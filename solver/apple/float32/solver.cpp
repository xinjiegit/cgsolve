// Compensated scaled-Givens solver: Algorithm 1 of the paper, using the arithmetic routines
// of its Section 2 (kernels.hpp, word_arithmetic.hpp).
#include "stable_qr.hpp"
#include <cassert>
#include "blocked_api.hpp"
#include "two_sided_basis_scalar.hpp"
#include "kernels.hpp"
#include "vector_update.hpp"
#include <dispatch/dispatch.h>
#include <atomic>
#include <cstring>
#include <memory>
#include "resident_team.hpp"
#include <cstdlib>
inline int cg_threads(const char*name,int fallback){return fallback;}
#include "io_kernels.hpp"

#include <algorithm>
#include <array>
#include <cfenv>
#include <cstddef>
#include <limits>
#include <new>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace stable_qr::detail {

// Every logical tile is copied before its first arithmetic read. Trailing tile
// padding is initialized independently to zero. Replay may update unused lanes;
// generation, compensation indices, export and substitution retain logical n.
// C++20 allocation creates implicit-lifetime scalar objects in this storage.
template<class T> struct AlignedMatrix {
    explicit AlignedMatrix(std::size_t count):data(static_cast<T*>(::operator new(count*sizeof(T),std::align_val_t(128)))){}
    ~AlignedMatrix(){::operator delete(data,std::align_val_t(128));}
    AlignedMatrix(const AlignedMatrix&)=delete;
    AlignedMatrix&operator=(const AlignedMatrix&)=delete;
    T&operator[](std::size_t i){return data[i];}
    const T&operator[](std::size_t i)const{return data[i];}
    T*data;
};

// Standard vector storage with a stronger base-alignment guarantee.
template<class U> struct CacheAlignedAllocator {
    using value_type=U;
    CacheAlignedAllocator() noexcept=default;
    template<class V> CacheAlignedAllocator(const CacheAlignedAllocator<V>&) noexcept {}
    template<class V> struct rebind {using other=CacheAlignedAllocator<V>;};
    [[nodiscard]] U* allocate(std::size_t count) {
        static_assert(alignof(U)<=128);
        if(count>std::numeric_limits<std::size_t>::max()/sizeof(U))throw std::bad_array_new_length{};
        return static_cast<U*>(::operator new(count*sizeof(U),std::align_val_t(128)));
    }
    void deallocate(U* pointer,std::size_t) noexcept {
        ::operator delete(pointer,std::align_val_t(128));
    }
    template<class V> bool operator==(const CacheAlignedAllocator<V>&) const noexcept {return true;}
    template<class V> bool operator!=(const CacheAlignedAllocator<V>&) const noexcept {return false;}
};

#ifndef CG_SMALL_F32_THRESHOLD
#define CG_SMALL_F32_THRESHOLD 512
#endif
static_assert(CG_SMALL_F32_THRESHOLD>=0,"small float32 threshold must be nonnegative");
#ifndef CG_LAZY_INPUT_MIN_N
#define CG_LAZY_INPUT_MIN_N 512
#endif
static_assert(CG_LAZY_INPUT_MIN_N>=0,"lazy input threshold must be nonnegative");

template<class T> struct State {
    explicit State(std::size_t order)
        : n(order), high(((n+16-1)/16)*n*16), diagonal_low(n), rhs(n), weight(n, T{1}),
          permutation(n), solution(n), raw_scores(n) {
        // Padding belongs to this allocation and never enters a logical column.
        if(n%16)for(std::size_t i=0;i<n;++i)
            for(std::size_t k=n%16;k<16;++k)high[(n/16)*n*16+i*16+k]=T(0);
    }

    const std::size_t n;
    // Internal storage uses 16-column tiles; external storage is column-major.
    AlignedMatrix<T> high;
    std::vector<T> diagonal_low;
    std::vector<Pair<T>,std::conditional_t<sizeof(T)==4,CacheAlignedAllocator<Pair<T>>,std::allocator<Pair<T>>>> rhs;
    std::vector<T> weight;
    std::vector<std::size_t> permutation;
    std::vector<T> solution;
    std::vector<T> raw_scores;
    bool use_blocked=false;
    std::atomic<std::uint64_t>block_gemms{0};
    bool raw_scores_ready=false;
    bool upper = false;
    bool banded = false;
    int input_shift = 0;
    T* async_factor=nullptr;
    std::size_t async_factor_ld=0;
    bool async_factor_complete=false;
    // Immutable until solve returns; external A is never written before finish.
    const T* lazy_input = nullptr;
    std::size_t lazy_lda = 0;

    T& cell(std::size_t i, std::size_t j) noexcept { return high[(j/16)*n*16+i*16+j%16]; }
    const T& cell(std::size_t i, std::size_t j) const noexcept { return high[(j/16)*n*16+i*16+j%16]; }
};

#include "layout_kernels.hpp"
#include "async_export.hpp"
#include "prep_fused_scan.hpp"

// Reject extents whose element/byte offset cannot be represented. Actual buffer
// lengths and provenance remain the caller's responsibility, as in the paper.
template<class T> bool extent_fits(std::size_t n, std::size_t ld) noexcept {
    constexpr std::size_t max_words =
        static_cast<std::size_t>(std::numeric_limits<std::ptrdiff_t>::max()) / sizeof(T);
    return n <= max_words && n - 1 <= (max_words - n) / ld;
}

// Section 2.2 / Listing 2, pp. 8-9; classifier order also p. 113.
template<class T> void classify(State<T>& s, const T* A, std::size_t lda) noexcept {
    const std::size_t n = s.n;
    s.upper = true;
    for (std::size_t j = 0; j < n && s.upper; ++j) {
        for (std::size_t i = j + 1; i < n; ++i) {
            if (A[i + j * lda] != T{0}) { s.upper = false; break; }
        }
    }
    s.banded = n >= 32 && !s.upper;
    if (s.banded) {
        const std::size_t lower_band = n / 4;
        for (std::size_t j = 0; j < n && s.banded; ++j) {
            for (std::size_t i = j + lower_band + 1; i < n; ++i) {
                if (A[i + j * lda] != T{0}) { s.banded = false; break; }
            }
        }
    }
}

template<class T> int select_input_scale(State<T>& s, const T* A,
                                         std::size_t lda, const T* b) {
    const bool cache_scores=!s.upper&&!s.banded;
    UInt<T> largest=cache_scores?largest_input_scores(A,s.n,lda,s.raw_scores.data()):largest_input(A,s.n,lda);
    if(largest>=exponent_mask<T>)return -3;
    for (std::size_t i = 0; i < s.n; ++i) {
        if (!finite(b[i])) return -3;
        largest = std::max(largest, bits(b[i]) & ~sign_mask<T>);
    }
    s.input_shift = 0;
    if (largest != 0) {
        const int E = binary_exponent(word<T>(largest));
        constexpr int L = Format<T>::preparation_limit;
        if (E > L || E < -L) s.input_shift = -E;
    }
    s.raw_scores_ready=cache_scores&&s.input_shift==0;
    return 0;
}

template<class T> int select_column_order(State<T>& s, const T* A, std::size_t lda) {
    std::iota(s.permutation.begin(), s.permutation.end(), std::size_t{0});
    if (s.upper || s.banded) return 0;

    constexpr int p = Format<T>::fraction_bits + 1;
    const std::size_t blocks = s.n / 16 + (s.n % 16 != 0 ? 1 : 0);
    // ceil(log2(blocks+4)) = bit_width(blocks+3), using only integers.
    const int r = static_cast<int>(std::bit_width(blocks + 3));
    const int cut = std::min(p - 1, r + std::max(0, p - 24));
    const UInt<T> clear_mask = ~((UInt<T>{1} << cut) - UInt<T>{1});
    std::vector<UInt<T>> keys(s.n);
    for (std::size_t j = 0; j < s.n; ++j) {
        if(s.raw_scores_ready) {
            const T score=nan(s.raw_scores[j])?std::numeric_limits<T>::infinity():s.raw_scores[j];
            keys[j]=bits(score)&clear_mask;
            continue;
        }
        std::array<T, 16> streams{}; // literal +0 in every stream
        if(s.input_shift==0)column_streams(A+j*lda,s.n,streams);
        else         for (std::size_t i = 0; i < s.n; ++i) {
            T a;
            if (!exact_input_scale(A[i + j * lda], s.input_shift, a)) return -3;
            streams[i % 16] = fma(a, a, streams[i % 16]);
        }
        // Ascending k permits this exact in-place reduction: each source pair
        // is consumed before a later destination can overwrite it.
        for (std::size_t width = 8; width != 0; width /= 2) {
            for (std::size_t k = 0; k < width; ++k) {
                streams[k] = add(streams[2 * k], streams[2 * k + 1]);
            }
        }
        const T score = nan(streams[0]) ? std::numeric_limits<T>::infinity() : streams[0];
        keys[j] = bits(score) & clear_mask;
    }
    std::sort(s.permutation.begin(), s.permutation.end(),
              [&keys](std::size_t a, std::size_t b) {
                  if (keys[a] != keys[b]) return keys[a] < keys[b];
                  return a < b;
              });
    return 0;
}

template<class T> int copy_prepared_input(State<T>& s, const T* A,
                                          std::size_t lda, const T* b) noexcept {
    const bool lazy=(true)&&!s.upper&&!s.banded&&s.input_shift==0
        &&s.n>=static_cast<std::size_t>(CG_LAZY_INPUT_MIN_N)
        &&(sizeof(T)!=4||s.n>=static_cast<std::size_t>(CG_SMALL_F32_THRESHOLD));
    if(lazy) { s.lazy_input=A;s.lazy_lda=lda; }
    else {
        s.lazy_input=nullptr;s.lazy_lda=0;
        if(copy_matrix(s,A,lda)!=0)return -3;
    }
    for (std::size_t i = 0; i < s.n; ++i) {
        if (!exact_input_scale(b[i], s.input_shift, s.rhs[i].high)) return -3;
        s.rhs[i].low = T{0};
        s.weight[i] = T{1};
    }
    return 0;
}

template<class T> void scale_pair(Pair<T>& p, int shift) noexcept {
    p.high = encode_power_of_two(p.high, shift);
    p.low = encode_power_of_two(p.low, shift);
}

// Recorded gates preserve the scalar arithmetic and row dependencies.
template<class T> struct RecordedGate {
    std::uint32_t j,i;
    struct Params { T alpha,beta; std::int16_t top_shift,bottom_shift; Form form; } gate;
    RecordedGate()=default;
    RecordedGate(std::size_t jj,std::size_t ii,const Gate<T>& g):j(jj),i(ii),gate{g.alpha,g.beta,std::int16_t(g.top_shift),std::int16_t(g.bottom_shift),g.form}{}
};
template<class T> void apply_columns(State<T>& s,const RecordedGate<T>& rec,std::size_t begin,std::size_t end) {
    const auto& r=rec.gate;const auto j=rec.j,i=rec.i;
    if(begin<=i && i<end) {
        update_span(&s.cell(j,begin),&s.cell(i,begin),0,i-begin,r);
        auto d=diagonal_update(r,s.cell(j,i),s.cell(i,i),s.diagonal_low[i]);
        s.cell(j,i)=d.top;s.cell(i,i)=d.bottom.high;s.diagonal_low[i]=d.bottom.low;
        if(i+1<end)update_span(&s.cell(j,i+1),&s.cell(i,i+1),0,end-i-1,r);
    } else if(begin<end)update_span(&s.cell(j,begin),&s.cell(i,begin),0,end-begin,r);
    if(r.top_shift)for(auto k=begin;k<end;++k)s.cell(j,k)=encode_power_of_two(s.cell(j,k),r.top_shift);
    if(r.bottom_shift){for(auto k=begin;k<end;++k)s.cell(i,k)=encode_power_of_two(s.cell(i,k),r.bottom_shift);
        if(begin<=i&&i<end)s.diagonal_low[i]=encode_power_of_two(s.diagonal_low[i],r.bottom_shift);}
}

#include "group_replay.hpp"
#include "cross_bank_replay.hpp"
#include "parallel_generate.hpp"
#include "vector_generate.hpp"

// Each task owns one column tile and consumes consecutive immutable banks.
template<class T> struct OriginalChunkReplay {
    static constexpr std::size_t adaptive_threshold32=3072;
    static constexpr std::size_t adaptive_threshold64=2048;
    static constexpr std::size_t small_workers=7,large_workers=11;
    struct alignas(128) Tile {
        std::atomic<std::size_t> progress{0};
        std::atomic<bool> busy{false};
        std::atomic<bool> sealed{false};
        std::size_t partial_groups22=0; // busy lock owns it; progress pins this bank
        bool copied=false; // accessed only while busy is held; never a hint
    };
    static constexpr std::size_t chunk=sizeof(T)==4?4:8;
    State<T>& s;
    const std::size_t panels;
    std::vector<std::unique_ptr<PanelRecords<T>>> banks;
    std::array<std::unique_ptr<PanelRecords<T>>,8> recycled22{};
    std::size_t recycled_count22=0; // caller only, before publication or after safe reclamation
    std::unique_ptr<Tile[]> tiles;
    std::atomic<std::size_t> published{0};
    std::atomic<std::size_t> started22{0};
    bool streaming22()const noexcept{return sizeof(T)==4&&!s.use_blocked&&s.n>=4096&&s.n<5120;}
    std::atomic<std::size_t> wanted{0};
    std::atomic<bool> stop{false};
    // One owner at a time advances the complete RHS bank prefix.
    struct alignas(128) RhsProgress {
        std::atomic<std::size_t> completed{0};
        std::atomic<bool> busy{false};
    } rhs;
    struct alignas(128) ExportProgress {
        std::atomic<std::size_t> completed{0};
        std::atomic<bool> busy{false};
    } output;
    static std::uint64_t read_rhs_fpcr() noexcept {
        std::uint64_t value;
        asm volatile("mrs %0, fpcr" : "=r"(value));
        return value;
    }
    const std::uint64_t rhs_fpcr=read_rhs_fpcr();
    std::size_t reclaimed=0; // accessed only by the caller
    explicit OriginalChunkReplay(State<T>& ss)
        :s(ss),panels(ss.n/16+(ss.n%16!=0)),banks(panels),tiles(new Tile[panels]) {}
    std::unique_ptr<PanelRecords<T>> acquire_stream22(std::size_t first,std::size_t end){
        assert(streaming22()&&end-first==16);
        if(recycled_count22){
            auto bank=std::move(recycled22[--recycled_count22]);
            bank->reset_stream22(first,end);return bank;
        }
        return std::make_unique<PanelRecords<T>>(s.n,first,end,0,true);
    }
    // Caller-only: tiles below sealed_prefix are permanently sealed.
    // The RHS prefix can lag generation and is an independent lifetime limit.
    void reclaim(std::size_t sealed_prefix) {
        auto safe=std::min(sealed_prefix,rhs.completed.load(std::memory_order_acquire));
        for(auto tile=sealed_prefix;tile<panels;++tile) {
            if(!tiles[tile].sealed.load(std::memory_order_acquire))
                safe=std::min(safe,tiles[tile].progress.load(std::memory_order_acquire));
        }
        // Indices are permanent: an old slot is cleared, never reused.
        while(reclaimed<safe) {
            if(streaming22()&&banks[reclaimed]&&banks[reclaimed]->streamed22&&recycled_count22<recycled22.size())
                recycled22[recycled_count22++]=std::move(banks[reclaimed]);
            else banks[reclaimed].reset();
            ++reclaimed;
        }
    }
    // Requires tiles[tile].busy. Different tiles write disjoint high words.
    bool copy_locked(std::size_t tile) noexcept {
        auto& state=tiles[tile];
        if(state.copied||s.lazy_input==nullptr)return false;
        copy_unscaled_input_tile(s,s.lazy_input,s.lazy_lda,tile*16);
        state.copied=true;
        return true;
    }
    bool process(std::size_t tile) {
        if(tile>=panels||stop.load(std::memory_order_acquire))return false;
        auto& state=tiles[tile];
        if(state.sealed.load(std::memory_order_acquire)||state.busy.load(std::memory_order_relaxed))return false;
        bool expected=false;
        if(!state.busy.compare_exchange_strong(expected,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
        if(state.sealed.load(std::memory_order_acquire)) {
            state.busy.store(false,std::memory_order_release);
            return false;
        }
        // Copy precedes every possible arithmetic read and occurs exactly once.
        // A copy alone is useful work even before the first bank is published.
        const bool copied_now=copy_locked(tile);
        const auto first=state.progress.load(std::memory_order_relaxed);
        const auto available=std::min(tile,streaming22()?started22.load(std::memory_order_acquire):published.load(std::memory_order_acquire));
        if(first>=available) {
            state.busy.store(false,std::memory_order_release);
            return copied_now;
        }
        if constexpr(sizeof(T)==4){
            if(streaming22()&&banks[first]->streamed22){
                const auto& bank=*banks[first];
                const auto ready=bank.ready_groups22.load(std::memory_order_acquire);
                const auto done=state.partial_groups22;
                assert(done<=ready&&ready<=4);
                if(done==ready){state.busy.store(false,std::memory_order_release);return copied_now;}
                const auto begin=tile*16;
                // Match replay_group's initialized independent final padding lanes.
                const auto end=std::min(s.n,begin+16);
                replay_stream_groups22(s,bank,done,ready,begin,end);
                CG_STREAM22_HOOK(3,first,done,ready);
                state.partial_groups22=ready;
                if(ready==4){
                    const auto complete=std::min(tile,published.load(std::memory_order_acquire));
                    const auto batch_end=first+std::min(chunk,complete>first?complete-first:std::size_t(1));
                    for(auto k=first+1;k<batch_end;++k){
                        const auto& next_bank=*banks[k];
                        assert(next_bank.streamed22&&next_bank.ready_groups22.load(std::memory_order_relaxed)==4);
                        replay_stream_groups22(s,next_bank,0,4,begin,end);
                        CG_STREAM22_HOOK(3,k,0,4);
                    }
                    state.partial_groups22=0;
                    state.progress.store(batch_end,std::memory_order_release);
                }
                state.busy.store(false,std::memory_order_release);
                return true;
            }
        }
        const auto last=first+std::min(chunk,available-first);
        const auto begin=tile*16,end=std::min(s.n,begin+16);
        replay_selected_chunk(s,banks,first,last,begin,end);
        state.progress.store(last,std::memory_order_release);
        state.busy.store(false,std::memory_order_release);
        return true;
    }
    bool process_export() noexcept {
        if(s.async_factor==nullptr||stop.load(std::memory_order_acquire)
           ||output.busy.load(std::memory_order_relaxed))return false;
        if(output.completed.load(std::memory_order_relaxed)>=published.load(std::memory_order_acquire))return false;
        bool expected=false;
        if(!output.busy.compare_exchange_strong(expected,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
        const auto panel=output.completed.load(std::memory_order_relaxed);
        const auto available=published.load(std::memory_order_acquire);
        if(panel>=available||stop.load(std::memory_order_acquire)) {
            output.busy.store(false,std::memory_order_release);
            return false;
        }
        // Publication follows generation: no later task writes these columns.
        export_completed_panel(s,s.async_factor,s.async_factor_ld,panel*16);
#ifdef CG_ASYNC_EXPORT_TEST_HOOK
        CG_ASYNC_EXPORT_TEST_HOOK(panel);
#endif
        output.completed.store(panel+1,std::memory_order_release);
        output.busy.store(false,std::memory_order_release);
        return true;
    }
    void drain_export() noexcept {
        if(s.async_factor==nullptr)return;
        while(output.completed.load(std::memory_order_acquire)<panels)
            if(!process_export())asm volatile("yield");
        s.async_factor_complete=true; // caller only; finish executes after join
    }
    bool process_rhs() {
        if(stop.load(std::memory_order_acquire)||rhs.busy.load(std::memory_order_relaxed))return false;
        // This is a readiness hint only; locked checks below authorize access.
        if(rhs.completed.load(std::memory_order_relaxed)>=published.load(std::memory_order_acquire))return false;
        if(read_rhs_fpcr()!=rhs_fpcr)return false;
        bool expected=false;
        if(!rhs.busy.compare_exchange_strong(expected,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
        const auto first=rhs.completed.load(std::memory_order_relaxed);
        const auto available=published.load(std::memory_order_acquire);
        if(first>=available||stop.load(std::memory_order_acquire)) {
            rhs.busy.store(false,std::memory_order_release);
            return false;
        }
        // No matrix/weight reads: this task owns RHS and one immutable bank.
        replay_rhs(s,*banks[first]);
        rhs.completed.store(first+1,std::memory_order_release);
        rhs.busy.store(false,std::memory_order_release);
        return true;
    }
    void drain_rhs() {
        // Success path only: caller FPCR still equals the captured environment.
        while(rhs.completed.load(std::memory_order_acquire)<panels) {
            if(!process_rhs())asm volatile("yield");
        }
    }
    bool help(std::size_t& cursor) {
        if(process(wanted.load(std::memory_order_relaxed)))return true;
        if(process_rhs())return true;
        if(process_export())return true;
        // Local cursors avoid a contended global atomic task counter.
        const auto attempts=std::min(panels,std::size_t(8));
        for(std::size_t i=0;i<attempts;++i) {
            if(cursor>=panels)cursor=0;
            const auto tile=cursor++;
            if(process(tile))return true;
        }
        return false;
    }
    static void worker(void* raw,std::size_t id) {
        auto& job=*static_cast<OriginalChunkReplay*>(raw);
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(0,id);
#endif
        std::size_t cursor=id+1;
        std::size_t idle_scans=0;
        while(!job.stop.load(std::memory_order_acquire)) {
            if constexpr(sizeof(T)==4) {
            if(job.help(cursor))idle_scans=0;
            else if(++idle_scans>=8) {
                idle_scans=0;
                std::this_thread::yield();
            } else asm volatile("yield");
            } else if(!job.help(cursor))asm volatile("yield");
        }
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(1,id);
#endif
    }
    void seal(std::size_t tile,std::size_t& cursor) {
        auto& state=tiles[tile];
        for(;;) {
            if(state.progress.load(std::memory_order_acquire)==tile) {
                bool expected=false;
                if(state.busy.compare_exchange_strong(expected,true,std::memory_order_acquire,std::memory_order_relaxed)) {
                    // Tile zero has no incoming banks, so sealing must also copy.
                    copy_locked(tile);
                    state.sealed.store(true,std::memory_order_release);
                    // Retain the lock permanently: this tile now belongs to caller.
                    return;
                }
            }
            if(!help(cursor))asm volatile("yield");
        }
    }
};


#include "ordered_block_replay.hpp"

// Shared across formats/schedules, private to the calling application thread.
inline ResidentTeam& cached_execution_team(std::size_t workers) {
    static thread_local std::array<std::unique_ptr<ResidentTeam>,12> owners{};
    assert(workers>0&&workers<owners.size());
    if(workers==0||workers>=owners.size())std::abort();
    auto& owner=owners[workers];
    if(!owner)owner=std::make_unique<ResidentTeam>(workers,0);
    return *owner;
}


template<class T> int eliminate_small(State<T>& s) {
    constexpr std::size_t replay_count=7;
    auto& trailing=cached_execution_team(replay_count);
    std::unique_ptr<PanelRecords<T>> old_records;
    std::unique_ptr<Replay<T>> old_job;
    bool replay_submitted=false;
    auto join=[&]() noexcept {
        if(replay_submitted){
            Replay<T>::worker(old_job.get(),replay_count);
            trailing.wait();
            replay_submitted=false;
        }
        old_job.reset();old_records.reset();
    };
#ifdef CG_PIPELINE_TEST_HOOK
    struct TracedSmallReplay {
        static void worker(void* raw,std::size_t id) {
            CG_PIPELINE_TEST_HOOK(0,id);
            Replay<T>::worker(raw,id);
            CG_PIPELINE_TEST_HOOK(1,id);
        }
    };
#endif
    struct SmallBarrierGuard {
        ResidentTeam& team;
        decltype(join)& join_work;
        bool started=false;
        ~SmallBarrierGuard() noexcept {
            join_work();
            team.end_batch();
#ifdef CG_PIPELINE_TEST_HOOK
            CG_PIPELINE_TEST_HOOK(4,started);
#endif
        }
    } guard{trailing,join};
    trailing.begin_batch();guard.started=true;
    std::array<std::vector<RecordedGate<T>>,16> columns;
    
    for(std::size_t first=0;first<s.n;first+=16){
        const auto end=std::min(s.n,first+16);
        for(auto& col:columns)col.clear();
        std::unique_ptr<PanelRecords<T>> next;
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(2,first/16);
#endif
        next=std::make_unique<PanelRecords<T>>(s.n,first,end,0);
        Generator<T> generator{s,first,end,columns};
        generator.error.store(generate_rank_panel(s,first,end,*next));
        if(int error=generator.error.load())return error;
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(3,first/16);
#endif
        next->prepare();
        // Previous replay owns its immutable records until every reader joins.
        join();
        if(next){
            old_records=std::move(next);
            old_job=std::make_unique<Replay<T>>(s,*old_records,end);
#ifdef CG_PIPELINE_TEST_HOOK
            trailing.submit(&TracedSmallReplay::worker,old_job.get());
#else
            trailing.submit(&Replay<T>::worker,old_job.get());
#endif
            replay_submitted=true;
            // The first trailing tile belongs exclusively to this caller;
            // Replay::next starts after it. Far-tile workers and the RHS worker
            // retain their original arithmetic and disjoint storage ownership.
            // Completing it locally makes next-panel values available before
            // the following generation without waiting for a worker handoff.
            if(end<s.n)replay_group(s,*old_records,end,std::min(s.n,end+16));
            old_job->priority_ready.store(true,std::memory_order_release);
        }
    }
    return 0;
}

#ifndef CG_ASYNC_EXPORT_MIN_N
#define CG_ASYNC_EXPORT_MIN_N 512
#endif
static_assert(CG_ASYNC_EXPORT_MIN_N>=0,"async export threshold must be nonnegative");

template<class T> int eliminate(State<T>& s) {
    if constexpr(sizeof(T)==4)if(s.n<static_cast<std::size_t>(CG_SMALL_F32_THRESHOLD))return eliminate_small(s);
    const auto threshold=sizeof(T)==4?ChunkReplay<T>::adaptive_threshold32:ChunkReplay<T>::adaptive_threshold64;
    const bool large=s.n>=threshold;
    const auto worker_count=(sizeof(T)==4&&s.use_blocked&&s.n==4097)?std::size_t(8):(s.use_blocked?(sizeof(T)==4?std::size_t(8):std::size_t(7)):(large?ChunkReplay<T>::large_workers:ChunkReplay<T>::small_workers));
    auto& team=cached_execution_team(worker_count);
    ChunkReplay<T> job(s);
    std::size_t cursor=0;
    struct ChunkBatchGuard {
        ResidentTeam& team;
        ChunkReplay<T>& job;
        bool submitted=false;
        ~ChunkBatchGuard() noexcept {
            job.stop.store(true,std::memory_order_release);
            if(submitted)team.wait();
            team.end_batch();
#ifdef CG_PIPELINE_TEST_HOOK
            CG_PIPELINE_TEST_HOOK(4,submitted);
#endif
        }
    } guard{team,job};
    team.begin_batch();
    team.submit(&ChunkReplay<T>::worker,&job);
    guard.submitted=true;
    for(std::size_t panel=0;panel<job.panels;++panel) {
        job.seal(panel,cursor);
        const auto first=panel*16,end=std::min(s.n,first+16);
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(2,panel);
#endif
        if constexpr(sizeof(T)==4){
            if(job.streaming22()&&end-first==16){
                job.banks[panel]=job.acquire_stream22(first,end);
                auto& bank=*job.banks[panel];
                job.started22.store(panel+1,std::memory_order_release);
                CG_STREAM22_HOOK(0,panel,0,0);
                int error=generate_stream_half22(s,first,first+8,end,bank);
                if(error)return error;
                bank.prepare_stream22(first,first+8);
                CG_STREAM22_HOOK(1,panel,0,2);
                error=generate_stream_half22(s,first+8,end,end,bank);
                if(error)return error;
                bank.prepare_stream22(first+8,end);
                CG_STREAM22_HOOK(2,panel,2,4);
#ifdef CG_PIPELINE_TEST_HOOK
                CG_PIPELINE_TEST_HOOK(3,panel);
#endif
                job.published.store(panel+1,std::memory_order_release);
                job.wanted.store(panel+1,std::memory_order_relaxed);
                job.reclaim(panel+1);
                continue;
            }
        }
        auto next=std::make_unique<PanelRecords<T>>(s.n,first,end,0);
        int error=0;
        if constexpr(sizeof(T)==4){
            if(s.use_blocked&&end-first==16){
                // BLOCKED_FAST24_BEGIN
                error=generate_stream_half22(s,first,first+8,end,*next);
                if(!error)error=generate_stream_half22(s,first+8,end,end,*next);
                // BLOCKED_FAST24_END
            }else error=generate_rank_panel(s,first,end,*next);
        }else error=generate_rank_panel(s,first,end,*next);
        if(error)return error;
#ifdef CG_PIPELINE_TEST_HOOK
        CG_PIPELINE_TEST_HOOK(3,panel);
#endif
        next->prepare();
        job.banks[panel]=std::move(next);
        job.prepare_cache(panel);
        job.published.store(panel+1,std::memory_order_release);
        if(job.streaming22())job.started22.store(panel+1,std::memory_order_release);
        job.wanted.store(panel+1,std::memory_order_relaxed);
        // RHS replay may overlap generation of the following panel.
        job.reclaim(panel+1);
    }
    job.drain_rhs();
    job.drain_export();
    job.reclaim(job.panels);
    return 0;
}

// Listing 6, pp. 12-13. Export precedes substitution; padding is untouched.
#include "solve_vector.hpp"
#include "export_float.hpp"
#include "contiguous_solve.hpp"
template<class T> int finish(State<T>& s, T* factor, std::size_t ldr, T* x) {
    for (Pair<T>& c : s.rhs) c = fast_sum(c.high, c.low);
    for (std::size_t j = 0; j < s.n; ++j) {
        if (s.cell(j, j) == T{0}) return static_cast<int>(j + 1);
    }
    if(factor!=nullptr&&!(s.async_factor_complete&&s.async_factor==factor&&s.async_factor_ld==ldr)){
        if constexpr(sizeof(T)==4)export_float(s,factor,ldr);else export_double(s,factor,ldr);
    }

    if (s.n == 1) {
        // Keep the specified scalar shortcut, including its rounded sum.
        const T numerator = add(s.rhs[0].high, s.rhs[0].low);
        s.solution[0] = divide(numerator, s.cell(0, 0));
    } else {
        bool done=false;
        if(factor){contiguous_substitute(s,factor,ldr);done=true;}
        if(!done){
        constexpr std::size_t W = Format<T>::solve_group;
        for (std::size_t cursor = s.n; cursor != 0; --cursor) {
            const std::size_t j = cursor - 1;
            s.solution[j] = corrected_quotient(Pair<T>{s.cell(j, j), s.diagonal_low[j]}, s.rhs[j]);
            const T alpha = -s.solution[j]; // propagate only this one-word answer
            std::size_t i = 0;
            while (j - i >= W) {
                bool any_nonzero = false;
                for (std::size_t k = i; k < i + W; ++k) {
                    if (s.cell(k, j) != T{0}) any_nonzero = true;
                }
                if (any_nonzero) {
                    solve_update(s,alpha,i,j);
                }
                i += W;
            }
            while (i < j) {
                if (s.cell(i, j) != T{0}) s.rhs[i] = add_product(alpha, s.cell(i, j), s.rhs[i]);
                ++i;
            }
        }
    }
    }
    for (T y : s.solution) if (!finite(y)) return -2;
    // solution is a separate snapshot. No inverse input scale is applied.
    for (std::size_t j = 0; j < s.n; ++j) x[s.permutation[j]] = s.solution[j];
    return 0;
}

#include "structured.hpp"

template<class T> int solve(int order, const T* A, int in_ld, const T* b, T* x,
                            T* factor, int out_ld, bool accelerated=false, std::uint64_t*gemms=nullptr,
                            bool allow_structured=true) {
    if (order < 1 || in_ld < order || A == nullptr || b == nullptr || x == nullptr) return -1;
    if ((factor == nullptr && out_ld != 0) || (factor != nullptr && out_ld < order)) return -1;
    const std::size_t n = static_cast<std::size_t>(order);
    const std::size_t lda = static_cast<std::size_t>(in_ld);
    const std::size_t ldr = static_cast<std::size_t>(out_ld);
    if (!extent_fits<T>(n, n) || !extent_fits<T>(n, lda) ||
        (factor != nullptr && !extent_fits<T>(n, ldr))) return -1;
    // Added interface guard, not a numerical policy change on valid inputs.
    // FTZ/DAZ and enabled traps remain caller prerequisites; no FP mode is set.
    if (std::fegetround() != FE_TONEAREST) return -5;
    // Remark rem:structured: specialized O(n) path, checked before any allocation.
    if (allow_structured && is_structured(n, A, lda))
        return solve_structured(n, A, lda, b, x, factor, ldr);

    State<T> s(n);
    assert(!accelerated);s.use_blocked=false;
    classify(s, A, lda);
    int status = select_input_scale(s, A, lda, b);
    if (status != 0) return status;
    status = select_column_order(s, A, lda);
    if (status != 0) return status;
    status = copy_prepared_input(s, A, lda, b);
    if (status != 0) return status;
    std::fill(s.diagonal_low.begin(), s.diagonal_low.end(), T{0});
    // Never export into a deferred input source. Partial overlap falls back too.
    if((true)&&factor!=nullptr&&!s.upper
       &&s.n>=static_cast<std::size_t>(CG_ASYNC_EXPORT_MIN_N)
       &&(sizeof(T)!=4||s.n>=static_cast<std::size_t>(CG_SMALL_F32_THRESHOLD))
       &&async_factor_disjoint(A,lda,factor,ldr,s.n)) {
        s.async_factor=factor;s.async_factor_ld=ldr;
    }
    if (!s.upper) {
        status = eliminate(s);
        if (status != 0) return status;
    }
    if(gemms)*gemms=s.block_gemms.load(std::memory_order_relaxed);
    return finish(s, factor, ldr, x);
}

template<class T> int solve_noexcept(int n, const T* A, int lda, const T* b, T* x,
                                     T* factor, int ldr, bool allow_structured=true) noexcept {
    try {
        return solve(n, A, lda, b, x, factor, ldr, false, nullptr, allow_structured);
    } catch (const std::bad_alloc&) {
        return -4;
    } catch (const std::length_error&) {
        return -4;
    }
}


// One arithmetic program, with physical 16-column tiles and ordered
// blocks of panel records. No residual acceptance or rejection path.
template<class T>
inline int solve_ordered(int n,const T*A,int lda,const T*b,T*x,T*factor,int ldr,
                         bool allow_structured=true)noexcept{
 cg_blocked::stats={};
 return solve_noexcept(n,A,lda,b,x,factor,ldr,allow_structured);
}

// General elimination only (Algorithm 1), bypassing the structured path.
template<class T>
inline int solve_general(int n,const T*A,int lda,const T*b,T*x,T*factor,int ldr)noexcept{
 return solve_ordered(n,A,lda,b,x,factor,ldr,false);
}

} // namespace stable_qr::detail

namespace stable_qr {
#ifndef CG_FLOAT64_ONLY
int solve_f32(int n, const float* A, int lda, const float* b, float* x,
              float* factor_high, int ld_factor) noexcept {
    return detail::solve_ordered(n, A, lda, b, x, factor_high, ld_factor);
}
#endif
#ifndef CG_FLOAT32_ONLY
int solve_f64(int n, const double* A, int lda, const double* b, double* x,
              double* factor_high, int ld_factor) noexcept {
    return detail::solve_ordered(n, A, lda, b, x, factor_high, ld_factor);
}
#endif
} // namespace stable_qr

#include "harness_api.hpp"
namespace stable_qr::harness {
#ifndef CG_FLOAT64_ONLY
int solve_general_f32(int n, const float* A, int lda, const float* b, float* x, float* factor, int ldr) noexcept {
    return detail::solve_general(n, A, lda, b, x, factor, ldr);
}
int solve_structured_plain_f32(int n, const float* A, int lda, const float* b, float* x, float* factor, int ldr) noexcept {
    try { return detail::solve_structured(std::size_t(n), A, std::size_t(lda), b, x, factor, std::size_t(ldr), true); }
    catch (...) { return -4; }
}
bool is_structured_f32(int n, const float* A, int lda) noexcept {
    return detail::is_structured(std::size_t(n), A, std::size_t(lda));
}
#endif
#ifndef CG_FLOAT32_ONLY
int solve_general_f64(int n, const double* A, int lda, const double* b, double* x, double* factor, int ldr) noexcept {
    return detail::solve_general(n, A, lda, b, x, factor, ldr);
}
int solve_structured_plain_f64(int n, const double* A, int lda, const double* b, double* x, double* factor, int ldr) noexcept {
    try { return detail::solve_structured(std::size_t(n), A, std::size_t(lda), b, x, factor, std::size_t(ldr), true); }
    catch (...) { return -4; }
}
bool is_structured_f64(int n, const double* A, int lda) noexcept {
    return detail::is_structured(std::size_t(n), A, std::size_t(lda));
}
#endif
} // namespace stable_qr::harness
