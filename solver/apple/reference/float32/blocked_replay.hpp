#define CG_BLOCK_WIDTH 16
#define CG_BLOCK_MIN_N 4096
#pragma once
#include "protected_group.hpp"
#include "formation_register32.hpp"
#include "split_prefix27.hpp"
#include "sme_packed_noinit29.hpp"
#include "deferred_matrix30.hpp"
#include "coallocate31.hpp"
#include "cache_arena32.hpp"
#ifndef CG_BLOCK_WIDTH
#define CG_BLOCK_WIDTH 128
#endif
#ifndef CG_BLOCK_MIN_N
#define CG_BLOCK_MIN_N 5120
#endif
static_assert(CG_BLOCK_WIDTH>0);
// Experimental reassociated path. Solution acceptance is separately certified.
// Typed float32 uses P64/B64/G4; double geometry remains P128/B128/G8.
template<class T> inline constexpr std::size_t cg_basis18_geometry_pivots=sizeof(T)==4?64:128;
template<class T> struct BlockTransform {
 static constexpr std::size_t P=cg_basis18_geometry_pivots<T>;
 std::size_t low,rows;cg_cache_arena32::Matrix<T> matrix;
 std::conditional_t<sizeof(T)==4,cg_coallocate31::PackedView<T>,std::vector<T>> sme_packed25;
 bool physical=false;std::vector<typename PanelRecords<T>::Group>physical_groups;
 BlockTransform(std::size_t l,std::size_t r,bool defer30):low(l),rows(r),matrix((P+r)*(P+r),0,defer30){}
};
template<class T> struct BlockCache {
 std::size_t first,boundary;cg_cache_arena32::Owner<T> arena32;std::vector<BlockTransform<T>> blocks;
 std::vector<typename PanelRecords<T>::Group>prefix_groups;
 std::unique_ptr<std::atomic<int>[]>ready,matrix_ready,pivot_ready27;
 std::atomic<std::size_t>formed{0};
 std::unique_ptr<cg_basis18::Coefficients<T>>workspace;
};
template<class T> struct ChunkReplay:OriginalChunkReplay<T>{
 static constexpr std::size_t cohort_width64=8;
 using Cache=BlockCache<T>;
 static constexpr std::size_t P=cg_basis18_geometry_pivots<T>,B=P,G=P/16;
 static_assert(P%16==0&&cohort_width64%G==0);
 using Base=OriginalChunkReplay<T>;
 using Base::s;using Base::panels;using Base::banks;using Base::tiles;
 using Base::published;using Base::wanted;using Base::stop;
 struct alignas(128) Cohort {
  std::atomic<bool>busy{false};std::vector<T> input,output,swapped;
  std::unique_ptr<T[]>coordinates;
  Cohort():input((P+B)*16*cohort_width64),output(input.size()),swapped(input.size()){}
 };
 std::unique_ptr<Cohort[]>cohorts;
 std::vector<std::unique_ptr<Cache>>cache;
 std::size_t cache_reclaimed=0;
#include "two_sided_methods.hpp"
 explicit ChunkReplay(State<T>&ss):Base(ss),
  cohorts(ss.use_blocked?new Cohort[(panels+cohort_width64-1)/cohort_width64]:nullptr),
  cache(ss.use_blocked?(panels+G-1)/G:0){
  if constexpr(sizeof(T)==4||sizeof(T)==8)if(cohorts){
   if(s.n>std::numeric_limits<std::size_t>::max()/coordinate_stride/sizeof(T))throw std::bad_array_new_length{};
   coordinate_valid=std::make_unique<unsigned char[]>(panels);
   for(std::size_t c=0;c<(panels+cohort_width64-1)/cohort_width64;++c)
    cohorts[c].coordinates.reset(new T[s.n*coordinate_stride]);
  }
 }
 void prepare_cache(std::size_t panel){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   if(!cohorts||(panel+1)%G!=0)return;
   const auto first=panel+1-G;
   for(auto k=first;k<=panel;++k)if(!banks[k])return;
   if(banks[panel]->end-banks[first]->first!=P)return;
   auto v=std::make_unique<Cache>();v->first=first;v->boundary=banks[panel]->end;
   if constexpr(sizeof(T)!=4&&sizeof(T)!=8)
    for(auto k=first;k<=panel;++k)for(const auto&g:banks[k]->groups)
     v->boundary=std::max(v->boundary,g.suffix);
   if constexpr(sizeof(T)==4||sizeof(T)==8)
    v->boundary+=std::min((B-v->boundary%B)%B,s.n-v->boundary);
#ifdef CG_BASIS_TEST_BOUNDARY
   if constexpr(sizeof(T)==4||sizeof(T)==8){
    const auto ordinary_boundary=v->boundary;
    v->boundary=CG_BASIS_TEST_BOUNDARY(v->first,v->boundary,s.n);
    assert(v->boundary>=ordinary_boundary&&v->boundary<=s.n&&
           (v->boundary%B==0||v->boundary==s.n));
   }
#endif
   if constexpr(sizeof(T)==4||sizeof(T)==8){
    // Prefix helpers do not clip mixed lists by row_end. Filter only if needed.
    bool filter=false;std::size_t group_count=0;
    for(auto k=first;k<=panel;++k){group_count+=banks[k]->groups.size();
     for(const auto&g:banks[k]->groups)filter|=g.suffix>v->boundary;
    }
    if(filter){v->prefix_groups.reserve(group_count);
     for(auto k=first;k<=panel;++k)for(const auto&g:banks[k]->groups){
      typename PanelRecords<T>::Group pg{g.first,g.count,g.suffix,g.packed,{}};
      const auto end=std::lower_bound(g.mixed.begin(),g.mixed.end(),v->boundary);
      pg.mixed.reserve(std::size_t(end-g.mixed.begin()));pg.mixed.insert(pg.mixed.end(),g.mixed.begin(),end);
      v->prefix_groups.push_back(std::move(pg));
     }
    }
   }
   for(auto low=v->boundary;low<s.n;low+=B){
    const auto rows=std::min(B,s.n-low),d=P+rows;
    v->blocks.emplace_back(low,rows,sizeof(T)==4&&s.n==4097);auto&block=v->blocks.back();
    if constexpr(sizeof(T)==4||sizeof(T)==8){
     const auto high=low+rows;
     for(auto k=first;k<=panel&&!block.physical;++k)for(const auto&g:banks[k]->groups)
      if(!block.physical)for(auto i=low;i<std::min(high,g.suffix)&&!block.physical;++i)
       for(std::size_t p=0;p<g.count;++p){const auto&r=banks[k]->gate(g.first+p,i);
        if(r.form!=Form::ordinary||r.top_shift||r.bottom_shift){block.physical=true;break;}
       }
     if(block.physical){
      std::size_t groups=0;for(auto k=first;k<=panel;++k)groups+=banks[k]->groups.size();
      block.physical_groups.reserve(groups);
      for(auto k=first;k<=panel;++k)for(const auto&g:banks[k]->groups){
       typename PanelRecords<T>::Group pg{g.first,g.count,std::max(low,g.suffix),g.packed,{}};
       const auto begin=std::lower_bound(g.mixed.begin(),g.mixed.end(),low);
       const auto end=std::lower_bound(begin,g.mixed.end(),high);
       pg.mixed.reserve(std::size_t(end-begin));pg.mixed.insert(pg.mixed.end(),begin,end);
       block.physical_groups.push_back(std::move(pg));
      }
     }
    }
    const bool packed31=sizeof(T)==4&&s.n==4097&&rows==64&&!block.physical&&cg_blocked::api().sme_products25;
    block.matrix.request32(packed31?8192:0);
   }
   if(split_prefix27()&&!v->blocks.empty()){
    std::size_t words32=0;
    for(const auto&block:v->blocks)words32+=block.matrix.words32();
    v->arena32.allocate32(words32,v->blocks.size());
    auto*next32=v->arena32.data();
    for(auto&block:v->blocks){
     block.matrix.bind32(next32);
     if constexpr(sizeof(T)==4)if(block.matrix.tail32())
      block.sme_packed25.bind31(block.matrix.data(),block.matrix.size());
     next32+=block.matrix.words32();
    }
    assert(next32==v->arena32.data()+words32);
   }
   v->ready=std::make_unique<std::atomic<int>[]>(v->blocks.size());
   if constexpr(sizeof(T)==4||sizeof(T)==8){
    v->matrix_ready=std::make_unique<std::atomic<int>[]>(v->blocks.size());
    if(split_prefix27())v->pivot_ready27=std::make_unique<std::atomic<int>[]>(v->blocks.size());
    if(!v->blocks.empty()&&!split_prefix27())v->workspace=std::make_unique<cg_basis18::Coefficients<T>>(P,B);
   }
   cache[first/G]=std::move(v);
  }
 }

 void form_block(Cache&v,std::size_t index){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   auto&block=v.blocks[index];const auto low=block.low,rows=block.rows,d=P+rows;
   block.matrix.prepare30(block.physical);
   if constexpr(sizeof(T)==4||sizeof(T)==8)if(block.physical){
    // No general transform or inverse is constructed for this block.
    v.matrix_ready[index].store(2,std::memory_order_release);return;
   }
   auto&c=block.matrix;
    for(std::size_t i=0;i<d;++i)c[i*d+i]=1;
    if constexpr(sizeof(T)==4){
     const auto pivots=std::size_t(P);
     for(auto k=v.first;k<v.first+G;++k)for(const auto&g:banks[k]->groups){
      const auto local=g.first-v.first*16;
      for(std::size_t column=0;column<d;column+=16){
       // Future pivot columns and earlier victim rows are structurally zero.
       if(column<pivots&&column>=local+g.count)continue;
       const auto first_victim=column<pivots?std::size_t(0):column-pivots;
       if(first_victim>=rows)continue;
       if(g.count==4&&column+16<=d){
        const auto*coeff=banks[k]->packed.get()+g.packed+(low+first_victim)*8;
        cg_form_g4_f32(c.data(),d,local,pivots+first_victim,pivots+rows,column,coeff);
       }else{
        const auto last_column=std::min(d,column+16);
        for(auto i=first_victim;i<rows;++i)for(std::size_t p=0;p<g.count;++p){
         const auto r=banks[k]->gate(g.first+p,low+i);
         auto*top=c.data()+(local+p)*d;auto*bottom=c.data()+(pivots+i)*d;
         for(auto col=column;col<last_column;++col){
          const auto old_top=top[col],old_bottom=bottom[col];
          bottom[col]=std::fma(-r.beta,old_top,old_bottom);
          top[col]=std::fma(r.alpha,old_bottom,old_top);
         }
        }
       }
      }
     }
     // The exact-real diagonal blocks are unit lower. Reassert their stored
     // structural entries after the extra zero FMAs used by full strips.
     for(std::size_t i=0;i<pivots;++i){
      c[i*d+i]=T{1};
      for(auto j=i+1;j<pivots;++j)c[i*d+j]=T{0};
     }
     for(std::size_t i=0;i<rows;++i){
      c[(pivots+i)*d+pivots+i]=T{1};
      for(auto j=i+1;j<rows;++j)c[(pivots+i)*d+pivots+j]=T{0};
     }
#ifdef CG_FORM_REGISTER32_HOOK
     CG_FORM_REGISTER32_HOOK(v.first,low,rows,pivots);
#endif
    }else{
    for(auto k=v.first;k<v.first+G;++k)for(const auto&g:banks[k]->groups)
     for(std::size_t i=0;i<rows;++i)for(std::size_t p=0;p<g.count;++p){
      const auto j=g.first+p,local=j-v.first*16;
      const auto r=banks[k]->gate(j,low+i);
      // Every block reaching this point has only ordinary, unscaled records.
      auto*top=c.data()+local*d;auto*bottom=c.data()+(P+i)*d;
      // Ordinary star updates leave both diagonal blocks unit lower
      // triangular. Before (local,i), support is pivots <=local and victims <=i.
      for(std::size_t col=0;col<local;++col){const auto old=bottom[col];
       bottom[col]=std::fma(-r.beta,top[col],old);
       top[col]=std::fma(r.alpha,old,top[col]);
      }
      bottom[local]=-r.beta;
      for(std::size_t col=P;col<P+i;++col){const auto old=bottom[col];
       bottom[col]=std::fma(-r.beta,top[col],old);
       top[col]=std::fma(r.alpha,old,top[col]);
      }
      top[P+i]=r.alpha;
     }
    }
   // Top row columns become [victims, pivots]; bottom rows stay unchanged.
   T reordered[(P+B)];
   for(std::size_t row=0;row<P;++row){
    auto*src=c.data()+row*d;
    std::memcpy(reordered,src+P,rows*sizeof(T));
    std::memcpy(reordered+rows,src,P*sizeof(T));
    std::memcpy(src,reordered,d*sizeof(T));
   }
   if constexpr(sizeof(T)==4||sizeof(T)==8)v.matrix_ready[index].store(2,std::memory_order_release);
   else v.ready[index].store(2,std::memory_order_release);
  }
 }
 void ensure_block(Cache&v,std::size_t index){
  if constexpr(sizeof(T)==4||sizeof(T)==8){ensure_coordinates(v,index);return;}
  auto claim=[&](std::size_t q){int expected=0;
   if(!v.ready[q].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed))return false;
   form_block(v,q);return true;
  };
  if(v.ready[index].load(std::memory_order_acquire)==2||claim(index))return;
  auto next=index+1;
  while(v.ready[index].load(std::memory_order_acquire)!=2){
   // Form independent future blocks while another reader owns this block.
   // The tile locks and unchanged progress pin the cache and all bank records.
   if(next<v.blocks.size())claim(next++);else asm volatile("yield");
  }
 }

 void reclaim(std::size_t prefix){
  Base::reclaim(prefix);
  // Typed coordinates at progress g still read cache g-1's bases.
  constexpr std::size_t retained_banks=2*G;
  while(cohorts&&cache_reclaimed+retained_banks<=this->reclaimed){
   cache[cache_reclaimed/G].reset();cache_reclaimed+=G;
  }
 }

 void apply(Cache&v,Cohort&cohort,std::size_t base,std::size_t count){
  if constexpr(sizeof(T)==4||sizeof(T)==8){apply_coordinates(v,cohort,base,count);return;}
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   for(auto k=v.first;k<v.first+G;++k)for(const auto&g:banks[k]->groups)
    for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16,end=std::min(s.n,begin+16);
     if constexpr(std::is_same_v<T,double>){
      if(g.count==3&&end-begin==16){
       cross_bank_group3_prefix(s,*banks[k],g,begin,end,v.boundary);continue;
      }
     }
     cross_bank_original_prefix(s,*banks[k],g,begin,end,v.boundary);
    }
   cg_blocked::ThreadMode mode(cg_blocked::api());
   const auto first_col=base*16,words=std::min(s.n-first_col,count*16);
   auto pack=[&](T*buffer,std::size_t local,std::size_t row,std::size_t rows){
    for(std::size_t first=0;first<rows;first+=std::size_t(16)){
     const auto last=std::min(rows,first+std::size_t(16));
     for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16,offset=q*16;
      const auto len=std::min(std::size_t(16),s.n-begin);
      if(len==16){
       const auto*src=&s.cell(row+first,begin);auto*dst=buffer+(local+first)*words+offset;
       for(auto r=first;r<last;++r){std::memcpy(dst,src,16*sizeof(T));src+=16;dst+=words;}
      }else for(auto r=first;r<last;++r)
       std::memcpy(buffer+(local+r)*words+offset,&s.cell(row+r,begin),len*sizeof(T));
     }
    }
   };
   auto unpack=[&](const T*buffer,std::size_t local,std::size_t row,std::size_t rows){
    for(std::size_t first=0;first<rows;first+=std::size_t(16)){
     const auto last=std::min(rows,first+std::size_t(16));
     for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16,offset=q*16;
      const auto len=std::min(std::size_t(16),s.n-begin);
      if(len==16){
       auto*dst=&s.cell(row+first,begin);const auto*src=buffer+(local+first)*words+offset;
       for(auto r=first;r<last;++r){std::memcpy(dst,src,16*sizeof(T));dst+=16;src+=words;}
      }else for(auto r=first;r<last;++r)
       std::memcpy(&s.cell(row+r,begin),buffer+(local+r)*words+offset,len*sizeof(T));
     }
    }
   };
   pack(cohort.input.data(),0,v.first*16,P);
   for(std::size_t index=0;index<v.blocks.size();++index){
    ensure_block(v,index);auto&block=v.blocks[index];
    const auto high=block.low+block.rows,d=P+block.rows;
    pack(cohort.input.data(),P,block.low,block.rows);
    // Original compensated work on protected tiles. The corresponding GEMM
    // values are deliberately discarded; private pivot buffers stay coherent.
    const auto first_protected=mode.ok?std::max(base,block.low/16):base;
    const auto last_protected=mode.ok?std::min(base+count,(high+15)/16):base+count;
    for(auto tile=first_protected;tile<last_protected;++tile){
     const auto begin=tile*16,end=std::min(s.n,begin+16),offset=begin-first_col;
     for(std::size_t p=0;p<P;++p)
      std::memcpy(&s.cell(v.first*16+p,begin),cohort.input.data()+p*words+offset,(end-begin)*sizeof(T));
     for(auto k=v.first;k<v.first+G;++k)for(const auto&g:banks[k]->groups){
      typename PanelRecords<T>::Group suffix{g.first,g.count,block.low,g.packed,{}};
      blocked_protected_prefix(s,*banks[k],suffix,begin,end,high);
     }
    }
    if(mode.ok){
     auto&api=cg_blocked::api();const auto*a=block.matrix.data();
     const auto*in=cohort.input.data();auto*out=cohort.output.data();
     std::size_t calls=0;
     auto*swapped=cohort.swapped.data();
     std::memcpy(swapped,in+P*words,block.rows*words*sizeof(T));
     std::memcpy(swapped+block.rows*words,in,P*words*sizeof(T));
     for(std::size_t row=0;row<P;row+=16){
      const auto m=std::min(std::size_t(16),P-row),k=block.rows+row+m;
      api.product(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(m),int(words),int(k),1.0f,
       a+row*d,int(d),swapped,int(words),0.0f,out+row*words,int(words));++calls;
     }
     for(std::size_t row=0;row<block.rows;row+=16){
      const auto m=std::min(std::size_t(16),block.rows-row),k=P+row+m;
      api.product(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(m),int(words),int(k),1.0f,
       a+(P+row)*d,int(d),in,int(words),0.0f,out+(P+row)*words,int(words));++calls;
     }
     s.block_gemms.fetch_add(calls,std::memory_order_relaxed);
    }
    for(auto tile=first_protected;tile<last_protected;++tile){
     const auto begin=tile*16,end=std::min(s.n,begin+16),offset=begin-first_col;
     for(std::size_t row=0;row<d;++row){const auto original=row<P?v.first*16+row:block.low+row-P;
      std::memcpy(cohort.output.data()+row*words+offset,&s.cell(original,begin),(end-begin)*sizeof(T));
     }
    }
    unpack(cohort.output.data(),P,block.low,block.rows);
    cohort.input.swap(cohort.output);
   }
   unpack(cohort.input.data(),0,v.first*16,P);
  }
 }
 bool process(std::size_t requested){
  if(!cohorts)return Base::process(requested);
  if(requested>=panels||stop.load(std::memory_order_acquire))return false;
  const auto fixed_base=requested/cohort_width64*cohort_width64;
  const auto cohort_end=std::min(panels,fixed_base+cohort_width64);
  auto&cohort=cohorts[fixed_base/cohort_width64];bool free=false;
  if(!cohort.busy.compare_exchange_strong(free,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
  std::size_t base=fixed_base,count=0;
  struct Guard{ChunkReplay&job;Cohort&cohort;std::size_t&base;std::size_t&count;
   ~Guard(){for(std::size_t q=0;q<count;++q)job.tiles[base+q].busy.store(false,std::memory_order_release);
    cohort.busy.store(false,std::memory_order_release);}
  }guard{*this,cohort,base,count};
  const auto frontier=wanted.load(std::memory_order_relaxed);
  if(frontier>=cohort_end)return false;
  if(frontier>=fixed_base){
   // Within each complete bank-group interval the wanted tile uses its original
   // partial-bank replay. Future tiles wait for the next complete interval.
   if(requested==frontier&&frontier%G!=0)return process_original_coordinates(requested);
   base=((frontier+G-1)/G)*G;
   if(base>=cohort_end)return false;
   // At a complete-bank boundary, finish its shared prefix before sealing.
   if(base==frontier&&tiles[base].progress.load(std::memory_order_acquire)>=base)
    return requested==frontier?process_original_coordinates(requested):false;
  }
  const auto available=std::min(base,published.load(std::memory_order_acquire));
  const auto first=tiles[base].progress.load(std::memory_order_acquire);
  if constexpr(sizeof(T)==4||sizeof(T)==8)assert(first%G==0);
  if(first+G>available)return false;
  // A stale wanted hint can select an already sealed tile, but can never
  // authorize writing it: both the permanent tile lock and sealed flag apply.
  for(auto t=base;t<cohort_end;++t){
   bool free_tile=false;
   if(tiles[t].sealed.load(std::memory_order_acquire)||
      !tiles[t].busy.compare_exchange_strong(free_tile,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
   ++count;
   if(tiles[t].progress.load(std::memory_order_relaxed)!=first)return false;
  }
  for(std::size_t q=0;q<count;++q)this->copy_locked(base+q);
  auto*v=cache[first/G].get();
#ifdef CG_BASIS_FORCE_NO_CACHE
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   if(v)ensure_all_split27(*v);
   v=nullptr;
  }
#endif
  if(v)apply(*v,cohort,base,count);
  else for(std::size_t q=0;q<count;++q){invalidate_coordinates(base+q);const auto begin=(base+q)*16;
   replay_selected_chunk(s,banks,first,first+G,begin,std::min(s.n,begin+16));
  }
  for(std::size_t q=0;q<count;++q)tiles[base+q].progress.store(first+G,std::memory_order_release);
  return true;
 }
 bool help(std::size_t&cursor){
  if(!cohorts)return Base::help(cursor);
  if(process(wanted.load(std::memory_order_relaxed)))return true;
  if(this->process_rhs())return true;
  if(this->process_export())return true;
  for(std::size_t k=0;k<std::min(std::size_t(8),(panels+cohort_width64-1)/cohort_width64);++k){
   if(cursor>=panels)cursor=0;
   const auto tile=cursor/cohort_width64*cohort_width64;cursor=tile+cohort_width64;
   if(process(tile))return true;
  }
  return false;
 }
 static void worker(void*raw,std::size_t id){
  auto&job=*static_cast<ChunkReplay*>(raw);
  if(!job.cohorts){Base::worker(static_cast<Base*>(&job),id);return;}
  std::size_t cursor=(id+1)*cohort_width64,idle=0;
  while(!job.stop.load(std::memory_order_acquire)){
   if(job.help(cursor))idle=0;
   else if(++idle>=8){idle=0;std::this_thread::yield();}else asm volatile("yield");
  }
 }
 void seal(std::size_t tile,std::size_t&cursor){
  if(!cohorts){Base::seal(tile,cursor);return;}
  auto&state=tiles[tile];
  for(;;){
   if(state.progress.load(std::memory_order_acquire)==tile){bool free=false;
    if(state.busy.compare_exchange_strong(free,true,std::memory_order_acquire,std::memory_order_relaxed)){
     invalidate_coordinates(tile);
     this->copy_locked(tile);state.sealed.store(true,std::memory_order_release);
     CG_BASIS_TEST_HOOK(7,tile,0,s.n);return;
    }
   }
   if(!help(cursor))asm volatile("yield");
  }
 }
};
