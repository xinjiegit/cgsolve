#pragma once
// Arithmetic-preserving blocked replay. A task consumes a consecutive block
// of immutable panel records for one 16-column tile. Coefficients and every
// dependent FMA/EFT retain their original per-row order. The matrix is always
// stored in physical coordinates; no rounded transform/basis is constructed.
template<class T> struct ChunkReplay : OriginalChunkReplay<T> {
    using Base=OriginalChunkReplay<T>;
    explicit ChunkReplay(State<T>& state):Base(state){}
    void prepare_cache(std::size_t) noexcept {}
    static void worker(void* raw,std::size_t id) {
        auto* self=static_cast<ChunkReplay*>(raw);
        Base::worker(static_cast<Base*>(self),id);
    }
};
