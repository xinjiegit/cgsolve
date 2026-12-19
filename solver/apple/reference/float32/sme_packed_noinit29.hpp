#pragma once
#include <cassert>
#include <cstddef>
#include <memory>
#include <type_traits>

#ifndef CG_PACKED_NOINIT29_ALLOC_HOOK
#define CG_PACKED_NOINIT29_ALLOC_HOOK(pointer, count) ((void)0)
#endif

namespace cg_packed_noinit29 {
// This optional payload has one allocation and one complete formation write.
// No element may be read before the unchanged final ready-release/acquire.
template<class T> class Buffer {
 static_assert(std::is_same_v<T,float>);
 std::unique_ptr<T[]> storage_;
public:
 Buffer() noexcept = default;
 Buffer(Buffer&&) noexcept = default;
 Buffer& operator=(Buffer&&) noexcept = default;
 Buffer(const Buffer&) = delete;
 Buffer& operator=(const Buffer&) = delete;
 bool empty() const noexcept { return !storage_; }
 std::size_t size() const noexcept { return storage_ ? 8192 : 0; }
 T* data() noexcept { return storage_.get(); }
 const T* data() const noexcept { return storage_.get(); }
 void resize(std::size_t count) {
  assert(count==8192 && !storage_);
  // Default-initialize scalar elements; parentheses would reintroduce zeros.
  storage_.reset(new T[count]);
  CG_PACKED_NOINIT29_ALLOC_HOOK(storage_.get(),count);
 }
};
static_assert(std::is_nothrow_move_constructible_v<Buffer<float>>);
static_assert(std::is_nothrow_move_assignable_v<Buffer<float>>);
} // namespace cg_packed_noinit29
