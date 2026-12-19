#pragma once
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <memory>
#include <type_traits>
#include <vector>
#ifndef CG_MATRIX_DEFER30_ALLOC_HOOK
#define CG_MATRIX_DEFER30_ALLOC_HOOK(pointer, count) ((void)0)
#endif
#ifndef CG_MATRIX_DEFER30_PREPARE_HOOK
#define CG_MATRIX_DEFER30_PREPARE_HOOK(pointer, count, physical) ((void)0)
#endif
namespace cg_matrix_defer30 {
template<class T> class Buffer {
 std::vector<T> initialized_;
 std::unique_ptr<T[]> deferred_storage_;
 std::size_t count_;
 bool deferred_;
public:
 Buffer(std::size_t count,T value,bool defer):initialized_(defer?0:count,value),
  deferred_storage_(defer?new T[count]:nullptr),count_(count),deferred_(defer) {
  assert(!defer || (std::is_same_v<T,float> && value==T{0}));
  if(deferred_)CG_MATRIX_DEFER30_ALLOC_HOOK(data(),count_);
 }
 Buffer(Buffer&&) noexcept=default;
 Buffer& operator=(Buffer&&) noexcept=default;
 Buffer(const Buffer&)=delete;
 Buffer& operator=(const Buffer&)=delete;
 T* data() noexcept {return deferred_?deferred_storage_.get():initialized_.data();}
 const T* data() const noexcept {return deferred_?deferred_storage_.get():initialized_.data();}
 std::size_t size() const noexcept {return deferred_?count_:initialized_.size();}
 bool empty() const noexcept {return size()==0;}
 T& operator[](std::size_t index) noexcept {return data()[index];}
 const T& operator[](std::size_t index) const noexcept {return data()[index];}
 void prepare30(bool physical) noexcept {
  if(!deferred_)return;
  if(!physical)std::fill_n(data(),count_,T{0});
  CG_MATRIX_DEFER30_PREPARE_HOOK(data(),count_,physical);
 }
 void swap(std::vector<T>& other) noexcept {
  // Deferred storage is used exactly when split_prefix27() is true; that
  // branch never exchanges a matrix with the nonsplit workspace.
  assert(!deferred_);initialized_.swap(other);
 }
};
static_assert(std::is_nothrow_move_constructible_v<Buffer<float>>);
static_assert(std::is_nothrow_move_assignable_v<Buffer<float>>);
} // namespace cg_matrix_defer30
