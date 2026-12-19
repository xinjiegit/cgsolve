#pragma once
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <memory>
#include <type_traits>
#include <utility>
#include <vector>
#ifndef CG_COALLOC31_OWNER
#define CG_COALLOC31_OWNER(pointer, count, tail) ((void)0)
#endif
#ifndef CG_COALLOC31_FREE
#define CG_COALLOC31_FREE(pointer) ((void)0)
#endif
#ifndef CG_COALLOC31_MOVE
#define CG_COALLOC31_MOVE(pointer) ((void)0)
#endif
#ifndef CG_COALLOC31_BIND
#define CG_COALLOC31_BIND(base, count, pointer) ((void)0)
#endif
#ifndef CG_COALLOC31_UNBIND
#define CG_COALLOC31_UNBIND(pointer) ((void)0)
#endif
#ifndef CG_COALLOC31_VIEW_MOVE
#define CG_COALLOC31_VIEW_MOVE(pointer) ((void)0)
#endif
namespace cg_coallocate31 {
// A deferred matrix owns its optional packed tail. Allocation is still in
// prepare_cache, before the Cache can be published, but after classification.
template<class T> class Matrix {
 std::vector<T> initialized_;
 std::unique_ptr<T[]> storage_;
 std::size_t count_;
 bool deferred_;
public:
 Matrix(std::size_t count,T value,bool defer):initialized_(defer?0:count,value),
  count_(count),deferred_(defer) {
  assert(!defer || (std::is_same_v<T,float> && value==T{0}));
 }
 Matrix(Matrix&& other) noexcept:initialized_(std::move(other.initialized_)),
  storage_(std::move(other.storage_)),count_(other.count_),deferred_(other.deferred_) {
  if(storage_)CG_COALLOC31_MOVE(storage_.get());
 }
 // Block vectors only move-construct on growth. Deleting assignment prevents
 // a future memberwise assignment from freeing an owner before its old view.
 Matrix& operator=(Matrix&&)=delete;
 Matrix(const Matrix&)=delete;
 Matrix& operator=(const Matrix&)=delete;
 ~Matrix(){if(storage_)CG_COALLOC31_FREE(storage_.get());}
 void allocate31(std::size_t tail) {
  if(!deferred_){assert(tail==0);return;}
  assert(!storage_ && (count_==16384 || count_==4225));
  assert(tail==0 || (tail==8192 && count_==16384));
  storage_.reset(new T[count_+tail]);
  CG_COALLOC31_OWNER(storage_.get(),count_,tail);
  CG_MATRIX_DEFER30_ALLOC_HOOK(storage_.get(),count_);
 }
 T* data() noexcept {return deferred_?storage_.get():initialized_.data();}
 const T* data() const noexcept {return deferred_?storage_.get():initialized_.data();}
 std::size_t size() const noexcept {return deferred_?count_:initialized_.size();}
 bool empty() const noexcept {return size()==0;}
 T& operator[](std::size_t index) noexcept {return data()[index];}
 const T& operator[](std::size_t index) const noexcept {return data()[index];}
 void prepare30(bool physical) noexcept {
  if(!deferred_)return;
  assert(storage_);
  if(!physical)std::fill_n(data(),count_,T{0});
  CG_MATRIX_DEFER30_PREPARE_HOOK(data(),count_,physical);
 }
 void swap(std::vector<T>& other) noexcept {
  assert(!deferred_);initialized_.swap(other);
 }
};

template<class T> class PackedView {
 static_assert(std::is_same_v<T,float>);
 T* pointer_=nullptr;
public:
 PackedView() noexcept=default;
 PackedView(PackedView&& other) noexcept:pointer_(std::exchange(other.pointer_,nullptr)) {
  if(pointer_)CG_COALLOC31_VIEW_MOVE(pointer_);
 }
 PackedView& operator=(PackedView&&)=delete;
 PackedView(const PackedView&)=delete;
 PackedView& operator=(const PackedView&)=delete;
 ~PackedView(){if(pointer_)CG_COALLOC31_UNBIND(pointer_);}
 bool empty() const noexcept {return pointer_==nullptr;}
 std::size_t size() const noexcept {return pointer_?8192:0;}
 T* data() noexcept {return pointer_;}
 const T* data() const noexcept {return pointer_;}
 void bind31(T* base,std::size_t count) noexcept {
  assert(!pointer_ && base && count==16384);
  pointer_=base+count;
  CG_COALLOC31_BIND(base,count,pointer_);
  // Retained diagnostic counts payload regions; the additional31 diagnostic
  // separately counts actual owning allocations and borrowing lifetimes.
  CG_PACKED_NOINIT29_ALLOC_HOOK(pointer_,8192);
 }
};
static_assert(std::is_nothrow_move_constructible_v<Matrix<float>>);
static_assert(std::is_nothrow_move_constructible_v<PackedView<float>>);
} // namespace cg_coallocate31
