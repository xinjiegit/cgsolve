#pragma once
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <memory>
#include <type_traits>
#include <utility>
#include <vector>
#ifndef CG_ARENA32_OWNER
#define CG_ARENA32_OWNER(pointer, words, regions) ((void)0)
#endif
#ifndef CG_ARENA32_FREE
#define CG_ARENA32_FREE(pointer) ((void)0)
#endif
#ifndef CG_ARENA32_REGION
#define CG_ARENA32_REGION(pointer, words) ((void)0)
#endif
#ifndef CG_ARENA32_REGION_FREE
#define CG_ARENA32_REGION_FREE(pointer) ((void)0)
#endif
namespace cg_cache_arena32 {
// This owner is declared before the block vector, and therefore dies after it.
// Cache objects themselves remain behind unique_ptr and are never relocated.
template<class T> class Owner {
 std::unique_ptr<T[]> storage_;
public:
 Owner() noexcept=default;
 Owner(const Owner&)=delete;
 Owner& operator=(const Owner&)=delete;
 Owner(Owner&&)=delete;
 Owner& operator=(Owner&&)=delete;
 ~Owner(){if(storage_)CG_ARENA32_FREE(storage_.get());}
 void allocate32(std::size_t words,std::size_t regions){
  assert(!storage_ && words && regions && regions<=64 && words<=64*24576);
  storage_.reset(new T[words]);
  CG_ARENA32_OWNER(storage_.get(),words,regions);
 }
 T* data() noexcept{return storage_.get();}
};
template<class T> class Matrix {
 std::vector<T> initialized_;
 T* storage_=nullptr;
 std::size_t count_,tail_=0;
 bool deferred_;
public:
 Matrix(std::size_t count,T value,bool defer):initialized_(defer?0:count,value),
  count_(count),deferred_(defer){
  assert(!defer || (std::is_same_v<T,float> && value==T{0}));
 }
 Matrix(Matrix&& other) noexcept:initialized_(std::move(other.initialized_)),
  storage_(std::exchange(other.storage_,nullptr)),count_(other.count_),tail_(other.tail_),deferred_(other.deferred_){
  if(storage_)CG_COALLOC31_MOVE(storage_);
 }
 Matrix& operator=(Matrix&&)=delete;
 Matrix(const Matrix&)=delete;
 Matrix& operator=(const Matrix&)=delete;
 ~Matrix(){if(storage_){CG_COALLOC31_FREE(storage_);CG_ARENA32_REGION_FREE(storage_);}}
 void request32(std::size_t tail) noexcept{
  if(!deferred_){assert(tail==0);return;}
  assert(!storage_ && (count_==16384 || count_==4225));
  assert(tail==0 || (tail==8192 && count_==16384));
  tail_=tail;
 }
 std::size_t words32()const noexcept{assert(deferred_);return count_+tail_;}
 std::size_t tail32()const noexcept{return tail_;}
 void bind32(T* pointer) noexcept{
  assert(deferred_ && !storage_ && pointer);storage_=pointer;
  CG_ARENA32_REGION(storage_,count_+tail_);
  // The inherited31 hooks now describe logical regions, not heap allocations.
  CG_COALLOC31_OWNER(storage_,count_,tail_);
  CG_MATRIX_DEFER30_ALLOC_HOOK(storage_,count_);
 }
 T* data() noexcept{return deferred_?storage_:initialized_.data();}
 const T* data()const noexcept{return deferred_?storage_:initialized_.data();}
 std::size_t size()const noexcept{return deferred_?count_:initialized_.size();}
 bool empty()const noexcept{return size()==0;}
 T& operator[](std::size_t index)noexcept{return data()[index];}
 const T& operator[](std::size_t index)const noexcept{return data()[index];}
 void prepare30(bool physical)noexcept{
  if(!deferred_)return;
  assert(storage_);
  if(!physical)std::fill_n(data(),count_,T{0});
  CG_MATRIX_DEFER30_PREPARE_HOOK(data(),count_,physical);
 }
 void swap(std::vector<T>& other)noexcept{assert(!deferred_);initialized_.swap(other);}
};
static_assert(std::is_nothrow_move_constructible_v<Matrix<float>>);
} // namespace cg_cache_arena32
