#pragma once
#include <atomic>
#include <condition_variable>
#include <mutex>
#include <thread>
#include <vector>
#include <pthread.h>

// A non-reentrant team attached to one calling thread. Workers poll only during
// an active factorization batch and park on a condition variable between calls.
class ResidentTeam {
public:
    using Callback=void(*)(void*,std::size_t);
    ResidentTeam(std::size_t count,std::size_t offset):count_(count),offset_(offset),done_(count){
        // Allocate the vector before any joinable thread exists.
        threads_.reserve(count_);
        try {
            for(std::size_t i=0;i<count_;++i)threads_.emplace_back([this,i]{loop(i+offset_);});
        } catch(...) {
            stop_.store(true,std::memory_order_release);
            batch_.store(false,std::memory_order_release);
            {std::lock_guard lock(mutex_);cv_.notify_all();}
            for(auto& thread:threads_)thread.join();
            throw;
        }
    }
    ~ResidentTeam(){
        stop_.store(true,std::memory_order_release);
        batch_.store(false,std::memory_order_release);
        {std::lock_guard lock(mutex_);cv_.notify_all();}
        for(auto&t:threads_)t.join();
    }
    void begin_batch(){
        batch_.store(true,std::memory_order_release);
        std::lock_guard lock(mutex_);cv_.notify_all();
    }
    void end_batch(){batch_.store(false,std::memory_order_release);}
    void submit(Callback fn,void*ctx){
        fn_=fn;context_=ctx;done_.store(0,std::memory_order_relaxed);
        epoch_.fetch_add(1,std::memory_order_release);
    }
    void wait(){while(done_.load(std::memory_order_acquire)!=count_)asm volatile("yield");}
private:
    void loop(std::size_t id){
        pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE,0);
        std::uint64_t seen=0;
        for(;;){
            {
                std::unique_lock lock(mutex_);
                cv_.wait(lock,[&]{return batch_.load(std::memory_order_acquire)||stop_.load(std::memory_order_acquire);});
            }
            if(stop_.load(std::memory_order_acquire))return;
            while(batch_.load(std::memory_order_acquire)){
                const auto epoch=epoch_.load(std::memory_order_acquire);
                if(epoch!=seen){
                    const auto fn=fn_;auto*ctx=context_;fn(ctx,id);seen=epoch;
                    done_.fetch_add(1,std::memory_order_release);
                }else asm volatile("yield");
            }
        }
    }
    const std::size_t count_,offset_;
    alignas(128) std::atomic<bool> batch_{false},stop_{false};
    alignas(128) std::atomic<std::uint64_t> epoch_{0};
    alignas(128) std::atomic<std::size_t> done_;
    Callback fn_=nullptr;void*context_=nullptr;
    std::mutex mutex_;std::condition_variable cv_;std::vector<std::thread> threads_;
};
