#include "asm_suffix.hpp"
#include "kernel_group3_suffix.hpp"
#ifndef CG_STREAM22_HOOK
#define CG_STREAM22_HOOK(event,panel,a,b) ((void)0)
#endif

template<class T> struct PanelRecords {
    using Params=typename RecordedGate<T>::Params;
    static constexpr std::size_t G=sizeof(T)==4?4:2;
    struct Group {std::size_t first,count,suffix,packed;std::vector<std::uint32_t> mixed;};
    std::size_t n,first,end;
    std::vector<Params> bank;
    std::unique_ptr<T[]> packed;
    std::vector<Group> groups;
    const bool streamed22;
    std::array<Group,4> stream_groups22{};
    std::atomic<std::size_t> ready_groups22{0};
    const Params& gate(std::size_t j,std::size_t i)const{return bank[(j-first)*n+i];}
    PanelRecords(std::size_t nn,std::size_t f,std::size_t e,int unused,bool stream22=false)
        :n(nn),first(f),end(e),bank((e-f)*n),packed(new T[(e-f)*n*2]),streamed22(stream22){
    }
    PanelRecords(std::size_t nn,std::size_t f,std::size_t e,const std::array<std::vector<RecordedGate<T>>,16>&columns):PanelRecords(nn,f,e,0){
        for(std::size_t j=f;j<e;++j)for(const auto&r:columns[j-f])bank[(j-f)*n+r.i]=r.gate;
        prepare();
    }
    void reset_stream22(std::size_t f,std::size_t e){
        assert(streamed22&&sizeof(T)==4&&e-f==16&&bank.size()==16*n);
        first=f;end=e;ready_groups22.store(0,std::memory_order_relaxed);
        for(auto&g:stream_groups22)g=Group{};
        groups.clear();
        // Every valid gate is assigned by generation before its half is published.
    }
    void prepare_stream22(std::size_t f,std::size_t e){
        static_assert(G>0);
        assert(streamed22&&sizeof(T)==4&&end-first==16&&f>=first&&e<=end&&(f-first)%4==0&&(e-f)%4==0);
        for(auto j=f;j<e;j+=4){
            const auto offset=(j-first)*n*2;
            Group g{j,4,j+4,offset,{}};
            for(auto i=j+4;i<n;++i){
                for(std::size_t p=0;p<4;++p){
                    const auto r=gate(j+p,i);
                    packed[offset+i*8+2*p]=r.alpha;
                    packed[offset+i*8+2*p+1]=r.beta;
                    if(r.form!=Form::ordinary||r.top_shift||r.bottom_shift)g.suffix=i+1;
                }
            }
            for(auto i=j+4;i<g.suffix;++i){
                bool active=false;
                for(std::size_t p=0;p<4;++p)active|=gate(j+p,i).form!=Form::identity;
                if(active)g.mixed.push_back(i);
            }
            stream_groups22[(j-first)/4]=std::move(g);
        }
        ready_groups22.store((e-first)/4,std::memory_order_release);
    }
    void prepare(){
if constexpr(sizeof(T)==4){
        const auto f=first,e=end;
        std::size_t offset=0;
        for(auto j=f;j<e;j+=G){
            const auto count=std::min(G,e-j),after=j+count;
            Group g{j,count,after,offset,{}};
            for(auto i=after;i<n;++i){
                for(std::size_t p=0;p<count;++p){
                    const auto r=gate(j+p,i);
                    packed[offset+i*2*count+2*p]=r.alpha;
                    packed[offset+i*2*count+2*p+1]=r.beta;
                    if(r.form!=Form::ordinary||r.top_shift||r.bottom_shift)g.suffix=i+1;
                }
            }
            for(auto i=after;i<g.suffix;++i){
                bool active=false;
                for(std::size_t p=0;p<count;++p)active|=gate(j+p,i).form!=Form::identity;
                if(active)g.mixed.push_back(i);
            }
            groups.push_back(std::move(g));offset+=n*count*2;
        }
    
}else if(n<3072){
        const auto f=first,e=end;
        std::size_t offset=0;
        for(auto j=f;j<e;j+=G){
            const auto count=std::min(G,e-j),after=j+count;
            Group g{j,count,after,offset,{}};
            for(auto i=after;i<n;++i){
                for(std::size_t p=0;p<count;++p){
                    const auto r=gate(j+p,i);
                    packed[offset+i*2*count+2*p]=r.alpha;
                    packed[offset+i*2*count+2*p+1]=r.beta;
                    if(r.form!=Form::ordinary||r.top_shift||r.bottom_shift)g.suffix=i+1;
                }
            }
            for(auto i=after;i<g.suffix;++i){
                bool active=false;
                for(std::size_t p=0;p<count;++p)active|=gate(j+p,i).form!=Form::identity;
                if(active)g.mixed.push_back(i);
            }
            groups.push_back(std::move(g));offset+=n*count*2;
        }
    
}else{
        const auto f=first,e=end;
        std::size_t offset=0;
        for(auto j=f;j<e;){
            const auto count=(e-j==4?std::size_t(2):std::min(std::size_t(3),e-j)),after=j+count;
            Group g{j,count,after,offset,{}};
            for(auto i=after;i<n;++i){
                for(std::size_t p=0;p<count;++p){
                    const auto r=gate(j+p,i);
                    packed[offset+i*2*count+2*p]=r.alpha;
                    packed[offset+i*2*count+2*p+1]=r.beta;
                    if(r.form!=Form::ordinary||r.top_shift||r.bottom_shift)g.suffix=i+1;
                }
            }
            for(auto i=after;i<g.suffix;++i){
                bool active=false;
                for(std::size_t p=0;p<count;++p)active|=gate(j+p,i).form!=Form::identity;
                if(active)g.mixed.push_back(i);
            }
            groups.push_back(std::move(g));offset+=n*count*2;j=after;
        }
    
}
}
};
template<class T> void replay_one(State<T>& s,const PanelRecords<T>& bank,std::size_t j,std::size_t i,std::size_t begin,std::size_t end){
    const auto r=bank.gate(j,i);
    if(r.form==Form::identity)return;
    RecordedGate<T> rec{};rec.j=j;rec.i=i;rec.gate=r;apply_columns(s,rec,begin,end);
}
inline float get_lane(float32x4_t v,std::size_t k){switch(k){
case 0:return vgetq_lane_f32(v,0);
case 1:return vgetq_lane_f32(v,1);
case 2:return vgetq_lane_f32(v,2);
default:return vgetq_lane_f32(v,3);}}
inline float32x4_t put_lane(float32x4_t v,std::size_t k,float x){switch(k){
case 0:return vsetq_lane_f32(x,v,0);
case 1:return vsetq_lane_f32(x,v,1);
case 2:return vsetq_lane_f32(x,v,2);
default:return vsetq_lane_f32(x,v,3);}}
inline double get_lane(float64x2_t v,std::size_t k){switch(k){
case 0:return vgetq_lane_f64(v,0);
default:return vgetq_lane_f64(v,1);}}
inline float64x2_t put_lane(float64x2_t v,std::size_t k,double x){switch(k){
case 0:return vsetq_lane_f64(x,v,0);
default:return vsetq_lane_f64(x,v,1);}}
template<class T> void kernel_replay_original_group(
    State<T>&s,const PanelRecords<T>&bank,const typename PanelRecords<T>::Group&g,
    std::size_t begin,std::size_t end){
        for(auto j=g.first;j<g.first+g.count;++j)
            for(auto i=j+1;i<g.first+g.count;++i)replay_one(s,bank,j,i,begin,end);
        if(end-begin!=16||g.count!=(sizeof(T)==4?4:2)){
        for(auto i:g.mixed)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            for(auto i=g.suffix;i<s.n;++i)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            return;
        }

if constexpr(std::is_same_v<T,float>) {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
T* p2=&s.cell(g.first+2,begin);
T* p3=&s.cell(g.first+3,begin);
auto v0_0=vld1q_f32(p0+0);
auto v0_1=vld1q_f32(p0+4);
auto v0_2=vld1q_f32(p0+8);
auto v0_3=vld1q_f32(p0+12);
auto v1_0=vld1q_f32(p1+0);
auto v1_1=vld1q_f32(p1+4);
auto v1_2=vld1q_f32(p1+8);
auto v1_3=vld1q_f32(p1+12);
auto v2_0=vld1q_f32(p2+0);
auto v2_1=vld1q_f32(p2+4);
auto v2_2=vld1q_f32(p2+8);
auto v2_3=vld1q_f32(p2+12);
auto v3_0=vld1q_f32(p3+0);
auto v3_1=vld1q_f32(p3+4);
auto v3_2=vld1q_f32(p3+8);
auto v3_3=vld1q_f32(p3+12);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<4;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
for(std::size_t p=0;p<4;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-r.beta);v0_0=vfmaq_n_f32(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-r.beta);v0_1=vfmaq_n_f32(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-r.beta);v0_2=vfmaq_n_f32(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-r.beta);v0_3=vfmaq_n_f32(v0_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v0_0),old,r.beta);v0_0=vfmaq_n_f32(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v0_1),old,r.beta);v0_1=vfmaq_n_f32(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v0_2),old,r.beta);v0_2=vfmaq_n_f32(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v0_3),old,r.beta);v0_3=vfmaq_n_f32(old,v0_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-r.beta);v1_0=vfmaq_n_f32(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-r.beta);v1_1=vfmaq_n_f32(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-r.beta);v1_2=vfmaq_n_f32(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-r.beta);v1_3=vfmaq_n_f32(v1_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v1_0),old,r.beta);v1_0=vfmaq_n_f32(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v1_1),old,r.beta);v1_1=vfmaq_n_f32(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v1_2),old,r.beta);v1_2=vfmaq_n_f32(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v1_3),old,r.beta);v1_3=vfmaq_n_f32(old,v1_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+2,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-r.beta);v2_0=vfmaq_n_f32(v2_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-r.beta);v2_1=vfmaq_n_f32(v2_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-r.beta);v2_2=vfmaq_n_f32(v2_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-r.beta);v2_3=vfmaq_n_f32(v2_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v2_0),old,r.beta);v2_0=vfmaq_n_f32(old,v2_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v2_1),old,r.beta);v2_1=vfmaq_n_f32(old,v2_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v2_2),old,r.beta);v2_2=vfmaq_n_f32(old,v2_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v2_3),old,r.beta);v2_3=vfmaq_n_f32(old,v2_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+3,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-r.beta);v3_0=vfmaq_n_f32(v3_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-r.beta);v3_1=vfmaq_n_f32(v3_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-r.beta);v3_2=vfmaq_n_f32(v3_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-r.beta);v3_3=vfmaq_n_f32(v3_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v3_0),old,r.beta);v3_0=vfmaq_n_f32(old,v3_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v3_1),old,r.beta);v3_1=vfmaq_n_f32(old,v3_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v3_2),old,r.beta);v3_2=vfmaq_n_f32(old,v3_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v3_3),old,r.beta);v3_3=vfmaq_n_f32(old,v3_3,r.alpha);}
}}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/4,sl=(i-begin)%4;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
const T a0=coeff[i*8+0],b0=coeff[i*8+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);}
const T a1=coeff[i*8+2],b1=coeff[i*8+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);}
const T a2=coeff[i*8+4],b2=coeff[i*8+5];
typename RecordedGate<T>::Params r2{a2,b2,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r2,get_lane(v2_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);
v2_0=put_lane(v2_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);}
if(sv==1){auto d=diagonal_update<T>(r2,get_lane(v2_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);
v2_1=put_lane(v2_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);}
if(sv==2){auto d=diagonal_update<T>(r2,get_lane(v2_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);
v2_2=put_lane(v2_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);}
if(sv==3){auto d=diagonal_update<T>(r2,get_lane(v2_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);
v2_3=put_lane(v2_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);}
const T a3=coeff[i*8+6],b3=coeff[i*8+7];
typename RecordedGate<T>::Params r3{a3,b3,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r3,get_lane(v3_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);
v3_0=put_lane(v3_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);}
if(sv==1){auto d=diagonal_update<T>(r3,get_lane(v3_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);
v3_1=put_lane(v3_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);}
if(sv==2){auto d=diagonal_update<T>(r3,get_lane(v3_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);
v3_2=put_lane(v3_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);}
if(sv==3){auto d=diagonal_update<T>(r3,get_lane(v3_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);
v3_3=put_lane(v3_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
}
else {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
auto v0_0=vld1q_f64(p0+0);
auto v0_1=vld1q_f64(p0+2);
auto v0_2=vld1q_f64(p0+4);
auto v0_3=vld1q_f64(p0+6);
auto v0_4=vld1q_f64(p0+8);
auto v0_5=vld1q_f64(p0+10);
auto v0_6=vld1q_f64(p0+12);
auto v0_7=vld1q_f64(p0+14);
auto v1_0=vld1q_f64(p1+0);
auto v1_1=vld1q_f64(p1+2);
auto v1_2=vld1q_f64(p1+4);
auto v1_3=vld1q_f64(p1+6);
auto v1_4=vld1q_f64(p1+8);
auto v1_5=vld1q_f64(p1+10);
auto v1_6=vld1q_f64(p1+12);
auto v1_7=vld1q_f64(p1+14);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<2;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
for(std::size_t p=0;p<2;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-r.beta);v0_0=vfmaq_n_f64(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-r.beta);v0_1=vfmaq_n_f64(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-r.beta);v0_2=vfmaq_n_f64(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-r.beta);v0_3=vfmaq_n_f64(v0_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-r.beta);v0_4=vfmaq_n_f64(v0_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-r.beta);v0_5=vfmaq_n_f64(v0_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-r.beta);v0_6=vfmaq_n_f64(v0_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-r.beta);v0_7=vfmaq_n_f64(v0_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v0_0),old,r.beta);v0_0=vfmaq_n_f64(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v0_1),old,r.beta);v0_1=vfmaq_n_f64(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v0_2),old,r.beta);v0_2=vfmaq_n_f64(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v0_3),old,r.beta);v0_3=vfmaq_n_f64(old,v0_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v0_4),old,r.beta);v0_4=vfmaq_n_f64(old,v0_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v0_5),old,r.beta);v0_5=vfmaq_n_f64(old,v0_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v0_6),old,r.beta);v0_6=vfmaq_n_f64(old,v0_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v0_7),old,r.beta);v0_7=vfmaq_n_f64(old,v0_7,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-r.beta);v1_0=vfmaq_n_f64(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-r.beta);v1_1=vfmaq_n_f64(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-r.beta);v1_2=vfmaq_n_f64(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-r.beta);v1_3=vfmaq_n_f64(v1_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-r.beta);v1_4=vfmaq_n_f64(v1_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-r.beta);v1_5=vfmaq_n_f64(v1_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-r.beta);v1_6=vfmaq_n_f64(v1_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-r.beta);v1_7=vfmaq_n_f64(v1_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v1_0),old,r.beta);v1_0=vfmaq_n_f64(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v1_1),old,r.beta);v1_1=vfmaq_n_f64(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v1_2),old,r.beta);v1_2=vfmaq_n_f64(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v1_3),old,r.beta);v1_3=vfmaq_n_f64(old,v1_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v1_4),old,r.beta);v1_4=vfmaq_n_f64(old,v1_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v1_5),old,r.beta);v1_5=vfmaq_n_f64(old,v1_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v1_6),old,r.beta);v1_6=vfmaq_n_f64(old,v1_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v1_7),old,r.beta);v1_7=vfmaq_n_f64(old,v1_7,r.alpha);}
}}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/2,sl=(i-begin)%2;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
const T a0=coeff[i*4+0],b0=coeff[i*4+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);}
if(sv==4){auto d=diagonal_update<T>(r0,get_lane(v0_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);
v0_4=put_lane(v0_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);}
if(sv==5){auto d=diagonal_update<T>(r0,get_lane(v0_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);
v0_5=put_lane(v0_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);}
if(sv==6){auto d=diagonal_update<T>(r0,get_lane(v0_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);
v0_6=put_lane(v0_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);}
if(sv==7){auto d=diagonal_update<T>(r0,get_lane(v0_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);
v0_7=put_lane(v0_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);}
const T a1=coeff[i*4+2],b1=coeff[i*4+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);}
if(sv==4){auto d=diagonal_update<T>(r1,get_lane(v1_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);
v1_4=put_lane(v1_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);}
if(sv==5){auto d=diagonal_update<T>(r1,get_lane(v1_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);
v1_5=put_lane(v1_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);}
if(sv==6){auto d=diagonal_update<T>(r1,get_lane(v1_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);
v1_6=put_lane(v1_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);}
if(sv==7){auto d=diagonal_update<T>(r1,get_lane(v1_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);
v1_7=put_lane(v1_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
}

}

inline void kernel_replay_group3(State<double>&s,const PanelRecords<double>&bank,
    const PanelRecords<double>::Group&g,std::size_t begin,std::size_t end){
    // Caller establishes three pivots and a complete 16-column tile.
    for(auto j=g.first;j<g.first+g.count;++j)
        for(auto i=j+1;i<g.first+g.count;++i)replay_one(s,bank,j,i,begin,end);
    for(auto i:g.mixed)
        for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
    auto*tile=&s.cell(0,begin);
    const auto*coeff=bank.packed.get()+g.packed;
    const auto before=std::min(begin,s.n),after=std::min(end,s.n);
    kernel_group3_suffix(tile,coeff,g.first,g.suffix,before);
    // Diagonal high/low correction retains the existing implementation.
    for(auto i=std::max(g.suffix,begin);i<after;++i)
        for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
    kernel_group3_suffix(tile,coeff,g.first,std::max(g.suffix,after),s.n);
}

template<class T> void replay_group(State<T>&s,const PanelRecords<T>&bank,
                                   std::size_t begin,std::size_t end){
    // Last storage tile has initialized independent padding lanes.
    // Logical rows/diagonal-low extents remain capped by s.n in replay helpers.
    if(end==s.n && begin%16==0)end=(end+15)/16*16;

    if constexpr(sizeof(T)==4){

    for(const auto&g:bank.groups){
        for(auto j=g.first;j<g.first+g.count;++j)
            for(auto i=j+1;i<g.first+g.count;++i)replay_one(s,bank,j,i,begin,end);
        if(end-begin!=16||g.count!=PanelRecords<T>::G){
        for(auto i:g.mixed)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            for(auto i=g.suffix;i<s.n;++i)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            continue;
        }

if constexpr(std::is_same_v<T,float>) {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
T* p2=&s.cell(g.first+2,begin);
T* p3=&s.cell(g.first+3,begin);
auto v0_0=vld1q_f32(p0+0);
auto v0_1=vld1q_f32(p0+4);
auto v0_2=vld1q_f32(p0+8);
auto v0_3=vld1q_f32(p0+12);
auto v1_0=vld1q_f32(p1+0);
auto v1_1=vld1q_f32(p1+4);
auto v1_2=vld1q_f32(p1+8);
auto v1_3=vld1q_f32(p1+12);
auto v2_0=vld1q_f32(p2+0);
auto v2_1=vld1q_f32(p2+4);
auto v2_2=vld1q_f32(p2+8);
auto v2_3=vld1q_f32(p2+12);
auto v3_0=vld1q_f32(p3+0);
auto v3_1=vld1q_f32(p3+4);
auto v3_2=vld1q_f32(p3+8);
auto v3_3=vld1q_f32(p3+12);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<4;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
for(std::size_t p=0;p<4;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-r.beta);v0_0=vfmaq_n_f32(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-r.beta);v0_1=vfmaq_n_f32(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-r.beta);v0_2=vfmaq_n_f32(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-r.beta);v0_3=vfmaq_n_f32(v0_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v0_0),old,r.beta);v0_0=vfmaq_n_f32(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v0_1),old,r.beta);v0_1=vfmaq_n_f32(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v0_2),old,r.beta);v0_2=vfmaq_n_f32(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v0_3),old,r.beta);v0_3=vfmaq_n_f32(old,v0_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-r.beta);v1_0=vfmaq_n_f32(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-r.beta);v1_1=vfmaq_n_f32(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-r.beta);v1_2=vfmaq_n_f32(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-r.beta);v1_3=vfmaq_n_f32(v1_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v1_0),old,r.beta);v1_0=vfmaq_n_f32(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v1_1),old,r.beta);v1_1=vfmaq_n_f32(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v1_2),old,r.beta);v1_2=vfmaq_n_f32(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v1_3),old,r.beta);v1_3=vfmaq_n_f32(old,v1_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+2,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-r.beta);v2_0=vfmaq_n_f32(v2_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-r.beta);v2_1=vfmaq_n_f32(v2_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-r.beta);v2_2=vfmaq_n_f32(v2_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-r.beta);v2_3=vfmaq_n_f32(v2_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v2_0),old,r.beta);v2_0=vfmaq_n_f32(old,v2_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v2_1),old,r.beta);v2_1=vfmaq_n_f32(old,v2_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v2_2),old,r.beta);v2_2=vfmaq_n_f32(old,v2_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v2_3),old,r.beta);v2_3=vfmaq_n_f32(old,v2_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+3,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-r.beta);v3_0=vfmaq_n_f32(v3_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-r.beta);v3_1=vfmaq_n_f32(v3_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-r.beta);v3_2=vfmaq_n_f32(v3_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-r.beta);v3_3=vfmaq_n_f32(v3_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v3_0),old,r.beta);v3_0=vfmaq_n_f32(old,v3_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v3_1),old,r.beta);v3_1=vfmaq_n_f32(old,v3_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v3_2),old,r.beta);v3_2=vfmaq_n_f32(old,v3_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v3_3),old,r.beta);v3_3=vfmaq_n_f32(old,v3_3,r.alpha);}
}}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/4,sl=(i-begin)%4;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
const T a0=coeff[i*8+0],b0=coeff[i*8+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);}
const T a1=coeff[i*8+2],b1=coeff[i*8+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);}
const T a2=coeff[i*8+4],b2=coeff[i*8+5];
typename RecordedGate<T>::Params r2{a2,b2,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r2,get_lane(v2_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);
v2_0=put_lane(v2_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);}
if(sv==1){auto d=diagonal_update<T>(r2,get_lane(v2_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);
v2_1=put_lane(v2_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);}
if(sv==2){auto d=diagonal_update<T>(r2,get_lane(v2_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);
v2_2=put_lane(v2_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);}
if(sv==3){auto d=diagonal_update<T>(r2,get_lane(v2_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);
v2_3=put_lane(v2_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);}
const T a3=coeff[i*8+6],b3=coeff[i*8+7];
typename RecordedGate<T>::Params r3{a3,b3,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r3,get_lane(v3_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);
v3_0=put_lane(v3_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);}
if(sv==1){auto d=diagonal_update<T>(r3,get_lane(v3_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);
v3_1=put_lane(v3_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);}
if(sv==2){auto d=diagonal_update<T>(r3,get_lane(v3_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);
v3_2=put_lane(v3_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);}
if(sv==3){auto d=diagonal_update<T>(r3,get_lane(v3_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);
v3_3=put_lane(v3_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
}
else {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
auto v0_0=vld1q_f64(p0+0);
auto v0_1=vld1q_f64(p0+2);
auto v0_2=vld1q_f64(p0+4);
auto v0_3=vld1q_f64(p0+6);
auto v0_4=vld1q_f64(p0+8);
auto v0_5=vld1q_f64(p0+10);
auto v0_6=vld1q_f64(p0+12);
auto v0_7=vld1q_f64(p0+14);
auto v1_0=vld1q_f64(p1+0);
auto v1_1=vld1q_f64(p1+2);
auto v1_2=vld1q_f64(p1+4);
auto v1_3=vld1q_f64(p1+6);
auto v1_4=vld1q_f64(p1+8);
auto v1_5=vld1q_f64(p1+10);
auto v1_6=vld1q_f64(p1+12);
auto v1_7=vld1q_f64(p1+14);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<2;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
for(std::size_t p=0;p<2;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-r.beta);v0_0=vfmaq_n_f64(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-r.beta);v0_1=vfmaq_n_f64(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-r.beta);v0_2=vfmaq_n_f64(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-r.beta);v0_3=vfmaq_n_f64(v0_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-r.beta);v0_4=vfmaq_n_f64(v0_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-r.beta);v0_5=vfmaq_n_f64(v0_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-r.beta);v0_6=vfmaq_n_f64(v0_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-r.beta);v0_7=vfmaq_n_f64(v0_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v0_0),old,r.beta);v0_0=vfmaq_n_f64(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v0_1),old,r.beta);v0_1=vfmaq_n_f64(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v0_2),old,r.beta);v0_2=vfmaq_n_f64(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v0_3),old,r.beta);v0_3=vfmaq_n_f64(old,v0_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v0_4),old,r.beta);v0_4=vfmaq_n_f64(old,v0_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v0_5),old,r.beta);v0_5=vfmaq_n_f64(old,v0_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v0_6),old,r.beta);v0_6=vfmaq_n_f64(old,v0_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v0_7),old,r.beta);v0_7=vfmaq_n_f64(old,v0_7,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-r.beta);v1_0=vfmaq_n_f64(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-r.beta);v1_1=vfmaq_n_f64(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-r.beta);v1_2=vfmaq_n_f64(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-r.beta);v1_3=vfmaq_n_f64(v1_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-r.beta);v1_4=vfmaq_n_f64(v1_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-r.beta);v1_5=vfmaq_n_f64(v1_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-r.beta);v1_6=vfmaq_n_f64(v1_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-r.beta);v1_7=vfmaq_n_f64(v1_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v1_0),old,r.beta);v1_0=vfmaq_n_f64(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v1_1),old,r.beta);v1_1=vfmaq_n_f64(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v1_2),old,r.beta);v1_2=vfmaq_n_f64(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v1_3),old,r.beta);v1_3=vfmaq_n_f64(old,v1_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v1_4),old,r.beta);v1_4=vfmaq_n_f64(old,v1_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v1_5),old,r.beta);v1_5=vfmaq_n_f64(old,v1_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v1_6),old,r.beta);v1_6=vfmaq_n_f64(old,v1_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v1_7),old,r.beta);v1_7=vfmaq_n_f64(old,v1_7,r.alpha);}
}}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/2,sl=(i-begin)%2;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
const T a0=coeff[i*4+0],b0=coeff[i*4+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);}
if(sv==4){auto d=diagonal_update<T>(r0,get_lane(v0_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);
v0_4=put_lane(v0_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);}
if(sv==5){auto d=diagonal_update<T>(r0,get_lane(v0_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);
v0_5=put_lane(v0_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);}
if(sv==6){auto d=diagonal_update<T>(r0,get_lane(v0_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);
v0_6=put_lane(v0_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);}
if(sv==7){auto d=diagonal_update<T>(r0,get_lane(v0_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);
v0_7=put_lane(v0_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);}
const T a1=coeff[i*4+2],b1=coeff[i*4+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);}
if(sv==4){auto d=diagonal_update<T>(r1,get_lane(v1_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);
v1_4=put_lane(v1_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);}
if(sv==5){auto d=diagonal_update<T>(r1,get_lane(v1_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);
v1_5=put_lane(v1_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);}
if(sv==6){auto d=diagonal_update<T>(r1,get_lane(v1_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);
v1_6=put_lane(v1_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);}
if(sv==7){auto d=diagonal_update<T>(r1,get_lane(v1_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);
v1_7=put_lane(v1_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
}
}
    }else if(s.n<3072){

    for(const auto&g:bank.groups){
        for(auto j=g.first;j<g.first+g.count;++j)
            for(auto i=j+1;i<g.first+g.count;++i)replay_one(s,bank,j,i,begin,end);
        if(end-begin!=16||g.count!=PanelRecords<T>::G){
        for(auto i:g.mixed)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            for(auto i=g.suffix;i<s.n;++i)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            continue;
        }

if constexpr(std::is_same_v<T,float>) {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
T* p2=&s.cell(g.first+2,begin);
T* p3=&s.cell(g.first+3,begin);
auto v0_0=vld1q_f32(p0+0);
auto v0_1=vld1q_f32(p0+4);
auto v0_2=vld1q_f32(p0+8);
auto v0_3=vld1q_f32(p0+12);
auto v1_0=vld1q_f32(p1+0);
auto v1_1=vld1q_f32(p1+4);
auto v1_2=vld1q_f32(p1+8);
auto v1_3=vld1q_f32(p1+12);
auto v2_0=vld1q_f32(p2+0);
auto v2_1=vld1q_f32(p2+4);
auto v2_2=vld1q_f32(p2+8);
auto v2_3=vld1q_f32(p2+12);
auto v3_0=vld1q_f32(p3+0);
auto v3_1=vld1q_f32(p3+4);
auto v3_2=vld1q_f32(p3+8);
auto v3_3=vld1q_f32(p3+12);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<4;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
for(std::size_t p=0;p<4;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-r.beta);v0_0=vfmaq_n_f32(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-r.beta);v0_1=vfmaq_n_f32(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-r.beta);v0_2=vfmaq_n_f32(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-r.beta);v0_3=vfmaq_n_f32(v0_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v0_0),old,r.beta);v0_0=vfmaq_n_f32(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v0_1),old,r.beta);v0_1=vfmaq_n_f32(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v0_2),old,r.beta);v0_2=vfmaq_n_f32(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v0_3),old,r.beta);v0_3=vfmaq_n_f32(old,v0_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-r.beta);v1_0=vfmaq_n_f32(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-r.beta);v1_1=vfmaq_n_f32(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-r.beta);v1_2=vfmaq_n_f32(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-r.beta);v1_3=vfmaq_n_f32(v1_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v1_0),old,r.beta);v1_0=vfmaq_n_f32(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v1_1),old,r.beta);v1_1=vfmaq_n_f32(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v1_2),old,r.beta);v1_2=vfmaq_n_f32(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v1_3),old,r.beta);v1_3=vfmaq_n_f32(old,v1_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+2,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-r.beta);v2_0=vfmaq_n_f32(v2_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-r.beta);v2_1=vfmaq_n_f32(v2_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-r.beta);v2_2=vfmaq_n_f32(v2_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-r.beta);v2_3=vfmaq_n_f32(v2_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v2_0),old,r.beta);v2_0=vfmaq_n_f32(old,v2_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v2_1),old,r.beta);v2_1=vfmaq_n_f32(old,v2_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v2_2),old,r.beta);v2_2=vfmaq_n_f32(old,v2_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v2_3),old,r.beta);v2_3=vfmaq_n_f32(old,v2_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+3,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-r.beta);v3_0=vfmaq_n_f32(v3_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-r.beta);v3_1=vfmaq_n_f32(v3_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-r.beta);v3_2=vfmaq_n_f32(v3_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-r.beta);v3_3=vfmaq_n_f32(v3_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v3_0),old,r.beta);v3_0=vfmaq_n_f32(old,v3_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v3_1),old,r.beta);v3_1=vfmaq_n_f32(old,v3_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v3_2),old,r.beta);v3_2=vfmaq_n_f32(old,v3_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v3_3),old,r.beta);v3_3=vfmaq_n_f32(old,v3_3,r.alpha);}
}}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/4,sl=(i-begin)%4;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
const T a0=coeff[i*8+0],b0=coeff[i*8+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);}
const T a1=coeff[i*8+2],b1=coeff[i*8+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);}
const T a2=coeff[i*8+4],b2=coeff[i*8+5];
typename RecordedGate<T>::Params r2{a2,b2,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r2,get_lane(v2_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);
v2_0=put_lane(v2_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);}
if(sv==1){auto d=diagonal_update<T>(r2,get_lane(v2_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);
v2_1=put_lane(v2_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);}
if(sv==2){auto d=diagonal_update<T>(r2,get_lane(v2_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);
v2_2=put_lane(v2_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);}
if(sv==3){auto d=diagonal_update<T>(r2,get_lane(v2_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);
v2_3=put_lane(v2_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);}
const T a3=coeff[i*8+6],b3=coeff[i*8+7];
typename RecordedGate<T>::Params r3{a3,b3,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r3,get_lane(v3_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);
v3_0=put_lane(v3_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);}
if(sv==1){auto d=diagonal_update<T>(r3,get_lane(v3_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);
v3_1=put_lane(v3_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);}
if(sv==2){auto d=diagonal_update<T>(r3,get_lane(v3_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);
v3_2=put_lane(v3_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);}
if(sv==3){auto d=diagonal_update<T>(r3,get_lane(v3_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);
v3_3=put_lane(v3_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
}
else {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
auto v0_0=vld1q_f64(p0+0);
auto v0_1=vld1q_f64(p0+2);
auto v0_2=vld1q_f64(p0+4);
auto v0_3=vld1q_f64(p0+6);
auto v0_4=vld1q_f64(p0+8);
auto v0_5=vld1q_f64(p0+10);
auto v0_6=vld1q_f64(p0+12);
auto v0_7=vld1q_f64(p0+14);
auto v1_0=vld1q_f64(p1+0);
auto v1_1=vld1q_f64(p1+2);
auto v1_2=vld1q_f64(p1+4);
auto v1_3=vld1q_f64(p1+6);
auto v1_4=vld1q_f64(p1+8);
auto v1_5=vld1q_f64(p1+10);
auto v1_6=vld1q_f64(p1+12);
auto v1_7=vld1q_f64(p1+14);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<2;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
for(std::size_t p=0;p<2;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-r.beta);v0_0=vfmaq_n_f64(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-r.beta);v0_1=vfmaq_n_f64(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-r.beta);v0_2=vfmaq_n_f64(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-r.beta);v0_3=vfmaq_n_f64(v0_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-r.beta);v0_4=vfmaq_n_f64(v0_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-r.beta);v0_5=vfmaq_n_f64(v0_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-r.beta);v0_6=vfmaq_n_f64(v0_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-r.beta);v0_7=vfmaq_n_f64(v0_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v0_0),old,r.beta);v0_0=vfmaq_n_f64(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v0_1),old,r.beta);v0_1=vfmaq_n_f64(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v0_2),old,r.beta);v0_2=vfmaq_n_f64(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v0_3),old,r.beta);v0_3=vfmaq_n_f64(old,v0_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v0_4),old,r.beta);v0_4=vfmaq_n_f64(old,v0_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v0_5),old,r.beta);v0_5=vfmaq_n_f64(old,v0_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v0_6),old,r.beta);v0_6=vfmaq_n_f64(old,v0_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v0_7),old,r.beta);v0_7=vfmaq_n_f64(old,v0_7,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-r.beta);v1_0=vfmaq_n_f64(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-r.beta);v1_1=vfmaq_n_f64(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-r.beta);v1_2=vfmaq_n_f64(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-r.beta);v1_3=vfmaq_n_f64(v1_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-r.beta);v1_4=vfmaq_n_f64(v1_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-r.beta);v1_5=vfmaq_n_f64(v1_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-r.beta);v1_6=vfmaq_n_f64(v1_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-r.beta);v1_7=vfmaq_n_f64(v1_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v1_0),old,r.beta);v1_0=vfmaq_n_f64(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v1_1),old,r.beta);v1_1=vfmaq_n_f64(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v1_2),old,r.beta);v1_2=vfmaq_n_f64(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v1_3),old,r.beta);v1_3=vfmaq_n_f64(old,v1_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v1_4),old,r.beta);v1_4=vfmaq_n_f64(old,v1_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v1_5),old,r.beta);v1_5=vfmaq_n_f64(old,v1_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v1_6),old,r.beta);v1_6=vfmaq_n_f64(old,v1_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v1_7),old,r.beta);v1_7=vfmaq_n_f64(old,v1_7,r.alpha);}
}}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/2,sl=(i-begin)%2;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
const T a0=coeff[i*4+0],b0=coeff[i*4+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);}
if(sv==4){auto d=diagonal_update<T>(r0,get_lane(v0_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);
v0_4=put_lane(v0_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);}
if(sv==5){auto d=diagonal_update<T>(r0,get_lane(v0_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);
v0_5=put_lane(v0_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);}
if(sv==6){auto d=diagonal_update<T>(r0,get_lane(v0_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);
v0_6=put_lane(v0_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);}
if(sv==7){auto d=diagonal_update<T>(r0,get_lane(v0_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);
v0_7=put_lane(v0_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);}
const T a1=coeff[i*4+2],b1=coeff[i*4+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);}
if(sv==4){auto d=diagonal_update<T>(r1,get_lane(v1_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);
v1_4=put_lane(v1_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);}
if(sv==5){auto d=diagonal_update<T>(r1,get_lane(v1_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);
v1_5=put_lane(v1_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);}
if(sv==6){auto d=diagonal_update<T>(r1,get_lane(v1_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);
v1_6=put_lane(v1_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);}
if(sv==7){auto d=diagonal_update<T>(r1,get_lane(v1_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);
v1_7=put_lane(v1_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
}
}
    }else{
        for(const auto&g:bank.groups){
            if(g.count==3&&end-begin==16){
                kernel_replay_group3(s,bank,g,begin,end);
                continue;
            }
            kernel_replay_original_group(s,bank,g,begin,end);
        }
    }
}



template<class T> inline void replay_stream_groups22(State<T>&s,const PanelRecords<T>&bank,
                                   std::size_t first_group,std::size_t last_group,
                                   std::size_t begin,std::size_t end){
    static_assert(sizeof(T)==4);
    if(end==s.n && begin%16==0)end=(end+15)/16*16;


    for(std::size_t group_index=first_group;group_index<last_group;++group_index){
        const auto&g=bank.stream_groups22[group_index];
        for(auto j=g.first;j<g.first+g.count;++j)
            for(auto i=j+1;i<g.first+g.count;++i)replay_one(s,bank,j,i,begin,end);
        if(end-begin!=16||g.count!=PanelRecords<T>::G){
        for(auto i:g.mixed)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            for(auto i=g.suffix;i<s.n;++i)for(std::size_t p=0;p<g.count;++p)replay_one(s,bank,g.first+p,i,begin,end);
            continue;
        }

if constexpr(std::is_same_v<T,float>) {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
T* p2=&s.cell(g.first+2,begin);
T* p3=&s.cell(g.first+3,begin);
auto v0_0=vld1q_f32(p0+0);
auto v0_1=vld1q_f32(p0+4);
auto v0_2=vld1q_f32(p0+8);
auto v0_3=vld1q_f32(p0+12);
auto v1_0=vld1q_f32(p1+0);
auto v1_1=vld1q_f32(p1+4);
auto v1_2=vld1q_f32(p1+8);
auto v1_3=vld1q_f32(p1+12);
auto v2_0=vld1q_f32(p2+0);
auto v2_1=vld1q_f32(p2+4);
auto v2_2=vld1q_f32(p2+8);
auto v2_3=vld1q_f32(p2+12);
auto v3_0=vld1q_f32(p3+0);
auto v3_1=vld1q_f32(p3+4);
auto v3_2=vld1q_f32(p3+8);
auto v3_3=vld1q_f32(p3+12);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<4;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
for(std::size_t p=0;p<4;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-r.beta);v0_0=vfmaq_n_f32(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-r.beta);v0_1=vfmaq_n_f32(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-r.beta);v0_2=vfmaq_n_f32(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-r.beta);v0_3=vfmaq_n_f32(v0_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v0_0),old,r.beta);v0_0=vfmaq_n_f32(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v0_1),old,r.beta);v0_1=vfmaq_n_f32(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v0_2),old,r.beta);v0_2=vfmaq_n_f32(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v0_3),old,r.beta);v0_3=vfmaq_n_f32(old,v0_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-r.beta);v1_0=vfmaq_n_f32(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-r.beta);v1_1=vfmaq_n_f32(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-r.beta);v1_2=vfmaq_n_f32(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-r.beta);v1_3=vfmaq_n_f32(v1_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v1_0),old,r.beta);v1_0=vfmaq_n_f32(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v1_1),old,r.beta);v1_1=vfmaq_n_f32(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v1_2),old,r.beta);v1_2=vfmaq_n_f32(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v1_3),old,r.beta);v1_3=vfmaq_n_f32(old,v1_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+2,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-r.beta);v2_0=vfmaq_n_f32(v2_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-r.beta);v2_1=vfmaq_n_f32(v2_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-r.beta);v2_2=vfmaq_n_f32(v2_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-r.beta);v2_3=vfmaq_n_f32(v2_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v2_0),old,r.beta);v2_0=vfmaq_n_f32(old,v2_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v2_1),old,r.beta);v2_1=vfmaq_n_f32(old,v2_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v2_2),old,r.beta);v2_2=vfmaq_n_f32(old,v2_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v2_3),old,r.beta);v2_3=vfmaq_n_f32(old,v2_3,r.alpha);}
}}
{const auto r=bank.gate(g.first+3,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-r.beta);v3_0=vfmaq_n_f32(v3_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-r.beta);v3_1=vfmaq_n_f32(v3_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-r.beta);v3_2=vfmaq_n_f32(v3_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-r.beta);v3_3=vfmaq_n_f32(v3_3,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f32(vnegq_f32(v3_0),old,r.beta);v3_0=vfmaq_n_f32(old,v3_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f32(vnegq_f32(v3_1),old,r.beta);v3_1=vfmaq_n_f32(old,v3_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f32(vnegq_f32(v3_2),old,r.beta);v3_2=vfmaq_n_f32(old,v3_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f32(vnegq_f32(v3_3),old,r.beta);v3_3=vfmaq_n_f32(old,v3_3,r.alpha);}
}}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f32(p0+0);
v0_1=vld1q_f32(p0+4);
v0_2=vld1q_f32(p0+8);
v0_3=vld1q_f32(p0+12);
v1_0=vld1q_f32(p1+0);
v1_1=vld1q_f32(p1+4);
v1_2=vld1q_f32(p1+8);
v1_3=vld1q_f32(p1+12);
v2_0=vld1q_f32(p2+0);
v2_1=vld1q_f32(p2+4);
v2_2=vld1q_f32(p2+8);
v2_3=vld1q_f32(p2+12);
v3_0=vld1q_f32(p3+0);
v3_1=vld1q_f32(p3+4);
v3_2=vld1q_f32(p3+8);
v3_3=vld1q_f32(p3+12);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/4,sl=(i-begin)%4;
auto w0=vld1q_f32(bottom+0);
auto w1=vld1q_f32(bottom+4);
auto w2=vld1q_f32(bottom+8);
auto w3=vld1q_f32(bottom+12);
const T a0=coeff[i*8+0],b0=coeff[i*8+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v0_0,-b0);v0_0=vfmaq_n_f32(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v0_1,-b0);v0_1=vfmaq_n_f32(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v0_2,-b0);v0_2=vfmaq_n_f32(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v0_3,-b0);v0_3=vfmaq_n_f32(v0_3,old,a0);}
const T a1=coeff[i*8+2],b1=coeff[i*8+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v1_0,-b1);v1_0=vfmaq_n_f32(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v1_1,-b1);v1_1=vfmaq_n_f32(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v1_2,-b1);v1_2=vfmaq_n_f32(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v1_3,-b1);v1_3=vfmaq_n_f32(v1_3,old,a1);}
const T a2=coeff[i*8+4],b2=coeff[i*8+5];
typename RecordedGate<T>::Params r2{a2,b2,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r2,get_lane(v2_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);
v2_0=put_lane(v2_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v2_0,-b2);v2_0=vfmaq_n_f32(v2_0,old,a2);}
if(sv==1){auto d=diagonal_update<T>(r2,get_lane(v2_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);
v2_1=put_lane(v2_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v2_1,-b2);v2_1=vfmaq_n_f32(v2_1,old,a2);}
if(sv==2){auto d=diagonal_update<T>(r2,get_lane(v2_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);
v2_2=put_lane(v2_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v2_2,-b2);v2_2=vfmaq_n_f32(v2_2,old,a2);}
if(sv==3){auto d=diagonal_update<T>(r2,get_lane(v2_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);
v2_3=put_lane(v2_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v2_3,-b2);v2_3=vfmaq_n_f32(v2_3,old,a2);}
const T a3=coeff[i*8+6],b3=coeff[i*8+7];
typename RecordedGate<T>::Params r3{a3,b3,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r3,get_lane(v3_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);
v3_0=put_lane(v3_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f32(old,v3_0,-b3);v3_0=vfmaq_n_f32(v3_0,old,a3);}
if(sv==1){auto d=diagonal_update<T>(r3,get_lane(v3_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);
v3_1=put_lane(v3_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f32(old,v3_1,-b3);v3_1=vfmaq_n_f32(v3_1,old,a3);}
if(sv==2){auto d=diagonal_update<T>(r3,get_lane(v3_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);
v3_2=put_lane(v3_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f32(old,v3_2,-b3);v3_2=vfmaq_n_f32(v3_2,old,a3);}
if(sv==3){auto d=diagonal_update<T>(r3,get_lane(v3_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);
v3_3=put_lane(v3_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f32(old,v3_3,-b3);v3_3=vfmaq_n_f32(v3_3,old,a3);}
vst1q_f32(bottom+0,w0);
vst1q_f32(bottom+4,w1);
vst1q_f32(bottom+8,w2);
vst1q_f32(bottom+12,w3);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f32(p0+0,v0_0);
vst1q_f32(p0+4,v0_1);
vst1q_f32(p0+8,v0_2);
vst1q_f32(p0+12,v0_3);
vst1q_f32(p1+0,v1_0);
vst1q_f32(p1+4,v1_1);
vst1q_f32(p1+8,v1_2);
vst1q_f32(p1+12,v1_3);
vst1q_f32(p2+0,v2_0);
vst1q_f32(p2+4,v2_1);
vst1q_f32(p2+8,v2_2);
vst1q_f32(p2+12,v2_3);
vst1q_f32(p3+0,v3_0);
vst1q_f32(p3+4,v3_1);
vst1q_f32(p3+8,v3_2);
vst1q_f32(p3+12,v3_3);
}
else {
T* p0=&s.cell(g.first+0,begin);
T* p1=&s.cell(g.first+1,begin);
auto v0_0=vld1q_f64(p0+0);
auto v0_1=vld1q_f64(p0+2);
auto v0_2=vld1q_f64(p0+4);
auto v0_3=vld1q_f64(p0+6);
auto v0_4=vld1q_f64(p0+8);
auto v0_5=vld1q_f64(p0+10);
auto v0_6=vld1q_f64(p0+12);
auto v0_7=vld1q_f64(p0+14);
auto v1_0=vld1q_f64(p1+0);
auto v1_1=vld1q_f64(p1+2);
auto v1_2=vld1q_f64(p1+4);
auto v1_3=vld1q_f64(p1+6);
auto v1_4=vld1q_f64(p1+8);
auto v1_5=vld1q_f64(p1+10);
auto v1_6=vld1q_f64(p1+12);
auto v1_7=vld1q_f64(p1+14);
T* mixed_tile=&s.cell(0,begin);
for(auto i:g.mixed){bool slow=begin<=i&&i<end;
for(std::size_t p=0;p<2;++p){const auto r=bank.gate(g.first+p,i);slow|=r.top_shift||r.bottom_shift;}
if(slow){
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
for(std::size_t p=0;p<2;++p)replay_one(s,bank,g.first+p,i,begin,end);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
continue;}
T* bottom=mixed_tile+std::size_t(i)*16;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
{const auto r=bank.gate(g.first+0,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-r.beta);v0_0=vfmaq_n_f64(v0_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-r.beta);v0_1=vfmaq_n_f64(v0_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-r.beta);v0_2=vfmaq_n_f64(v0_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-r.beta);v0_3=vfmaq_n_f64(v0_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-r.beta);v0_4=vfmaq_n_f64(v0_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-r.beta);v0_5=vfmaq_n_f64(v0_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-r.beta);v0_6=vfmaq_n_f64(v0_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-r.beta);v0_7=vfmaq_n_f64(v0_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v0_0),old,r.beta);v0_0=vfmaq_n_f64(old,v0_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v0_1),old,r.beta);v0_1=vfmaq_n_f64(old,v0_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v0_2),old,r.beta);v0_2=vfmaq_n_f64(old,v0_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v0_3),old,r.beta);v0_3=vfmaq_n_f64(old,v0_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v0_4),old,r.beta);v0_4=vfmaq_n_f64(old,v0_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v0_5),old,r.beta);v0_5=vfmaq_n_f64(old,v0_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v0_6),old,r.beta);v0_6=vfmaq_n_f64(old,v0_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v0_7),old,r.beta);v0_7=vfmaq_n_f64(old,v0_7,r.alpha);}
}}
{const auto r=bank.gate(g.first+1,i);if(r.form==Form::ordinary){
{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-r.beta);v1_0=vfmaq_n_f64(v1_0,old,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-r.beta);v1_1=vfmaq_n_f64(v1_1,old,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-r.beta);v1_2=vfmaq_n_f64(v1_2,old,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-r.beta);v1_3=vfmaq_n_f64(v1_3,old,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-r.beta);v1_4=vfmaq_n_f64(v1_4,old,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-r.beta);v1_5=vfmaq_n_f64(v1_5,old,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-r.beta);v1_6=vfmaq_n_f64(v1_6,old,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-r.beta);v1_7=vfmaq_n_f64(v1_7,old,r.alpha);}
}else if(r.form==Form::exchanged){
{auto old=w0;w0=vfmaq_n_f64(vnegq_f64(v1_0),old,r.beta);v1_0=vfmaq_n_f64(old,v1_0,r.alpha);}
{auto old=w1;w1=vfmaq_n_f64(vnegq_f64(v1_1),old,r.beta);v1_1=vfmaq_n_f64(old,v1_1,r.alpha);}
{auto old=w2;w2=vfmaq_n_f64(vnegq_f64(v1_2),old,r.beta);v1_2=vfmaq_n_f64(old,v1_2,r.alpha);}
{auto old=w3;w3=vfmaq_n_f64(vnegq_f64(v1_3),old,r.beta);v1_3=vfmaq_n_f64(old,v1_3,r.alpha);}
{auto old=w4;w4=vfmaq_n_f64(vnegq_f64(v1_4),old,r.beta);v1_4=vfmaq_n_f64(old,v1_4,r.alpha);}
{auto old=w5;w5=vfmaq_n_f64(vnegq_f64(v1_5),old,r.beta);v1_5=vfmaq_n_f64(old,v1_5,r.alpha);}
{auto old=w6;w6=vfmaq_n_f64(vnegq_f64(v1_6),old,r.beta);v1_6=vfmaq_n_f64(old,v1_6,r.alpha);}
{auto old=w7;w7=vfmaq_n_f64(vnegq_f64(v1_7),old,r.beta);v1_7=vfmaq_n_f64(old,v1_7,r.alpha);}
}}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
}
const T* coeff=bank.packed.get()+g.packed;T* tile=&s.cell(0,begin);
auto ordinary_range=[&](std::size_t first,std::size_t last){
if(first>=last)return;
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
asm_suffix(tile,coeff,g.first,first,last);
v0_0=vld1q_f64(p0+0);
v0_1=vld1q_f64(p0+2);
v0_2=vld1q_f64(p0+4);
v0_3=vld1q_f64(p0+6);
v0_4=vld1q_f64(p0+8);
v0_5=vld1q_f64(p0+10);
v0_6=vld1q_f64(p0+12);
v0_7=vld1q_f64(p0+14);
v1_0=vld1q_f64(p1+0);
v1_1=vld1q_f64(p1+2);
v1_2=vld1q_f64(p1+4);
v1_3=vld1q_f64(p1+6);
v1_4=vld1q_f64(p1+8);
v1_5=vld1q_f64(p1+10);
v1_6=vld1q_f64(p1+12);
v1_7=vld1q_f64(p1+14);
};
const auto before=std::min(begin,s.n),after=std::min(end,s.n);
ordinary_range(g.suffix,before);
for(auto i=std::max(g.suffix,begin);i<after;++i){
T* bottom=tile+i*16;const auto sv=(i-begin)/2,sl=(i-begin)%2;
auto w0=vld1q_f64(bottom+0);
auto w1=vld1q_f64(bottom+2);
auto w2=vld1q_f64(bottom+4);
auto w3=vld1q_f64(bottom+6);
auto w4=vld1q_f64(bottom+8);
auto w5=vld1q_f64(bottom+10);
auto w6=vld1q_f64(bottom+12);
auto w7=vld1q_f64(bottom+14);
const T a0=coeff[i*4+0],b0=coeff[i*4+1];
typename RecordedGate<T>::Params r0{a0,b0,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r0,get_lane(v0_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);
v0_0=put_lane(v0_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v0_0,-b0);v0_0=vfmaq_n_f64(v0_0,old,a0);}
if(sv==1){auto d=diagonal_update<T>(r0,get_lane(v0_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);
v0_1=put_lane(v0_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v0_1,-b0);v0_1=vfmaq_n_f64(v0_1,old,a0);}
if(sv==2){auto d=diagonal_update<T>(r0,get_lane(v0_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);
v0_2=put_lane(v0_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v0_2,-b0);v0_2=vfmaq_n_f64(v0_2,old,a0);}
if(sv==3){auto d=diagonal_update<T>(r0,get_lane(v0_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);
v0_3=put_lane(v0_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v0_3,-b0);v0_3=vfmaq_n_f64(v0_3,old,a0);}
if(sv==4){auto d=diagonal_update<T>(r0,get_lane(v0_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);
v0_4=put_lane(v0_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v0_4,-b0);v0_4=vfmaq_n_f64(v0_4,old,a0);}
if(sv==5){auto d=diagonal_update<T>(r0,get_lane(v0_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);
v0_5=put_lane(v0_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v0_5,-b0);v0_5=vfmaq_n_f64(v0_5,old,a0);}
if(sv==6){auto d=diagonal_update<T>(r0,get_lane(v0_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);
v0_6=put_lane(v0_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v0_6,-b0);v0_6=vfmaq_n_f64(v0_6,old,a0);}
if(sv==7){auto d=diagonal_update<T>(r0,get_lane(v0_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);
v0_7=put_lane(v0_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v0_7,-b0);v0_7=vfmaq_n_f64(v0_7,old,a0);}
const T a1=coeff[i*4+2],b1=coeff[i*4+3];
typename RecordedGate<T>::Params r1{a1,b1,0,0,Form::ordinary};
if(sv==0){auto d=diagonal_update<T>(r1,get_lane(v1_0,sl),get_lane(w0,sl),s.diagonal_low[i]);
auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);
v1_0=put_lane(v1_0,sl,d.top);w0=put_lane(w0,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w0;w0=vfmaq_n_f64(old,v1_0,-b1);v1_0=vfmaq_n_f64(v1_0,old,a1);}
if(sv==1){auto d=diagonal_update<T>(r1,get_lane(v1_1,sl),get_lane(w1,sl),s.diagonal_low[i]);
auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);
v1_1=put_lane(v1_1,sl,d.top);w1=put_lane(w1,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w1;w1=vfmaq_n_f64(old,v1_1,-b1);v1_1=vfmaq_n_f64(v1_1,old,a1);}
if(sv==2){auto d=diagonal_update<T>(r1,get_lane(v1_2,sl),get_lane(w2,sl),s.diagonal_low[i]);
auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);
v1_2=put_lane(v1_2,sl,d.top);w2=put_lane(w2,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w2;w2=vfmaq_n_f64(old,v1_2,-b1);v1_2=vfmaq_n_f64(v1_2,old,a1);}
if(sv==3){auto d=diagonal_update<T>(r1,get_lane(v1_3,sl),get_lane(w3,sl),s.diagonal_low[i]);
auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);
v1_3=put_lane(v1_3,sl,d.top);w3=put_lane(w3,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w3;w3=vfmaq_n_f64(old,v1_3,-b1);v1_3=vfmaq_n_f64(v1_3,old,a1);}
if(sv==4){auto d=diagonal_update<T>(r1,get_lane(v1_4,sl),get_lane(w4,sl),s.diagonal_low[i]);
auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);
v1_4=put_lane(v1_4,sl,d.top);w4=put_lane(w4,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w4;w4=vfmaq_n_f64(old,v1_4,-b1);v1_4=vfmaq_n_f64(v1_4,old,a1);}
if(sv==5){auto d=diagonal_update<T>(r1,get_lane(v1_5,sl),get_lane(w5,sl),s.diagonal_low[i]);
auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);
v1_5=put_lane(v1_5,sl,d.top);w5=put_lane(w5,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w5;w5=vfmaq_n_f64(old,v1_5,-b1);v1_5=vfmaq_n_f64(v1_5,old,a1);}
if(sv==6){auto d=diagonal_update<T>(r1,get_lane(v1_6,sl),get_lane(w6,sl),s.diagonal_low[i]);
auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);
v1_6=put_lane(v1_6,sl,d.top);w6=put_lane(w6,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w6;w6=vfmaq_n_f64(old,v1_6,-b1);v1_6=vfmaq_n_f64(v1_6,old,a1);}
if(sv==7){auto d=diagonal_update<T>(r1,get_lane(v1_7,sl),get_lane(w7,sl),s.diagonal_low[i]);
auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);
v1_7=put_lane(v1_7,sl,d.top);w7=put_lane(w7,sl,d.bottom.high);s.diagonal_low[i]=d.bottom.low;
}else{auto old=w7;w7=vfmaq_n_f64(old,v1_7,-b1);v1_7=vfmaq_n_f64(v1_7,old,a1);}
vst1q_f64(bottom+0,w0);
vst1q_f64(bottom+2,w1);
vst1q_f64(bottom+4,w2);
vst1q_f64(bottom+6,w3);
vst1q_f64(bottom+8,w4);
vst1q_f64(bottom+10,w5);
vst1q_f64(bottom+12,w6);
vst1q_f64(bottom+14,w7);
continue;
}
ordinary_range(std::max(g.suffix,after),s.n);
vst1q_f64(p0+0,v0_0);
vst1q_f64(p0+2,v0_1);
vst1q_f64(p0+4,v0_2);
vst1q_f64(p0+6,v0_3);
vst1q_f64(p0+8,v0_4);
vst1q_f64(p0+10,v0_5);
vst1q_f64(p0+12,v0_6);
vst1q_f64(p0+14,v0_7);
vst1q_f64(p1+0,v1_0);
vst1q_f64(p1+2,v1_1);
vst1q_f64(p1+4,v1_2);
vst1q_f64(p1+6,v1_3);
vst1q_f64(p1+8,v1_4);
vst1q_f64(p1+10,v1_5);
vst1q_f64(p1+12,v1_6);
vst1q_f64(p1+14,v1_7);
}
}
    
}

#include "rhs_replay.hpp"
template<class T> struct Replay {
    State<T>& s;const PanelRecords<T>& records;std::size_t begin;std::atomic<std::size_t> next;
    std::atomic<bool> priority_ready{false};
    Replay(State<T>& ss,const PanelRecords<T>& rr,std::size_t b):s(ss),records(rr),begin(b),next((b+15)/16+1){if(b>=s.n)priority_ready.store(true);}
    static void worker(void* p,std::size_t id){auto& c=*static_cast<Replay*>(p);
        if(id==0)replay_rhs(c.s,c.records);
        for(;;){auto base=c.next.fetch_add(1)*16;if(base>=c.s.n)break;
            replay_group(c.s,c.records,base,std::min(c.s.n,base+16));
            if(base==c.begin)c.priority_ready.store(true,std::memory_order_release);
        }
    }
};
