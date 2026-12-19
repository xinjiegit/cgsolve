template<class T> struct Generator {
    State<T>& s;std::size_t first,end;
    std::array<std::vector<RecordedGate<T>>,16>& columns;
    struct alignas(128) Progress {std::atomic<std::size_t> value{0};};
    std::array<Progress,16> progress;
    std::atomic<int> error{0};
    bool wait(std::size_t j,std::size_t i){
        if(j==first)return true;
        while(progress[j-first-1].value.load(std::memory_order_acquire)<i){
            if(error.load(std::memory_order_relaxed))return false;
            asm volatile("yield");
        }return true;
    }
    static void worker(void* p,std::size_t worker){auto&g=*static_cast<Generator*>(p);auto&s=g.s;
        for(auto j=g.first+worker;j<g.end;j+=cg_threads("CG_COEFF_THREADS",3)){
            if(!g.wait(j,j))return;
            T ell=s.diagonal_low[j],pivot_weight=s.weight[j];auto&records=g.columns[j-g.first];
            for(auto i=j+1;i<s.n;++i){
                if(!g.wait(j,i))return;
                const auto r=generate(s.cell(j,j),ell,s.cell(i,j),pivot_weight,s.weight[i]);
                if(r.form!=Form::identity){
                    pivot_weight=r.top_weight;s.weight[i]=r.bottom_weight;
                    RecordedGate<T> rec{j,i,r};apply_columns(s,rec,j+1,g.end);
                    s.cell(j,j)=r.pivot.high;ell=r.pivot.low;s.cell(i,j)=T(0);
                    if(r.top_shift){s.cell(j,j)=encode_power_of_two(s.cell(j,j),r.top_shift);ell=encode_power_of_two(ell,r.top_shift);}
                    records.push_back(rec);
                }
                if((i&15)==15||i+1==s.n)g.progress[j-g.first].value.store(i,std::memory_order_release);
            }
            s.diagonal_low[j]=ell;s.weight[j]=pivot_weight;
            if(!finite(s.cell(j,j))){g.error.store(int(j+1));return;}
            g.progress[j-g.first].value.store(s.n,std::memory_order_release);
        }
    }
};
