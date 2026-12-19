// Included inside ChunkReplay<T>. Every data movement requires the affected
// logical tile locks. A valid shadow has progress divisible by G outside apply.
#ifndef CG_BASIS_TEST_HOOK
#define CG_BASIS_TEST_HOOK(event,tile,first,last) ((void)0)
#endif
#ifndef CG_BASIS_ALLOW_BLAS
#define CG_BASIS_ALLOW_BLAS(kind,index) true
#endif
#ifndef CG_BASIS_COEFFICIENT_HOOK
#define CG_BASIS_COEFFICIENT_HOOK(first,low,rows,data,leading) ((void)0)
#endif
 bool split_prefix27()const noexcept{return sizeof(T)==4&&s.n==4097;}
 static constexpr std::size_t coordinate_stride=16*cohort_width64;
 void mark_coordinate_work() noexcept {
  // All stores during this State's lifetime are positive; only construction
  // initializes zero. Existing team completion publishes work before checking.
  if(s.block_gemms.load(std::memory_order_relaxed)==0)
   s.block_gemms.store(1,std::memory_order_relaxed);
 }
 std::unique_ptr<unsigned char[]>coordinate_valid;
 struct BasisView {const T*data=nullptr;std::size_t leading=P,rows=P;};
 T* coordinate_tile(std::size_t tile,std::size_t row=0) noexcept {
  return cohorts[tile/cohort_width64].coordinates.get()+row*coordinate_stride+(tile%cohort_width64)*16;
 }
 BasisView basis_at(std::size_t progress,std::size_t low){
  assert(progress%G==0&&low%B==0);
  BasisView result;result.rows=std::min(B,s.n-low);
  if(progress==0||low<progress*16)return result;
  auto*previous=cache[progress/G-1].get();
  // A globally absent cache means the whole group used retained physical replay.
  if(!previous||low<previous->boundary)return result;
  const auto index=(low-previous->boundary)/B;
  assert(index<previous->blocks.size());
  // Prior application finishes every block even when its BLAS mode fails.
  // One extra retained cache group keeps this immutable snapshot alive.
  assert(previous->ready[index].load(std::memory_order_acquire)==2);
  const auto&block=previous->blocks[index];
  if(block.physical)return result; // This victim block was materialized/reset.
  result.leading=P+block.rows;result.rows=block.rows;
  result.data=block.matrix.data()+P*result.leading+P;
  return result;
 }
 void decode_basis(BasisView f,std::size_t columns,const T*z,std::size_t ldz,
                   T*x,std::size_t ldx,bool blas){
  // The inherited wrapper gates certification on this positive-work counter.
  // It now counts representation operations as well as application GEMMs.
  if(f.data&&columns){mark_coordinate_work();/* prior one changed-work slots */CG_BASIS_TEST_HOOK(9,0,0,columns);}
  if(blas)cg_basis18::decode(cg_blocked::api(),f.rows,columns,f.data,f.leading,z,ldz,x,ldx);
  else cg_basis18::decode_scalar(f.rows,columns,f.data,f.leading,z,ldz,x,ldx);
 }
 void encode_basis(BasisView f,std::size_t columns,const T*x,std::size_t ldx,
                   T*z,std::size_t ldz,bool blas){
  if(f.data&&columns){mark_coordinate_work();/* prior one changed-work slots */CG_BASIS_TEST_HOOK(9,0,1,columns);}
  if(blas)cg_basis18::encode(cg_blocked::api(),f.rows,columns,f.data,f.leading,x,ldx,z,ldz);
  else cg_basis18::encode_scalar(f.rows,columns,f.data,f.leading,x,ldx,z,ldz);
 }
 void materialize_range(std::size_t tile,std::size_t first,std::size_t last,bool blas){
  assert(coordinate_valid&&coordinate_valid[tile]&&first%B==0&&last<=s.n);
  const auto progress=tiles[tile].progress.load(std::memory_order_relaxed);
  const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin);
  for(auto low=first;low<last;low+=B){
   const auto f=basis_at(progress,low);assert(low+f.rows<=last);
   decode_basis(f,len,coordinate_tile(tile,low),coordinate_stride,&s.cell(low,begin),16,blas);
  }
  CG_BASIS_TEST_HOOK(1,tile,first,last);
 }
 void copy_physical_range(std::size_t tile,std::size_t first,std::size_t last){
  const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin);
  for(auto row=first;row<last;++row)
   std::memcpy(coordinate_tile(tile,row),&s.cell(row,begin),len*sizeof(T));
 }
 void import_coordinates(std::size_t tile,bool blas){
  if(coordinate_valid[tile])return;
  Base::copy_locked(tile);
  const auto progress=tiles[tile].progress.load(std::memory_order_relaxed);
  assert(progress%G==0);
  const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin);
  // A retained fallback produced physical values. Encode under the deterministic
  // basis snapshot associated with this progress instead of treating them as z.
  for(std::size_t low=0;low<s.n;low+=B){
   const auto f=basis_at(progress,low);
   encode_basis(f,len,&s.cell(low,begin),16,coordinate_tile(tile,low),coordinate_stride,blas);
  }
  coordinate_valid[tile]=1;
  CG_BASIS_TEST_HOOK(0,tile,0,progress);
 }
 void invalidate_coordinates(std::size_t tile){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   if(coordinate_valid&&coordinate_valid[tile]){
    cg_blocked::ThreadMode mode(cg_blocked::api());
    mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(0,tile);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
    mode.ok=false;
#endif
    materialize_range(tile,0,s.n,mode.ok);
    coordinate_valid[tile]=0;
    CG_BASIS_TEST_HOOK(2,tile,0,s.n);
   }
  }
 }
 bool process_original_coordinates(std::size_t tile){
  if constexpr(sizeof(T)!=4&&sizeof(T)!=8)return Base::process(tile);
  else{
   if(tile>=panels||stop.load(std::memory_order_acquire))return false;
   auto&state=tiles[tile];
   if(state.sealed.load(std::memory_order_acquire)||state.busy.load(std::memory_order_relaxed))return false;
   bool free=false;
   if(!state.busy.compare_exchange_strong(free,true,std::memory_order_acquire,std::memory_order_relaxed))return false;
   struct Release{typename Base::Tile&state;~Release(){state.busy.store(false,std::memory_order_release);}}release{state};
   if(state.sealed.load(std::memory_order_acquire))return false;
   invalidate_coordinates(tile);
   const bool copied=Base::copy_locked(tile);
   const auto first=state.progress.load(std::memory_order_relaxed);
   const auto available=std::min(tile,published.load(std::memory_order_acquire));
   if(first>=available)return copied;
   const auto last=first+std::min(Base::chunk,available-first),begin=tile*16;
   replay_selected_chunk(s,banks,first,last,begin,std::min(s.n,begin+16));
   state.progress.store(last,std::memory_order_release);
   CG_BASIS_TEST_HOOK(3,tile,first,last);
   return true;
  }
 }
 void form_pivot_prefix27(Cache&v,std::size_t index){
  auto&block=v.blocks[index];if(block.physical)return;
  const T*fp=nullptr;std::size_t ldp=P;
  if(index){const auto&previous=v.blocks[index-1];
   assert(v.pivot_ready27[index-1].load(std::memory_order_acquire)==2);
   if(!previous.physical){fp=previous.matrix.data();ldp=P+previous.rows;}
  }
  cg_blocked::ThreadMode mode(cg_blocked::api());mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(1,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
  mode.ok=false;
#endif
  cg_split_prefix27::pivot(cg_blocked::api(),block.matrix.data(),P,block.rows,fp,ldp,mode.ok);
 }
 void form_coordinates(Cache&v,std::size_t index){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   auto&block=v.blocks[index];
   if(block.physical){
    // A physical block resets both bases to I. Publication still follows the
    // serialized prefix; no matrix storage is read or interpreted as a basis.
    CG_BASIS_TEST_HOOK(4,v.first,block.low,block.low+block.rows);return;
   }
   if(split_prefix27()){
    assert(v.pivot_ready27[index].load(std::memory_order_acquire)==2);
    const auto old_v=basis_at(v.first,block.low);
    const T*fp=nullptr;std::size_t ldp=P;
    if(index){const auto&previous=v.blocks[index-1];
     assert(v.pivot_ready27[index-1].load(std::memory_order_acquire)==2);
     if(!previous.physical){fp=previous.matrix.data();ldp=P+previous.rows;}
    }
    cg_blocked::ThreadMode mode(cg_blocked::api());mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(1,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
    mode.ok=false;
#endif
    cg_split_prefix27::rest(cg_blocked::api(),block.matrix.data(),P,block.rows,fp,ldp,old_v.data,old_v.leading,mode.ok);
    if constexpr(sizeof(T)==4)if(!block.sme_packed25.empty()){
     assert(s.n==4097&&P==64&&block.rows==64&&block.sme_packed25.size()==8192);
     const auto*coeff=block.matrix.data();auto*packed=block.sme_packed25.data();
     for(std::size_t row=0;row<64;row+=16)for(std::size_t k=0;k<64;++k)for(std::size_t r=0;r<16;++r){
      packed[row*64+k*16+r]=coeff[(row+r)*128+64+k];
      packed[4096+row*64+k*16+r]=coeff[(64+row+r)*128+k];
     }
#ifdef CG_SME25_FORM
     CG_SME25_FORM(coeff,packed);
#endif
    }
    CG_BASIS_COEFFICIENT_HOOK(v.first,block.low,block.rows,block.matrix.data(),P+block.rows);
    CG_BASIS_TEST_HOOK(4,v.first,block.low,block.low+block.rows);return;
   }
   auto&out=*v.workspace;
   const auto old_v=basis_at(v.first,block.low);
   const T*old_p=nullptr;std::size_t old_ldp=P;
   if(index){
    const auto&previous=v.blocks[index-1];
    assert(v.ready[index-1].load(std::memory_order_acquire)==2);
    if(!previous.physical){old_p=previous.matrix.data();old_ldp=P+previous.rows;}
   }
   out.p=P;out.b=block.rows;out.d=P+block.rows;
   assert(out.data.size()>=out.d*out.d);
   cg_blocked::ThreadMode mode(cg_blocked::api());
   mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(1,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
   mode.ok=false;
#endif
   if(mode.ok)cg_basis18::form(cg_blocked::api(),out,block.matrix.data(),out.d,true,
     old_p,old_ldp,old_v.data,old_v.leading);
   else cg_basis18::form_scalar(out,block.matrix.data(),out.d,true,
     old_p,old_ldp,old_v.data,old_v.leading);
   // Transfer the new immutable coefficients into this block. The unique
   // formation owner reuses the old T allocation for the next block's workspace.
   block.matrix.swap(out.data);
   if constexpr(sizeof(T)==4)if(!block.sme_packed25.empty()){
    assert(s.n==4097&&P==64&&block.rows==64&&block.sme_packed25.size()==8192);
    const auto*coeff=block.matrix.data();auto*packed=block.sme_packed25.data();
    for(std::size_t row=0;row<64;row+=16)for(std::size_t k=0;k<64;++k)for(std::size_t r=0;r<16;++r){
     packed[row*64+k*16+r]=coeff[(row+r)*128+64+k];
     packed[4096+row*64+k*16+r]=coeff[(64+row+r)*128+k];
    }
#ifdef CG_SME25_FORM
    CG_SME25_FORM(coeff,packed);
#endif
   }
   CG_BASIS_COEFFICIENT_HOOK(v.first,block.low,block.rows,block.matrix.data(),out.d);
   CG_BASIS_TEST_HOOK(4,v.first,block.low,block.low+block.rows);
  }
 }
 void ensure_coordinates(Cache&v,std::size_t index){
  if(split_prefix27()){
   while(v.ready[index].load(std::memory_order_acquire)!=2){
    bool helped=false;
    const auto next=v.formed.load(std::memory_order_acquire);
    if(next<v.blocks.size()){
     int expected=0;
     if(v.matrix_ready[next].load(std::memory_order_acquire)==2){
      if(v.pivot_ready27[next].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
       form_pivot_prefix27(v,next);v.pivot_ready27[next].store(2,std::memory_order_release);
       v.formed.store(next+1,std::memory_order_release);helped=true;
      }
     }else if(v.matrix_ready[next].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_block(v,next);helped=true;
     }
    }
    if(v.pivot_ready27[index].load(std::memory_order_acquire)==2){int expected=0;
     if(v.ready[index].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_coordinates(v,index);v.ready[index].store(2,std::memory_order_release);return;
     }
    }
    // Completed prefix quadrants are immutable; other workers may finish their
    // disjoint E/H/victim quadrants while the pivot prefix advances further.
    const auto prefix=v.formed.load(std::memory_order_acquire);
    for(std::size_t j=0;j<prefix&&!helped;++j){int expected=0;
     if(v.ready[j].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_coordinates(v,j);v.ready[j].store(2,std::memory_order_release);helped=true;
     }
    }
    for(auto j=prefix;j<v.blocks.size()&&!helped;++j){int expected=0;
     if(v.matrix_ready[j].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_block(v,j);helped=true;
     }
    }
    if(!helped)asm volatile("yield");
   }
   return;
  }
  // Gate-to-T formation remains independently claimable and parallel. Only the
  // basis conversion/workspace follows the monotonic pivot-basis prefix.
  while(v.ready[index].load(std::memory_order_acquire)!=2){
   const auto next=v.formed.load(std::memory_order_acquire);
   if(next<=index){
    if(v.matrix_ready[next].load(std::memory_order_acquire)==2){
     int expected=0;
     if(v.ready[next].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_coordinates(v,next);
      v.ready[next].store(2,std::memory_order_release);
      v.formed.store(next+1,std::memory_order_release);continue;
     }
    }
    bool helped=false;
    for(auto candidate=next;candidate<v.blocks.size();++candidate){
     int expected=0;
     if(v.matrix_ready[candidate].compare_exchange_strong(expected,1,std::memory_order_acquire,std::memory_order_relaxed)){
      form_block(v,candidate);helped=true;break;
     }
    }
    if(helped)continue;
   }
   asm volatile("yield");
  }
 }
 void ensure_all_split27(Cache&v){
  if(split_prefix27())for(std::size_t i=0;i<v.blocks.size();++i)ensure_coordinates(v,i);
  else if(!v.blocks.empty())ensure_coordinates(v,v.blocks.size()-1);
 }
 void apply_physical_block(Cache&v,const BlockTransform<T>&block,Cohort&cohort,
                           std::size_t base,std::size_t count,BasisView old_p,BasisView old_v){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   const auto pivot=v.first*16,first_col=base*16;
   const auto coordinate_offset=(base%cohort_width64)*16;
   const auto words=std::min(s.n-first_col,count*16),high=block.low+block.rows;
   auto*physical=cohort.swapped.data();auto*out=cohort.output.data();
   auto*victim=cohort.coordinates.get()+block.low*coordinate_stride+coordinate_offset;
   assert(block.physical&&base%G==0&&cohort_width64==8);
   assert(cohort.swapped.size()>=(P+block.rows)*words);
   decode_basis(old_p,words,cohort.input.data(),words,physical,words,true);
   decode_basis(old_v,words,victim,coordinate_stride,physical+P*words,words,true);
   // Materialize before modifying any coordinate. Every tile remains owned.
   for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16;
    const auto len=std::min(std::size_t(16),s.n-begin),column=begin-first_col;
    for(std::size_t row=0;row<P;++row)
     std::memcpy(&s.cell(pivot+row,begin),physical+row*words+column,len*sizeof(T));
    for(std::size_t row=0;row<block.rows;++row)
     std::memcpy(&s.cell(block.low+row,begin),physical+(P+row)*words+column,len*sizeof(T));
    std::size_t group_index=0;
    for(auto k=v.first;k<v.first+G;++k)for(const auto&original:banks[k]->groups){
     (void)original;const auto&g=block.physical_groups[group_index++];
     blocked_protected_prefix(s,*banks[k],g,begin,begin+len,high);
    }
    assert(group_index==block.physical_groups.size());
    for(std::size_t row=0;row<P;++row)
     std::memcpy(out+row*words+column,&s.cell(pivot+row,begin),len*sizeof(T));
    for(std::size_t row=0;row<block.rows;++row)
     std::memcpy(victim+row*coordinate_stride+column,&s.cell(block.low+row,begin),len*sizeof(T));
   }
   // Both outputs now use identity bases. Conservatively certify this new route
   // even if both incoming bases were identity and no ordinary product ran.
   mark_coordinate_work();/* prior one changed-work slots */
#ifdef CG_BASIS_PHYSICAL_BLOCK_HOOK
   CG_BASIS_PHYSICAL_BLOCK_HOOK(base,v.first,block.low,block.rows,words);
#endif
   cohort.input.swap(cohort.output);
  }
 }

#ifndef CG_SME25_SCOPE
#define CG_SME25_SCOPE(n,p,b,w,old,ld,packed,in,out,victim,stride,applied) ((void)0)
#endif
#ifndef CG_SME25_HOOK
#define CG_SME25_HOOK(w,applied) ((void)0)
#endif
#ifndef CG_SME25_FALLBACK
#define CG_SME25_FALLBACK(b,w) ((void)0)
#endif
 bool apply_sme_products25(const BlockTransform<T>&block,Cohort&cohort,T*victim,std::size_t words){
  if constexpr(sizeof(T)==4){
   if(s.n!=4097)return false;
   if(!cg_blocked::api().sme_products25||block.rows!=64||words%32||block.sme_packed25.empty()){
    CG_SME25_FALLBACK(block.rows,words);return false;
   }
   assert(P==64&&words>0&&words<=coordinate_stride&&block.sme_packed25.size()==8192);
   const auto*in=cohort.input.data();auto*out=cohort.output.data();
   bool applied=false;
   CG_SME25_SCOPE(s.n,P,block.rows,words,block.matrix.data(),P+block.rows,block.sme_packed25.data(),in,out,victim,coordinate_stride,applied);
   applied=cg_sme_products25::run(block.sme_packed25.data(),in,out,victim,coordinate_stride,words);
   CG_SME25_HOOK(words,applied);
   return applied;
  }else return false;
 }


#ifndef CG_SME_FIXED12825_HOOK
#define CG_SME_FIXED12825_HOOK(number,applied) ((void)0)
#endif
#ifndef CG_SME_BATCH25_SCOPE
#define CG_SME_BATCH25_SCOPE(descriptors,number,words,input,output,stride,applied) ((void)0)
#endif
#ifndef CG_SME_BATCH25_HOOK
#define CG_SME_BATCH25_HOOK(number,words,applied) ((void)0)
#endif
 std::size_t apply_sme_batch25(Cache&v,Cohort&cohort,std::size_t base,std::size_t count,std::size_t index){
  if constexpr(sizeof(T)==4){
   if(s.n!=4097||!cg_blocked::api().sme_products25)return 0;
   const auto first_col=base*16,offset=(base%cohort_width64)*16;
   const auto words=std::min(s.n-first_col,count*16);
   if(!words||words%32||words>128)return 0;
   cg_sme_batch25::Block descriptors[4];std::size_t number=0;
   for(auto next=index;next<v.blocks.size()&&number<4;++next){
    const auto&block=v.blocks[next];const auto high=block.low+block.rows;
    if(block.physical||block.rows!=64||block.sme_packed25.size()!=8192)break;
    if(block.low<first_col+words&&high>first_col)break;
    ensure_coordinates(v,next);
    descriptors[number++]={block.sme_packed25.data(),cohort.coordinates.get()+block.low*coordinate_stride+offset};
   }
   if(number<2)return 0;
   bool applied=false;
   CG_SME_BATCH25_SCOPE(descriptors,number,words,cohort.input.data(),cohort.output.data(),coordinate_stride,applied);
   if(words==128){
    applied=cg_sme_fixed12825::run(descriptors,number,cohort.input.data(),cohort.output.data(),coordinate_stride,words);
    CG_SME_FIXED12825_HOOK(number,applied);
   }else applied=cg_sme_batch25::run(descriptors,number,cohort.input.data(),cohort.output.data(),coordinate_stride,words);
   CG_SME_BATCH25_HOOK(number,words,applied);
   if(!applied)return 0;
   mark_coordinate_work();
   if(number%2)cohort.input.swap(cohort.output);
   for(std::size_t k=0;k<number;++k){const auto&block=v.blocks[index+k];
    CG_BASIS_TEST_HOOK(5,base,block.low,block.low+block.rows);
   }
   return number;
  }else return 0;
 }

 void apply_coordinates(Cache&v,Cohort&cohort,std::size_t base,std::size_t count){
  if constexpr(sizeof(T)==4||sizeof(T)==8){
   assert(count>0&&base%G==0&&cohort_width64==8);
   assert(base/cohort_width64==(base+count-1)/cohort_width64);
   const auto pivot=v.first*16,first_col=base*16;
   const auto coordinate_offset=(base%cohort_width64)*16;
   const auto words=std::min(s.n-first_col,count*16);
   assert(coordinate_offset+words<=coordinate_stride);
#ifdef CG_BASIS_P64_APPLY_HOOK
   CG_BASIS_P64_APPLY_HOOK(base,count,coordinate_offset,words);
#endif
   cg_blocked::ThreadMode mode(cg_blocked::api());
   mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(2,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
   mode.ok=false;
#endif
   if(!mode.ok){
    // Form all snapshots before progress can publish, even though this cohort
    // uses retained physical replay. The next generation/cache may need them.
    ensure_all_split27(v);
    for(std::size_t q=0;q<count;++q){const auto tile=base+q,begin=tile*16;
     invalidate_coordinates(tile);
     replay_selected_chunk(s,banks,v.first,v.first+G,begin,std::min(s.n,begin+16));
    }
    CG_BASIS_TEST_HOOK(8,base,v.first,v.first+G);return;
   }
   for(std::size_t q=0;q<count;++q){
    import_coordinates(base+q,true);
    materialize_range(base+q,pivot,v.boundary,true);
   }
   std::size_t prefix_index=0;
   for(auto k=v.first;k<v.first+G;++k)for(const auto&original:banks[k]->groups){
    const auto&g=v.prefix_groups.empty()?original:v.prefix_groups[prefix_index];++prefix_index;
    for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16,end=std::min(s.n,begin+16);
     if constexpr(sizeof(T)==8){
      if(g.count==3&&end-begin==16){cross_bank_group3_prefix(s,*banks[k],g,begin,end,v.boundary);continue;}
     }
     cross_bank_original_prefix(s,*banks[k],g,begin,end,v.boundary);
    }
   }
   // Every affected whole row block is now in the identity basis.
   for(std::size_t q=0;q<count;++q)copy_physical_range(base+q,pivot,v.boundary);
   for(std::size_t row=0;row<P;++row)
    std::memcpy(cohort.input.data()+row*words,cohort.coordinates.get()+(pivot+row)*coordinate_stride+coordinate_offset,words*sizeof(T));
   for(std::size_t index=0;index<v.blocks.size();++index){
    if(const auto batched=apply_sme_batch25(v,cohort,base,count,index)){index+=batched-1;continue;}
    ensure_coordinates(v,index);const auto&block=v.blocks[index];
    const auto high=block.low+block.rows,d=P+block.rows;
    const auto old_v=basis_at(v.first,block.low);
    BasisView old_p;old_p.rows=P;
    if(index&&!v.blocks[index-1].physical){
     old_p.data=v.blocks[index-1].matrix.data();old_p.leading=P+v.blocks[index-1].rows;
    }
    if(block.physical){apply_physical_block(v,block,cohort,base,count,old_p,old_v);continue;}
    BasisView new_p{block.matrix.data(),d,P};
    BasisView new_v{block.matrix.data()+P*d+P,d,block.rows};
    const auto first_protected=std::max(base,block.low/16);
    const auto last_protected=std::min(base+count,(high+15)/16);
    const bool protected_subset=first_protected<last_protected;
    auto*physical=cohort.swapped.data();
    std::size_t protected_first_col=0,protected_offset=0,protected_words=0;
    if(protected_subset){
     protected_first_col=first_protected*16;
     protected_offset=protected_first_col-first_col;
     protected_words=std::min(s.n-protected_first_col,(last_protected-first_protected)*16);
     // A C8 cohort contains two B64 blocks or its final four-tile suffix.
     assert(protected_first_col==block.low&&protected_words==block.rows);
     assert(protected_offset+protected_words<=words&&protected_words<=B);
     assert(cohort.swapped.size()>=d*protected_words);
     decode_basis(old_p,protected_words,cohort.input.data()+protected_offset,
       words,physical,protected_words,true);
     decode_basis(old_v,protected_words,coordinate_tile(first_protected,block.low),
       coordinate_stride,physical+P*protected_words,protected_words,true);
     for(auto tile=first_protected;tile<last_protected;++tile){
      const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin),column=begin-protected_first_col;
      for(std::size_t row=0;row<P;++row)
       std::memcpy(&s.cell(pivot+row,begin),physical+row*protected_words+column,len*sizeof(T));
      for(std::size_t row=0;row<block.rows;++row)
       std::memcpy(&s.cell(block.low+row,begin),physical+(P+row)*protected_words+column,len*sizeof(T));
      for(auto k=v.first;k<v.first+G;++k)for(const auto&g:banks[k]->groups){
       typename PanelRecords<T>::Group suffix{g.first,g.count,block.low,g.packed,{}};
       blocked_protected_prefix(s,*banks[k],suffix,begin,begin+len,high);
      }
     }
    }
    auto&api=cg_blocked::api();const auto*in=cohort.input.data();auto*out=cohort.output.data();
    auto*victim=cohort.coordinates.get()+block.low*coordinate_stride+coordinate_offset;
    if(!apply_sme_products25(block,cohort,victim,words)){
    std::memcpy(out,in,P*words*sizeof(T));
    api.product(CblasRowMajor,CblasNoTrans,CblasNoTrans,P,int(words),int(block.rows),1.0,
      block.matrix.data()+P,int(d),victim,int(coordinate_stride),1.0,out,int(words));
    api.product(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(block.rows),int(words),P,1.0,
      block.matrix.data()+P*d,int(d),in,int(words),1.0,victim,int(coordinate_stride));
    }
    mark_coordinate_work();/* prior two changed-work slots */
    if(protected_subset){
     for(auto tile=first_protected;tile<last_protected;++tile){
      const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin),column=begin-protected_first_col;
      for(std::size_t row=0;row<P;++row)
       std::memcpy(physical+row*protected_words+column,&s.cell(pivot+row,begin),len*sizeof(T));
      for(std::size_t row=0;row<block.rows;++row)
       std::memcpy(physical+(P+row)*protected_words+column,&s.cell(block.low+row,begin),len*sizeof(T));
     }
     encode_basis(new_p,protected_words,physical,protected_words,out+protected_offset,words,true);
     encode_basis(new_v,protected_words,physical+P*protected_words,protected_words,
       coordinate_tile(first_protected,block.low),coordinate_stride,true);
#ifdef CG_BASIS_P64_PROTECTION_HOOK
     CG_BASIS_P64_PROTECTION_HOOK(base,block.low,words,protected_offset,protected_words);
#endif
    }
    cohort.input.swap(cohort.output);
    CG_BASIS_TEST_HOOK(5,base,block.low,high);
   }
   // Retired pivot rows become physical once, so their bases need not survive
   // cache reclamation. Remaining victim rows keep this cache's new bases.
   BasisView final_p;final_p.rows=P;
   if(!v.blocks.empty()&&!v.blocks.back().physical){
    final_p.data=v.blocks.back().matrix.data();final_p.leading=P+v.blocks.back().rows;
   }
   decode_basis(final_p,words,cohort.input.data(),words,
     cohort.coordinates.get()+pivot*coordinate_stride+coordinate_offset,coordinate_stride,true);
   CG_BASIS_TEST_HOOK(6,base,v.first,v.first+G);
  }
 }
