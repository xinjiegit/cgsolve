// Included inside ChunkReplay<T>. Every data movement requires the affected
// logical tile locks. A valid shadow has progress divisible by eight outside apply.
#ifndef CG_BASIS_TEST_HOOK
#define CG_BASIS_TEST_HOOK(event,tile,first,last) ((void)0)
#endif
#ifndef CG_BASIS_ALLOW_BLAS
#define CG_BASIS_ALLOW_BLAS(kind,index) true
#endif
#ifndef CG_BASIS_COEFFICIENT_HOOK
#define CG_BASIS_COEFFICIENT_HOOK(first,low,rows,data,leading) ((void)0)
#endif
 static constexpr std::size_t coordinate_stride=16*cohort_width64;
 void mark_coordinate_work() noexcept {
  // All stores during this State's lifetime are positive; only construction
  // initializes zero. Existing team completion publishes work before checking.
  if(s.block_gemms.load(std::memory_order_relaxed)==0)
   s.block_gemms.store(1,std::memory_order_relaxed);
 }
 std::unique_ptr<unsigned char[]>coordinate_valid;
 struct BasisView {const double*data=nullptr;std::size_t leading=128,rows=128;};
 T* coordinate_tile(std::size_t tile,std::size_t row=0) noexcept {
  return cohorts[tile/cohort_width64].coordinates.get()+row*coordinate_stride+(tile%cohort_width64)*16;
 }
 BasisView basis_at(std::size_t progress,std::size_t low){
  assert(progress%8==0&&low%128==0);
  BasisView result;result.rows=std::min(std::size_t(128),s.n-low);
  if(progress==0||low<progress*16)return result;
  auto*previous=cache[progress/8-1].get();
  // A globally absent cache means the whole group used retained physical replay.
  if(!previous||low<previous->boundary)return result;
  const auto index=(low-previous->boundary)/128;
  assert(index<previous->blocks.size());
  // Prior application finishes every block even when its BLAS mode fails.
  // One extra retained cache group keeps this immutable snapshot alive.
  assert(previous->ready[index].load(std::memory_order_acquire)==2);
  const auto&block=previous->blocks[index];
  if(block.physical)return result; // This victim block was materialized/reset.
  result.leading=128+block.rows;result.rows=block.rows;
  result.data=block.matrix.data()+128*result.leading+128;
  return result;
 }
 void decode_basis(BasisView f,std::size_t columns,const double*z,std::size_t ldz,
                   double*x,std::size_t ldx,bool blas){
  // The inherited wrapper gates certification on this positive-work counter.
  // It now counts representation operations as well as application GEMMs.
  if(f.data&&columns){mark_coordinate_work();/* prior one changed-work slots */CG_BASIS_TEST_HOOK(9,0,0,columns);}
  if(blas)cg_basis16::decode(cg_blocked::api(),f.rows,columns,f.data,f.leading,z,ldz,x,ldx);
  else cg_basis16::decode_scalar(f.rows,columns,f.data,f.leading,z,ldz,x,ldx);
 }
 void encode_basis(BasisView f,std::size_t columns,const double*x,std::size_t ldx,
                   double*z,std::size_t ldz,bool blas){
  if(f.data&&columns){mark_coordinate_work();/* prior one changed-work slots */CG_BASIS_TEST_HOOK(9,0,1,columns);}
  if(blas)cg_basis16::encode(cg_blocked::api(),f.rows,columns,f.data,f.leading,x,ldx,z,ldz);
  else cg_basis16::encode_scalar(f.rows,columns,f.data,f.leading,x,ldx,z,ldz);
 }
 void copy_physical_preserve_diagonal(std::size_t row,std::size_t begin,const double*src,std::size_t len){
  const bool diagonal=row>=begin&&row<begin+len;
  const double old=diagonal?s.cell(row,row):0.0;
  std::memcpy(&s.cell(row,begin),src,len*sizeof(T));
  if(diagonal)s.cell(row,row)=old;
 }
 void materialize_range(std::size_t tile,std::size_t first,std::size_t last,bool blas){
  assert(coordinate_valid&&coordinate_valid[tile]&&first%128==0&&last<=s.n);
  const auto progress=tiles[tile].progress.load(std::memory_order_relaxed);
  const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin);
  for(auto low=first;low<last;low+=128){
   const auto f=basis_at(progress,low);assert(low+f.rows<=last);
   double saved[16];
   for(size_t j=begin;j<begin+len;++j)if(j>=low&&j<low+f.rows)saved[j-begin]=s.cell(j,j);
   decode_basis(f,len,coordinate_tile(tile,low),coordinate_stride,&s.cell(low,begin),16,blas);
   for(size_t j=begin;j<begin+len;++j)if(j>=low&&j<low+f.rows)s.cell(j,j)=saved[j-begin];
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
  assert(progress%8==0);
  const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin);
  // A retained fallback produced physical values. Encode under the deterministic
  // basis snapshot associated with this progress instead of treating them as z.
  for(std::size_t low=0;low<s.n;low+=128){
   const auto f=basis_at(progress,low);
   encode_basis(f,len,&s.cell(low,begin),16,coordinate_tile(tile,low),coordinate_stride,blas);
  }
  coordinate_valid[tile]=1;
  CG_BASIS_TEST_HOOK(0,tile,0,progress);
 }
 void invalidate_coordinates(std::size_t tile){
  if constexpr(sizeof(T)==8){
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
  if constexpr(sizeof(T)!=8)return Base::process(tile);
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
 void form_coordinates(Cache&v,std::size_t index){
  if constexpr(sizeof(T)==8){
   auto&block=v.blocks[index];
   if(block.physical){
    // A physical block resets both bases to I. Publication still follows the
    // serialized prefix; no matrix storage is read or interpreted as a basis.
    CG_BASIS_TEST_HOOK(4,v.first,block.low,block.low+block.rows);return;
   }
   auto&out=*v.workspace;
   const auto old_v=basis_at(v.first,block.low);
   const double*old_p=nullptr;std::size_t old_ldp=128;
   if(index){
    const auto&previous=v.blocks[index-1];
    assert(v.ready[index-1].load(std::memory_order_acquire)==2);
    if(!previous.physical){old_p=previous.matrix.data();old_ldp=128+previous.rows;}
   }
   out.p=128;out.b=block.rows;out.d=128+block.rows;
   assert(out.data.size()>=out.d*out.d);
   cg_blocked::ThreadMode mode(cg_blocked::api());
   mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(1,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
   mode.ok=false;
#endif
   if(mode.ok)cg_basis16::form(cg_blocked::api(),out,block.matrix.data(),out.d,true,
     old_p,old_ldp,old_v.data,old_v.leading);
   else cg_basis16::form_scalar(out,block.matrix.data(),out.d,true,
     old_p,old_ldp,old_v.data,old_v.leading);
   // Transfer the new immutable coefficients into this block. The unique
   // formation owner reuses the old T allocation for the next block's workspace.
   block.matrix.swap(out.data);
   CG_BASIS_COEFFICIENT_HOOK(v.first,block.low,block.rows,block.matrix.data(),out.d);
   CG_BASIS_TEST_HOOK(4,v.first,block.low,block.low+block.rows);
  }
 }
 void ensure_coordinates(Cache&v,std::size_t index){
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
 void apply_physical_block(Cache&v,const BlockTransform<T>&block,Cohort&cohort,
                           std::size_t base,std::size_t count,BasisView old_p,BasisView old_v){
  if constexpr(sizeof(T)==8){
   const auto pivot=v.first*16,first_col=base*16;
   const auto words=std::min(s.n-first_col,count*16),high=block.low+block.rows;
   auto*physical=cohort.swapped.data();auto*out=cohort.output.data();
   auto*victim=cohort.coordinates.get()+block.low*coordinate_stride;
   assert(block.physical&&base%8==0&&cohort_width64==8);
   assert(cohort.swapped.size()>=(128+block.rows)*words);
   decode_basis(old_p,words,cohort.input.data(),words,physical,words,true);
   decode_basis(old_v,words,victim,coordinate_stride,physical+128*words,words,true);
   // Materialize before modifying any coordinate. Every tile remains owned.
   for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16;
    const auto len=std::min(std::size_t(16),s.n-begin),column=begin-first_col;
    for(std::size_t row=0;row<128;++row)
     copy_physical_preserve_diagonal(pivot+row,begin,physical+row*words+column,len);
    for(std::size_t row=0;row<block.rows;++row)
     copy_physical_preserve_diagonal(block.low+row,begin,physical+(128+row)*words+column,len);
    std::size_t group_index=0;
    for(auto k=v.first;k<v.first+8;++k)for(const auto&original:banks[k]->groups){
     (void)original;const auto&g=block.physical_groups[group_index++];
     blocked_protected_prefix(s,*banks[k],g,begin,begin+len,high);
    }
    assert(group_index==block.physical_groups.size());
    for(std::size_t row=0;row<128;++row)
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
 void apply_coordinates(Cache&v,Cohort&cohort,std::size_t base,std::size_t count){
  if constexpr(sizeof(T)==8){
   assert(count>0&&base%cohort_width64==0&&cohort_width64==8);
   const auto pivot=v.first*16,first_col=base*16;
   const auto words=std::min(s.n-first_col,count*16);
   cg_blocked::ThreadMode mode(cg_blocked::api());
   mode.ok=mode.ok&&CG_BASIS_ALLOW_BLAS(2,v.first);
#ifdef CG_BASIS_FORCE_MODE_FAILURE
   mode.ok=false;
#endif
   if(!mode.ok){
    // Form all snapshots before progress can publish, even though this cohort
    // uses retained physical replay. The next generation/cache may need them.
    if(!v.blocks.empty())ensure_coordinates(v,v.blocks.size()-1);
    for(std::size_t q=0;q<count;++q){const auto tile=base+q,begin=tile*16;
     invalidate_coordinates(tile);
     replay_selected_chunk(s,banks,v.first,v.first+8,begin,std::min(s.n,begin+16));
    }
    CG_BASIS_TEST_HOOK(8,base,v.first,v.first+8);return;
   }
   for(std::size_t q=0;q<count;++q){
    import_coordinates(base+q,true);
    materialize_range(base+q,pivot,v.boundary,true);
   }
   std::size_t prefix_index=0;
   for(auto k=v.first;k<v.first+8;++k)for(const auto&original:banks[k]->groups){
    const auto&g=v.prefix_groups.empty()?original:v.prefix_groups[prefix_index];++prefix_index;
    for(std::size_t q=0;q<count;++q){const auto begin=(base+q)*16,end=std::min(s.n,begin+16);
     if(g.count==3&&end-begin==16)cross_bank_group3_prefix(s,*banks[k],g,begin,end,v.boundary);
     else cross_bank_original_prefix(s,*banks[k],g,begin,end,v.boundary);
    }
   }
   // Every affected whole row block is now in the identity basis.
   for(std::size_t q=0;q<count;++q)copy_physical_range(base+q,pivot,v.boundary);
   for(std::size_t row=0;row<128;++row)
    std::memcpy(cohort.input.data()+row*words,cohort.coordinates.get()+(pivot+row)*coordinate_stride,words*sizeof(T));
   for(std::size_t index=0;index<v.blocks.size();++index){
    ensure_coordinates(v,index);const auto&block=v.blocks[index];
    const auto high=block.low+block.rows,d=128+block.rows;
    const auto old_v=basis_at(v.first,block.low);
    BasisView old_p;old_p.rows=128;
    if(index&&!v.blocks[index-1].physical){
     old_p.data=v.blocks[index-1].matrix.data();old_p.leading=128+v.blocks[index-1].rows;
    }
    if(block.physical){apply_physical_block(v,block,cohort,base,count,old_p,old_v);continue;}
    BasisView new_p{block.matrix.data(),d,128};
    BasisView new_v{block.matrix.data()+128*d+128,d,block.rows};
    const auto first_protected=std::max(base,block.low/16);
    const auto last_protected=std::min(base+count,(high+15)/16);
    const bool protected_cohort=first_protected<last_protected;
    auto*physical=cohort.swapped.data();
    if(protected_cohort){
     // P128/B128 row blocks and C8 columns align: the intersection is the
     // entire active cohort, including a final partial row/column block.
     assert(first_protected==base&&last_protected==base+count);
     assert(block.low==first_col&&block.rows==words&&cohort.swapped.size()>=d*words);
     decode_basis(old_p,words,cohort.input.data(),words,physical,words,true);
     decode_basis(old_v,words,cohort.coordinates.get()+block.low*coordinate_stride,
       coordinate_stride,physical+128*words,words,true);
     for(auto tile=first_protected;tile<last_protected;++tile){
      const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin),column=begin-first_col;
      for(std::size_t row=0;row<128;++row)
       copy_physical_preserve_diagonal(pivot+row,begin,physical+row*words+column,len);
      for(std::size_t row=0;row<block.rows;++row)
       copy_physical_preserve_diagonal(block.low+row,begin,physical+(128+row)*words+column,len);
      for(auto k=v.first;k<v.first+8;++k)for(const auto&g:banks[k]->groups){
       typename PanelRecords<T>::Group suffix{g.first,g.count,block.low,g.packed,{}};
       blocked_protected_prefix(s,*banks[k],suffix,begin,begin+len,high);
      }
     }
    }
    auto&api=cg_blocked::api();const auto*in=cohort.input.data();auto*out=cohort.output.data();
    auto*victim=cohort.coordinates.get()+block.low*coordinate_stride;
    if(!protected_cohort){
     std::memcpy(out,in,128*words*sizeof(T));
     api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,128,int(words),int(block.rows),1.0,
       block.matrix.data()+128,int(d),victim,int(coordinate_stride),1.0,out,int(words));
     api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(block.rows),int(words),128,1.0,
       block.matrix.data()+128*d,int(d),in,int(words),1.0,victim,int(coordinate_stride));
     mark_coordinate_work();/* prior two changed-work slots */
    }else{
     // Both ordinary results would be overwritten in their entirety by the
     // following protected encode calls. Those calls mark changed work.
#ifdef CG_BASIS_SKIPPED_PRODUCTS_HOOK
     CG_BASIS_SKIPPED_PRODUCTS_HOOK(base,block.low,words);
#endif
    }
    if(protected_cohort){
     for(auto tile=first_protected;tile<last_protected;++tile){
      const auto begin=tile*16,len=std::min(std::size_t(16),s.n-begin),column=begin-first_col;
      for(std::size_t row=0;row<128;++row)
       std::memcpy(physical+row*words+column,&s.cell(pivot+row,begin),len*sizeof(T));
      for(std::size_t row=0;row<block.rows;++row)
       std::memcpy(physical+(128+row)*words+column,&s.cell(block.low+row,begin),len*sizeof(T));
     }
     encode_basis(new_p,words,physical,words,out,words,true);
     encode_basis(new_v,words,physical+128*words,words,victim,coordinate_stride,true);
#ifdef CG_BASIS_BATCH_PROTECTION_HOOK
     CG_BASIS_BATCH_PROTECTION_HOOK(base,block.low,words);
#endif
    }
    cohort.input.swap(cohort.output);
    if(!protected_cohort)CG_BASIS_TEST_HOOK(5,base,block.low,high);
   }
   // Retired pivot rows become physical once, so their bases need not survive
   // cache reclamation. Remaining victim rows keep this cache's new bases.
   BasisView final_p;final_p.rows=128;
   if(!v.blocks.empty()&&!v.blocks.back().physical){
    final_p.data=v.blocks.back().matrix.data();final_p.leading=128+v.blocks.back().rows;
   }
   decode_basis(final_p,words,cohort.input.data(),words,
     cohort.coordinates.get()+pivot*coordinate_stride,coordinate_stride,true);
   CG_BASIS_TEST_HOOK(6,base,v.first,v.first+8);
  }
 }
