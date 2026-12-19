import VectorBounds
import LocalDefects
import GateFacts

/-! The deferred RHS is not assumed SmallLow. Exact residual cancellation and
separate high/low bounds are proved for the executed unnormalized graph. -/
namespace StableQRReconstruction
noncomputable section

/-- Product and FastSum residuals cancel the complete high-word defect. -/
theorem deferred_residual_cancellation {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v) :
    (product p α w.high).low + (fastSum p v.high (product p α w.high).high).low =
      -((deferredCorrect p α w v).high - (v.high + α * w.high)) := by
  have hP := product_exact hp hα hw.1
  have hS := fastSum_exact (by omega : 1 ≤ p) hv.1 (product_words (by omega) α w.high).1
  change (product p α w.high).high + (product p α w.high).low = α * w.high at hP
  change (fastSum p v.high (product p α w.high).high).high +
    (fastSum p v.high (product p α w.high).high).low =
      v.high + (product p α w.high).high at hS
  change _ = -((fastSum p v.high (product p α w.high).high).high - _)
  linarith only [hP, hS]

theorem deferred_low_graph {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v) :
    (deferredCorrect p α w v).low =
      binaryRN p (binaryRN p (-((deferredCorrect p α w v).high - (v.high + α * w.high))) +
        binaryRN p (α * w.low + v.low)) := by
  have he := deferred_residual_cancellation hp hα hw hv
  change binaryRN p (binaryRN p _ + binaryRN p _) = _
  rw [he]

theorem deferred_high_error (p : ℕ) (α : ℝ) (w v : WordPair) :
    |(deferredCorrect p α w v).high - (v.high + α * w.high)| ≤
      binaryUnitRoundoff p * |v.high + α * w.high| +
      binaryUnitRoundoff p * (1 + binaryUnitRoundoff p) * |α * w.high| := by
  let u := binaryUnitRoundoff p
  let P := binaryRN p (α * w.high)
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hP : |P - α * w.high| ≤ u * |α * w.high| := binaryRN_error p _
  have hm : |v.high + P| ≤ |v.high + α * w.high| + |P - α * w.high| := by
    have h := abs_add_le (v.high + α * w.high) (P - α * w.high)
    rw [show v.high + α * w.high + (P - α * w.high) = v.high + P by ring] at h
    exact h
  have hS := (binaryRN_error p (v.high + P)).trans (mul_le_mul_of_nonneg_left hm hu)
  have ht := abs_sub_le (binaryRN p (v.high + P)) (v.high + P) (v.high + α * w.high)
  rw [show v.high + P - (v.high + α * w.high) = P - α * w.high by ring] at ht
  have hs := mul_le_mul_of_nonneg_left hP hu
  change |binaryRN p (v.high + P) - (v.high + α * w.high)| ≤ _
  change _ ≤ u * (|v.high + α * w.high| + |P - α * w.high|) at hS
  change _ ≤ u * |v.high + α * w.high| + u * (1 + u) * |α * w.high|
  nlinarith only [ht, hS, hP, hs]

theorem deferred_value_error {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v) :
    |(deferredCorrect p α w v).value - (v.value + α * w.value)| ≤
      binaryUnitRoundoff p * (2 + binaryUnitRoundoff p) *
        (|(deferredCorrect p α w v).high - (v.high + α * w.high)| + |α * w.low + v.low|) := by
  have he := rounded_two_level_error p
    (-((deferredCorrect p α w v).high - (v.high + α * w.high))) (α * w.low + v.low)
  rw [abs_neg, ← deferred_low_graph hp hα hw hv] at he
  convert he using 1
  congr 1
  simp only [WordPair.value]
  ring

/-- A batch of actual DeferredCorrect calls, with exact observation scales.
There are no low-size assumptions and the scales need not be dyadic. The
executed rounding still occurs strictly before the observation scaling. -/
theorem deferred_batch_bounds {n p : ℕ} (hp : 2 ≤ p) (c α : Vec n)
    (w v : Fin n → WordPair) (hα : ∀ i, BinaryGridWord p (α i))
    (hw : ∀ i, PairWords p (w i)) (hv : ∀ i, PairWords p (v i)) :
    let out := fun i => deferredCorrect p (α i) (w i) (v i)
    let X : Vec n := fun i => c i * ((v i).high + α i * (w i).high)
    let P : Vec n := fun i => c i * (α i * (w i).high)
    let L : Vec n := fun i => c i * (α i * (w i).low + (v i).low)
    let H : Vec n := fun i => c i * (out i).high
    let Q : Vec n := fun i => c i * (out i).low
    let Δ := H - X
    let ε := (H + Q) - (X + L)
    let u := binaryUnitRoundoff p
    let β := u * (2 + u)
    euclideanNorm Δ ≤ u * euclideanNorm X + u * (1 + u) * euclideanNorm P ∧
    euclideanNorm ε ≤ β * (euclideanNorm Δ + euclideanNorm L) ∧
    euclideanNorm H ≤ euclideanNorm X + euclideanNorm Δ ∧
    euclideanNorm Q ≤ (1 + β) * (euclideanNorm L + euclideanNorm Δ) := by
  dsimp only
  let u := binaryUnitRoundoff p
  let β := u * (2 + u)
  let out := fun i => deferredCorrect p (α i) (w i) (v i)
  let X : Vec n := fun i => c i * ((v i).high + α i * (w i).high)
  let P : Vec n := fun i => c i * (α i * (w i).high)
  let L : Vec n := fun i => c i * (α i * (w i).low + (v i).low)
  let H : Vec n := fun i => c i * (out i).high
  let Q : Vec n := fun i => c i * (out i).low
  let Δ := H - X
  let ε := (H + Q) - (X + L)
  change euclideanNorm Δ ≤ u * euclideanNorm X + u * (1 + u) * euclideanNorm P ∧
    euclideanNorm ε ≤ β * (euclideanNorm Δ + euclideanNorm L) ∧
    euclideanNorm H ≤ euclideanNorm X + euclideanNorm Δ ∧
    euclideanNorm Q ≤ (1 + β) * (euclideanNorm L + euclideanNorm Δ)
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hd : euclideanNorm Δ ≤ u * euclideanNorm X + u * (1 + u) * euclideanNorm P := by
    apply euclideanNorm_component_bound hu (by positivity)
    intro i
    have h := scaled_abs_bound_two (c := c i) (deferred_high_error p (α i) (w i) (v i))
    convert h using 1
    dsimp [Δ, H, X, P, out, u]
    congr 1
    ring
  have he : euclideanNorm ε ≤ β * (euclideanNorm Δ + euclideanNorm L) := by
    rw [mul_add]
    apply euclideanNorm_component_bound hb hb
    intro i
    have hs := deferred_value_error hp (hα i) (hw i) (hv i)
    rw [mul_add] at hs
    have h := scaled_abs_bound_two (c := c i) hs
    convert h using 1
    · dsimp [ε, H, Q, X, L, out]
      congr 1
      simp only [WordPair.value]
      ring
    · dsimp [β, u, Δ, H, X, L, out]
      simp only [← mul_sub, abs_mul]
  have hh : euclideanNorm H ≤ euclideanNorm X + euclideanNorm Δ := by
    have hid : H = X + Δ := by dsimp [Δ]; abel
    rw [hid]
    exact euclideanNorm_add_le _ _
  have hq : euclideanNorm Q ≤ (1 + β) * (euclideanNorm L + euclideanNorm Δ) := by
    have hid : Q = (L - Δ) + ε := by dsimp [Δ, ε]; abel
    have ht := euclideanNorm_add_le (L - Δ) ε
    rw [← hid] at ht
    have hs := euclideanNorm_sub_le L Δ
    nlinarith only [ht, hs, he]
  exact ⟨hd, he, hh, hq⟩

theorem deferred_zero_coefficient {p : ℕ} (_hp : 1 ≤ p) {w v : WordPair}
    (hv : PairWords p v) : deferredCorrect p 0 w v = v := by
  have hz : product p 0 w.high = ⟨0, 0⟩ := by
    simp [product, wordMul, wordFMA]
  rw [deferredCorrect, hz, fastSum_word_zero p hv.1]
  simp only [wordFMA, wordAdd, zero_mul, zero_add, binaryRN_zero, binaryRN_exact p hv.2]

def rhsCoefficient (r : GateRecord) : Vec 2 :=
  match r.form with
  | .identity => ![0, 0]
  | .ordinary => ![r.alpha, -r.beta]
  | .exchanged => ![r.alpha, r.beta]

def rhsMultiplicand (r : GateRecord) (v w : WordPair) : Fin 2 → WordPair :=
  match r.form with
  | .identity | .ordinary => ![w, v]
  | .exchanged => ![v, w]

def rhsAddend (r : GateRecord) (v w : WordPair) : Fin 2 → WordPair :=
  match r.form with
  | .identity | .ordinary => ![v, w]
  | .exchanged => ![w, v.neg]

def rhsObservationScale (r : GateRecord) : Vec 2 :=
  ![(2 : ℝ) ^ r.topShift / Real.sqrt r.topWeight,
    (2 : ℝ) ^ r.bottomShift / Real.sqrt r.bottomWeight]

/-- The two literal deferred calls, before exact maintenance. -/
def gateDeferredOutputs (p : ℕ) (r : GateRecord) (v w : WordPair) : Fin 2 → WordPair :=
  match r.form with
  | .identity => ![v, w]
  | .ordinary => ![deferredCorrect p r.alpha w v, deferredCorrect p (-r.beta) v w]
  | .exchanged => ![deferredCorrect p r.alpha v w, deferredCorrect p r.beta w v.neg]

theorem gateDeferredOutputs_eq_batch {p : ℕ} (hp : 1 ≤ p) (r : GateRecord)
    {v w : WordPair} (hv : PairWords p v) (hw : PairWords p w) :
    gateDeferredOutputs p r v w = fun i => deferredCorrect p (rhsCoefficient r i)
      (rhsMultiplicand r v w i) (rhsAddend r v w i) := by
  funext i
  fin_cases i <;> cases h : r.form <;>
    simp [gateDeferredOutputs, rhsCoefficient, rhsMultiplicand, rhsAddend, h,
      deferred_zero_coefficient hp hv, deferred_zero_coefficient hp hw]

theorem rhs_batch_words {p : ℕ} (r : GateRecord) {v w : WordPair}
    (hα : BinaryGridWord p r.alpha) (hβ : BinaryGridWord p r.beta)
    (hv : PairWords p v) (hw : PairWords p w) :
    (∀ i, BinaryGridWord p (rhsCoefficient r i)) ∧
    (∀ i, PairWords p (rhsMultiplicand r v w i)) ∧
    (∀ i, PairWords p (rhsAddend r v w i)) := by
  have hneg : PairWords p v.neg := ⟨binaryGridWord_neg hv.1, binaryGridWord_neg hv.2⟩
  constructor
  · intro i
    fin_cases i <;> cases h : r.form <;>
      simpa only [rhsCoefficient, h, Matrix.cons_val_zero, Matrix.cons_val_one] using
        (by first | exact binaryGridWord_zero p | exact hα | exact hβ | exact binaryGridWord_neg hβ)
  constructor <;> intro i <;> fin_cases i <;> cases h : r.form <;>
    simp only [rhsMultiplicand, rhsAddend, h] <;>
    first | exact hv | exact hw | exact hneg

/-- The high/low selector is required only to be a linear component of a pair. -/
theorem rhs_batch_target (r : GateRecord) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (v w : WordPair) (select : WordPair → ℝ)
    (hneg : select v.neg = -select v) :
    (fun i => rhsObservationScale r i *
      (select (rhsAddend r v w i) + rhsCoefficient r i * select (rhsMultiplicand r v w i))) =
    physicalForward r f g ![select v / Real.sqrt f, select w / Real.sqrt g] := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  funext i
  fin_cases i <;> cases h : r.form <;>
    simp [rhsObservationScale, rhsAddend, rhsCoefficient, rhsMultiplicand,
      physicalForward, gateTopTarget, gateBottomTarget, h, hneg] <;>
    field_simp [hsf, hsg] <;> ring

theorem rhs_batch_product (r : GateRecord) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (v w : WordPair) :
    (fun i => rhsObservationScale r i *
      (rhsCoefficient r i * (rhsMultiplicand r v w i).high)) =
    (productPhysicalMatrix r f g).mulVec ![v.high / Real.sqrt f, w.high / Real.sqrt g] := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  funext i
  fin_cases i <;> cases h : r.form <;>
    simp [rhsObservationScale, rhsCoefficient, rhsMultiplicand, productPhysicalMatrix,
      sparseMask, physicalMatrix, gateTopTarget, gateBottomTarget, h, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;> field_simp [hsf, hsg]

theorem physicalForward_add (r : GateRecord) (f g : ℝ) (x y : Vec 2) :
    physicalForward r f g (x + y) = physicalForward r f g x + physicalForward r f g y := by
  simp only [← physicalMatrix_mulVec, Matrix.mulVec_add]

/-- Lemma 3.13, for the actual generated coefficients and both literal RHS
calls. `hplus` and `lplus` observe stored output words after maintenance. -/
theorem generated_deferred_rhs_cone {p : ℕ} (hp : 2 ≤ p)
    (hu1 : binaryUnitRoundoff p < 1) (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hf : 0 < f) (hg : 0 < g) (hap : PairWords p ⟨a, ell⟩)
    (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (v w : WordPair) (hv : PairWords p v) (hw : PairWords p w) :
    let r := generate p ct cb a ell z f g
    let h : Vec 2 := ![v.high / Real.sqrt f, w.high / Real.sqrt g]
    let l : Vec 2 := ![v.low / Real.sqrt f, w.low / Real.sqrt g]
    let hplus : Vec 2 := fun i => rhsObservationScale r i * (gateDeferredOutputs p r v w i).high
    let lplus : Vec 2 := fun i => rhsObservationScale r i * (gateDeferredOutputs p r v w i).low
    let Δ := hplus - physicalForward r f g h
    let ε := (hplus + lplus) - physicalForward r f g (h + l)
    let u := binaryUnitRoundoff p
    let au := 1 / (1 - u) ^ 2
    let β := u * (2 + u)
    let ru := au * (1 + u) ^ 2
    euclideanNorm Δ ≤ au * β * euclideanNorm h ∧
    euclideanNorm ε ≤ au * β * (β * euclideanNorm h + euclideanNorm l) ∧
    euclideanNorm hplus ≤ ru * euclideanNorm h ∧
    euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h) := by
  let r := generate p ct cb a ell z f g
  let h : Vec 2 := ![v.high / Real.sqrt f, w.high / Real.sqrt g]
  let l : Vec 2 := ![v.low / Real.sqrt f, w.low / Real.sqrt g]
  let hplus : Vec 2 := fun i => rhsObservationScale r i * (gateDeferredOutputs p r v w i).high
  let lplus : Vec 2 := fun i => rhsObservationScale r i * (gateDeferredOutputs p r v w i).low
  let Δ := hplus - physicalForward r f g h
  let ε := (hplus + lplus) - physicalForward r f g (h + l)
  let u := binaryUnitRoundoff p
  let au := 1 / (1 - u) ^ 2
  let β := u * (2 + u)
  let ru := au * (1 + u) ^ 2
  change euclideanNorm Δ ≤ au * β * euclideanNorm h ∧
    euclideanNorm ε ≤ au * β * (β * euclideanNorm h + euclideanNorm l) ∧
    euclideanNorm hplus ≤ ru * euclideanNorm h ∧
    euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h)
  have hp1 : 1 ≤ p := by omega
  have hwgen := generate_words hp1 ct cb a ell z f g hap hfw hgw
  have hwbatch := rhs_batch_words r hwgen.1 hwgen.2.1 hv hw
  have hout (i : Fin 2) := congrFun (gateDeferredOutputs_eq_batch hp1 r hv hw) i
  have hX := rhs_batch_target r f g hf hg v w WordPair.high rfl
  have hL : (fun i => rhsObservationScale r i *
      (rhsCoefficient r i * (rhsMultiplicand r v w i).low + (rhsAddend r v w i).low)) =
      physicalForward r f g l := by
    simpa only [add_comm] using rhs_batch_target r f g hf hg v w WordPair.low rfl
  have hP := rhs_batch_product r f g hf hg v w
  have hb := deferred_batch_bounds hp (rhsObservationScale r) (rhsCoefficient r)
    (rhsMultiplicand r v w) (rhsAddend r v w) hwbatch.1 hwbatch.2.1 hwbatch.2.2
  dsimp only at hb
  simp_rw [← hout] at hb
  rw [hX, hL, hP, ← physicalForward_add] at hb
  change euclideanNorm Δ ≤ u * euclideanNorm (physicalForward r f g h) +
      u * (1 + u) * euclideanNorm ((productPhysicalMatrix r f g).mulVec h) ∧
    euclideanNorm ε ≤ β * (euclideanNorm Δ + euclideanNorm (physicalForward r f g l)) ∧
    euclideanNorm hplus ≤ euclideanNorm (physicalForward r f g h) + euclideanNorm Δ ∧
    euclideanNorm lplus ≤ (1 + β) * (euclideanNorm (physicalForward r f g l) + euclideanNorm Δ) at hb
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hbeta : 0 ≤ β := by dsimp [β]; positivity
  have hm := generated_physical_norm_bound p hu1 ct cb a ell z f g hf hg h
  have hl := generated_physical_norm_bound p hu1 ct cb a ell z f g hf hg l
  have hpmap := (mulVec_norm_le (productPhysicalMatrix r f g) h).trans
    (mul_le_mul_of_nonneg_right
      (generated_product_operatorNorm_bound p hu1 ct cb a ell z f g hf hg)
      (euclideanNorm_nonneg h))
  change euclideanNorm (physicalForward r f g h) ≤ au * euclideanNorm h at hm
  change euclideanNorm (physicalForward r f g l) ≤ au * euclideanNorm l at hl
  change euclideanNorm ((productPhysicalMatrix r f g).mulVec h) ≤ au * euclideanNorm h at hpmap
  have hd : euclideanNorm Δ ≤ au * β * euclideanNorm h := by
    have hm' := mul_le_mul_of_nonneg_left hm hu
    have hp' := mul_le_mul_of_nonneg_left hpmap (show 0 ≤ u * (1 + u) by positivity)
    dsimp [β]
    nlinarith only [hb.1, hm', hp']
  have he : euclideanNorm ε ≤ au * β * (β * euclideanNorm h + euclideanNorm l) := by
    have hs := mul_le_mul_of_nonneg_left (add_le_add hd hl) hbeta
    nlinarith only [hb.2.1, hs]
  have hh : euclideanNorm hplus ≤ ru * euclideanNorm h := by
    dsimp [ru, β] at hd ⊢
    nlinarith only [hb.2.2.1, hm, hd]
  have hq : euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h) := by
    have hs := mul_le_mul_of_nonneg_left (add_le_add hl hd) (show 0 ≤ 1 + β by positivity)
    dsimp [ru, β] at hs ⊢
    dsimp [β] at hb
    nlinarith only [hb.2.2.2, hs]
  exact ⟨hd, he, hh, hq⟩

theorem eliminateGate_rhs_outputs {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ji : Fin n × Fin n) (hji : ji.1 < ji.2) :
    let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
      (s.weight ji.1) (s.weight ji.2)
    let s' := eliminateGate p ct cb s ji
    s'.rhs ji.1 = (gateDeferredOutputs p r (s.rhs ji.1) (s.rhs ji.2) 0).scale r.topShift ∧
    s'.rhs ji.2 = (gateDeferredOutputs p r (s.rhs ji.1) (s.rhs ji.2) 1).scale r.bottomShift ∧
    s'.weight ji.1 = r.topWeight ∧ s'.weight ji.2 = r.bottomWeight := by
  by_cases hz : s.high ji.2 ji.1 = 0
  · simp only [eliminateGate, hz, generate_zero_victim, ↓reduceIte, gateDeferredOutputs,
      WordPair.scale, zpow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨True.intro, True.intro, True.intro, True.intro⟩
  let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2)
  have hr : generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2) = r := rfl
  have hid : r.form ≠ .identity := by
    intro h
    exact hz ((generate_identity_iff p ct cb _ _ _ _ _).mp h)
  simp only [eliminateGate, hr, ite_eq_right hid]
  cases hform : r.form
  · exact False.elim (hid hform)
  · simp [hform, gateDeferredOutputs, Ne.symm (ne_of_lt hji)]
  · simp [hform, gateDeferredOutputs, Ne.symm (ne_of_lt hji)]

def physicalRhsHigh {n : ℕ} (s : SolverState n) (ji : Fin n × Fin n) : Vec 2 :=
  ![(s.rhs ji.1).high / Real.sqrt (s.weight ji.1),
    (s.rhs ji.2).high / Real.sqrt (s.weight ji.2)]

def physicalRhsLow {n : ℕ} (s : SolverState n) (ji : Fin n × Fin n) : Vec 2 :=
  ![(s.rhs ji.1).low / Real.sqrt (s.weight ji.1),
    (s.rhs ji.2).low / Real.sqrt (s.weight ji.2)]

theorem eliminateGate_rhs_observations {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ji : Fin n × Fin n) (hji : ji.1 < ji.2) :
    let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
      (s.weight ji.1) (s.weight ji.2)
    physicalRhsHigh (eliminateGate p ct cb s ji) ji =
      (fun i => rhsObservationScale r i * (gateDeferredOutputs p r (s.rhs ji.1) (s.rhs ji.2) i).high) ∧
    physicalRhsLow (eliminateGate p ct cb s ji) ji =
      (fun i => rhsObservationScale r i * (gateDeferredOutputs p r (s.rhs ji.1) (s.rhs ji.2) i).low) := by
  have he := eliminateGate_rhs_outputs p ct cb s ji hji
  dsimp only at he ⊢
  constructor <;> funext i <;> fin_cases i <;>
    simp [physicalRhsHigh, physicalRhsLow, rhsObservationScale, he.1, he.2.1,
      he.2.2.1, he.2.2.2, WordPair.scale] <;> ring

/-- The cone is tied to the reached-state interpreter, with only proved word
and positive-weight invariants as premises; it does not require SmallLow RHS. -/
theorem eliminateGate_rhs_cone {n p : ℕ} (hp : 2 ≤ p) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : StoredWords p s) (hw : PositiveWeights s)
    (ji : Fin n × Fin n) (hji : ji.1 < ji.2) :
    let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
      (s.weight ji.1) (s.weight ji.2)
    let M := physicalForward r (s.weight ji.1) (s.weight ji.2)
    let h := physicalRhsHigh s ji
    let l := physicalRhsLow s ji
    let hplus := physicalRhsHigh (eliminateGate p ct cb s ji) ji
    let lplus := physicalRhsLow (eliminateGate p ct cb s ji) ji
    let u := binaryUnitRoundoff p
    let au := 1 / (1 - u) ^ 2
    let β := u * (2 + u)
    let ru := au * (1 + u) ^ 2
    euclideanNorm (hplus - M h) ≤ au * β * euclideanNorm h ∧
    euclideanNorm ((hplus + lplus) - M (h + l)) ≤
      au * β * (β * euclideanNorm h + euclideanNorm l) ∧
    euclideanNorm hplus ≤ ru * euclideanNorm h ∧
    euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h) := by
  have he := eliminateGate_rhs_observations p ct cb s ji hji
  dsimp only at he ⊢
  rw [he.1, he.2]
  exact generated_deferred_rhs_cone hp hu1 ct cb _ _ _ _ _ (hw ji.1) (hw ji.2)
    ⟨hs.1 _ _, hs.2.1 _⟩ (hs.2.2.2 _) (hs.2.2.2 _)
    (s.rhs ji.1) (s.rhs ji.2) (hs.2.2.1 _) (hs.2.2.1 _)

end
end StableQRReconstruction
