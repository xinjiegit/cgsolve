import PhysicalCharges
import CommonTransport

/-! Physical vector defects of actual retained-column transitions. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def physicalPair (f g v w : ℝ) : Vec 2 := ![v / Real.sqrt f, w / Real.sqrt g]

def scaledPhysicalPair (r : GateRecord) (v w : ℝ) : Vec 2 :=
  physicalPair r.topWeight r.bottomWeight ((2 : ℝ) ^ r.topShift * v) ((2 : ℝ) ^ r.bottomShift * w)

theorem physicalPair_sq (f g v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    euclideanNorm (physicalPair f g v w) ^ 2 = weightedEnergy f g v w := by
  rw [euclideanNorm_sq, Fin.sum_univ_two]
  simp only [physicalPair, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
    Real.sq_sqrt hf.le, Real.sq_sqrt hg.le, weightedEnergy]

theorem physical_pair_difference (r : GateRecord) (f g v w V W : ℝ)
    (hf : 0 < f) (hg : 0 < g) :
    scaledPhysicalPair r V W - physicalForward r f g (physicalPair f g v w) =
      scaledPhysicalPair r (V - gateTopTarget r v w) (W - gateBottomTarget r v w) := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  funext i
  fin_cases i <;> simp [scaledPhysicalPair, physicalPair, physicalForward,
    hsf, hsg, mul_div_cancel₀] <;> ring

theorem physical_column_bound_of_energy (r : GateRecord) (f g v w V W u q : ℝ)
    (hf : 0 < f) (hg : 0 < g) (hF : 0 < r.topWeight) (hG : 0 < r.bottomWeight)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hq : 0 ≤ q)
    (he : (1 - u) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * (V - gateTopTarget r v w))
      ((2 : ℝ) ^ r.bottomShift * (W - gateBottomTarget r v w)) ≤
        (q * u) ^ 2 * weightedEnergy f g v w) :
    euclideanNorm (scaledPhysicalPair r V W - physicalForward r f g (physicalPair f g v w)) ≤
      (1 / (1 - u) ^ 2) * u * q * euclideanNorm (physicalPair f g v w) := by
  rw [physical_pair_difference r f g v w V W hf hg]
  have hs := physicalPair_sq r.topWeight r.bottomWeight
    ((2 : ℝ) ^ r.topShift * (V - gateTopTarget r v w))
    ((2 : ℝ) ^ r.bottomShift * (W - gateBottomTarget r v w)) hF hG
  change euclideanNorm (scaledPhysicalPair r (V - gateTopTarget r v w) (W - gateBottomTarget r v w)) ^ 2 = _ at hs
  rw [← hs, ← physicalPair_sq f g v w hf hg] at he
  have hb : (1 - u) ^ 4 * euclideanNorm
      (scaledPhysicalPair r (V - gateTopTarget r v w) (W - gateBottomTarget r v w)) ^ 2 ≤
      (q * u * euclideanNorm (physicalPair f g v w)) ^ 2 := by simpa only [mul_pow] using he
  have hn := norm_bound_of_energy hu1 (mul_nonneg (mul_nonneg hq hu0) (euclideanNorm_nonneg _))
    (euclideanNorm_nonneg _) hb
  nlinarith only [hn]

theorem generated_pivot_physical_bound {p : ℕ} (hp : 2 ≤ p) (ct cb : ℝ → ℤ)
    (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hap : PairWords p ⟨a, ell⟩) (hzword : BinaryGridWord p z)
    (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (hsmall : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    let r := generate p ct cb a ell z f g
    euclideanNorm (scaledPhysicalPair r r.pivot.value 0 -
      physicalForward r f g (physicalPair f g (a + ell) z)) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * binaryUnitRoundoff p * (1 + 14 * binaryUnitRoundoff p) *
        euclideanNorm (physicalPair f g (a + ell) z) := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hu1 : binaryUnitRoundoff p < 1 := by linarith
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  apply physical_column_bound_of_energy _ f g (a + ell) z _ 0 _ _ hf hg hw.1 hw.2 hu0 hu1 (by positivity)
  simpa only [zero_sub] using generated_pivot_defect hp ct cb a ell z f g hf hg hap hzword hfw hgw hsmall hcap

theorem generated_diagonal_physical_bound {p : ℕ} (hp : 2 ≤ p) (ct cb : ℝ → ℤ)
    (a ell z f g v wh wl : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hap : PairWords p ⟨a, ell⟩) (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (hv : BinaryGridWord p v) (hw : PairWords p ⟨wh, wl⟩)
    (hsmall : SmallLow (binaryUnitRoundoff p) ⟨wh, wl⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) (hz : z ≠ 0) :
    let r := generate p ct cb a ell z f g
    euclideanNorm (scaledPhysicalPair r (diagonalUpdate p r v wh wl).1 (diagonalUpdate p r v wh wl).2.value -
      physicalForward r f g (physicalPair f g v (wh + wl))) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * binaryUnitRoundoff p * (1 + 8 * binaryUnitRoundoff p) *
        euclideanNorm (physicalPair f g v (wh + wl)) := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hu1 : binaryUnitRoundoff p < 1 := by linarith
  have hwnew := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  apply physical_column_bound_of_energy _ f g v (wh + wl) _ _ _ _ hf hg hwnew.1 hwnew.2 hu0 hu1 (by positivity)
  exact generated_diagonal_defect hp ct cb a ell z f g v wh wl hf hg hap hfw hgw hv hw hsmall hcap hz

theorem generated_trailing_physical_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    euclideanNorm (scaledPhysicalPair r (gateComputedTop p r v w) (gateComputedBottom p r v w) -
      physicalForward r f g (physicalPair f g v w)) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * binaryUnitRoundoff p * euclideanNorm (physicalPair f g v w) := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hwnew := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have he := generated_fma_column_defect p hu1 ct cb a ell z f g v w hf hg
  have hh := physical_column_bound_of_energy (generate p ct cb a ell z f g) f g v w _ _ _ 1
    hf hg hwnew.1 hwnew.2 hu0 hu1 (by norm_num) (by simpa only [one_mul] using he)
  simpa only [mul_one] using hh

def retainedColumn {n : ℕ} (s : SolverState n) (col : Fin n) : Vec n :=
  fun row => physicalRetainedMatrix s row col

theorem retainedColumn_pair {n : ℕ} (s : SolverState n) (ij : Fin n × Fin n) (col : Fin n) :
    restrictPair ij (retainedColumn s col) = physicalPair (s.weight ij.1) (s.weight ij.2)
      (s.high ij.1 col + if ij.1 = col then s.diagonalLow ij.1 else 0)
      (s.high ij.2 col + if ij.2 = col then s.diagonalLow ij.2 else 0) := rfl

theorem eliminateGate_pivot_column {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij : Fin n × Fin n) (hij : ij.1 < ij.2) :
    let r := executionRecord p ct cb s ij
    restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) ij.1) =
      scaledPhysicalPair r r.pivot.value 0 := by
  let r := executionRecord p ct cb s ij
  have hr : generate p ct cb (s.high ij.1 ij.1) (s.diagonalLow ij.1) (s.high ij.2 ij.1)
      (s.weight ij.1) (s.weight ij.2) = r := rfl
  have hne := ne_of_lt hij
  by_cases hz : s.high ij.2 ij.1 = 0
  · simp [executionRecord, eliminateGate, hz, generate_zero_victim, retainedColumn_pair,
      scaledPhysicalPair, physicalPair, WordPair.value, Ne.symm hne]
  have hid : r.form ≠ .identity := fun h => hz ((generate_identity_iff p ct cb _ _ _ _ _).mp h)
  funext i
  fin_cases i <;> simp [retainedColumn, restrictPair, physicalRetainedMatrix, eliminateGate,
    hr, hid, scaledPhysicalPair, physicalPair, Ne.symm hne, WordPair.value]
  ring

theorem eliminateGate_diagonal_column {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij : Fin n × Fin n) (hij : ij.1 < ij.2) (hz : s.high ij.2 ij.1 ≠ 0) :
    let r := executionRecord p ct cb s ij
    let d := diagonalUpdate p r (s.high ij.1 ij.2) (s.high ij.2 ij.2) (s.diagonalLow ij.2)
    restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) ij.2) = scaledPhysicalPair r d.1 d.2.value := by
  let r := executionRecord p ct cb s ij
  have hr : generate p ct cb (s.high ij.1 ij.1) (s.diagonalLow ij.1) (s.high ij.2 ij.1)
      (s.weight ij.1) (s.weight ij.2) = r := rfl
  have hid : r.form ≠ .identity := fun h => hz ((generate_identity_iff p ct cb _ _ _ _ _).mp h)
  have hne := ne_of_lt hij
  funext i
  fin_cases i <;> simp [retainedColumn, restrictPair, physicalRetainedMatrix, eliminateGate,
    hr, hid, scaledPhysicalPair, physicalPair, hne, Ne.symm hne, not_lt_of_gt hij, WordPair.value] <;> ring

theorem eliminateGate_trailing_column {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij : Fin n × Fin n) (col : Fin n)
    (hij : ij.1 < ij.2) (hc : ij.1 < col) (hci : col ≠ ij.2) :
    let r := executionRecord p ct cb s ij
    restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) col) =
      scaledPhysicalPair r (gateComputedTop p r (s.high ij.1 col) (s.high ij.2 col))
        (gateComputedBottom p r (s.high ij.1 col) (s.high ij.2 col)) := by
  have hh := eliminateGate_trailing_outputs p ct cb s ij col hij hc hci
  have hw := (eliminateGate_rhs_outputs p ct cb s ij hij).2.2
  rw [retainedColumn_pair]
  simp only [Ne.symm (ne_of_gt hc), Ne.symm hci, ↓reduceIte, add_zero, hh.1, hh.2, hw.1, hw.2]
  rfl

theorem physicalForward_zero (r : GateRecord) (f g : ℝ) : physicalForward r f g 0 = 0 := by
  funext i
  fin_cases i <;> cases hr : r.form <;> simp [physicalForward, gateTopTarget, gateBottomTarget, hr]

theorem physicalForward_identity (p : ℕ) (ct cb : ℝ → ℤ) (a ell f g : ℝ)
    (hf : 0 < f) (hg : 0 < g) (x : Vec 2) :
    physicalForward (generate p ct cb a ell 0 f g) f g x = x := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  funext i
  fin_cases i <;> simp [generate_zero_victim, physicalForward, gateTopTarget, gateBottomTarget, hsf, hsg]

def gateColumnCharge {n : ℕ} (u : ℝ) (ij : Fin n × Fin n) (col : Fin n) : ℝ :=
  if col < ij.1 then 0 else if col = ij.1 then 1 + 14 * u else if col = ij.2 then 1 + 8 * u else 1

theorem gateColumnCharge_nonneg {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (ij : Fin n × Fin n) (col : Fin n) :
    0 ≤ gateColumnCharge u ij col := by
  unfold gateColumnCharge
  split_ifs <;> positivity

/-- The actual pair transition, including both retained diagonal lows and the
structural-zero case. The reached-zero premise is discharged for layers below. -/
theorem eliminateGate_column_pair_bound {n p : ℕ} (hp : 2 ≤ p)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : StoredWords p s) (hw : PositiveWeights s)
    (hl : DiagonalSmallLow p s) (ij : Fin n × Fin n) (hij : ij.1 < ij.2) (col : Fin n)
    (hzero : col < ij.1 → s.high ij.1 col = 0 ∧ s.high ij.2 col = 0)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    euclideanNorm (restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) col) -
      physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2)
        (restrictPair ij (retainedColumn s col))) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * binaryUnitRoundoff p *
        gateColumnCharge (binaryUnitRoundoff p) ij col * euclideanNorm (restrictPair ij (retainedColumn s col)) := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hne := ne_of_lt hij
  by_cases hz : s.high ij.2 ij.1 = 0
  · have he : eliminateGate p ct cb s ij = s := by simp [eliminateGate, hz, generate_zero_victim]
    have hm (x : Vec 2) : physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2) x = x := by
      unfold executionRecord
      rw [hz]
      exact physicalForward_identity p ct cb _ _ _ _ (hw _) (hw _) x
    rw [he, hm, sub_self, euclideanNorm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hu0)
      (gateColumnCharge_nonneg hu0 ij col)) (euclideanNorm_nonneg _)
  by_cases hc : col < ij.1
  · have hin : restrictPair ij (retainedColumn s col) = 0 := by
      rw [retainedColumn_pair]
      simp [physicalPair, Ne.symm (ne_of_lt hc), Ne.symm (ne_of_lt (hc.trans hij)), (hzero hc).1, (hzero hc).2]
    have hout : restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) col) = 0 := by
      rw [retainedColumn_pair, eliminateGate_earlier_column p ct cb s ij ij.1 col hc,
        eliminateGate_earlier_column p ct cb s ij ij.2 col hc]
      simp [physicalPair, Ne.symm (ne_of_lt hc), Ne.symm (ne_of_lt (hc.trans hij)), (hzero hc).1, (hzero hc).2]
    rw [hout, hin, physicalForward_zero, sub_self, euclideanNorm_zero, mul_zero]
  by_cases hj : col = ij.1
  · subst col
    have hin : restrictPair ij (retainedColumn s ij.1) =
        physicalPair (s.weight ij.1) (s.weight ij.2) (s.high ij.1 ij.1 + s.diagonalLow ij.1) (s.high ij.2 ij.1) := by
      rw [retainedColumn_pair]
      simp only [Ne.symm hne, ↓reduceIte, add_zero]
    rw [eliminateGate_pivot_column p ct cb s ij hij, hin]
    simpa only [executionRecord, gateColumnCharge, lt_self_iff_false, ↓reduceIte] using
      generated_pivot_physical_bound hp ct cb _ _ _ _ _ (hw _) (hw _)
        ⟨hs.1 _ _, hs.2.1 _⟩ (hs.1 _ _) (hs.2.2.2 _) (hs.2.2.2 _) (hl _) hcap
  by_cases hi : col = ij.2
  · subst col
    have hin : restrictPair ij (retainedColumn s ij.2) =
        physicalPair (s.weight ij.1) (s.weight ij.2) (s.high ij.1 ij.2) (s.high ij.2 ij.2 + s.diagonalLow ij.2) := by
      rw [retainedColumn_pair]
      simp only [hne, ↓reduceIte, add_zero]
    rw [eliminateGate_diagonal_column p ct cb s ij hij hz, hin]
    simpa only [executionRecord, gateColumnCharge, not_lt_of_gt hij, Ne.symm hne, ↓reduceIte] using
      generated_diagonal_physical_bound hp ct cb _ _ _ _ _ _ _ _ (hw _) (hw _)
        ⟨hs.1 _ _, hs.2.1 _⟩ (hs.2.2.2 _) (hs.2.2.2 _) (hs.1 _ _)
        ⟨hs.1 _ _, hs.2.1 _⟩ (hl _) hcap hz
  have hc' : ij.1 < col := lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm hj)
  have hin : restrictPair ij (retainedColumn s col) =
      physicalPair (s.weight ij.1) (s.weight ij.2) (s.high ij.1 col) (s.high ij.2 col) := by
    rw [retainedColumn_pair]
    simp only [Ne.symm hj, Ne.symm hi, ↓reduceIte, add_zero]
  rw [eliminateGate_trailing_column p ct cb s ij col hij hc' hi, hin]
  simpa only [executionRecord, gateColumnCharge, hc, hj, hi, ↓reduceIte, mul_one] using
    generated_trailing_physical_bound p (by linarith) ct cb _ _ _ _ _ _ _ (hw _) (hw _)

end
end StableQRReconstruction
