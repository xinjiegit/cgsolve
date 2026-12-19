import HaarWeights
import DeferredRHS

/-! The physical Haar map and the literal two-output prefix defects. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators

def haarExact (x : Vec 2) : Vec 2 :=
  ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2]

theorem haarExact_sq (x : Vec 2) : euclideanNorm (haarExact x) ^ 2 = euclideanNorm x ^ 2 := by
  rw [euclideanNorm_sq, euclideanNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [haarExact, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem haarExact_norm (x : Vec 2) : euclideanNorm (haarExact x) = euclideanNorm x :=
  (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp (haarExact_sq x)

theorem haarExact_involutive (x : Vec 2) : haarExact (haarExact x) = x := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext i
  fin_cases i <;> simp [haarExact] <;> field_simp [hs] <;> rw [hs2] <;> ring

theorem haar_physical_exact (f : ℝ) (_hf : 0 < f) (v w : ℝ) :
    ![(v + w) / Real.sqrt (2 * f), (v - w) / Real.sqrt (2 * f)] =
      haarExact ![v / Real.sqrt f, w / Real.sqrt f] := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  funext i
  fin_cases i <;> simp [haarExact] <;> ring

theorem haar_matrix_gate_defect (p : ℕ) (f : ℝ) (hf : 0 < f) (v w : ℝ) :
    let x : Vec 2 := ![v / Real.sqrt f, w / Real.sqrt f]
    let y : Vec 2 := ![wordAdd p v w / Real.sqrt (2 * f), wordSub p v w / Real.sqrt (2 * f)]
    euclideanNorm (y - haarExact x) ≤ binaryUnitRoundoff p * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) * euclideanNorm x := by
  dsimp only
  let x : Vec 2 := ![v / Real.sqrt f, w / Real.sqrt f]
  let y : Vec 2 := ![wordAdd p v w / Real.sqrt (2 * f), wordSub p v w / Real.sqrt (2 * f)]
  change euclideanNorm (y - haarExact x) ≤ binaryUnitRoundoff p * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) * euclideanNorm x
  have he : euclideanNorm (y - haarExact x) ≤ binaryUnitRoundoff p * euclideanNorm (haarExact x) := by
    have hh := haar_physical_exact f hf v w
    apply (euclideanNorm_component_bound (binaryUnitRoundoff_pos p).le (le_refl (0 : ℝ))
      (x := haarExact x) (y := haarExact x) ?_).trans (by simp only [zero_mul, add_zero, le_refl])
    intro i
    rw [← hh]
    fin_cases i
    · change |wordAdd p v w / Real.sqrt (2 * f) - (v + w) / Real.sqrt (2 * f)| ≤
        binaryUnitRoundoff p * |(v + w) / Real.sqrt (2 * f)| + 0 * _
      simp only [wordAdd, zero_mul, add_zero, div_eq_mul_inv]
      simpa only [mul_sub, mul_comm] using
        scaled_abs_bound (c := (Real.sqrt (2 * f))⁻¹) (binaryRN_error p (v + w))
    · change |wordSub p v w / Real.sqrt (2 * f) - (v - w) / Real.sqrt (2 * f)| ≤
        binaryUnitRoundoff p * |(v - w) / Real.sqrt (2 * f)| + 0 * _
      simp only [wordSub, zero_mul, add_zero, div_eq_mul_inv]
      simpa only [mul_sub, mul_comm] using
        scaled_abs_bound (c := (Real.sqrt (2 * f))⁻¹) (binaryRN_error p (v - w))
  rw [haarExact_norm] at he
  have ht := euclideanNorm_add_le (haarExact x) (y - haarExact x)
  rw [add_sub_cancel] at ht
  rw [haarExact_norm] at ht
  exact ⟨he, by nlinarith only [ht, he]⟩

theorem haar_rhs_gate_defect {p : ℕ} (hp : 2 ≤ p) (hu : binaryUnitRoundoff p ≤ 1 / 512)
    (f : ℝ) (hf : 0 < f) (v w : WordPair) (hv : PairWords p v) (hw : PairWords p w)
    (hvl : SmallLow (binaryUnitRoundoff p) v) (hwl : SmallLow (binaryUnitRoundoff p) w) :
    let x : Vec 2 := ![v.value / Real.sqrt f, w.value / Real.sqrt f]
    let y : Vec 2 := ![(correct p 1 w v).value / Real.sqrt (2 * f),
      (correct p (-1) w v).value / Real.sqrt (2 * f)]
    euclideanNorm (y - haarExact x) ≤ 10 * binaryUnitRoundoff p ^ 2 * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) * euclideanNorm x := by
  let u := binaryUnitRoundoff p
  let x : Vec 2 := ![v.value / Real.sqrt f, w.value / Real.sqrt f]
  let y : Vec 2 := ![(correct p 1 w v).value / Real.sqrt (2 * f),
    (correct p (-1) w v).value / Real.sqrt (2 * f)]
  change euclideanNorm (y - haarExact x) ≤ 10 * u ^ 2 * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + u) * euclideanNorm x
  have hu0 : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hcap : binaryUnitRoundoff p ≤ 1 / 12 := by linarith
  have h1 := correct_error_seven hp (binaryGridWord_one (by omega)) hw hv hwl hvl hcap
  have h2 := correct_error_seven hp (binaryGridWord_neg (binaryGridWord_one (by omega))) hw hv hwl hvl hcap
  simp only [abs_one, one_mul] at h1
  simp only [abs_neg, abs_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at h2
  have he : euclideanNorm (y - haarExact x) ^ 2 ≤ (10 * u ^ 2 * euclideanNorm x) ^ 2 := by
    rw [← haar_physical_exact f hf v.value w.value]
    rw [euclideanNorm_sq, Fin.sum_univ_two, mul_pow, euclideanNorm_sq, Fin.sum_univ_two]
    simp only [y, x, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_div,
      div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * f), Real.sq_sqrt hf.le]
    have h12 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 7 * u ^ 2 * (|v.value| + |w.value|))).mpr h1
    have h22 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 7 * u ^ 2 * (|v.value| + |w.value|))).mpr h2
    simp only [sq_abs] at h12 h22
    apply (le_of_mul_le_mul_right _ (show 0 < 2 * f by positivity))
    field_simp
    have habs : (|v.value| + |w.value|) ^ 2 ≤ 2 * (v.value ^ 2 + w.value ^ 2) := by
      nlinarith only [sq_nonneg (|v.value| - |w.value|), sq_abs v.value, sq_abs w.value]
    have hscale := mul_le_mul_of_nonneg_left habs (show 0 ≤ 98 * u ^ 4 by positivity)
    nlinarith only [h12, h22, hscale, mul_nonneg (show 0 ≤ u ^ 4 by positivity)
      (add_nonneg (sq_nonneg v.value) (sq_nonneg w.value))]
  have he' : euclideanNorm (y - haarExact x) ≤ 10 * u ^ 2 * euclideanNorm x :=
    (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg (by positivity) (euclideanNorm_nonneg x))).mp he
  have ht := euclideanNorm_add_le (haarExact x) (y - haarExact x)
  rw [add_sub_cancel, haarExact_norm] at ht
  have h10 : 10 * u ^ 2 ≤ u := by change u ≤ 1 / 512 at hu; nlinarith
  have hscale := mul_le_mul_of_nonneg_right h10 (euclideanNorm_nonneg x)
  exact ⟨he', by nlinarith only [ht, he', hscale]⟩

end
end StableQRReconstruction
