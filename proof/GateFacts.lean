import CommonMap
import QuotientBound
import StateInvariants

/-! Concrete generator and retained pivot defects, before transport. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def gateTopBudget (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => |v|
  | .ordinary => |v| + |r.alpha| * |w|
  | .exchanged => |w| + |r.alpha| * |v|

theorem correct_error_seven {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w) (hvlow : SmallLow (binaryUnitRoundoff p) v)
    (hcap : binaryUnitRoundoff p ≤ 1 / 12) :
    |(correct p α w v).value - (v.value + α * w.value)| ≤
      7 * binaryUnitRoundoff p ^ 2 * (|v.value| + |α| * |w.value|) := by
  apply (correct_error hp hα hw hv hwlow hvlow).trans
  have hc := correctConstant_le_seven (binaryUnitRoundoff_pos p).le hcap
  have hs := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ binaryUnitRoundoff p ^ 2 * (|v.value| + |α| * |w.value|) by positivity)
  nlinarith only [hs]

theorem generated_beta_abs_lt_two {p : ℕ} (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hpair : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩) (hz : z ≠ 0)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    |(generate p ct cb a ell z f g).beta| < 2 := by
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simpa only [generate, hz, hd, ↓reduceIte] using
      correctedQuotient_abs_lt_two hpair (zero_low_smallLow p z) ho.1 hcap ho.2
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have hsel : |a| ≤ |z| := by
      by_cases ha : a = 0
      · simp [ha]
      · exact le_of_lt (lt_of_not_ge (fun h => ho ⟨ha, h⟩))
    simpa only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte] using
      correctedQuotient_abs_lt_two (zero_low_smallLow p z) hpair hz hcap hsel

theorem generated_forced_zero_residual {p : ℕ} (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hpair : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩) (hz : z ≠ 0)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    let r := generate p ct cb a ell z f g
    |gateBottomTarget r (a + ell) z| ≤
      (binaryUnitRoundoff p + 13 * binaryUnitRoundoff p ^ 2) *
        (if a ≠ 0 ∧ |a| ≥ |z| then |z| else |a + ell|) := by
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    have he := correctedQuotient_residual hpair (zero_low_smallLow p z) ho.1 hcap
    rw [abs_sub_comm] at he
    simp only [generate, hz, hd, gateBottomTarget, WordPair.value, add_zero, ↓reduceIte] at he ⊢
    simpa only [ite_eq_left ho] using he
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have he := correctedQuotient_residual (zero_low_smallLow p z) hpair hz hcap
    simp only [generate, hz, hd, Bool.false_eq_true, gateBottomTarget, WordPair.value,
      add_zero, ↓reduceIte] at he ⊢
    simpa only [ite_eq_right ho] using he

theorem generated_pivot_error {p : ℕ} (hp : 2 ≤ p) (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hwords : PairWords p ⟨a, ell⟩) (hzw : BinaryGridWord p z)
    (hpair : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 12) :
    let r := generate p ct cb a ell z f g
    |r.pivot.value - gateTopTarget r (a + ell) z| ≤
      7 * binaryUnitRoundoff p ^ 2 * gateTopBudget r (a + ell) z := by
  have hp1 : 1 ≤ p := by omega
  by_cases hz : z = 0
  · simp only [generate, hz, ↓reduceIte, gateTopTarget, gateTopBudget, WordPair.value,
      sub_self, abs_zero]
    positivity
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    have he := correct_error_seven hp
      (binaryRN_word hp1 ((wordDiv p f g) * correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩))
      (show PairWords p ⟨z, 0⟩ from ⟨hzw, binaryGridWord_zero p⟩) hwords
      (zero_low_smallLow p z) hpair hcap
    simpa only [generate, hz, hd, ↓reduceIte, gateTopTarget, gateTopBudget, WordPair.value,
      add_zero, wordMul] using he
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have he := correct_error_seven hp
      (binaryRN_word hp1 ((wordDiv p g f) * correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩))
      hwords (show PairWords p ⟨z, 0⟩ from ⟨hzw, binaryGridWord_zero p⟩)
      hpair (zero_low_smallLow p z) hcap
    simpa only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte, gateTopTarget, gateTopBudget,
      WordPair.value, add_zero, wordMul] using he

end
end StableQRReconstruction
