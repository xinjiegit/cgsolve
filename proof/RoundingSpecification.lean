import GridArithmetic

/-! Equivalence with the manuscript's bounded-integer-significand grid,
and the explicit midpoint rule for the concrete binary rounding function. -/
namespace StableQRReconstruction
noncomputable section

theorem binaryGridWord_iff_significand (p : ℕ) (x : ℝ) :
    BinaryGridWord p x ↔ ∃ m e : ℤ, |(m : ℝ)| < (2 : ℝ) ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ e := by
  constructor
  · rintro (hz | ⟨E, m, _hlo, hhi, hm⟩)
    · exact ⟨0, 0, by simp, by simp [hz]⟩
    · refine ⟨m, E - (p : ℤ) + 1, ?_, hm⟩
      have hδ := zpow_pos (by norm_num : (0 : ℝ) < 2) (E - (p : ℤ) + 1)
      have hpow : (2 : ℝ) ^ (E + 1) = (2 : ℝ) ^ p * (2 : ℝ) ^ (E - (p : ℤ) + 1) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      rw [hm, abs_mul, abs_of_pos hδ, hpow] at hhi
      exact (mul_lt_mul_iff_left₀ hδ).mp (by simpa only [mul_comm] using hhi)
  · rintro ⟨m, e, hm, rfl⟩
    exact binaryGridWord_of_significand p m e hm

theorem binaryRN_idempotent {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    binaryRN p (binaryRN p x) = binaryRN p x := binaryRN_exact p (binaryRN_word hp x)

theorem binaryRN_midpoint (p : ℕ) (E m : ℤ) (x : ℝ)
    (hbinade : (2 : ℝ) ^ E ≤ |x| ∧ |x| < (2 : ℝ) ^ (E + 1))
    (hmid : x = ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ (E - (p : ℤ) + 1)) :
    binaryRN p x =
      (if m % 2 = 0 then (m : ℝ) else ((m + 1 : ℤ) : ℝ)) * (2 : ℝ) ^ (E - (p : ℤ) + 1) := by
  have hx : x ≠ 0 := by
    intro hz
    have he := zpow_pos (by norm_num : (0 : ℝ) < 2) E
    rw [hz, abs_zero] at hbinade
    linarith [hbinade.1]
  have hE := binade_unique (binaryExponent_spec hx) hbinade
  have hδ : (2 : ℝ) ^ (E - (p : ℤ) + 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  unfold binaryRN gridSpacing
  rw [ite_eq_right hx, hE, hmid, mul_div_cancel_right₀ _ hδ, nearestEvenInt_tie]
  split_ifs <;> rfl

end
end StableQRReconstruction
