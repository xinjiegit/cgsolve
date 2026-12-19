import TheoremTarget

/-! Rounding to nearest, ties to even, on the unbounded-exponent binary grid
(Section 2.1). No error oracle is a parameter of the definitions. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def nearestEvenInt (x : ℝ) : ℤ :=
  let m := Int.floor x
  if x - (m : ℝ) < 1 / 2 then m
  else if x - (m : ℝ) = 1 / 2 then
    if m % 2 = 0 then m else m + 1
  else m + 1

def binaryExponent (x : ℝ) : ℤ :=
  if hx : x = 0 then 0
  else Classical.choose (exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num : (1 : ℝ) < 2))

def gridSpacing (p : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (binaryExponent x - (p : ℤ) + 1)

def binaryRN (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (nearestEvenInt (x / gridSpacing p x) : ℝ) * gridSpacing p x

theorem nearestEvenInt_int (m : ℤ) : nearestEvenInt (m : ℝ) = m := by
  simp [nearestEvenInt]

theorem nearestEvenInt_error (x : ℝ) : |(nearestEvenInt x : ℝ) - x| ≤ 1 / 2 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  dsimp only [nearestEvenInt]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem nearestEvenInt_tie (m : ℤ) :
    nearestEvenInt ((m : ℝ) + 1 / 2) = if m % 2 = 0 then m else m + 1 := by
  have hf : Int.floor ((m : ℝ) + 1 / 2) = m := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  dsimp only [nearestEvenInt]
  rw [hf]
  have ht : (m : ℝ) + 1 / 2 - (m : ℝ) = 1 / 2 := by ring
  rw [ht]
  simp only [lt_self_iff_false, ↓reduceIte]

theorem nearestEvenInt_floor_distance (x : ℝ) :
    |(nearestEvenInt x : ℝ) - x| ≤ x - (Int.floor x : ℝ) := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  dsimp only [nearestEvenInt]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem nearestEvenInt_ceil_distance (x : ℝ) :
    |(nearestEvenInt x : ℝ) - x| ≤ (Int.floor x : ℝ) + 1 - x := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  dsimp only [nearestEvenInt]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem nearestEvenInt_optimal (x : ℝ) (m : ℤ) :
    |(nearestEvenInt x : ℝ) - x| ≤ |(m : ℝ) - x| := by
  by_cases hm : m ≤ Int.floor x
  · have hm' : (m : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast hm
    have hd := neg_le_abs ((m : ℝ) - x)
    have he := nearestEvenInt_floor_distance x
    linarith
  · have hm' : (Int.floor x : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show Int.floor x + 1 ≤ m by omega)
    have hd := le_abs_self ((m : ℝ) - x)
    have he := nearestEvenInt_ceil_distance x
    linarith

theorem binaryExponent_spec {x : ℝ} (hx : x ≠ 0) :
    (2 : ℝ) ^ binaryExponent x ≤ |x| ∧ |x| < (2 : ℝ) ^ (binaryExponent x + 1) := by
  simp only [binaryExponent, dite_eq_right hx]
  exact Classical.choose_spec (exists_mem_Ico_zpow (abs_pos.mpr hx)
    (by norm_num : (1 : ℝ) < 2))

theorem binade_unique {x : ℝ} {e f : ℤ}
    (he : (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1))
    (hf : (2 : ℝ) ^ f ≤ |x| ∧ |x| < (2 : ℝ) ^ (f + 1)) : e = f := by
  have hef : e < f + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (he.1.trans_lt hf.2)
  have hfe : f < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (hf.1.trans_lt he.2)
  omega

theorem gridSpacing_pos (p : ℕ) (x : ℝ) : 0 < gridSpacing p x := by
  exact zpow_pos (by norm_num) _

@[simp] theorem binaryRN_zero (p : ℕ) : binaryRN p 0 = 0 := by simp [binaryRN]

theorem binaryRN_exact (p : ℕ) {x : ℝ} (hx : BinaryGridWord p x) : binaryRN p x = x := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, hm⟩
  · exact binaryRN_zero p
  · have hx0 : x ≠ 0 := by
      intro hz
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) e
      simp only [hz, abs_zero] at hlo
      linarith
    have he : binaryExponent x = e := binade_unique (binaryExponent_spec hx0) ⟨hlo, hhi⟩
    have hspace : gridSpacing p x = (2 : ℝ) ^ (e - (p : ℤ) + 1) := by
      simp [gridSpacing, he]
    have hdiv : x / gridSpacing p x = (m : ℝ) := by
      rw [hspace, hm, mul_div_cancel_right₀ _ (ne_of_gt (zpow_pos (by norm_num) _))]
    rw [binaryRN, ite_eq_right hx0, hdiv, nearestEvenInt_int, hspace]
    exact hm.symm

theorem binaryRN_error (p : ℕ) (x : ℝ) :
    |binaryRN p x - x| ≤ binaryUnitRoundoff p * |x| := by
  by_cases hx : x = 0
  · simp [hx]
  have hs := gridSpacing_pos p x
  have hi := nearestEvenInt_error (x / gridSpacing p x)
  have hscaled : |binaryRN p x - x| ≤ gridSpacing p x / 2 := by
    have hid := mul_le_mul_of_nonneg_right hi hs.le
    conv_lhs at hid => rhs; rw [← abs_of_pos hs]
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hs)] at hid
    simpa [binaryRN, hx, mul_comm, div_eq_mul_inv] using hid
  have hpow : gridSpacing p x / 2 =
      binaryUnitRoundoff p * (2 : ℝ) ^ binaryExponent x := by
    unfold gridSpacing binaryUnitRoundoff
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num),
      sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hpow] at hscaled
  exact hscaled.trans (mul_le_mul_of_nonneg_left (binaryExponent_spec hx).1
    (le_of_lt (zpow_pos (by norm_num) _)))

theorem binaryUnitRoundoff_pos (p : ℕ) : 0 < binaryUnitRoundoff p := by
  exact zpow_pos (by norm_num) _

theorem binaryRN_pos (p : ℕ) (hu : binaryUnitRoundoff p < 1) {x : ℝ}
    (hx : 0 < x) : 0 < binaryRN p x := by
  have he := (abs_le.mp (binaryRN_error p x)).1
  rw [abs_of_pos hx] at he
  nlinarith [mul_pos (sub_pos.mpr hu) hx]

theorem binaryRN_nonneg (p : ℕ) (hu : binaryUnitRoundoff p ≤ 1) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ binaryRN p x := by
  have he := (abs_le.mp (binaryRN_error p x)).1
  rw [abs_of_nonneg hx] at he
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hx]

theorem binaryRN_nonpos (p : ℕ) (hu : binaryUnitRoundoff p ≤ 1) {x : ℝ}
    (hx : x ≤ 0) : binaryRN p x ≤ 0 := by
  have he := (abs_le.mp (binaryRN_error p x)).2
  rw [abs_of_nonpos hx] at he
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr hx)]

theorem binaryRN_mul_self_nonneg (p : ℕ) (hu : binaryUnitRoundoff p ≤ 1) (x : ℝ) :
    0 ≤ binaryRN p x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg (binaryRN_nonneg p hu hx) hx
  · exact mul_nonneg_of_nonpos_of_nonpos (binaryRN_nonpos p hu hx) hx

theorem binaryGridWord_zero (p : ℕ) : BinaryGridWord p 0 := Or.inl rfl

theorem binaryGridWord_neg {p : ℕ} {x : ℝ} (hx : BinaryGridWord p x) :
    BinaryGridWord p (-x) := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, hm⟩
  · exact Or.inl (neg_zero)
  · refine Or.inr ⟨e, -m, ?_, ?_, ?_⟩
    · simpa using hlo
    · simpa using hhi
    · rw [Int.cast_neg, neg_mul, hm]

theorem binaryGridWord_scale {p : ℕ} {x : ℝ} (hx : BinaryGridWord p x) (k : ℤ) :
    BinaryGridWord p ((2 : ℝ) ^ k * x) := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, hm⟩
  · exact Or.inl (mul_zero _)
  · have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
    refine Or.inr ⟨k + e, m, ?_, ?_, ?_⟩
    · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), abs_mul, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left hlo hk.le
    · rw [show k + e + 1 = k + (e + 1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), abs_mul, abs_of_pos hk]
      exact mul_lt_mul_of_pos_left hhi hk
    · rw [show k + e - (p : ℤ) + 1 = k + (e - (p : ℤ) + 1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hm]
      ring

/-- A bounded integer significand is on its own binade's grid. This bridges
the set definition of the grid and the existential predicate in TheoremTarget. -/
theorem binaryGridWord_of_significand (p : ℕ) (m e : ℤ)
    (hm : |(m : ℝ)| < (2 : ℝ) ^ p) :
    BinaryGridWord p ((m : ℝ) * (2 : ℝ) ^ e) := by
  let x : ℝ := (m : ℝ) * (2 : ℝ) ^ e
  change BinaryGridWord p x
  by_cases hx : x = 0
  · exact Or.inl hx
  let t := binaryExponent x
  have ht := binaryExponent_spec hx
  have hepos := zpow_pos (by norm_num : (0 : ℝ) < 2) e
  have hbound : |x| < (2 : ℝ) ^ (e + (p : ℤ)) := by
    dsimp only [x]
    rw [abs_mul, abs_of_pos hepos, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    nlinarith [mul_lt_mul_of_pos_right hm hepos]
  have htlt : t < e + (p : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (ht.1.trans_lt hbound)
  let d : ℤ := e - (t - (p : ℤ) + 1)
  have hd : 0 ≤ d := by dsimp [d]; omega
  refine Or.inr ⟨t, m * 2 ^ d.toNat, ht.1, ht.2, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg hd, mul_assoc,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have heq : d + (t - (p : ℤ) + 1) = e := by dsimp [d]; omega
  rw [heq]

theorem binaryGridWord_one {p : ℕ} (hp : 1 ≤ p) : BinaryGridWord p 1 := by
  have hm : |(1 : ℝ)| < (2 : ℝ) ^ p := by
    simpa using (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : p ≠ 0))
  simpa using binaryGridWord_of_significand p 1 0 (by simpa using hm)

theorem binaryRN_word {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : BinaryGridWord p (binaryRN p x) := by
  by_cases hx : x = 0
  · simp only [hx, binaryRN_zero]
    exact binaryGridWord_zero p
  let h := gridSpacing p x
  let y := x / h
  let m := nearestEvenInt y
  have hh : 0 < h := gridSpacing_pos p x
  have hprod : (2 : ℝ) ^ p * h = (2 : ℝ) ^ (binaryExponent x + 1) := by
    dsimp only [h, gridSpacing]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have hy : |y| < (2 : ℝ) ^ p := by
    dsimp only [y]
    rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh, hprod]
    exact (binaryExponent_spec hx).2
  have hmerr : |(m : ℝ) - y| ≤ 1 / 2 := nearestEvenInt_error y
  have hmbound : |(m : ℝ)| < (2 : ℝ) ^ p + 1 := by
    have htri : |(m : ℝ)| ≤ |(m : ℝ) - y| + |y| := by
      simpa only [sub_add_cancel] using abs_add_le ((m : ℝ) - y) y
    linarith
  have hmInt : |m| < (2 : ℤ) ^ p + 1 := by exact_mod_cast hmbound
  have hmle : |(m : ℝ)| ≤ (2 : ℝ) ^ p := by
    exact_mod_cast (show |m| ≤ (2 : ℤ) ^ p by omega)
  have hRN : binaryRN p x = (m : ℝ) * h := by
    rw [binaryRN, ite_eq_right hx]
  rw [hRN]
  by_cases hlt : |(m : ℝ)| < (2 : ℝ) ^ p
  · exact binaryGridWord_of_significand p m (binaryExponent x - (p : ℤ) + 1) hlt
  · have heq : |(m : ℝ)| = (2 : ℝ) ^ p := le_antisymm hmle (le_of_not_gt hlt)
    have hsplit : (m : ℝ) = (2 : ℝ) ^ p ∨ (m : ℝ) = -((2 : ℝ) ^ p) := by
      rcases le_total 0 (m : ℝ) with hmpos | hmneg
      · exact Or.inl (by simpa [abs_of_nonneg hmpos] using heq)
      · exact Or.inr (by rw [abs_of_nonpos hmneg] at heq; linarith)
    have hword : BinaryGridWord p ((2 : ℝ) ^ (binaryExponent x + 1)) := by
      simpa using binaryGridWord_scale (binaryGridWord_one hp) (binaryExponent x + 1)
    rcases hsplit with hmpos | hmneg
    · rw [hmpos, hprod]
      exact hword
    · rw [hmneg, neg_mul, hprod]
      exact binaryGridWord_neg hword

end
end StableQRReconstruction
