import MatrixCompletion

/-! Positive reciprocal-budget arithmetic and the first rational envelope of
Lemma 4.3. All budgets are proved for the explicit allowance expressions. -/
namespace StableQRReconstruction
noncomputable section

theorem reciprocal_budget_mul {u r s X Y : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : (1 - r * u) * X ≤ 1) (hy : (1 - s * u) * Y ≤ 1) :
    (1 - (r + s) * u) * (X * Y) ≤ 1 := by
  by_cases h : (r + s) * u < 1
  · have hrp : 0 ≤ 1 - r * u := by nlinarith only [h, mul_nonneg hs hu]
    have hsp : 0 ≤ 1 - s * u := by nlinarith only [h, mul_nonneg hr hu]
    have hp := mul_le_mul hx hy (mul_nonneg hsp hY) (by norm_num : (0 : ℝ) ≤ 1)
    have hc : 0 ≤ r * s * u ^ 2 * X * Y := by positivity
    nlinarith only [hp, hc]
  · have hh := mul_nonpos_of_nonpos_of_nonneg (show 1 - (r + s) * u ≤ 0 by linarith)
      (mul_nonneg hX hY)
    linarith

theorem reciprocal_budget_pow {u r X : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hX : 0 ≤ X) (hx : (1 - r * u) * X ≤ 1) (m : ℕ) :
    (1 - ((m : ℝ) * r) * u) * X ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := reciprocal_budget_mul hu (show 0 ≤ (m : ℝ) * r by positivity) hr
      (pow_nonneg hX m) hX ih hx
    rw [Nat.cast_succ, pow_succ]
    nlinarith only [hh]

theorem reciprocal_budget_mono {u r s X : ℝ} (hu : 0 ≤ u) (hX : 0 ≤ X)
    (hrs : r ≤ s) (hx : (1 - r * u) * X ≤ 1) : (1 - s * u) * X ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrs hu) hX
  nlinarith only [hh, hx]

theorem reciprocal_budget_bound {u r X : ℝ} (hr : r * u < 1)
    (hx : (1 - r * u) * X ≤ 1) : X ≤ 1 / (1 - r * u) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [hx]

theorem inv_one_sub_budget {u : ℝ} (hu : u < 1) :
    (1 - 1 * u) * (1 / (1 - u)) ≤ 1 := by
  have hh : 1 - u ≠ 0 := by linarith
  simp only [one_mul, one_div, mul_inv_cancel₀ hh, le_refl]

theorem one_add_budget {u c : ℝ} : (1 - c * u) * (1 + c * u) ≤ 1 := by
  nlinarith only [sq_nonneg (c * u)]

def envelopeA (D : Input) : ℝ := 2 * (D.n : ℝ) + 3 / 7 + (enabledHaarDepth D : ℝ)
def envelopeB (D : Input) : ℝ := (76 * (D.n : ℝ) - 93) / 7 + (enabledHaarDepth D : ℝ)
def envelopeC (D : Input) : ℝ := 12 * (D.n : ℝ) - 20 + (enabledHaarDepth D : ℝ)
def substitutionAllowance (D : Input) : ℝ := 3 * D.u / (1 - 3 * D.u)
def totalMatrixAllowance (D : Input) : ℝ := matrixAllowance D + substitutionAllowance D * matrixGrowthAllowance D

theorem layer_count_cast (D : Input) : ((2 * D.n - 3 : ℕ) : ℝ) = 2 * (D.n : ℝ) - 3 := by
  rw [Nat.cast_sub (by have := D.order_ge_two; omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]

theorem layer_count_pred_cast (D : Input) : ((2 * D.n - 3 - 1 : ℕ) : ℝ) = 2 * (D.n : ℝ) - 4 := by
  rw [Nat.cast_sub (by have := D.order_ge_two; omega), layer_count_cast, Nat.cast_one]
  ring

theorem envelopeB_pos (D : Input) : 0 < envelopeB D := by
  have hn : (2 : ℝ) ≤ D.n := by exact_mod_cast D.order_ge_two
  have hH : 0 ≤ (enabledHaarDepth D : ℝ) := by positivity
  unfold envelopeB
  linarith

theorem matrix_factor_budgets (D : Input) (hu : D.u < 1 / 3) :
    let a := 1 / (1 - D.u) ^ 2
    let W := a ^ 2 * (1 + 10 / 7 * D.u)
    let P := (1 + D.u) ^ enabledHaarDepth D
    (1 - envelopeB D * D.u) * (a ^ 2 * W ^ (2 * D.n - 3 - 1) * P) ≤ 1 ∧
    (1 - envelopeB D * D.u) * (matrixGrowthAllowance D / (1 - 3 * D.u)) ≤ 1 := by
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  let P := (1 + D.u) ^ enabledHaarDepth D
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hup : 0 < 1 - D.u := by linarith
  have haeq : (1 / (1 - D.u)) ^ 4 = a ^ 2 := by simp only [a, one_div, inv_pow, ← pow_mul]
  have haB : (1 - 4 * D.u) * a ^ 2 ≤ 1 := by
    have hh := reciprocal_budget_pow hu0 (by norm_num : (0 : ℝ) ≤ 1)
      (show 0 ≤ 1 / (1 - D.u) by positivity) (inv_one_sub_budget (by linarith : D.u < 1)) 4
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    rwa [haeq] at hh
  have hwB : (1 - (38 / 7) * D.u) * W ≤ 1 := by
    have hh := reciprocal_budget_mul hu0 (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 10 / 7)
      (sq_nonneg a) (show 0 ≤ 1 + 10 / 7 * D.u by positivity) haB (one_add_budget (u := D.u) (c := 10 / 7))
    norm_num only at hh
    exact hh
  have hpB : (1 - (H : ℝ) * D.u) * P ≤ 1 := prefix_product_bound hu0 H
  have hwPow := reciprocal_budget_pow hu0 (by norm_num : (0 : ℝ) ≤ 38 / 7) hW hwB
  have hbase := reciprocal_budget_mul hu0 (by norm_num : (0 : ℝ) ≤ 4)
    (show 0 ≤ ((L - 1 : ℕ) : ℝ) * (38 / 7) by positivity)
    (sq_nonneg a) (pow_nonneg hW _) haB (hwPow (L - 1))
  have hfull := reciprocal_budget_mul hu0
    (show 0 ≤ 4 + ((L - 1 : ℕ) : ℝ) * (38 / 7) by positivity)
    (show 0 ≤ (H : ℝ) by positivity) (show 0 ≤ a ^ 2 * W ^ (L - 1) by positivity) hP hbase hpB
  constructor
  · apply reciprocal_budget_mono hu0 (by positivity) _ hfull
    dsimp [L, H, envelopeB]
    rw [layer_count_pred_cast]
    linarith
  · have h3 : 3 * D.u < 1 := by linarith
    have hgB := reciprocal_budget_mul hu0 (show 0 ≤ (L : ℝ) * (38 / 7) by positivity)
      (show 0 ≤ (H : ℝ) by positivity) (pow_nonneg hW L) hP (hwPow L) hpB
    have hiB : (1 - 3 * D.u) * (1 / (1 - 3 * D.u)) ≤ 1 := by
      have hh : 1 - 3 * D.u ≠ 0 := by linarith
      simp [hh]
    have hh := reciprocal_budget_mul hu0
      (show 0 ≤ (L : ℝ) * (38 / 7) + (H : ℝ) by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      (show 0 ≤ W ^ L * P by positivity) (show 0 ≤ 1 / (1 - 3 * D.u) by positivity) hgB hiB
    have hb : (L : ℝ) * (38 / 7) + (H : ℝ) + 3 = envelopeB D := by
      dsimp [L, H, envelopeB]
      rw [layer_count_cast]
      ring
    rw [hb] at hh
    simpa only [matrixGrowthAllowance, W, L, P, a, div_eq_mul_inv, one_mul] using hh

theorem totalMatrixAllowance_nonneg (D : Input) (hu : D.u < 1 / 3) :
    0 ≤ totalMatrixAllowance D := by
  have hM := matrixAllowance_nonneg D
  have hG := matrixGrowthAllowance_nonneg D
  have hu0 := (binaryUnitRoundoff_pos (D.q + 2)).le
  have hd : 0 < 1 - 3 * D.u := by linarith
  unfold totalMatrixAllowance substitutionAllowance
  exact add_nonneg hM (mul_nonneg (by change 0 ≤ 3 * binaryUnitRoundoff (D.q + 2) / (1 - 3 * D.u); positivity) hG)

theorem matrix_rational_envelope (D : Input) (hu : D.u < 1 / 3)
    (hB : envelopeB D * D.u < 1) :
    totalMatrixAllowance D ≤ envelopeA D * D.u / (1 - envelopeB D * D.u) := by
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  let F := a ^ 2 * W ^ (L - 1) * (1 + D.u) ^ H
  let C := (L : ℝ) + 3 / 7 + (H : ℝ)
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hf := reciprocal_budget_bound hB (matrix_factor_budgets D hu).1
  have hg := reciprocal_budget_bound hB (matrix_factor_budgets D hu).2
  change F ≤ 1 / (1 - envelopeB D * D.u) at hf
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ C * D.u by dsimp [C]; positivity)
  have hs := mul_le_mul_of_nonneg_left hg (show 0 ≤ 3 * D.u by positivity)
  have hA : C + 3 = envelopeA D := by
    dsimp [C, L, H, envelopeA]
    rw [layer_count_cast]
    ring
  have he : totalMatrixAllowance D = C * D.u * F +
      3 * D.u * (matrixGrowthAllowance D / (1 - 3 * D.u)) := by
    dsimp [totalMatrixAllowance, matrixAllowance, substitutionAllowance, C, F, L, H, a, W]
    ring
  rw [he, ← hA]
  simp only [div_eq_mul_inv, one_mul] at hm hs ⊢
  nlinarith only [hm, hs]

end
end StableQRReconstruction
