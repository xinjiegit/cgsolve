import ScalarBudgets

/-! Endpoint-derived depth, reciprocal-denominator and completion domains.
No numerical domain is added to either original endpoint. -/
namespace StableQRReconstruction
noncomputable section

theorem enabledHaarDepth_small (D : Input) (hn : D.n < 32) : enabledHaarDepth D = 0 := by
  have hb : D.prefixEnabled = false := by
    cases h : D.prefixEnabled
    · rfl
    · have := D.prefix_order h
      omega
  simp only [enabledHaarDepth, hb, Bool.false_eq_true, ↓reduceIte]

theorem enabledHaarDepth_le_log (D : Input) : enabledHaarDepth D ≤ Nat.log 2 D.n := by
  unfold enabledHaarDepth
  split
  · rw [Nat.log2_eq_log_two]
  · exact Nat.zero_le _

theorem dyadic_depth_budget {h : ℕ} (hh : 5 ≤ h) : 16 * h ≤ 2 ^ h + 48 := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hp : 32 ≤ 2 ^ h := by
      calc
        32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    rw [pow_succ]
    omega

theorem enabledHaarDepth_bound (D : Input) : 16 * enabledHaarDepth D ≤ D.n + 48 := by
  by_cases hb : D.prefixEnabled = true
  · have hn := D.prefix_order hb
    have hlog : 5 ≤ Nat.log 2 D.n := Nat.le_log_of_pow_le (by omega) (by norm_num; exact hn)
    have hp := Nat.pow_log_le_self 2 (by omega : D.n ≠ 0)
    have hh := dyadic_depth_budget hlog
    simp only [enabledHaarDepth, hb, ↓reduceIte, Nat.log2_eq_log_two]
    omega
  · unfold enabledHaarDepth
    rw [ite_eq_right hb]
    omega

theorem enabledHaarDepth_bound_real (D : Input) : (enabledHaarDepth D : ℝ) ≤ (D.n : ℝ) / 16 + 3 := by
  have hh : (16 : ℝ) * (enabledHaarDepth D : ℝ) ≤ (D.n : ℝ) + 48 := by
    exact_mod_cast enabledHaarDepth_bound D
  linarith

theorem enabledHaarDepth_edge (D : Input) (hn : D.n ≤ 33) : enabledHaarDepth D ≤ 5 := by
  have hh := (enabledHaarDepth_le_log D).trans (Nat.log_mono_right hn : Nat.log 2 D.n ≤ Nat.log 2 33)
  norm_num [Nat.log] at hh
  exact hh

theorem conditionQuantity_nonneg (D : Input) (Ainv : Mat D.n) : 0 ≤ conditionQuantity D Ainv :=
  mul_nonneg (operatorNorm_nonneg Ainv) (frobeniusNorm_nonneg D.A)

theorem conditionQuantity_lower_28 (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 32 ≤ D.n) : 28 / 5 ≤ conditionQuantity D Ainv := by
  have hn' : (32 : ℝ) ≤ D.n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show 0 ≤ (D.n : ℝ) by positivity)
  have hh : 28 / 5 ≤ Real.sqrt (D.n : ℝ) := by nlinarith [Real.sqrt_nonneg (D.n : ℝ)]
  exact hh.trans (conditionQuantity_lower D Ainv hBA)

theorem conditionQuantity_lower_29 (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 34 ≤ D.n) : 29 / 5 ≤ conditionQuantity D Ainv := by
  have hn' : (34 : ℝ) ≤ D.n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show 0 ≤ (D.n : ℝ) by positivity)
  have hh : 29 / 5 ≤ Real.sqrt (D.n : ℝ) := by nlinarith [Real.sqrt_nonneg (D.n : ℝ)]
  exact hh.trans (conditionQuantity_lower D Ainv hBA)

theorem largeOrder_envelope_comparison (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 34 ≤ D.n) :
    envelopeB D + envelopeA D * conditionQuantity D Ainv ≤ 4 * (D.n : ℝ) * conditionQuantity D Ainv := by
  let K := conditionQuantity D Ainv
  let H := (enabledHaarDepth D : ℝ)
  let N := (D.n : ℝ)
  have hn' : (34 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hK : 29 / 5 ≤ K := conditionQuantity_lower_29 D Ainv hBA hn
  have hH : H ≤ N / 16 + 3 := enabledHaarDepth_bound_real D
  have h1 : 0 ≤ (31 * N / 16 - 24 / 7) * (K - 29 / 5) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 89 * N / 280 - 48 / 5 := by linarith
  have h3 : 0 ≤ (N / 16 + 3 - H) * (K + 1) := mul_nonneg (by linarith) (by linarith)
  change ((76 * N - 93) / 7 + H) + (2 * N + 3 / 7 + H) * K ≤ 4 * N * K
  nlinarith only [h1, h2, h3]

theorem endpoint_scalar_domains (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    envelopeB D * D.u < 1 ∧ envelopeC D * D.u ≤ 3 / 5 ∧
      6 * (D.n : ℝ) * D.u ≤ 1 ∧
      envelopeA D * D.u * conditionQuantity D Ainv + envelopeB D * D.u < 1 := by
  let K := conditionQuantity D Ainv
  let N := (D.n : ℝ)
  let H := (enabledHaarDepth D : ℝ)
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hK0 : 0 ≤ K := conditionQuantity_nonneg D Ainv
  have hNu : 0 ≤ N * D.u := by dsimp [N]; positivity
  have huK : 0 ≤ D.u * K := mul_nonneg hu0 hK0
  have hn2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast D.order_ge_two
  by_cases hn : 32 ≤ D.n
  · have hn' : (32 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
    have hK : 28 / 5 ≤ K := conditionQuantity_lower_28 D Ainv hBA hn
    have hH : H ≤ N / 16 + 3 := enabledHaarDepth_bound_real D
    have hB : envelopeB D ≤ 4 * N * K := by
      change (76 * N - 93) / 7 + H ≤ _
      have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ 4 * N by positivity)
      nlinarith only [hh, hH, hn']
    have hC : envelopeC D ≤ (12 / 5) * N * K := by
      change 12 * N - 20 + H ≤ _
      have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ (12 / 5) * N by positivity)
      nlinarith only [hh, hH, hn']
    have hb := mul_le_mul_of_nonneg_right hB hu0
    have hc := mul_le_mul_of_nonneg_right hC hu0
    have hk := mul_le_mul_of_nonneg_left hK hNu
    refine ⟨by nlinarith only [hb, hsmall], by nlinarith only [hc, hsmall],
      by nlinarith only [hk, hsmall, hNu], ?_⟩
    by_cases hn34 : 34 ≤ D.n
    · have hh := mul_le_mul_of_nonneg_right (largeOrder_envelope_comparison D Ainv hBA hn34) hu0
      nlinarith only [hh, hsmall]
    · have hn33 : D.n ≤ 33 := by omega
      have hn33' : N ≤ 33 := by dsimp only [N]; exact_mod_cast hn33
      have hH5 : H ≤ 5 := by dsimp only [H]; exact_mod_cast enabledHaarDepth_edge D hn33
      have hB350 : envelopeB D ≤ 350 := by unfold envelopeB; dsimp [N, H] at *; linarith
      have hAc : envelopeA D ≤ (5 / 2) * N := by change 2 * N + 3 / 7 + H ≤ _; linarith
      have hBu := mul_le_mul_of_nonneg_right hB350 hu0
      have hAu := mul_le_mul_of_nonneg_right hAc huK
      nlinarith only [hBu, hAu, hcap, hsmall]
  · have hn31 : D.n ≤ 31 := by omega
    have hn31' : N ≤ 31 := by dsimp only [N]; exact_mod_cast hn31
    have hH0 : enabledHaarDepth D = 0 := enabledHaarDepth_small D (by omega)
    have hB : envelopeB D ≤ 2263 / 7 := by simp only [envelopeB, hH0, Nat.cast_zero, add_zero]; dsimp [N] at hn31'; linarith
    have hC : envelopeC D ≤ 352 := by simp only [envelopeC, hH0, Nat.cast_zero, add_zero]; dsimp [N] at hn31'; linarith
    have hA : envelopeA D ≤ (8 / 3) * N := by simp only [envelopeA, hH0, Nat.cast_zero, add_zero]; dsimp [N] at hn2 ⊢; linarith
    have hb := mul_le_mul_of_nonneg_right hB hu0
    have hc := mul_le_mul_of_nonneg_right hC hu0
    have ha := mul_le_mul_of_nonneg_right hA huK
    have hnU := mul_le_mul_of_nonneg_right hn31' hu0
    refine ⟨by nlinarith only [hb, hcap], by nlinarith only [hc, hcap],
      by nlinarith only [hnU, hcap], ?_⟩
    nlinarith only [ha, hb, hcap, hsmall]

theorem totalMatrixAllowance_small_allOrder (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    totalMatrixAllowance D * conditionQuantity D Ainv < 1 := by
  have hd := endpoint_scalar_domains D Ainv hBA hcap hsmall
  have hh := mul_le_mul_of_nonneg_right (matrix_rational_envelope D (by linarith) hd.1)
    (conditionQuantity_nonneg D Ainv)
  have hlt : envelopeA D * D.u / (1 - envelopeB D * D.u) * conditionQuantity D Ainv < 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_one (by linarith : 0 < 1 - envelopeB D * D.u)).mpr
    linarith only [hd.2.2.2]
  exact hh.trans_lt hlt

theorem terminal_completed_allOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) := by
  apply terminal_completed_of_matrixAllowance D k π (by linarith) Ainv hBA hsmall
  have ht := totalMatrixAllowance_small_allOrder D Ainv hBA hcap hsmall
  have hg := matrixGrowthAllowance_nonneg D
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hK := conditionQuantity_nonneg D Ainv
  have hd : 0 < 1 - 3 * D.u := by linarith
  have hh : 0 ≤ substitutionAllowance D * matrixGrowthAllowance D * conditionQuantity D Ainv := by
    unfold substitutionAllowance
    positivity
  unfold totalMatrixAllowance at ht
  nlinarith only [ht, hh]

theorem terminal_completed_largeOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) :=
  terminal_completed_allOrder D k π Ainv hBA (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

end
end StableQRReconstruction
