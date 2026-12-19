import ScalarDomains

/-! The second rational envelope of Lemma 4.3, retaining arbitrary Haar depth. -/
namespace StableQRReconstruction
noncomputable section

theorem rhsAllowance_nonneg (D : Input) : 0 ≤ rhsAllowance D := by
  have hu : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  unfold rhsAllowance
  positivity

theorem rhs_factor_budget (D : Input) (hu : D.u < 1) :
    let a := 1 / (1 - D.u) ^ 2
    let V := a ^ 2 * (1 + D.u) ^ 2
    let P := (1 + D.u) ^ enabledHaarDepth D
    (1 - envelopeC D * D.u) * (a ^ 2 * V ^ (2 * D.n - 3 - 1) * P) ≤ 1 := by
  let a := 1 / (1 - D.u) ^ 2
  let V := a ^ 2 * (1 + D.u) ^ 2
  let P := (1 + D.u) ^ enabledHaarDepth D
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hup : 0 < 1 - D.u := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have haeq : (1 / (1 - D.u)) ^ 4 = a ^ 2 := by simp only [a, one_div, inv_pow, ← pow_mul]
  have haB : (1 - 4 * D.u) * a ^ 2 ≤ 1 := by
    have hh := reciprocal_budget_pow hu0 (by norm_num : (0 : ℝ) ≤ 1)
      (show 0 ≤ 1 / (1 - D.u) by positivity) (inv_one_sub_budget hu) 4
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    rwa [haeq] at hh
  have hb2 : (1 - 2 * D.u) * (1 + D.u) ^ 2 ≤ 1 := by
    have hh := reciprocal_budget_pow hu0 (by norm_num : (0 : ℝ) ≤ 1)
      (show 0 ≤ 1 + D.u by positivity) (by simpa only [one_mul] using (one_add_budget (u := D.u) (c := 1))) 2
    simpa only [Nat.cast_ofNat, mul_one, one_mul] using hh
  have hvB : (1 - 6 * D.u) * V ≤ 1 := by
    have hh := reciprocal_budget_mul hu0 (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2)
      (sq_nonneg a) (sq_nonneg (1 + D.u)) haB hb2
    norm_num only at hh
    exact hh
  have hpB : (1 - (H : ℝ) * D.u) * P ≤ 1 := prefix_product_bound hu0 H
  have hvPow := reciprocal_budget_pow hu0 (by norm_num : (0 : ℝ) ≤ 6) hV hvB (L - 1)
  have hbase := reciprocal_budget_mul hu0 (by norm_num : (0 : ℝ) ≤ 4)
    (show 0 ≤ ((L - 1 : ℕ) : ℝ) * 6 by positivity)
    (sq_nonneg a) (pow_nonneg hV _) haB hvPow
  have hfull := reciprocal_budget_mul hu0
    (show 0 ≤ 4 + ((L - 1 : ℕ) : ℝ) * 6 by positivity)
    (show 0 ≤ (H : ℝ) by positivity) (show 0 ≤ a ^ 2 * V ^ (L - 1) by positivity) hP hbase hpB
  have hc : 4 + ((L - 1 : ℕ) : ℝ) * 6 + (H : ℝ) = envelopeC D := by
    dsimp [L, H, envelopeC]
    rw [layer_count_pred_cast]
    ring
  rwa [hc] at hfull

theorem rhs_quadratic_bound {u L : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 12) (hL : 0 ≤ L) :
    (2 + u) * L + (2 + u) ^ 2 * (1 + u) * L * (L + 1) / 2 ≤
      (12 / 5) * L ^ 2 + (9 / 2) * L := by
  have h1 : 2 + u ≤ 21 / 10 := by linarith
  have h2 : (2 + u) ^ 2 * (1 + u) ≤ 24 / 5 := by
    calc
      _ ≤ (2 + (1 / 12 : ℝ)) ^ 2 * (1 + 1 / 12) := by gcongr
      _ ≤ 24 / 5 := by norm_num
  have hh1 := mul_le_mul_of_nonneg_right h1 hL
  have hh2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L * (L + 1) / 2 by positivity)
  nlinarith only [hh1, hh2]

theorem rhs_rational_envelope (D : Input) (hu : D.u ≤ 1 / 12)
    (hB : envelopeB D * D.u < 1) (hC : envelopeC D * D.u ≤ 3 / 5) :
    rhsAllowance D ≤ 2 * (D.n : ℝ) * envelopeB D * D.u ^ 2 / (1 - envelopeB D * D.u) := by
  let N := (D.n : ℝ)
  let H := (enabledHaarDepth D : ℝ)
  let L := ((2 * D.n - 3 : ℕ) : ℝ)
  let P := (1 + D.u) ^ enabledHaarDepth D
  let a := 1 / (1 - D.u) ^ 2
  let V := a ^ 2 * (1 + D.u) ^ 2
  let F := a ^ 2 * V ^ (2 * D.n - 3 - 1) * P
  let T := (2 + D.u) * L + (2 + D.u) ^ 2 * (1 + D.u) * L * (L + 1) / 2
  let poly := (12 / 5) * L ^ 2 + (9 / 2) * L
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hn2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast D.order_ge_two
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hF0 : 0 ≤ F := by dsimp [F, a, V, P]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hBC : 8 * envelopeC D - 7 * envelopeB D ≤ (5 / 3) * envelopeC D := by
    change 8 * (12 * N - 20 + H) - 7 * ((76 * N - 93) / 7 + H) ≤ (5 / 3) * (12 * N - 20 + H)
    linarith
  have hcross : 7 * (1 - envelopeB D * D.u) ≤ 8 * (1 - envelopeC D * D.u) := by
    have hh := mul_le_mul_of_nonneg_right hBC hu0
    nlinarith only [hh, hC]
  have hf := rhs_factor_budget D (by linarith)
  change (1 - envelopeC D * D.u) * F ≤ 1 at hf
  have hfB : (1 - envelopeB D * D.u) * F ≤ 8 / 7 := by
    have hh := mul_le_mul_of_nonneg_right hcross hF0
    nlinarith only [hh, hf]
  have hHB : H ≤ envelopeB D := by
    change H ≤ (76 * N - 93) / 7 + H
    linarith
  have hpB := reciprocal_budget_mono hu0 hP0 hHB (prefix_product_bound hu0 (enabledHaarDepth D))
  have hT : T ≤ poly := rhs_quadratic_bound hu0 hu hL0
  have hterm := mul_le_mul hfB hT hT0 (by norm_num : (0 : ℝ) ≤ 8 / 7)
  have hprefix := mul_le_mul_of_nonneg_left hpB (show 0 ≤ 20 * H by positivity)
  have hpoly : 20 * H + (8 / 7) * poly ≤ 2 * N * envelopeB D := by
    have hsupport : H = 0 ∨ 10 ≤ N := by
      by_cases hb : D.prefixEnabled = true
      · right
        have hh : (32 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast D.prefix_order hb
        linarith
      · left
        dsimp [H, enabledHaarDepth]
        rw [ite_eq_right hb]
        norm_num
    have hh : 0 ≤ (2 * N - 20) * H := by
      rcases hsupport with h0 | h10
      · rw [h0, mul_zero]
      · exact mul_nonneg (by linarith) hH0
    have hcert : 0 ≤ (376 * (N - 2) ^ 2 + 1366 * (N - 2) + 904) / 35 + (2 * N - 20) * H := by
      have hs := sq_nonneg (N - 2)
      linarith
    have hL : L = 2 * N - 3 := layer_count_cast D
    dsimp [poly]
    rw [hL]
    change 20 * H + 8 / 7 * (12 / 5 * (2 * N - 3) ^ 2 + 9 / 2 * (2 * N - 3)) ≤
      2 * N * ((76 * N - 93) / 7 + H)
    nlinarith only [hcert]
  have hid : rhsAllowance D = D.u ^ 2 * (20 * H * P + F * T) := by
    dsimp [rhsAllowance, H, P, F, T, L, a, V]
    ring
  apply (le_div_iff₀ (by linarith : 0 < 1 - envelopeB D * D.u)).mpr
  rw [hid]
  have hh : (1 - envelopeB D * D.u) * (20 * H * P + F * T) ≤ 2 * N * envelopeB D := by
    nlinarith only [hterm, hprefix, hpoly]
  have hu2 := mul_le_mul_of_nonneg_left hh (sq_nonneg D.u)
  dsimp only [N] at hu2
  nlinarith only [hu2]

end
end StableQRReconstruction
