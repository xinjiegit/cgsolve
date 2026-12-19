import RhsEnvelope

/-! The joint coefficient-four scalar comparison, including the favorable RHS
cross term. These lemmas do not assert the still separate substitution theorem. -/
namespace StableQRReconstruction
noncomputable section

theorem joint_envelope_linear {N u K A B η g : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hden : B * u < 1) (ht : 4 * N * u * K < 1)
    (hη : η ≤ A * u / (1 - B * u)) (hg : g ≤ 2 * N * B * u ^ 2 / (1 - B * u))
    (hlin : B + A * K ≤ 4 * N * K) :
    η * K + (1 - 4 * N * u * K) * g * K ≤ 4 * N * u * K := by
  let t := 4 * N * u * K
  have hd : 0 < 1 - B * u := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := ht
  have heta := (le_div_iff₀ hd).mp hη
  have hgg := (le_div_iff₀ hd).mp hg
  have heK := mul_le_mul_of_nonneg_right heta hK
  have hgK := mul_le_mul_of_nonneg_right hgg hK
  have hBu : 0 ≤ B * u := mul_nonneg hB hu
  have hgu : g * K * (1 - B * u) ≤ B * u := by
    have hh := mul_le_mul_of_nonneg_right (show t ≤ 2 by linarith) hBu
    dsimp [t] at hh
    nlinarith only [hgK, hh]
  have hgT := mul_le_mul_of_nonneg_left hgu (show 0 ≤ 1 - t by linarith)
  have hlinu := mul_le_mul_of_nonneg_right hlin hu
  apply (mul_le_mul_iff_left₀ hd).mp
  dsimp [t] at hgT ht1 ⊢
  nlinarith only [heK, hgT, hlinu]

theorem joint_envelope_quadratic {N u K A B η g : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hden : B * u < 1) (ht : 4 * N * u * K < 1)
    (hη : η ≤ A * u / (1 - B * u)) (hg : g ≤ 2 * N * B * u ^ 2 / (1 - B * u))
    (hquad : A + N * B * u * (6 - 8 * N * u * K) ≤ 4 * N) :
    η * K + (1 - 4 * N * u * K) * g * K ≤ 4 * N * u * K := by
  have hd : 0 < 1 - B * u := by linarith
  have heta := (le_div_iff₀ hd).mp hη
  have hgg := (le_div_iff₀ hd).mp hg
  have hgT := mul_le_mul_of_nonneg_left hgg (show 0 ≤ 1 - 4 * N * u * K by linarith)
  have hqu := mul_le_mul_of_nonneg_right hquad hu
  have hmid : η + (1 - 4 * N * u * K) * g ≤ 4 * N * u := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [heta, hgT, hqu]
  have hh := mul_le_mul_of_nonneg_right hmid hK
  nlinarith only [hh]

theorem smallOrder_joint_certificate (D : Input) (hn : D.n < 32) (hcap : D.u ≤ 1 / 1024) :
    envelopeA D + 6 * (D.n : ℝ) * envelopeB D * D.u ≤ 4 * (D.n : ℝ) := by
  let N := (D.n : ℝ)
  have hn2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast D.order_ge_two
  have hn31 : N ≤ 31 := by dsimp [N]; exact_mod_cast (show D.n ≤ 31 by omega)
  have hH := enabledHaarDepth_small D hn
  have hcert : 0 ≤ (31 - N) * (456 * N - 758) := mul_nonneg (by linarith) (by linarith)
  have hB := (envelopeB_pos D).le
  have hh := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 6 * N * envelopeB D by positivity)
  simp only [envelopeA, envelopeB, hH, Nat.cast_zero, add_zero] at hh ⊢
  change (2 * N + 3 / 7) + 6 * N * ((76 * N - 93) / 7) * D.u ≤ 4 * N
  change 6 * N * ((76 * N - 93) / 7) * D.u ≤ 6 * N * ((76 * N - 93) / 7) * (1 / 1024) at hh
  nlinarith only [hh, hcert]

theorem edge_joint_certificate (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn32 : 32 ≤ D.n) (hn33 : D.n ≤ 33) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    envelopeA D + (D.n : ℝ) * envelopeB D * D.u *
      (6 - 8 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) ≤ 4 * (D.n : ℝ) := by
  let N := (D.n : ℝ)
  let K := conditionQuantity D Ainv
  let As := 2 * N + 38 / 7
  let Bs := (76 * N - 93) / 7 + 5
  let U : ℝ := 1 / 1024
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hn32' : (32 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn32
  have hn33' : N ≤ 33 := by dsimp [N]; exact_mod_cast hn33
  have hH : (enabledHaarDepth D : ℝ) ≤ 5 := by exact_mod_cast enabledHaarDepth_edge D hn33
  have hK : 28 / 5 ≤ K := conditionQuantity_lower_28 D Ainv hBA hn32
  have hA : envelopeA D ≤ As := by dsimp [As, N, envelopeA]; linarith
  have hB : envelopeB D ≤ Bs := by dsimp [Bs, N, envelopeB]; linarith
  have hBs : 0 ≤ Bs := by dsimp [Bs]; linarith
  have hfac : 0 ≤ N * D.u * (6 - 8 * N * D.u * K) :=
    mul_nonneg (by positivity) (by change 4 * N * D.u * K < 1 at hsmall; linarith)
  have hBb := mul_le_mul_of_nonneg_right hB hfac
  have hKb := mul_le_mul_of_nonneg_left hK (show 0 ≤ 8 * N ^ 2 * Bs * D.u ^ 2 by positivity)
  have hNu := mul_le_mul hn33' (show U + D.u ≤ 1 / 512 by dsimp [U]; linarith)
    (show 0 ≤ U + D.u by dsimp [U]; positivity) (by norm_num : (0 : ℝ) ≤ 33)
  have hbr : 0 ≤ 6 - (224 / 5) * N * (U + D.u) := by nlinarith only [hNu]
  have hmono : 0 ≤ (U - D.u) * N * Bs * (6 - (224 / 5) * N * (U + D.u)) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [U]; linarith) (by positivity)) hBs) hbr
  have hedge : As + 6 * N * Bs * U - (224 / 5) * N ^ 2 * Bs * U ^ 2 ≤ 4 * N := by
    have hn : D.n = 32 ∨ D.n = 33 := by omega
    rcases hn with hn | hn <;> norm_num [As, Bs, N, U, hn]
  change envelopeA D + N * envelopeB D * D.u * (6 - 8 * N * D.u * K) ≤ 4 * N
  nlinarith only [hA, hBb, hKb, hmono, hedge]

theorem endpoint_joint_allowance (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    totalMatrixAllowance D * conditionQuantity D Ainv +
      (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) * rhsAllowance D * conditionQuantity D Ainv ≤
        4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv := by
  have hd := endpoint_scalar_domains D Ainv hBA hcap hsmall
  have he := matrix_rational_envelope D (by linarith) hd.1
  have hg := rhs_rational_envelope D (by linarith) hd.1 hd.2.1
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hK := conditionQuantity_nonneg D Ainv
  by_cases hn : 34 ≤ D.n
  · exact joint_envelope_linear (by positivity) hu0 hK (envelopeB_pos D).le hd.1 hsmall he hg
      (largeOrder_envelope_comparison D Ainv hBA hn)
  · apply joint_envelope_quadratic hu0 hK hd.1 hsmall he hg
    by_cases hn32 : 32 ≤ D.n
    · exact edge_joint_certificate D Ainv hBA hn32 (by omega) hcap hsmall
    · have hh := smallOrder_joint_certificate D (by omega) hcap
      have hp : 0 ≤ 8 * (D.n : ℝ) ^ 2 * envelopeB D * D.u ^ 2 * conditionQuantity D Ainv := by
        have hB := (envelopeB_pos D).le
        positivity
      nlinarith only [hh, hp]

theorem joint_fraction_comparison {η g K t : ℝ} (_hg : 0 ≤ g) (_hK : 0 ≤ K)
    (ht : t < 1) (hη : η * K < 1) (hj : η * K + (1 - t) * g * K ≤ t) :
    (η * K + g * K) / (1 - η * K) ≤ t / (1 - t) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - η * K) (by linarith : 0 < 1 - t)).mpr
  nlinarith only [hj]

end
end StableQRReconstruction
