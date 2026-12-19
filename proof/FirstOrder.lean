import OriginalBackward

/-!
# First-order forward error

A corollary of the backward-error theorem for the solver without Haar preprocessing
(Theorem 1 of the paper): the forward error is at most `(2n + 3/7) u K` to first order,
with an explicit second-order remainder `100 n² u² K²`, whenever `32 n u K ≤ 1`;
since `2n + 3/7 ≤ 3n`, also at most `3 n u K + 100 n² u² K²`.
-/
namespace StableQRReconstruction
noncomputable section

/-- Scalar step: the explicit backward-error envelopes give a first-order forward bound
with an explicit second-order remainder. -/
theorem firstOrder_scalar {N u K η g : ℝ} (hN : 2 ≤ N) (hu : 0 < u) (hK : 1 ≤ K)
    (hx : 32 * N * u * K ≤ 1) (hη0 : 0 ≤ η) (hg0 : 0 ≤ g)
    (hdu : (76 * N - 93) / 7 * u < 1)
    (hη : η ≤ (2 * N + 3 / 7) * u / (1 - (76 * N - 93) / 7 * u))
    (hg : g ≤ 2 * N * ((76 * N - 93) / 7) * u ^ 2 / (1 - (76 * N - 93) / 7 * u)) :
    (η * K + g * K) / (1 - η * K) ≤
      (2 * N + 3 / 7) * u * K + 100 * N ^ 2 * u ^ 2 * K ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hN0 : 0 < N := by linarith
  have hδpos : 0 < 1 - (76 * N - 93) / 7 * u := by linarith
  -- abbreviations: δ = d u, x = n u K, y = (2n + 3/7) u K, s = η K, t = g K
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (76 * N - 93) / 7 * u := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = N * u * K := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = (2 * N + 3 / 7) * u * K := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = η * K := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = g * K := ⟨_, rfl⟩
  rw [← hδ] at hδpos hη hg
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have hx32 : x ≤ 1 / 32 := by rw [hxd]; linarith
  have hδ0 : 0 ≤ δ := by
    rw [hδ]; exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) hu.le
  have hNu : N * u ≤ x := by
    rw [hxd]; exact le_mul_of_one_le_right (mul_nonneg hN0.le hu.le) hK
  have hδx : δ ≤ 76 / 7 * x := by rw [hδ]; linarith [hNu, hu]
  have hδ1 : 37 / 56 ≤ 1 - δ := by linarith
  have hyx : y ≤ 31 / 14 * x := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hN) hu.le) hK0
    rw [hyd, hxd]; linarith
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hs0 : 0 ≤ s := by rw [hsd]; positivity
  have ht0 : 0 ≤ t := by rw [htd]; positivity
  -- s (1 - δ) ≤ y and t (1 - δ) ≤ 2 δ x
  have hs1 : s * (1 - δ) ≤ y := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hδpos).mp hη) hK0
    rw [hsd, hyd]; linarith
  have ht1 : t * (1 - δ) ≤ 2 * δ * x := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hδpos).mp hg) hK0
    have he : 2 * N * ((76 * N - 93) / 7) * u ^ 2 * K = 2 * δ * x := by rw [hδ, hxd]; ring
    rw [htd]; linarith
  -- first-order and second-order pieces
  have hsx : s ≤ 124 / 37 * x := by
    have h := mul_le_mul_of_nonneg_left hδ1 hs0
    linarith
  have hsy : s - y ≤ s * δ := by linarith
  have hsδ : s * δ ≤ 124 / 37 * x * (76 / 7 * x) :=
    mul_le_mul hsx hδx hδ0 (by positivity)
  have htx : t ≤ 8512 / 259 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hδ1 ht0
    have h2 : 2 * δ * x ≤ 2 * (76 / 7 * x) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδx (by norm_num)) hx0
    linarith
  have hys : y * s ≤ 31 / 14 * x * (124 / 37 * x) := mul_le_mul hyx hsx hs0 (by positivity)
  have hxs : x ^ 2 * s ≤ x ^ 2 * (124 / 37 * (1 / 32)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hgoal : s + t ≤ (y + 100 * x ^ 2) * (1 - s) := by linarith
  have hx2 : 100 * N ^ 2 * u ^ 2 * K ^ 2 = 100 * x ^ 2 := by rw [hxd]; ring
  rw [hx2, ← hyd, ← hsd, ← htd, div_le_iff₀ (by linarith)]
  exact hgoal

/-- **First-order forward error** (Theorem 1 without Haar preprocessing, `D.prefixEnabled = false`).
Under the hypotheses of Theorem 1 and `32 n u K ≤ 1`, the relative forward error is at most
`(2n + 3/7) u K + 100 n² u² K²`. -/
theorem general_original_forward_firstOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hcase : 32 ≤ D.n ∨ D.u ≤ 1 / 1024)
    (hD : D.prefixEnabled = false)
    (hx : 32 * (D.n : ℝ) * D.u * conditionQuantity D Ainv ≤ 1) :
    euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) /
      euclideanNorm (Ainv.mulVec D.b) ≤
      (2 * (D.n : ℝ) + 3 / 7) * D.u * conditionQuantity D Ainv +
        100 * (D.n : ℝ) ^ 2 * D.u ^ 2 * conditionQuantity D Ainv ^ 2 := by
  have hu : 0 < D.u := binaryUnitRoundoff_pos _
  have hK0 := conditionQuantity_nonneg D Ainv
  have hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1 := by nlinarith
  have hcap : D.u ≤ 1 / 1024 :=
    hcase.elim (fun hn => largeOrder_binary_edge D Ainv hBA hn hsmall) id
  have hs := actual_original_perturbation_allOrder D k π σ Ainv hBA hcap hsmall
  have hηsmall := totalMatrixAllowance_small_allOrder D Ainv hBA hcap hsmall
  have hforward := perturbed_system_forward_bound D.A Ainv
    (originalTotalMatrixPerturbation D k π σ) D.b (originalRhsPerturbation D k π)
    (generalSolution D k π σ) hBA hAB hb
    (totalMatrixAllowance_nonneg D (by linarith)) (rhsAllowance_nonneg D)
    hs.2.1 hs.2.2.1 hs.2.2.2 hηsmall
  have hd := endpoint_scalar_domains D Ainv hBA hcap hsmall
  have hη := matrix_rational_envelope D (by linarith) hd.1
  have hg := rhs_rational_envelope D (by linarith) hd.1 hd.2.1
  have hA : envelopeA D = 2 * (D.n : ℝ) + 3 / 7 := by
    simp [envelopeA, enabledHaarDepth, hD]
  have hB : envelopeB D = (76 * (D.n : ℝ) - 93) / 7 := by
    simp [envelopeB, enabledHaarDepth, hD]
  rw [hA, hB] at hη
  rw [hB] at hg
  have hdu : (76 * (D.n : ℝ) - 93) / 7 * D.u < 1 := by rw [← hB]; exact hd.1
  have hN : (2 : ℝ) ≤ D.n := by exact_mod_cast D.order_ge_two
  have hK1 : 1 ≤ conditionQuantity D Ainv :=
    (Real.one_le_sqrt.mpr (by linarith)).trans (conditionQuantity_lower D Ainv hBA)
  exact hforward.trans (firstOrder_scalar hN hu hK1 hx
    (totalMatrixAllowance_nonneg D (by linarith)) (rhsAllowance_nonneg D) hdu hη hg)

/-- **First-order forward error, clean constant**: since `2n + 3/7 ≤ 3n`, the forward error is
at most `3 n u K + 100 n² u² K²` under the same hypotheses (Corollary 1 of the paper). -/
theorem general_original_forward_firstOrder_three (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hcase : 32 ≤ D.n ∨ D.u ≤ 1 / 1024)
    (hD : D.prefixEnabled = false)
    (hx : 32 * (D.n : ℝ) * D.u * conditionQuantity D Ainv ≤ 1) :
    euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) /
      euclideanNorm (Ainv.mulVec D.b) ≤
      3 * (D.n : ℝ) * D.u * conditionQuantity D Ainv +
        100 * (D.n : ℝ) ^ 2 * D.u ^ 2 * conditionQuantity D Ainv ^ 2 := by
  have h := general_original_forward_firstOrder D k π σ Ainv hAB hBA hb hcase hD hx
  have hu : 0 < D.u := binaryUnitRoundoff_pos _
  have hK0 := conditionQuantity_nonneg D Ainv
  have hN : (2 : ℝ) ≤ D.n := by exact_mod_cast D.order_ge_two
  have hc : (2 * (D.n : ℝ) + 3 / 7) * D.u * conditionQuantity D Ainv ≤
      3 * (D.n : ℝ) * D.u * conditionQuantity D Ainv :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu.le) hK0
  linarith

end
end StableQRReconstruction
