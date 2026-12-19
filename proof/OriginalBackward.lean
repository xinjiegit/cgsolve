import GeneralForward

/-!
# Complete-solve backward error in original coordinates

The perturbation below restores `totalMatrixPerturbation`, including transported
compensated-substitution error. It is deliberately not the elimination-only
`originalMatrixPerturbation` from `MatrixAllowance`.

Preparation stores A₀(i,j) = 2^k A(i,π(j)) and restoration returns
x̂(i) = y(π⁻¹(i)). Thus the component definition below is precisely
ΔA = 2^(-k) E P⁻¹, for the same permutation P as the actual program.
All public endpoint hypotheses are the original endpoint premises; completion,
the perturbed equation and error estimates are conclusions, not certificates.
-/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

/-- Exact coordinate restoration for a prepared matrix perturbation. The
pointwise definition fixes the matrix type before scalar multiplication. -/
def restorePreparedMatrixPerturbation {n : ℕ} (k : ℤ)
    (π : Equiv.Perm (Fin n)) (E : Mat n) : Mat n :=
  fun i j => ((2 : ℝ) ^ k)⁻¹ * E i (π.symm j)

/-- Restore both the common scale and original column order of the complete
matrix perturbation, including the actual compensated substitution. -/
def originalTotalMatrixPerturbation (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Mat D.n :=
  restorePreparedMatrixPerturbation k π (totalMatrixPerturbation D k π σ)

theorem originalTotalMatrixPerturbation_apply (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (i j : Fin D.n) :
    originalTotalMatrixPerturbation D k π σ i j =
      (2 : ℝ) ^ (-k) * totalMatrixPerturbation D k π σ i (π.symm j) := by
  change ((2 : ℝ) ^ k)⁻¹ * totalMatrixPerturbation D k π σ i (π.symm j) = _
  rw [zpow_neg]

theorem originalRhsPerturbation_apply (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (i : Fin D.n) :
    originalRhsPerturbation D k π i =
      (2 : ℝ) ^ (-k) * layeredRhsPerturbation D k π i := by
  simp only [originalRhsPerturbation, Pi.smul_apply, smul_eq_mul, zpow_neg]

/-- Exact coordinate change for an arbitrary prepared perturbation. This is a
geometric lemma; the public endpoint below supplies its equation from the
concrete rounded execution rather than taking it as a hypothesis. -/
theorem restore_prepared_perturbed_equation (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (E : Mat D.n) (e y : Vec D.n)
    (hprepared : (physicalHighMatrix (prepare D k π) + E).mulVec y =
      physicalRhs (prepare D k π) + e) :
    (D.A + restorePreparedMatrixPerturbation k π E).mulVec
        (fun i => y (π.symm i)) = D.b + ((2 : ℝ) ^ k)⁻¹ • e := by
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [prepared_physical_matrix, prepared_physical_rhs] at hprepared
  ext i
  have hh := congrFun hprepared i
  change (∑ j, ((2 : ℝ) ^ k * D.A i (π j) + E i j) * y j) =
    (2 : ℝ) ^ k * D.b i + e i at hh
  change (∑ j, (D.A i j + ((2 : ℝ) ^ k)⁻¹ * E i (π.symm j)) * y (π.symm j)) =
    D.b i + ((2 : ℝ) ^ k)⁻¹ * e i
  calc
    _ = ∑ j, (D.A i (π j) + ((2 : ℝ) ^ k)⁻¹ * E i j) * y j := by
      have hp := Equiv.sum_comp π
        (fun j : Fin D.n => (D.A i j + ((2 : ℝ) ^ k)⁻¹ * E i (π.symm j)) * y (π.symm j))
      simpa only [Equiv.symm_apply_apply] using hp.symm
    _ = ((2 : ℝ) ^ k)⁻¹ *
        ∑ j, ((2 : ℝ) ^ k * D.A i (π j) + E i j) * y j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hk]
    _ = _ := by rw [hh]; field_simp [hk]

/-- Frobenius norm is unchanged by restoration of the column permutation and
scales exactly by the inverse preparation factor. -/
theorem originalTotalMatrixPerturbation_norm (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) :
    frobeniusNorm (originalTotalMatrixPerturbation D k π σ) =
      ((2 : ℝ) ^ k)⁻¹ * frobeniusNorm (totalMatrixPerturbation D k π σ) := by
  calc
    _ = |((2 : ℝ) ^ k)⁻¹| *
        frobeniusNorm (fun i j => totalMatrixPerturbation D k π σ i (π.symm j)) :=
      frobeniusNorm_smul (((2 : ℝ) ^ k)⁻¹)
        (fun i j => totalMatrixPerturbation D k π σ i (π.symm j))
    _ = _ := by
      rw [frobeniusNorm_column_permute,
        abs_of_pos (inv_pos.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) k))]

/-- The actual complete-solve returned vector satisfies the total perturbed
system in the original coordinates, with relative Frobenius/Euclidean bounds.
`Input` already includes n ≥ 2 and the permitted complete-Haar policy. -/
theorem actual_original_perturbation_allOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) ∧
    (D.A + originalTotalMatrixPerturbation D k π σ).mulVec
      (generalSolution D k π σ) = D.b + originalRhsPerturbation D k π ∧
    frobeniusNorm (originalTotalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm D.A ∧
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b := by
  have hs := actual_prepared_perturbation_allOrder D k π σ Ainv hBA hcap hsmall
  refine ⟨hs.1, ?_, ?_, original_rhs_allowance_allOrder D k π hcap⟩
  · exact restore_prepared_perturbed_equation D k π
      (totalMatrixPerturbation D k π σ) (layeredRhsPerturbation D k π)
      (triangularSolve (D.q + 2) (terminalState D k π) σ) hs.2.1
  · have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hs.2.2.1
      (inv_pos.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) k)).le
    rw [prepared_physical_matrix, prepared_frobeniusNorm] at hh
    rw [originalTotalMatrixPerturbation_norm]
    calc
      _ ≤ ((2 : ℝ) ^ k)⁻¹ *
          (totalMatrixAllowance D * ((2 : ℝ) ^ k * frobeniusNorm D.A)) := hh
      _ = _ := by field_simp [hk]

/-- Large-order complete-solve backward endpoint: the precision bound is
proved from n ≥ 32 and 4nuK < 1, not added as an independent assumption. -/
theorem actual_original_perturbation_largeOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) ∧
    (D.A + originalTotalMatrixPerturbation D k π σ).mulVec
      (generalSolution D k π σ) = D.b + originalRhsPerturbation D k π ∧
    frobeniusNorm (originalTotalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm D.A ∧
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b :=
  actual_original_perturbation_allOrder D k π σ Ainv hBA
    (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

/-- The manuscript's explicit a,d,H envelopes, together with the actual
original-coordinate total backward equation and complete-solve bounds.
Here a=`envelopeA`, d=`envelopeB`, H=`enabledHaarDepth`, η=`totalMatrixAllowance`
and g=`rhsAllowance`; none is an arbitrary backward-error certificate. -/
theorem actual_original_backward_error_allOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) ∧
    (D.A + originalTotalMatrixPerturbation D k π σ).mulVec
      (generalSolution D k π σ) = D.b + originalRhsPerturbation D k π ∧
    frobeniusNorm (originalTotalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm D.A ∧
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b ∧
    0 < 1 - envelopeB D * D.u ∧
    totalMatrixAllowance D ≤ envelopeA D * D.u / (1 - envelopeB D * D.u) ∧
    rhsAllowance D ≤ 2 * (D.n : ℝ) * envelopeB D * D.u ^ 2 / (1 - envelopeB D * D.u) := by
  have hs := actual_original_perturbation_allOrder D k π σ Ainv hBA hcap hsmall
  have hd := endpoint_scalar_domains D Ainv hBA hcap hsmall
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, by linarith only [hd.1],
    matrix_rational_envelope D (by linarith) hd.1,
    rhs_rational_envelope D (by linarith) hd.1 hd.2.1⟩

theorem actual_original_backward_error_largeOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) ∧
    (D.A + originalTotalMatrixPerturbation D k π σ).mulVec
      (generalSolution D k π σ) = D.b + originalRhsPerturbation D k π ∧
    frobeniusNorm (originalTotalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm D.A ∧
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b ∧
    0 < 1 - envelopeB D * D.u ∧
    totalMatrixAllowance D ≤ envelopeA D * D.u / (1 - envelopeB D * D.u) ∧
    rhsAllowance D ≤ 2 * (D.n : ℝ) * envelopeB D * D.u ^ 2 / (1 - envelopeB D * D.u) :=
  actual_original_backward_error_allOrder D k π σ Ainv hBA
    (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

/-- Coefficient four derived through the newly restored total backward
system, on the same computed vector and under the old all-order hypotheses.
This makes the original-coordinate backward-to-forward chain explicit without
changing or replacing either previously checked endpoint. -/
theorem general_original_forward_allOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) /
      euclideanNorm (Ainv.mulVec D.b) ≤
      (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
        (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) := by
  have hs := actual_original_perturbation_allOrder D k π σ Ainv hBA hcap hsmall
  have hηsmall := totalMatrixAllowance_small_allOrder D Ainv hBA hcap hsmall
  have hforward := perturbed_system_forward_bound D.A Ainv
    (originalTotalMatrixPerturbation D k π σ) D.b (originalRhsPerturbation D k π)
    (generalSolution D k π σ) hBA hAB hb
    (totalMatrixAllowance_nonneg D (by linarith)) (rhsAllowance_nonneg D)
    hs.2.1 hs.2.2.1 hs.2.2.2 hηsmall
  exact hforward.trans (joint_fraction_comparison (rhsAllowance_nonneg D)
    (conditionQuantity_nonneg D Ainv) hsmall hηsmall
    (endpoint_joint_allowance D Ainv hBA hcap hsmall))

theorem general_original_forward_largeOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) /
      euclideanNorm (Ainv.mulVec D.b) ≤
      (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
        (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) :=
  general_original_forward_allOrder D k π σ Ainv hAB hBA hb
    (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

end
end StableQRReconstruction
