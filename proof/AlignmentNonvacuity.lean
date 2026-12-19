import OriginalBackward
import ManuscriptScalar

/-! Concrete nonvacuity checks for the additive manuscript-alignment endpoints.
The instance is a 32-by-32 identity matrix, p=24, all-ones RHS, disabled Haar,
zero maintenance shifts, exact common scale k=0 and identity column permutation.
Every conditioning/domain fact is proved below. No solver-completion or final
error certificate is supplied to any endpoint. This does not execute native C++.
-/
namespace StableQRReconstruction.ManuscriptExamples
noncomputable section

abbrev identityInput : Input where
  n := 32
  q := 22
  A := 1
  b := fun _ => 1
  prefixEnabled := false
  ct := fun _ => 0
  cb := fun _ => 0
  order_ge_two := by decide
  matrix_words := by
    intro i j
    by_cases h : i = j
    · simpa [Matrix.one_apply, h] using (binaryGridWord_one (p := 24) (by decide))
    · simpa [Matrix.one_apply, h] using (binaryGridWord_zero 24)
  rhs_words := by intro i; exact binaryGridWord_one (by decide)
  prefix_order := by intro h; cases h

def noSkips : SkipZero := fun _ _ => false

theorem identity_frobenius_square : frobeniusNorm (1 : Mat 32) ^ 2 = 32 := by
  rw [frobeniusNorm_sq]
  simp [Matrix.one_apply]

theorem identity_condition_bound : conditionQuantity identityInput (1 : Mat 32) ≤ 32 := by
  change operatorNorm (1 : Mat 32) * frobeniusNorm (1 : Mat 32) ≤ 32
  have h := mul_le_mul_of_nonneg_right (operatorNorm_le_frobenius (1 : Mat 32))
    (frobeniusNorm_nonneg (1 : Mat 32))
  nlinarith [identity_frobenius_square]

theorem identity_unit_roundoff : identityInput.u = (1 : ℝ) / 16777216 := by
  norm_num [Input.u, binaryUnitRoundoff, identityInput]

theorem identity_precision_cap : identityInput.u ≤ 1 / 1024 := by
  rw [identity_unit_roundoff]
  norm_num

theorem identity_smallness :
    4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput (1 : Mat 32) < 1 := by
  change 4 * (32 : ℝ) * identityInput.u * conditionQuantity identityInput (1 : Mat 32) < 1
  calc
    _ ≤ 4 * (32 : ℝ) * identityInput.u * 32 :=
      mul_le_mul_of_nonneg_left identity_condition_bound
        (by rw [identity_unit_roundoff]; positivity)
    _ < 1 := by rw [identity_unit_roundoff]; norm_num

theorem identity_nonzero_rhs : identityInput.b ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 32)
  change (1 : ℝ) = 0 at hh
  norm_num at hh

theorem identity_inverse_left : (1 : Mat 32) * identityInput.A = 1 := by
  change (1 : Mat 32) * 1 = 1
  simp

theorem identity_inverse_right : identityInput.A * (1 : Mat 32) = 1 := by
  change (1 : Mat 32) * 1 = 1
  simp

/-- A concrete instance of the full new backward endpoint, including a,d,H.
The hcomplete fact is derived by the endpoint, never assumed here. -/
theorem identity_original_backward_allOrder :
    terminalCompleted (terminalState identityInput 0 (Equiv.refl _)) ∧
    (identityInput.A + originalTotalMatrixPerturbation identityInput 0 (Equiv.refl _) noSkips).mulVec
      (generalSolution identityInput 0 (Equiv.refl _) noSkips) =
        identityInput.b + originalRhsPerturbation identityInput 0 (Equiv.refl _) ∧
    frobeniusNorm (originalTotalMatrixPerturbation identityInput 0 (Equiv.refl _) noSkips) ≤
      totalMatrixAllowance identityInput * frobeniusNorm identityInput.A ∧
    euclideanNorm (originalRhsPerturbation identityInput 0 (Equiv.refl _)) ≤
      rhsAllowance identityInput * euclideanNorm identityInput.b ∧
    0 < 1 - envelopeB identityInput * identityInput.u ∧
    totalMatrixAllowance identityInput ≤
      envelopeA identityInput * identityInput.u / (1 - envelopeB identityInput * identityInput.u) ∧
    rhsAllowance identityInput ≤ 2 * (identityInput.n : ℝ) * envelopeB identityInput *
      identityInput.u ^ 2 / (1 - envelopeB identityInput * identityInput.u) :=
  actual_original_backward_error_allOrder identityInput 0 (Equiv.refl _) noSkips
    1 identity_inverse_left identity_precision_cap identity_smallness

/-- The large-order route independently derives its precision domain. -/
theorem identity_original_backward_largeOrder :
    (identityInput.A + originalTotalMatrixPerturbation identityInput 0 (Equiv.refl _) noSkips).mulVec
      (generalSolution identityInput 0 (Equiv.refl _) noSkips) =
        identityInput.b + originalRhsPerturbation identityInput 0 (Equiv.refl _) :=
  (actual_original_backward_error_largeOrder identityInput 0 (Equiv.refl _) noSkips
    1 identity_inverse_left (by decide) identity_smallness).2.1

/-- New backward-to-forward chain on the actual computed matrix solution. -/
theorem identity_original_forward_allOrder :
    euclideanNorm (generalSolution identityInput 0 (Equiv.refl _) noSkips - identityInput.b) /
      euclideanNorm identityInput.b ≤
      (4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) /
        (1 - 4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) := by
  simpa only [Matrix.one_mulVec] using
    general_original_forward_allOrder identityInput 0 (Equiv.refl _) noSkips 1
      identity_inverse_right identity_inverse_left identity_nonzero_rhs
      identity_precision_cap identity_smallness

theorem identity_original_forward_largeOrder :
    euclideanNorm (generalSolution identityInput 0 (Equiv.refl _) noSkips - identityInput.b) /
      euclideanNorm identityInput.b ≤
      (4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) /
        (1 - 4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) := by
  simpa only [Matrix.one_mulVec] using
    general_original_forward_largeOrder identityInput 0 (Equiv.refl _) noSkips 1
      identity_inverse_right identity_inverse_left identity_nonzero_rhs
      (by decide) identity_smallness

/-- The explicit piecewise matrix interface preserves actual completion. -/
theorem identity_piecewise_matrix :
    ∃ hu12 : identityInput.u ≤ 1 / 12,
      concreteGeneralProgram.completed identityInput 0 (Equiv.refl _) hu12 ∧
      euclideanNorm (manuscriptSolve (.matrix identityInput 0 (Equiv.refl _) noSkips) - identityInput.b) /
        euclideanNorm identityInput.b ≤
        (4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) /
          (1 - 4 * (identityInput.n : ℝ) * identityInput.u * conditionQuantity identityInput 1) := by
  simpa only [Matrix.one_mulVec] using
    manuscript_matrix_all_order_coefficient_four identityInput 0 (Equiv.refl _) noSkips 1
      identity_inverse_right identity_inverse_left identity_nonzero_rhs
      identity_precision_cap identity_smallness

/-- Concrete scalar branch, with the preserved stronger u bound in norm form. -/
theorem scalar_identity_sharp :
    euclideanNorm (manuscriptSolve (.scalar 24 1 1 noSkips) - fun _ => 1) /
      euclideanNorm (fun _ : Fin 1 => 1) ≤ binaryUnitRoundoff 24 := by
  simpa using manuscript_scalar_relative_error_norm 24 1 1 noSkips
    (by norm_num) (by norm_num) (binaryGridWord_one (by decide))

theorem scalar_identity_coefficient_four :
    euclideanNorm (manuscriptSolve (.scalar 24 1 1 noSkips) - fun _ => 1) /
      euclideanNorm (fun _ : Fin 1 => 1) ≤
      (4 * binaryUnitRoundoff 24) / (1 - 4 * binaryUnitRoundoff 24) := by
  simpa using manuscript_one_order_clean_norm 24 1 1 noSkips
    (by norm_num) (by norm_num) (binaryGridWord_one (by decide))
    (by norm_num [binaryUnitRoundoff])

end
end StableQRReconstruction.ManuscriptExamples
