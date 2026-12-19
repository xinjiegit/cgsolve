import SubstitutionPerturbation

/-! The actual returned prepared vector solves the common perturbed system.
Completion and every bound are derived from the original endpoint premises. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def physicalRowScale {n : ℕ} (s : SolverState n) : Vec n := fun i => 1 / Real.sqrt (s.weight i)

theorem scaleMatrixRows_add {n : ℕ} (w : Vec n) (A B : Mat n) :
    scaleMatrixRows w (A + B) = scaleMatrixRows w A + scaleMatrixRows w B := by
  ext i j
  simp only [scaleMatrixRows, Matrix.add_apply, mul_add]

theorem scaleMatrixRows_mulVec {n : ℕ} (w : Vec n) (A : Mat n) (y : Vec n) :
    (scaleMatrixRows w A).mulVec y = fun i => w i * A.mulVec y i := by
  funext i
  simp only [scaleMatrixRows, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem terminal_scaled_factor (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    scaleMatrixRows (physicalRowScale (terminalState D k π)) (virtualR (terminalState D k π)) =
      physicalRetainedMatrix (terminalState D k π) := by
  ext i j
  simp only [scaleMatrixRows, physicalRowScale, virtualR, terminal_highR_eq, physicalRetainedMatrix,
    div_eq_mul_inv, one_mul, mul_comm]

def transportedSubstitutionCorrection (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Mat D.n :=
  layeredCompleteInverse D k π * scaleMatrixRows (physicalRowScale (terminalState D k π))
    (terminalSubstitutionCorrection D k π σ)

def totalMatrixPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Mat D.n :=
  layeredMatrixPerturbation D k π + transportedSubstitutionCorrection D k π σ

theorem actual_prepared_perturbed_equation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1)
    (hcomplete : terminalCompleted (terminalState D k π)) :
    (physicalHighMatrix (prepare D k π) + totalMatrixPerturbation D k π σ).mulVec
      (triangularSolve (D.q + 2) (terminalState D k π) σ) =
        physicalRhs (prepare D k π) + layeredRhsPerturbation D k π := by
  let s := terminalState D k π
  let y := triangularSolve (D.q + 2) s σ
  let F := terminalSubstitutionCorrection D k π σ
  let SF := scaleMatrixRows (physicalRowScale s) F
  have hsolve := (terminal_substitution_perturbation D k π σ hcap hnu hcomplete).1
  have hs : (physicalRetainedMatrix s + SF).mulVec y = physicalRhs s := by
    rw [← terminal_scaled_factor D k π]
    change (scaleMatrixRows (physicalRowScale s) (virtualR s) + scaleMatrixRows (physicalRowScale s) F).mulVec y = _
    rw [← scaleMatrixRows_add, scaleMatrixRows_mulVec]
    change (fun i => physicalRowScale s i * (virtualR s + F).mulVec y i) = _
    rw [hsolve]
    funext i
    simp only [s, physicalRowScale, physicalRhs, div_eq_mul_inv, one_mul, mul_comm]
  have hh := congrArg (fun z => (layeredCompleteInverse D k π).mulVec z) hs
  rw [Matrix.mulVec_mulVec, Matrix.mul_add] at hh
  have hleft : physicalHighMatrix (prepare D k π) + totalMatrixPerturbation D k π σ =
      layeredCompleteInverse D k π * physicalRetainedMatrix s + layeredCompleteInverse D k π * SF := by
    dsimp [totalMatrixPerturbation, layeredMatrixPerturbation, transportedSubstitutionCorrection, SF, F, s]
    abel
  rw [hleft]
  rw [layeredRhsPerturbation, add_sub_cancel]
  exact hh

theorem actual_total_matrix_bound (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1)
    (hcomplete : terminalCompleted (terminalState D k π))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    frobeniusNorm (totalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm (physicalHighMatrix (prepare D k π)) := by
  let s := terminalState D k π
  let F := terminalSubstitutionCorrection D k π σ
  let SF := scaleMatrixRows (physicalRowScale s) F
  let U := layeredCompleteInverse D k π
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hd : 0 < 1 - 3 * D.u := by linarith
  have hγ : 0 ≤ substitutionAllowance D := by unfold substitutionAllowance; positivity
  have hf := (terminal_substitution_perturbation D k π σ hcap hnu hcomplete).2.2.2 (physicalRowScale s)
  rw [terminal_scaled_factor] at hf
  have hsf := (frobeniusNorm_mul_bound U SF).trans
    (mul_le_mul_of_nonneg_left hf (operatorNorm_nonneg U))
  have hg := mul_le_mul_of_nonneg_left (layered_matrix_coupled_growth D k π hcap) hγ
  have he := layered_matrix_allowance D k π hcap Ainv hBA hsmall
  have ht := frobeniusNorm_add_le (layeredMatrixPerturbation D k π) (transportedSubstitutionCorrection D k π σ)
  change frobeniusNorm (totalMatrixPerturbation D k π σ) ≤ _ at ht
  change frobeniusNorm (transportedSubstitutionCorrection D k π σ) ≤
    operatorNorm U * (substitutionAllowance D * frobeniusNorm (physicalRetainedMatrix s)) at hsf
  unfold totalMatrixAllowance
  dsimp [U, s] at hsf
  nlinarith only [ht, he, hsf, hg]

theorem actual_prepared_perturbation_allOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) ∧
    (physicalHighMatrix (prepare D k π) + totalMatrixPerturbation D k π σ).mulVec
      (triangularSolve (D.q + 2) (terminalState D k π) σ) =
        physicalRhs (prepare D k π) + layeredRhsPerturbation D k π ∧
    frobeniusNorm (totalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm (physicalHighMatrix (prepare D k π)) ∧
    euclideanNorm (layeredRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm (physicalRhs (prepare D k π)) := by
  have hc := terminal_completed_allOrder D k π Ainv hBA hcap hsmall
  have hn := (endpoint_scalar_domains D Ainv hBA hcap hsmall).2.2.1
  exact ⟨hc, actual_prepared_perturbed_equation D k π σ (by linarith) hn hc,
    actual_total_matrix_bound D k π σ (by linarith) hn hc Ainv hBA hsmall,
    layered_rhs_allowance D k π (by linarith)⟩

end
end StableQRReconstruction
