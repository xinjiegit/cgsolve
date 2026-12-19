import GeneralForward

/-! The manuscript's conventional sign-at-zero perturbation witness.

The previous `signedUnit` witness is valid but chooses +1 at zero.  This
additional construction has sign(0)=0 and the explicit positive-row-mass guard
printed in main_1.tex.  It is a proof witness, not an executed solver update.
The actual rounded solver and all previous endpoints remain unchanged. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

/-- Conventional real sign: zero at zero, +1 on positive arguments and -1 on
negative arguments.  The existing `signedUnit` is retained unchanged. -/
def manuscriptSign (x : ℝ) : ℝ := if x = 0 then 0 else signedUnit x

theorem manuscriptSign_zero : manuscriptSign 0 = 0 := by
  simp [manuscriptSign]

theorem manuscriptSign_of_pos {x : ℝ} (hx : 0 < x) : manuscriptSign x = 1 := by
  simp [manuscriptSign, ne_of_gt hx, signedUnit, le_of_lt hx]

theorem manuscriptSign_of_neg {x : ℝ} (hx : x < 0) : manuscriptSign x = -1 := by
  simp [manuscriptSign, ne_of_lt hx, signedUnit, not_le.mpr hx]

theorem manuscriptSign_abs_le_one (x : ℝ) : |manuscriptSign x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [manuscriptSign, hx]
  · simp only [manuscriptSign, ite_eq_right hx, signedUnit_abs, le_refl]

theorem manuscriptSign_mul (x : ℝ) : manuscriptSign x * x = |x| := by
  by_cases hx : x = 0
  · simp [hx, manuscriptSign]
  · simp only [manuscriptSign, ite_eq_right hx]
    exact signedUnit_mul x

/-- The exact witness printed in the manuscript: the formula applies when the
row mass is positive and the whole row is zero otherwise. -/
def manuscriptResidualCorrection {n : ℕ} (R : Mat n) (y c : Vec n) : Mat n :=
  fun i j => if 0 < rowMass R y i then
    -(rowResidual R y c i / rowMass R y i) * manuscriptSign (R i j * y j) * R i j
  else 0

/-- The two witnesses can differ only at entries whose contribution to R*y is
zero.  This statement does not assert entrywise equality of the witnesses. -/
theorem manuscriptResidualCorrection_eq_masked {n : ℕ} (R : Mat n) (y c : Vec n)
    (i j : Fin n) :
    manuscriptResidualCorrection R y c i j =
      if R i j * y j = 0 then 0 else residualCorrection R y c i j := by
  by_cases hm : 0 < rowMass R y i
  · by_cases hz : R i j * y j = 0
    · simp [manuscriptResidualCorrection, hm, manuscriptSign, hz]
    · simp [manuscriptResidualCorrection, hm, manuscriptSign, hz, residualCorrection]
  · have hz : rowMass R y i = 0 :=
      le_antisymm (le_of_not_gt hm) (rowMass_nonneg R y i)
    simp [manuscriptResidualCorrection, residualCorrection, hz]

/-- Removing entries that multiply a zero component leaves the actual product
unchanged, including every zero-row-mass case. -/
theorem manuscriptResidualCorrection_mulVec_eq {n : ℕ} (R : Mat n) (y c : Vec n) :
    (manuscriptResidualCorrection R y c).mulVec y = (residualCorrection R y c).mulVec y := by
  funext i
  change (∑ j, manuscriptResidualCorrection R y c i j * y j) =
    ∑ j, residualCorrection R y c i j * y j
  apply Finset.sum_congr rfl
  intro j _
  rw [manuscriptResidualCorrection_eq_masked]
  by_cases hz : R i j * y j = 0
  · rw [ite_eq_left hz]
    rcases mul_eq_zero.mp hz with hR | hy
    · simp [residualCorrection, hR]
    · simp [hy]
  · rw [ite_eq_right hz]

/-- The manuscript sign choice gives the same perturbed equation and the same
componentwise allowance as the previous valid witness. -/
theorem manuscriptResidualCorrection_properties {n : ℕ} (R : Mat n) (y c : Vec n)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (he : ∀ i, |rowResidual R y c i| ≤ γ * rowMass R y i) :
    (R + manuscriptResidualCorrection R y c).mulVec y = c ∧
      ∀ i j, |manuscriptResidualCorrection R y c i j| ≤ γ * |R i j| := by
  have hold := residualCorrection_properties R y c hγ he
  constructor
  · rw [Matrix.add_mulVec, manuscriptResidualCorrection_mulVec_eq, ← Matrix.add_mulVec]
    exact hold.1
  · intro i j
    rw [manuscriptResidualCorrection_eq_masked]
    by_cases hz : R i j * y j = 0
    · rw [ite_eq_left hz, abs_zero]
      exact mul_nonneg hγ (abs_nonneg _)
    · rw [ite_eq_right hz]
      exact hold.2 i j

/-- The row-mass-zero branch has zero residual, not merely a division-by-zero
convention; the displayed manuscript witness is identically zero on that row. -/
theorem manuscriptResidualCorrection_zero_rowMass {n : ℕ} (R : Mat n) (y c : Vec n)
    {γ : ℝ} (he : ∀ i, |rowResidual R y c i| ≤ γ * rowMass R y i)
    (i : Fin n) (hm : rowMass R y i = 0) :
    rowResidual R y c i = 0 ∧ ∀ j, manuscriptResidualCorrection R y c i j = 0 := by
  constructor
  · have hh := he i
    rw [hm, mul_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  · intro j
    simp [manuscriptResidualCorrection, hm]

/-- A zero original factor entry remains zero in the manuscript witness. -/
theorem manuscriptResidualCorrection_zero {n : ℕ} (R : Mat n) (y c : Vec n)
    (i j : Fin n) (h : R i j = 0) : manuscriptResidualCorrection R y c i j = 0 := by
  simp [manuscriptResidualCorrection, h]

def terminalManuscriptSubstitutionCorrection (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Mat D.n :=
  let s := terminalState D k π
  manuscriptResidualCorrection (virtualR s) (triangularSolve (D.q + 2) s σ)
    (fun i => (s.rhs i).value)

/-- Substitution witness for the actual computed vector with precisely the
manuscript's sign-at-zero convention and gamma_3 allowance. -/
theorem terminal_manuscript_substitution_perturbation (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1)
    (hcomplete : terminalCompleted (terminalState D k π)) :
    let s := terminalState D k π
    let F := terminalManuscriptSubstitutionCorrection D k π σ
    (virtualR s + F).mulVec (triangularSolve (D.q + 2) s σ) = (fun i => (s.rhs i).value) ∧
      (∀ i j, |F i j| ≤ substitutionAllowance D * |virtualR s i j|) ∧
      F.IsUpperTriangular ∧
      ∀ w : Vec D.n, frobeniusNorm (scaleMatrixRows w F) ≤
        substitutionAllowance D * frobeniusNorm (scaleMatrixRows w (virtualR s)) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hd : 0 < 1 - 3 * D.u := by linarith
  have hγ : 0 ≤ substitutionAllowance D := by unfold substitutionAllowance; positivity
  have hh := manuscriptResidualCorrection_properties (virtualR (terminalState D k π))
    (triangularSolve (D.q + 2) (terminalState D k π) σ)
    (fun i => ((terminalState D k π).rhs i).value) hγ
    (substitution_row_residual D k π σ hcap hnu hcomplete)
  refine ⟨hh.1, hh.2, ?_, fun w => scaled_frobenius_entry_bound w _ _ hγ hh.2⟩
  intro i j hji
  apply manuscriptResidualCorrection_zero
  have hne : i ≠ j := Ne.symm (ne_of_lt hji)
  have hij : ¬ i ≤ j := by change j < i at hji; exact not_le.mpr hji
  simp only [virtualR, highR, ite_eq_right hij, ite_eq_right hne, add_zero]

/-- No completed-run or residual certificate is assumed: both the completion
and gamma_3 residual estimate come from the original all-order premises. -/
theorem terminal_manuscript_substitution_perturbation_allOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n)
    (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    let s := terminalState D k π
    let F := terminalManuscriptSubstitutionCorrection D k π σ
    (virtualR s + F).mulVec (triangularSolve (D.q + 2) s σ) = (fun i => (s.rhs i).value) ∧
      (∀ i j, |F i j| ≤ substitutionAllowance D * |virtualR s i j|) ∧
      F.IsUpperTriangular ∧
      ∀ w : Vec D.n, frobeniusNorm (scaleMatrixRows w F) ≤
        substitutionAllowance D * frobeniusNorm (scaleMatrixRows w (virtualR s)) := by
  have hc := terminal_completed_allOrder D k π Ainv hBA hcap hsmall
  have hn := (endpoint_scalar_domains D Ainv hBA hcap hsmall).2.2.1
  exact terminal_manuscript_substitution_perturbation D k π σ (by linarith) hn hc

/-- Large-order form: the endpoint conditioning premise supplies the precision
restriction; it is not added as another manuscript assumption. -/
theorem terminal_manuscript_substitution_perturbation_largeOrder (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n)
    (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    let s := terminalState D k π
    let F := terminalManuscriptSubstitutionCorrection D k π σ
    (virtualR s + F).mulVec (triangularSolve (D.q + 2) s σ) = (fun i => (s.rhs i).value) ∧
      (∀ i j, |F i j| ≤ substitutionAllowance D * |virtualR s i j|) ∧
      F.IsUpperTriangular ∧
      ∀ w : Vec D.n, frobeniusNorm (scaleMatrixRows w F) ≤
        substitutionAllowance D * frobeniusNorm (scaleMatrixRows w (virtualR s)) :=
  terminal_manuscript_substitution_perturbation_allOrder D k π σ Ainv hBA
    (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

end
end StableQRReconstruction

#print axioms StableQRReconstruction.terminal_manuscript_substitution_perturbation_allOrder
#print axioms StableQRReconstruction.terminal_manuscript_substitution_perturbation_largeOrder
