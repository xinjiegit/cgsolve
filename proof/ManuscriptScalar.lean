import GeneralForward
import ScalarProof

/-! Explicit scalar/matrix interface for the two domains of the solver.

The order-one endpoint is separate. For order one the solver normalizes `(b,0)`,
forms the rounded component sum, and performs an ordinary rounded division, in
contrast to CQ for the other orders. The matrix `Input` has
`order_ge_two`. This interface exposes that intended piecewise computation; it
does not pretend that the scalar branch is the matrix CQ graph at dimension one.
No inverse, completion certificate or error premise is data of the program.
-/
namespace StableQRReconstruction
noncomputable section

inductive ManuscriptCase where
  | scalar (p : ℕ) (a b : ℝ) (σ : SkipZero)
  | matrix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)

abbrev ManuscriptCase.order : ManuscriptCase → ℕ
  | .scalar _ _ _ _ => 1
  | .matrix D _ _ _ => D.n

def manuscriptSolve : (C : ManuscriptCase) → Vec C.order
  | .scalar p a b σ => fun _ => scalarSolve p a b σ
  | .matrix D k π σ => generalSolution D k π σ

/-- The matrix branch is exactly the already proved complete rounded solver. -/
theorem manuscriptSolve_matrix (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) :
    manuscriptSolve (.matrix D k π σ) = generalSolution D k π σ := rfl

/-- The scalar branch executes the literal final normalization/sum/division. -/
theorem manuscriptSolve_scalar (p : ℕ) (a b : ℝ) (σ : SkipZero) :
    manuscriptSolve (.scalar p a b σ) = fun _ =>
      let c := fastSum p b 0
      wordDiv p (wordAdd p c.high c.low) a := rfl

/-- Word-valued b makes the normalization and rounded component sum exact. -/
theorem manuscriptSolve_scalar_eq_rounded_division (p : ℕ) (a b : ℝ)
    (σ : SkipZero) (hword : BinaryGridWord p b) (i : Fin 1) :
    manuscriptSolve (.scalar p a b σ) i = binaryRN p (b / a) :=
  scalarSolve_eq_rounded_division p a b σ hword

/-- Exact scalar preparation is meaningful before running the rounded quotient.
The final scalar value is unchanged because normalization of the scaled word b is
exact and the exact quotient cancels the common nonzero power of two. This is a
scalar statement, not homogeneity of the matrix program's intermediate words. -/
theorem manuscript_scalar_preparation (p : ℕ) (a b : ℝ) (k : ℤ)
    (σ : SkipZero) (hword : BinaryGridWord p b) (i : Fin 1) :
    manuscriptSolve (.scalar p ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b) σ) i =
      binaryRN p (b / a) := by
  rw [manuscriptSolve_scalar_eq_rounded_division p _ _ σ
    (binaryGridWord_scale hword k) i]
  rw [mul_div_mul_left b a (zpow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0))]

/-- A one-dimensional column permutation cannot change the returned component. -/
theorem manuscript_scalar_restoration (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (π : Equiv.Perm (Fin 1)) (i : Fin 1) :
    manuscriptSolve (.scalar p a b σ) (π.symm i) =
      manuscriptSolve (.scalar p a b σ) i := rfl

/-- No strict-upper coefficient exists for the scalar skip policy to control. -/
theorem manuscriptSolve_scalar_skip_independent (p : ℕ) (a b : ℝ)
    (σ τ : SkipZero) :
    manuscriptSolve (.scalar p a b σ) = manuscriptSolve (.scalar p a b τ) := rfl

/-- Euclidean norm in the scalar case is exactly the absolute value. -/
theorem manuscript_scalar_euclideanNorm (v : Vec 1) :
    euclideanNorm v = |v 0| := by
  unfold euclideanNorm
  rw [Fin.sum_univ_one]
  exact Real.sqrt_sq_eq_abs (v 0)

/-- The sharper scalar endpoint is preserved for the exposed scalar branch. -/
theorem manuscript_scalar_relative_error (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b) (i : Fin 1) :
    |manuscriptSolve (.scalar p a b σ) i - b / a| / |b / a| ≤
      binaryUnitRoundoff p :=
  scalar_relative_error p a b σ ha hb hword

/-- The stronger u bound also holds in relative Euclidean norm form. -/
theorem manuscript_scalar_relative_error_norm (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b) :
    euclideanNorm (manuscriptSolve (.scalar p a b σ) - fun _ => b / a) /
      euclideanNorm (fun _ : Fin 1 => b / a) ≤ binaryUnitRoundoff p := by
  change euclideanNorm (fun _ : Fin 1 => scalarSolve p a b σ - b / a) /
    euclideanNorm (fun _ : Fin 1 => b / a) ≤ binaryUnitRoundoff p
  rw [manuscript_scalar_euclideanNorm, manuscript_scalar_euclideanNorm]
  exact scalar_relative_error p a b σ ha hb hword

/-- Coefficient four on the manuscript's separate one-row program. -/
theorem manuscript_one_order_clean (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b)
    (hsmall : 4 * binaryUnitRoundoff p < 1) (i : Fin 1) :
    |manuscriptSolve (.scalar p a b σ) i - b / a| / |b / a| ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p) :=
  one_order_clean p a b σ ha hb hword hsmall

/-- The same scalar result in the manuscript's relative Euclidean norm notation. -/
theorem manuscript_one_order_clean_norm (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b)
    (hsmall : 4 * binaryUnitRoundoff p < 1) :
    euclideanNorm (manuscriptSolve (.scalar p a b σ) - fun _ => b / a) /
      euclideanNorm (fun _ : Fin 1 => b / a) ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p) := by
  change euclideanNorm (fun _ : Fin 1 => scalarSolve p a b σ - b / a) /
    euclideanNorm (fun _ : Fin 1 => b / a) ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p)
  rw [manuscript_scalar_euclideanNorm, manuscript_scalar_euclideanNorm]
  exact one_order_clean p a b σ ha hb hword hsmall

/-- The coefficient-four scalar result also covers exact common preparation. -/
theorem manuscript_one_order_clean_prepared (p : ℕ) (a b : ℝ) (k : ℤ)
    (σ : SkipZero) (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b)
    (hsmall : 4 * binaryUnitRoundoff p < 1) (i : Fin 1) :
    |manuscriptSolve (.scalar p ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b) σ) i -
      b / a| / |b / a| ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p) := by
  have hs : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  have h := one_order_clean p ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b) σ
    (mul_ne_zero hs ha) (mul_ne_zero hs hb) (binaryGridWord_scale hword k) hsmall
  change |scalarSolve p ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b) σ -
    ((2 : ℝ) ^ k * b) / ((2 : ℝ) ^ k * a)| /
    |((2 : ℝ) ^ k * b) / ((2 : ℝ) ^ k * a)| ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p) at h
  have hquot : ((2 : ℝ) ^ k * b) / ((2 : ℝ) ^ k * a) = b / a :=
    mul_div_mul_left b a hs
  change |scalarSolve p ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b) σ - b / a| /
    |b / a| ≤ _
  rw [hquot] at h
  exact h

/-- The piecewise interface excludes zero order without a hidden run predicate. -/
theorem manuscript_order_positive (C : ManuscriptCase) : 0 < C.order := by
  cases C with
  | scalar p a b σ => norm_num [ManuscriptCase.order]
  | matrix D k π σ =>
    change 0 < D.n
    exact lt_of_lt_of_le (by decide : 0 < 2) D.order_ge_two

/-- All-order matrix result transported through the definitional branch bridge.
All completion and error facts are conclusions of the old complete-solve theorem. -/
theorem manuscript_matrix_all_order_coefficient_four
    (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    ∃ hu12 : D.u ≤ 1 / 12,
      concreteGeneralProgram.completed D k π hu12 ∧
      euclideanNorm (manuscriptSolve (.matrix D k π σ) - Ainv.mulVec D.b) /
        euclideanNorm (Ainv.mulVec D.b) ≤
        (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
          (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) := by
  exact (concrete_general_all_order_iff.mpr general_all_order_coefficient_four)
    D k π σ Ainv hAB hBA hb hcap hsmall

/-- Large-order matrix result, with no independent precision premise. -/
theorem manuscript_matrix_coefficient_four
    (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1)
    (hb : D.b ≠ 0) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    ∃ hu12 : D.u ≤ 1 / 12,
      concreteGeneralProgram.completed D k π hu12 ∧
      euclideanNorm (manuscriptSolve (.matrix D k π σ) - Ainv.mulVec D.b) /
        euclideanNorm (Ainv.mulVec D.b) ≤
        (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
          (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) := by
  exact (concrete_general_large_order_iff.mpr general_coefficient_four)
    D k π σ Ainv hAB hBA hb hn hsmall

end
end StableQRReconstruction


/-! One-dimensional identification of the paper's inverse-operator/Frobenius K.
These are the same explicit norms used by the matrix theorem, not an entrywise
norm substituted for an operator norm. The scalar rounded program is unchanged. -/
namespace StableQRReconstruction
noncomputable section

abbrev manuscriptScalarMatrix (a : ℝ) : Mat 1 := fun _ _ => a

theorem manuscript_scalar_matrix_frobenius (a : ℝ) :
    frobeniusNorm (manuscriptScalarMatrix a) = |a| := by
  unfold frobeniusNorm
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  exact Real.sqrt_sq_eq_abs a

theorem manuscript_scalar_matrix_operator (a : ℝ) :
    operatorNorm (manuscriptScalarMatrix a) = |a| := by
  apply le_antisymm
  · simpa only [manuscript_scalar_matrix_frobenius] using
      operatorNorm_le_frobenius (manuscriptScalarMatrix a)
  · have h := mulVec_norm_le (manuscriptScalarMatrix a) (fun _ : Fin 1 => (1 : ℝ))
    rw [manuscript_scalar_euclideanNorm, manuscript_scalar_euclideanNorm] at h
    simpa [manuscriptScalarMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h

/-- The scalar inverse used in K really is a two-sided matrix inverse. -/
theorem manuscript_scalar_matrix_inverse (a : ℝ) (ha : a ≠ 0) :
    manuscriptScalarMatrix a * manuscriptScalarMatrix a⁻¹ = 1 ∧
      manuscriptScalarMatrix a⁻¹ * manuscriptScalarMatrix a = 1 := by
  constructor
  · ext i j
    have hij : i = j := Subsingleton.elim _ _
    simp [manuscriptScalarMatrix, Matrix.mul_apply, Matrix.one_apply, hij, ha]
  · ext i j
    have hij : i = j := Subsingleton.elim _ _
    simp [manuscriptScalarMatrix, Matrix.mul_apply, Matrix.one_apply, hij, ha]

/-- The exact scalar quotient is the inverse matrix applied to the RHS. -/
theorem manuscript_scalar_inverse_solution (a b : ℝ) :
    (manuscriptScalarMatrix a⁻¹).mulVec (fun _ : Fin 1 => b) = fun _ => b / a := by
  ext i
  simp [manuscriptScalarMatrix, Matrix.mulVec, dotProduct,
    div_eq_mul_inv, mul_comm]

theorem manuscript_scalar_condition_eq_one (a : ℝ) (ha : a ≠ 0) :
    operatorNorm (manuscriptScalarMatrix a⁻¹) *
      frobeniusNorm (manuscriptScalarMatrix a) = 1 := by
  rw [manuscript_scalar_matrix_operator, manuscript_scalar_matrix_frobenius, abs_inv]
  exact inv_mul_cancel₀ (abs_ne_zero.mpr ha)

/-- The scalar program in the exact n=1, K=||A^-1||2 ||A||F notation of the paper.
No new precision/word/success assumption is introduced; hsmall is 4*n*u*K<1. -/
theorem manuscript_scalar_paper_coefficient_four (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b)
    (hsmall : 4 * (1 : ℝ) * binaryUnitRoundoff p *
      (operatorNorm (manuscriptScalarMatrix a⁻¹) * frobeniusNorm (manuscriptScalarMatrix a)) < 1) :
    euclideanNorm (manuscriptSolve (.scalar p a b σ) - fun _ => b / a) /
      euclideanNorm (fun _ : Fin 1 => b / a) ≤
      (4 * (1 : ℝ) * binaryUnitRoundoff p *
        (operatorNorm (manuscriptScalarMatrix a⁻¹) * frobeniusNorm (manuscriptScalarMatrix a))) /
      (1 - 4 * (1 : ℝ) * binaryUnitRoundoff p *
        (operatorNorm (manuscriptScalarMatrix a⁻¹) * frobeniusNorm (manuscriptScalarMatrix a))) := by
  have hu : 4 * binaryUnitRoundoff p < 1 := by
    simpa only [manuscript_scalar_condition_eq_one a ha, mul_one] using hsmall
  simpa only [manuscript_scalar_condition_eq_one a ha, mul_one] using
    manuscript_one_order_clean_norm p a b σ ha hb hword hu

end
end StableQRReconstruction
