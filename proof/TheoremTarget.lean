import Mathlib

/-!
# Theorem statements

Definitions of the input, the norms, and the error-bound propositions of the paper.
This file only states them; they are proved in `GeneralForward.lean`,
`ScalarProof.lean` and `OriginalBackward.lean`.

There are no `axiom`, `opaque` placeholders, or `sorry` proofs. The endpoint
declarations below are definitions of propositions. `Program` is an interface for
a rounded solver; `ConcreteSolver.lean` instantiates it with the solver of
Algorithm 1 (`concreteProgram`), and the theorems are proved for that program.

Modeling choices:
* Norms are defined explicitly (Euclidean vector norm, induced operator norm,
  Frobenius norm) rather than taken from Mathlib's default matrix norm.
* `BinaryGridWord` describes the unbounded-exponent binary grid of Section 2.1
  by an existential binade witness.
* The derived hu12 proof is existentially packaged in the conclusion. It is not
  an extra hypothesis; proof irrelevance makes its choice immaterial.
* The interface fixes the pivoting rule of Algorithm 1: compare raw high-word
  magnitudes, ties ordinary, with the prescribed nonzero guards.
* The Boolean `structuralEnabled` selects whether the specialized solver for
  Frank-type matrices (Remark `rem:structured`) is part of the program. All
  theorems proved in this development use `false`, the general solver.

These statements concern the formal unbounded-exponent program. Finite IEEE
arithmetic and the C++ implementation are outside their scope.
-/

namespace StableQRReconstruction

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev SkipZero := ℕ → ℕ → Bool

noncomputable def binaryUnitRoundoff (p : ℕ) : ℝ := (2 : ℝ) ^ (-(p : ℤ))

/-- Unbounded-exponent p-bit binary words, including zero (Section 2.1).
For nonzero x, e witnesses its binade and m witnesses grid membership.
Only p = q + 2 is used in the matrix endpoints below. -/
def BinaryGridWord (p : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (e m : ℤ),
    (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1) ∧
    x = (m : ℝ) * (2 : ℝ) ^ (e - (p : ℤ) + 1)

noncomputable def euclideanNorm {n : ℕ} (x : Vec n) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def frobeniusNorm {n : ℕ} (A : Mat n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- The induced Euclidean operator norm, explicitly defined on the unit ball.
Finite-dimensional boundedness and agreement with the continuous-linear-map
norm are proof obligations, not numerical hypotheses added to the endpoint. -/
noncomputable def operatorNorm {n : ℕ} (A : Mat n) : ℝ :=
  sSup {r : ℝ | ∃ x : Vec n,
    euclideanNorm x ≤ 1 ∧ r = euclideanNorm (A.mulVec x)}

/-- The input of the solver and its premises.
There is no inverse, solution, conditioning bound, or completion certificate. -/
structure Input where
  n : ℕ
  q : ℕ
  A : Mat n
  b : Vec n
  prefixEnabled : Bool
  ct : ℝ → ℤ
  cb : ℝ → ℤ
  order_ge_two : 2 ≤ n
  matrix_words : ∀ i j, BinaryGridWord (q + 2) (A i j)
  rhs_words : ∀ i, BinaryGridWord (q + 2) (b i)
  prefix_order : prefixEnabled = true → 32 ≤ n

noncomputable def Input.u (D : Input) : ℝ := binaryUnitRoundoff (D.q + 2)

noncomputable def conditionQuantity (D : Input) (Ainv : Mat D.n) : ℝ :=
  operatorNorm Ainv * frobeniusNorm D.A

/-!
MANDATORY semantics for the future concrete Program (not axioms of this file):

* Define binaryRN/nearestEvenInt from the grid with nearest-even ties and
  unbounded exponents. Every displayed RN and FMA node must be literal.
* Prepare the generic input as A0 = 2^k A P, b0 = 2^k b, and restore the
  column order on output. Derive preparation facts; do not assume them.
* Execute the complete Haar forest when D.prefixEnabled; retain pivot,
  victim-diagonal and terminal low words, deferred RHS, prescribed generator,
  exact dyadic maintenance using ct/cb, and the descending retained-pair solve.
* skipZero may skip a coefficient only when that coefficient is actually zero.
* With structuralEnabled = true, dispatch iff n >= 32 and the ORIGINAL A is
  upper Hessenberg with a column-constant upper triangle. This branch uses
  the structural recurrence and identity column permutation. Otherwise execute
  the generic path. No RHS/family/expected-answer predicate may affect dispatch.
* completed must assert the actual terminal nonzero divisor facts: in the
  generic branch, BOTH virtualR[i,i] != 0 and stored R[i,i] != 0 for every i;
  in the structural branch, every retained difference diagonal high != 0.
  It must not be defined as True or replaced by an assumed successful run.
* No final error, backward-error relation, or prefix bound may be assumed in
  the program data. These must be proved from the actual rounded trace.

Program fields below merely give the statement a type until those definitions
exist. A proof quantified over all Program values is NOT the intended theorem.
-/
structure Program where
  completed : (structuralEnabled : Bool) → (D : Input) →
    (k : ℤ) → (π : Equiv.Perm (Fin D.n)) → (hu12 : D.u ≤ 1 / 12) → Prop
  solution : (structuralEnabled : Bool) → (D : Input) →
    (k : ℤ) → (π : Equiv.Perm (Fin D.n)) → (σ : SkipZero) →
    (hu12 : D.u ≤ 1 / 12) → Vec D.n
  /-- The separate order-one solve: normalize `(b,0)`, then one rounded division. -/
  scalarSolution : (p : ℕ) → (a b : ℝ) → SkipZero → ℝ

/-- Completion and the forward-error bound of Theorem 1, with hu12 derived rather
than assumed. -/
def completionAndBound (program : Program) (structuralEnabled : Bool)
    (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) : Prop :=
  ∃ hu12 : D.u ≤ 1 / 12,
    program.completed structuralEnabled D k π hu12 ∧
    euclideanNorm
        (program.solution structuralEnabled D k π σ hu12 - Ainv.mulVec D.b) /
        euclideanNorm (Ainv.mulVec D.b) ≤
      (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
        (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv)

/-- The forward-error statement for `n ≥ 32` (Theorem 1). -/
def largeOrderStatement (program : Program) (structuralEnabled : Bool) : Prop :=
  ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
      (Ainv : Mat D.n),
    D.A * Ainv = 1 → Ainv * D.A = 1 → D.b ≠ 0 →
    32 ≤ D.n → 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1 →
    completionAndBound program structuralEnabled D k π σ Ainv

/-- The same statement for all `n ≥ 2` when `u ≤ 1/1024` (Theorem 1). -/
def allOrderStatement (program : Program) (structuralEnabled : Bool) : Prop :=
  ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
      (Ainv : Mat D.n),
    D.A * Ainv = 1 → Ainv * D.A = 1 → D.b ≠ 0 →
    D.u ≤ 1 / 1024 → 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1 →
    completionAndBound program structuralEnabled D k π σ Ainv

/-- The large-order statement with the structural branch enabled. Not proved in
this development. -/
def native_coefficient_four_statement (program : Program) : Prop :=
  largeOrderStatement program true

/-- The all-order statement with the structural branch enabled. Not proved in
this development. -/
def native_all_order_coefficient_four_statement (program : Program) : Prop :=
  allOrderStatement program true

/-- The large-order statement for the general solver (structural branch
disabled), proved as `general_coefficient_four`. -/
def general_coefficient_four_statement (program : Program) : Prop :=
  largeOrderStatement program false

/-- The all-order statement for the general solver, proved as
`general_all_order_coefficient_four`. It concerns the formal unbounded-exponent
program; finite IEEE arithmetic and the C++ implementation are outside its scope. -/
def general_all_order_coefficient_four_statement (program : Program) : Prop :=
  allOrderStatement program false

/-- The order-one statement, proved as `one_order_clean`. It requires word
membership of b, not of a. -/
def one_order_clean_statement (program : Program) : Prop :=
  ∀ (p : ℕ) (a b : ℝ) (σ : SkipZero),
    a ≠ 0 → b ≠ 0 → BinaryGridWord p b → 4 * binaryUnitRoundoff p < 1 →
    |program.scalarSolution p a b σ - b / a| / |b / a| ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p)

/-!
The general statements are proved in `GeneralForward.lean`
(`general_coefficient_four`, `general_all_order_coefficient_four`) and the
order-one statement in `ScalarProof.lean` (`one_order_clean`). `Audit.lean`
checks that they depend only on propext, Quot.sound and Classical.choice. The
native_* statements, which include the structural branch, are not proved here.
-/

end StableQRReconstruction
