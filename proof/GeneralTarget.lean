import TheoremTarget

/-! General-only interface. The original statement file is unchanged.
The extension below uses the general program at both Boolean values solely to
embed its false specialization into the old type; it is NOT a combined solver.
No theorem about either `native_*` proposition is asserted. -/
namespace StableQRReconstruction

structure GeneralProgram where
  completed : (D : Input) → ℤ → Equiv.Perm (Fin D.n) → (D.u ≤ 1 / 12) → Prop
  solution : (D : Input) → ℤ → Equiv.Perm (Fin D.n) → SkipZero →
    (D.u ≤ 1 / 12) → Vec D.n
  scalarSolution : ℕ → ℝ → ℝ → SkipZero → ℝ

def GeneralProgram.toLegacy (g : GeneralProgram) : Program where
  completed := fun _ => g.completed
  solution := fun _ => g.solution
  scalarSolution := g.scalarSolution

def generalCompletionAndBound (g : GeneralProgram) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n) : Prop :=
  ∃ hu12 : D.u ≤ 1 / 12,
    g.completed D k π hu12 ∧
    euclideanNorm (g.solution D k π σ hu12 - Ainv.mulVec D.b) /
      euclideanNorm (Ainv.mulVec D.b) ≤
      (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
        (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv)

def generalAllOrderStatement (g : GeneralProgram) : Prop :=
  ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n),
    D.A * Ainv = 1 → Ainv * D.A = 1 → D.b ≠ 0 → D.u ≤ 1 / 1024 →
    4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1 →
    generalCompletionAndBound g D k π σ Ainv

def generalLargeOrderStatement (g : GeneralProgram) : Prop :=
  ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n),
    D.A * Ainv = 1 → Ainv * D.A = 1 → D.b ≠ 0 → 32 ≤ D.n →
    4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1 →
    generalCompletionAndBound g D k π σ Ainv

theorem generalCompletionAndBound_iff (g : GeneralProgram) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n) :
    generalCompletionAndBound g D k π σ Ainv ↔
      completionAndBound g.toLegacy false D k π σ Ainv := Iff.rfl

theorem generalAllOrderStatement_iff (g : GeneralProgram) :
    generalAllOrderStatement g ↔
      general_all_order_coefficient_four_statement g.toLegacy := Iff.rfl

theorem generalLargeOrderStatement_iff (g : GeneralProgram) :
    generalLargeOrderStatement g ↔
      general_coefficient_four_statement g.toLegacy := Iff.rfl

end StableQRReconstruction
