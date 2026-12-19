import GeneralForward
import ScalarProof

/-! Blocked evaluation of the concrete program (Remark `rem:blocked` of the paper).

Elimination is grouped into banks of consecutive pivot stages, and banks into
tasks; back substitution is grouped into blocks. No rounded matrix
representation of a product of rotations is formed: every rotation is applied
with its own rounded operations, in an order that preserves every shared-row
dependency. The theorems below show that the blocked program reaches the same
complete rounded state (matrix, generated coefficients, diagonal lows,
right-hand-side pairs, weights) and returns the same solution as the concrete
program, for every positive bank, task and block width, so the error bounds of
`GeneralForward` apply to it unchanged.

The native implementation realizes this order by tile ownership, immutable
records of rotation coefficients, and dependency-preserving replay. Native
compilation and concurrency are outside the formal model, as for the concrete
program. -/
namespace StableQRReconstruction.Blocked
noncomputable section

/-- A positive block width, represented by its predecessor. -/
noncomputable def orderedChunks {α : Type*} (b : ℕ) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | x :: rest => (x :: rest).take (b + 1) :: orderedChunks b ((x :: rest).drop (b + 1))
termination_by xs.length
decreasing_by simp_wf

theorem orderedChunks_flatten {α : Type*} (b : ℕ) (xs : List α) :
    (orderedChunks b xs).flatten = xs := by
  match xs with
  | [] => simp [orderedChunks]
  | x :: rest =>
    rw [orderedChunks, List.flatten_cons, orderedChunks_flatten]
    exact List.take_append_drop _ _
termination_by xs.length
decreasing_by simp_wf

/-- Folding blocks changes no dependent rounded operation. -/
theorem orderedChunks_fold {α S : Type*} (b : ℕ) (step : S → α → S)
    (xs : List α) (s : S) :
    (orderedChunks b xs).foldl (fun v block => block.foldl step v) s = xs.foldl step s := by
  rw [← List.foldl_flatten, orderedChunks_flatten]

/-- Dynamic publication may produce shorter tasks. Any exhaustive ordered
partition has the same interpretation; there is no fixed-size assumption. -/
theorem panel_schedule_fold {α S : Type*} (tasks : List (List (List α)))
    (xs : List α) (horder : tasks.flatten.flatten = xs) (step : S → α → S) (s : S) :
    tasks.foldl (fun v task => task.foldl (fun v bank => bank.foldl step v) v) s =
      xs.foldl step s := by
  rw [← List.foldl_flatten, ← List.foldl_flatten, horder]

def stageTrace {n : ℕ} (j : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter fun i => j < i).map fun i => (j, i)

/-- Banks of `bankPred + 1` pivot stages, tasks of `taskPred + 1` banks. The
measured float32 and float64 builds use 16-stage banks and tasks of at most four
and eight banks. -/
def panelBlocks (n bankPred taskPred : ℕ) : List (List (List (Fin n))) :=
  orderedChunks taskPred (orderedChunks bankPred (List.finRange n))

def blockedTerminal (bankPred taskPred : ℕ) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) : SolverState D.n :=
  (panelBlocks D.n bankPred taskPred).foldl (fun state task =>
    task.foldl (fun state bank =>
      bank.foldl (fun state j => (stageTrace j).foldl
        (eliminateGate (D.q + 2) D.ct D.cb) state) state) state) (preparedPrefix D k π)

theorem blockedTerminal_eq (bankPred taskPred : ℕ) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) :
    blockedTerminal bankPred taskPred D k π = terminalState D k π := by
  unfold blockedTerminal panelBlocks
  rw [orderedChunks_fold, orderedChunks_fold]
  rw [← List.foldl_flatMap]
  rfl

/-- Explicit banked substitution, with the original decreasing pivot order. -/
def blockedSubstitution {n : ℕ} (blockPred p : ℕ) (s : SolverState n)
    (σ : SkipZero) : Vec n :=
  let initial : SubstitutionState n :=
    ⟨fun i => fastSum p (s.rhs i).high (s.rhs i).low, fun _ => 0⟩
  ((orderedChunks blockPred (List.finRange n).reverse).foldl
    (fun state block => block.foldl (substitutionStep p s σ) state) initial).solution

theorem blockedSubstitution_eq {n : ℕ} (blockPred p : ℕ) (s : SolverState n)
    (σ : SkipZero) : blockedSubstitution blockPred p s σ = triangularSolve p s σ := by
  simp only [blockedSubstitution, orderedChunks_fold, triangularSolve]

def blockedSolution (bankPred taskPred : ℕ) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Vec D.n :=
  let state := blockedTerminal bankPred taskPred D k π
  let y := blockedSubstitution bankPred (D.q + 2) state σ
  fun i => y (π.symm i)

theorem blockedSolution_eq (bankPred taskPred : ℕ) (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) :
    blockedSolution bankPred taskPred D k π σ = generalSolution D k π σ := by
  simp only [blockedSolution, blockedTerminal_eq, blockedSubstitution_eq, generalSolution]

/-- The direct proof's explicitly constructed common perturbations also apply
to the blocked execution, with their original input-only allowances. -/
theorem ordered_blocked_actual_perturbation (bankPred taskPred : ℕ)
    (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    terminalCompleted (blockedTerminal bankPred taskPred D k π) ∧
    (physicalHighMatrix (prepare D k π) + totalMatrixPerturbation D k π σ).mulVec
      (blockedSubstitution bankPred (D.q + 2) (blockedTerminal bankPred taskPred D k π) σ) =
        physicalRhs (prepare D k π) + layeredRhsPerturbation D k π ∧
    frobeniusNorm (totalMatrixPerturbation D k π σ) ≤
      totalMatrixAllowance D * frobeniusNorm (physicalHighMatrix (prepare D k π)) ∧
    euclideanNorm (layeredRhsPerturbation D k π) ≤
      rhsAllowance D * euclideanNorm (physicalRhs (prepare D k π)) := by
  simpa only [blockedTerminal_eq, blockedSubstitution_eq] using
    actual_prepared_perturbation_allOrder D k π σ Ainv hBA hcap hsmall

/-- Any adjacent swap of independent complete row gates is legal even though
their coefficients are generated from the evolving rounded state. -/
theorem independent_swap {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (before after : List (Fin n × Fin n)) (a b : Fin n × Fin n)
    (h : PairDisjoint a b) (s : SolverState n) :
    (before ++ a :: b :: after).foldl (eliminateGate p ct cb) s =
      (before ++ b :: a :: after).foldl (eliminateGate p ct cb) s := by
  simp only [List.foldl_append, List.foldl_cons]
  rw [eliminateGate_disjoint_commute p ct cb _ a b h]

/-- A separately defined complete program, not a residual acceptance wrapper. -/
def orderedBlockedProgram (bankPred taskPred : ℕ) : GeneralProgram where
  completed := fun D k π _ => terminalCompleted (blockedTerminal bankPred taskPred D k π)
  solution := fun D k π σ _ => blockedSolution bankPred taskPred D k π σ
  scalarSolution := scalarSolve

theorem orderedBlockedProgram_eq (bankPred taskPred : ℕ) :
    orderedBlockedProgram bankPred taskPred = concreteGeneralProgram := by
  simp only [orderedBlockedProgram, blockedTerminal_eq, blockedSolution_eq, concreteGeneralProgram]

/-- Original all-order input domain and original constant four. -/
theorem ordered_blocked_all_order_coefficient_four (bankPred taskPred : ℕ) :
    general_all_order_coefficient_four_statement
      (orderedBlockedProgram bankPred taskPred).toLegacy := by
  rw [orderedBlockedProgram_eq]
  exact general_all_order_coefficient_four

/-- Original large-order endpoint, with no independent precision cap. -/
theorem ordered_blocked_coefficient_four (bankPred taskPred : ℕ) :
    general_coefficient_four_statement (orderedBlockedProgram bankPred taskPred).toLegacy := by
  rw [orderedBlockedProgram_eq]
  exact general_coefficient_four

theorem ordered_blocked_one_order_clean (bankPred taskPred : ℕ) :
    one_order_clean_statement (orderedBlockedProgram bankPred taskPred).toLegacy := by
  rw [orderedBlockedProgram_eq]
  exact one_order_clean

/-- The measured float32 configuration: 16-stage banks, tasks of four banks. -/
theorem binary32_blocked_bound :
    general_all_order_coefficient_four_statement (orderedBlockedProgram 15 3).toLegacy :=
  ordered_blocked_all_order_coefficient_four 15 3

/-- The measured float64 configuration: 16-stage banks, tasks of eight banks. -/
theorem binary64_blocked_bound :
    general_all_order_coefficient_four_statement (orderedBlockedProgram 15 7).toLegacy :=
  ordered_blocked_all_order_coefficient_four 15 7

end
end StableQRReconstruction.Blocked
