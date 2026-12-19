import ScalarClosure

/-! Exact observations of the literal descending substitution. In particular,
row replay uses the final computed quotient words, not postulated solutions. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def substitutionReplayStep {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (y : Vec n) (i : Fin n) (z : WordPair) (j : Fin n) : WordPair :=
  if i < j then
    if σ i.val j.val = true ∧ s.high i j = 0 then z
    else addProduct p (-y j) (s.high i j) z
  else z

def substitutionInitial {n : ℕ} (p : ℕ) (s : SolverState n) : SubstitutionState n :=
  ⟨fun i => fastSum p (s.rhs i).high (s.rhs i).low, fun _ => 0⟩

def substitutionFinal {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero) : SubstitutionState n :=
  (List.finRange n).reverse.foldl (substitutionStep p s σ) (substitutionInitial p s)

theorem substitution_fold_solution_unchanged {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (L : List (Fin n)) (v : SubstitutionState n) (i : Fin n) (hi : i ∉ L) :
    (L.foldl (substitutionStep p s σ) v).solution i = v.solution i := by
  apply fold_preserves_of_mem (fun w : SubstitutionState n => w.solution i = v.solution i)
    (substitutionStep p s σ) L _ v rfl
  intro w j hj hw
  have hne : i ≠ j := by intro h; subst j; exact hi hj
  simpa only [substitutionStep, Function.update_of_ne hne] using hw

theorem substitution_fold_rhs_unchanged {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (L : List (Fin n)) (v : SubstitutionState n) (i : Fin n) (hi : ∀ j ∈ L, j ≤ i) :
    (L.foldl (substitutionStep p s σ) v).rhs i = v.rhs i := by
  apply fold_preserves_of_mem (fun w : SubstitutionState n => w.rhs i = v.rhs i)
    (substitutionStep p s σ) L _ v rfl
  intro w j hj hw
  have hnot : ¬i < j := not_lt.mpr (hi j hj)
  simpa only [substitutionStep, ite_eq_right hnot] using hw

theorem substitution_fold_replay {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (L : List (Fin n)) (hL : L.Nodup) (v : SubstitutionState n) (i : Fin n) :
    (L.foldl (substitutionStep p s σ) v).rhs i =
      L.foldl (substitutionReplayStep p s σ (L.foldl (substitutionStep p s σ) v).solution i) (v.rhs i) := by
  induction L generalizing v with
  | nil => rfl
  | cons j L ih =>
    have hn := List.nodup_cons.mp hL
    let w := substitutionStep p s σ v j
    let out := L.foldl (substitutionStep p s σ) w
    have hy : out.solution j = correctedQuotient p ⟨s.high j j, s.diagonalLow j⟩ (v.rhs j) := by
      have hh := substitution_fold_solution_unchanged p s σ L w j hn.1
      change out.solution j = w.solution j at hh
      exact hh.trans (Function.update_self j _ v.solution)
    have hr : w.rhs i = substitutionReplayStep p s σ out.solution i (v.rhs i) j := by
      dsimp only [w, substitutionStep, substitutionReplayStep]
      rw [hy]
    simp only [List.foldl_cons]
    change out.rhs i = L.foldl (substitutionReplayStep p s σ out.solution i) _
    rw [← hr]
    exact ih hn.2 w

theorem substitution_fold_quotient {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (L : List (Fin n)) (hL : L.Pairwise (fun i j => j < i)) (v : SubstitutionState n) :
    ∀ i ∈ L, (L.foldl (substitutionStep p s σ) v).solution i =
      correctedQuotient p ⟨s.high i i, s.diagonalLow i⟩ ((L.foldl (substitutionStep p s σ) v).rhs i) := by
  induction L generalizing v with
  | nil => simp
  | cons j L ih =>
    have hp := List.pairwise_cons.mp hL
    intro i hi
    rcases List.mem_cons.mp hi with heq | hi
    · subst i
      rw [List.foldl_cons]
      have hn : j ∉ L := by intro hj; exact (lt_irrefl j) (hp.1 j hj)
      rw [substitution_fold_solution_unchanged p s σ L _ j hn,
        substitution_fold_rhs_unchanged p s σ L _ j (fun k hk => (hp.1 k hk).le)]
      simp only [substitutionStep, Function.update_self, lt_self_iff_false, ↓reduceIte]
    · simpa only [List.foldl_cons] using ih hp.2 (substitutionStep p s σ v j) i hi

theorem substitutionFinal_quotient {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero) (i : Fin n) :
    (triangularSolve p s σ) i =
      correctedQuotient p ⟨s.high i i, s.diagonalLow i⟩ ((substitutionFinal p s σ).rhs i) :=
  substitution_fold_quotient p s σ (List.finRange n).reverse
    (List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)) (substitutionInitial p s) i
    (List.mem_reverse.mpr (List.mem_finRange i))

theorem substitutionFinal_replay {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero) (i : Fin n) :
    (substitutionFinal p s σ).rhs i = (List.finRange n).reverse.foldl
      (substitutionReplayStep p s σ (triangularSolve p s σ) i) ((substitutionInitial p s).rhs i) :=
  substitution_fold_replay p s σ _ (List.nodup_reverse.mpr (List.nodup_finRange n)) _ i

theorem substitutionFinal_invariant {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : StoredWords p s) (σ : SkipZero) : SubstitutionInvariant p (substitutionFinal p s σ) :=
  descending_solve_invariant hp s hs σ

def substitutionTerm {n : ℕ} (s : SolverState n) (y : Vec n) (i j : Fin n) : ℝ :=
  if i < j then -y j * s.high i j else 0

theorem substitutionReplayStep_invariant {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (σ : SkipZero) (y : Vec n) (i j : Fin n) (z : WordPair)
    (hz : PairWords p z ∧ SmallLow (binaryUnitRoundoff p) z) :
    PairWords p (substitutionReplayStep p s σ y i z j) ∧
      SmallLow (binaryUnitRoundoff p) (substitutionReplayStep p s σ y i z j) := by
  unfold substitutionReplayStep
  split_ifs <;> first | exact hz | exact ⟨addProduct_words hp _ _ _, addProduct_smallLow hp _ _ _⟩

theorem substitutionReplayStep_error {n p : ℕ} (hp : 2 ≤ p) (s : SolverState n)
    (hs : StoredWords p s) (σ : SkipZero) (y : Vec n) (hy : ∀ j, BinaryGridWord p (y j))
    (i j : Fin n) (z : WordPair) (hz : PairWords p z ∧ SmallLow (binaryUnitRoundoff p) z)
    (hu : binaryUnitRoundoff p ≤ 1 / 12) :
    |(substitutionReplayStep p s σ y i z j).value - (z.value + substitutionTerm s y i j)| ≤
      5 * binaryUnitRoundoff p ^ 2 * (|z.value| + |substitutionTerm s y i j|) := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  by_cases hij : i < j
  · by_cases hskip : σ i.val j.val = true ∧ s.high i j = 0
    · rw [substitutionReplayStep, ite_eq_left hij, ite_eq_left hskip]
      simp only [substitutionTerm, ite_eq_left hij, hskip.2, mul_zero, add_zero, sub_self, abs_zero]
      positivity
    · have he := addProduct_error hp (binaryGridWord_neg (hy j)) (hs.1 i j) hz.1 hz.2
      have hh := mul_le_mul_of_nonneg_right (addProductConstant_le_five hu0 hu)
        (show 0 ≤ binaryUnitRoundoff p ^ 2 * (|z.value| + |-y j * s.high i j|) by positivity)
      simp only [substitutionReplayStep, substitutionTerm, ite_eq_left hij, ite_eq_right hskip]
      nlinarith only [he, hh]
  · simp only [substitutionReplayStep, substitutionTerm, ite_eq_right hij, add_zero, sub_self, abs_zero]
    positivity

end
end StableQRReconstruction
