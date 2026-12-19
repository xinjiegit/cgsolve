import KernelBounds
import ScalarProof

/-! Induction over actual prefix and elimination traces. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def DiagonalSmallLow {n : ℕ} (p : ℕ) (s : SolverState n) : Prop :=
  ∀ i, SmallLow (binaryUnitRoundoff p) ⟨s.high i i, s.diagonalLow i⟩

theorem zero_low_smallLow (p : ℕ) (a : ℝ) :
    SmallLow (binaryUnitRoundoff p) ⟨a, 0⟩ := by
  change |(0 : ℝ)| ≤ binaryUnitRoundoff p * |a + 0|
  simpa only [abs_zero, add_zero] using mul_nonneg (binaryUnitRoundoff_pos p).le (abs_nonneg a)

theorem generate_pivot_smallLow {p : ℕ} (hp : 1 ≤ p) (ct cb : ℝ → ℤ)
    (a ell z f g : ℝ) (h : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩) :
    SmallLow (binaryUnitRoundoff p) (generate p ct cb a ell z f g).pivot := by
  by_cases hz : z = 0
  · simpa only [generate, hz, ↓reduceIte] using h
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simp only [generate, hz, hd, ↓reduceIte]
    exact correct_smallLow hp _ _ _
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    simp only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte]
    exact correct_smallLow hp _ _ _

theorem diagonalUpdate_smallLow {p : ℕ} (hp : 1 ≤ p) (r : GateRecord) (v wh wl : ℝ) :
    SmallLow (binaryUnitRoundoff p) (diagonalUpdate p r v wh wl).2 := by
  unfold diagonalUpdate
  split_ifs <;> exact correct_smallLow hp _ _ _

theorem eliminateGate_diagonal_smallLow {n p : ℕ} (hp : 1 ≤ p)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : DiagonalSmallLow p s)
    (ji : Fin n × Fin n) (hji : ji.1 < ji.2) :
    DiagonalSmallLow p (eliminateGate p ct cb s ji) := by
  intro row
  have hne : ji.1 ≠ ji.2 := ne_of_lt hji
  let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2)
  have hr : generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2) = r := rfl
  have hpiv := generate_pivot_smallLow hp ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1)
    (s.high ji.2 ji.1) (s.weight ji.1) (s.weight ji.2) (hs ji.1)
  change SmallLow (binaryUnitRoundoff p) r.pivot at hpiv
  have hdiag := diagonalUpdate_smallLow hp r (s.high ji.1 ji.2) (s.high ji.2 ji.2)
    (s.diagonalLow ji.2)
  by_cases hid : r.form = .identity
  · simpa only [eliminateGate, show (generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1)
      (s.high ji.2 ji.1) (s.weight ji.1) (s.weight ji.2)).form = .identity from hid,
      ↓reduceIte] using hs row
  by_cases hj : row = ji.1
  · subst row
    simpa only [eliminateGate, hr, hid, ↓reduceIte, lt_self_iff_false, WordPair.scale] using
      pair_scale_smallLow r.topShift (binaryUnitRoundoff p) r.pivot hpiv
  by_cases hi : row = ji.2
  · subst row
    simpa only [eliminateGate, hr, hid, hj, ↓reduceIte, not_lt_of_gt hji,
      Ne.symm hne, WordPair.scale] using pair_scale_smallLow r.bottomShift (binaryUnitRoundoff p)
        (diagonalUpdate p r (s.high ji.1 ji.2) (s.high ji.2 ji.2) (s.diagonalLow ji.2)).2 hdiag
  · simpa only [eliminateGate, hr, hid, hj, hi, ↓reduceIte] using hs row

theorem fold_preserves_of_mem {α β : Type*} (P : β → Prop) (f : β → α → β)
    (as : List α) (h : ∀ b a, a ∈ as → P b → P (f b a)) (b : β) (hb : P b) :
    P (as.foldl f b) := by
  induction as generalizing b with
  | nil => exact hb
  | cons a as ih =>
    apply ih
    · intro c x hx hc
      exact h c x (List.mem_cons_of_mem a hx) hc
    · exact h b a (List.mem_cons_self) hb

theorem eliminationTrace_order {n : ℕ} {ji : Fin n × Fin n}
    (hji : ji ∈ eliminationTrace n) : ji.1 < ji.2 := by
  simp only [eliminationTrace, List.mem_flatMap, List.mem_map, List.mem_filter] at hji
  rcases hji with ⟨j, _, i, ⟨_, hi⟩, he⟩
  subst ji
  simpa only [decide_eq_true_eq] using hi

theorem haarPrefix_diagonalLow {n : ℕ} (p : ℕ) (s : SolverState n) :
    (haarPrefix p s).diagonalLow = s.diagonalLow := by
  unfold haarPrefix
  apply fold_preserves (fun t : SolverState n => t.diagonalLow = s.diagonalLow) (haarRhsGate p)
  · intro t ij h
    exact h
  · apply fold_preserves (fun t : SolverState n => t.diagonalLow = s.diagonalLow) _ _ _ s rfl
    intro old tile h
    apply fold_preserves (fun t : SolverState n => t.diagonalLow = s.diagonalLow)
      (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) _ _ old h
    intro t ij hh
    exact hh

theorem terminal_diagonal_smallLow (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    DiagonalSmallLow (D.q + 2) (terminalState D k π) := by
  unfold terminalState
  apply fold_preserves_of_mem (DiagonalSmallLow (D.q + 2))
    (eliminateGate (D.q + 2) D.ct D.cb) (eliminationTrace D.n)
  · intro s ji hji hs
    exact eliminateGate_diagonal_smallLow (by omega) D.ct D.cb s hs ji (eliminationTrace_order hji)
  · split_ifs
    · intro i
      have hlow := congrFun (haarPrefix_diagonalLow (D.q + 2) (prepare D k π)) i
      change _ = 0 at hlow
      change SmallLow (binaryUnitRoundoff (D.q + 2)) ⟨_, _⟩
      rw [hlow]
      exact zero_low_smallLow _ _

    · intro i
      exact zero_low_smallLow _ _

def StoredWords {n : ℕ} (p : ℕ) (s : SolverState n) : Prop :=
  (∀ i j, BinaryGridWord p (s.high i j)) ∧
  (∀ i, BinaryGridWord p (s.diagonalLow i)) ∧
  (∀ i, PairWords p (s.rhs i)) ∧ ∀ i, BinaryGridWord p (s.weight i)

theorem generate_words {p : ℕ} (hp : 1 ≤ p) (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hpair : PairWords p ⟨a, ell⟩) (hf : BinaryGridWord p f) (hg : BinaryGridWord p g) :
    let r := generate p ct cb a ell z f g
    BinaryGridWord p r.alpha ∧ BinaryGridWord p r.beta ∧
      BinaryGridWord p r.topWeight ∧ BinaryGridWord p r.bottomWeight ∧ PairWords p r.pivot := by
  by_cases hz : z = 0
  · simpa only [generate, hz, ↓reduceIte] using
      And.intro (binaryGridWord_zero p) ⟨binaryGridWord_zero p, hf, hg, hpair⟩
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simp only [generate, hz, hd, ↓reduceIte, maintainWeight]
    exact ⟨binaryRN_word hp _, correctedQuotient_word hp _ _,
      binaryGridWord_scale (binaryRN_word hp _) _, binaryGridWord_scale (binaryRN_word hp _) _,
      correct_words hp _ _ _⟩
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    simp only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte, maintainWeight]
    exact ⟨binaryRN_word hp _, correctedQuotient_word hp _ _,
      binaryGridWord_scale (binaryRN_word hp _) _, binaryGridWord_scale (binaryRN_word hp _) _,
      correct_words hp _ _ _⟩

theorem diagonalUpdate_words {p : ℕ} (hp : 1 ≤ p) (r : GateRecord) (v wh wl : ℝ) :
    BinaryGridWord p (diagonalUpdate p r v wh wl).1 ∧
      PairWords p (diagonalUpdate p r v wh wl).2 := by
  unfold diagonalUpdate
  split_ifs <;> exact ⟨(correct_words hp _ _ _).1, correct_words hp _ _ _⟩

theorem eliminateGate_words {n p : ℕ} (hp : 1 ≤ p) (ct cb : ℝ → ℤ)
    (s : SolverState n) (hs : StoredWords p s) (ji : Fin n × Fin n) :
    StoredWords p (eliminateGate p ct cb s ji) := by
  let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2)
  have hr : generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2) = r := rfl
  have hg := generate_words hp ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2) ⟨hs.1 _ _, hs.2.1 _⟩ (hs.2.2.2 _) (hs.2.2.2 _)
  change BinaryGridWord p r.alpha ∧ BinaryGridWord p r.beta ∧
    BinaryGridWord p r.topWeight ∧ BinaryGridWord p r.bottomWeight ∧ PairWords p r.pivot at hg
  have hd := diagonalUpdate_words hp r (s.high ji.1 ji.2) (s.high ji.2 ji.2) (s.diagonalLow ji.2)
  by_cases hid : r.form = .identity
  · simpa only [eliminateGate, hr, hid, ↓reduceIte] using hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row col
    simp only [eliminateGate, hr, hid, ↓reduceIte]
    split_ifs <;> first
      | exact hs.1 _ _
      | exact binaryGridWord_zero p
      | exact binaryGridWord_scale hg.2.2.2.2.1 _
      | exact binaryGridWord_scale hd.1 _
      | exact binaryGridWord_scale hd.2.1 _
      | exact binaryGridWord_scale (binaryRN_word hp _) _
  · intro row
    simp only [eliminateGate, hr, hid, ↓reduceIte]
    split_ifs <;> first
      | exact hs.2.1 _
      | exact binaryGridWord_scale hg.2.2.2.2.2 _
      | exact binaryGridWord_scale hd.2.2 _
  · intro row
    simp only [eliminateGate, hr, hid, ↓reduceIte]
    split_ifs <;> first
      | exact hs.2.2.1 _
      | exact pair_scale_words _ _ _ (deferredCorrect_words hp _ _ _)
  · intro row
    simp only [eliminateGate, hr, hid, ↓reduceIte]
    split_ifs <;> first
      | exact hs.2.2.2 _
      | exact hg.2.2.1
      | exact hg.2.2.2.1

theorem haarMatrixGate_words {n p : ℕ} (hp : 1 ≤ p) (first last : ℕ)
    (s : SolverState n) (hs : StoredWords p s) (ij : Fin n × Fin n) :
    StoredWords p (haarMatrixGate p first last s ij) := by
  refine ⟨?_, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  intro row col
  simp only [haarMatrixGate]
  split_ifs <;> first | exact hs.1 _ _ | exact binaryRN_word hp _

theorem haarRhsGate_words {n p : ℕ} (hp : 1 ≤ p)
    (s : SolverState n) (hs : StoredWords p s) (ij : Fin n × Fin n) :
    StoredWords p (haarRhsGate p s ij) := by
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro row
    simp only [haarRhsGate]
    split_ifs <;> first | exact hs.2.2.1 _ | exact correct_words hp _ _ _
  · intro row
    simp only [haarRhsGate]
    split_ifs <;> first | exact hs.2.2.2 _ | exact binaryRN_word hp _

theorem haarPrefix_words {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n) (hs : StoredWords p s) :
    StoredWords p (haarPrefix p s) := by
  unfold haarPrefix
  apply fold_preserves (StoredWords p) (haarRhsGate p) (fun t ij h => haarRhsGate_words hp t h ij)
  apply fold_preserves (StoredWords p) _ _ _ s hs
  intro t tile h
  exact fold_preserves (StoredWords p) _
    (fun old ij hold => haarMatrixGate_words hp _ _ old hold ij) _ t h

theorem prepared_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    StoredWords (D.q + 2) (prepare D k π) :=
  ⟨prepared_matrix_words D k π, fun _ => binaryGridWord_zero _, prepared_rhs_words D k π,
    fun _ => binaryGridWord_one (by omega)⟩

theorem terminal_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    StoredWords (D.q + 2) (terminalState D k π) := by
  unfold terminalState
  apply fold_preserves (StoredWords (D.q + 2)) _
    (fun s ji h => eliminateGate_words (by omega) D.ct D.cb s h ji)
  split_ifs
  · exact haarPrefix_words (by omega) _ (prepared_words D k π)
  · exact prepared_words D k π

def SubstitutionInvariant {n : ℕ} (p : ℕ) (v : SubstitutionState n) : Prop :=
  (∀ i, PairWords p (v.rhs i) ∧ SmallLow (binaryUnitRoundoff p) (v.rhs i)) ∧
    ∀ i, BinaryGridWord p (v.solution i)

theorem substitutionStep_invariant {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (σ : SkipZero) (v : SubstitutionState n) (hv : SubstitutionInvariant p v) (j : Fin n) :
    SubstitutionInvariant p (substitutionStep p s σ v j) := by
  constructor
  · intro i
    simp only [substitutionStep]
    split_ifs <;> first
      | exact hv.1 i
      | exact ⟨addProduct_words hp _ _ _, addProduct_smallLow hp _ _ _⟩
  · intro i
    simp only [substitutionStep, Function.update_apply]
    split_ifs <;> first | exact hv.2 i | exact correctedQuotient_word hp _ _

theorem descending_solve_invariant {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : StoredWords p s) (σ : SkipZero) :
    let initial : SubstitutionState n :=
      ⟨fun i => fastSum p (s.rhs i).high (s.rhs i).low, fun _ => 0⟩
    SubstitutionInvariant p
      ((List.finRange n).reverse.foldl (substitutionStep p s σ) initial) := by
  dsimp only
  apply fold_preserves (SubstitutionInvariant p) _
    (fun v j hv => substitutionStep_invariant hp s σ v hv j)
  exact ⟨fun i => ⟨fastSum_words hp _ _, fastSum_smallLow hp (hs.2.2.1 i).1 (hs.2.2.1 i).2⟩,
    fun _ => binaryGridWord_zero p⟩

theorem generalSolution_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (σ : SkipZero) (i : Fin D.n) : BinaryGridWord (D.q + 2) (generalSolution D k π σ i) :=
  (descending_solve_invariant (by omega) (terminalState D k π) (terminal_words D k π) σ).2 _

/-- This removes only the redundant high-divisor subgoal after the actual
retained diagonal sums have been proved nonzero; it does not assert completion. -/
theorem terminalCompleted_iff_retained (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    terminalCompleted (terminalState D k π) ↔
      ∀ i, (terminalState D k π).high i i + (terminalState D k π).diagonalLow i ≠ 0 := by
  rw [terminalCompleted_iff]
  constructor
  · intro h i
    exact (h i).1
  · intro h i
    exact ⟨h i, smallLow_high_nonzero D.u _ hu (terminal_diagonal_smallLow D k π i) (h i)⟩

theorem addProduct_zero_value {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (v : WordPair)
    (hv : PairWords p v) : (addProduct p α 0 v).value = v.value := by
  simp only [addProduct, product, wordMul, wordFMA, mul_zero, binaryRN_zero, neg_zero,
    zero_add, fastSum_word_zero p hv.1, wordAdd, binaryRN_exact p hv.2]
  exact fastSum_exact hp hv.1 hv.2

theorem final_normalization_exact {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : StoredWords p s) (i : Fin n) :
    (fastSum p (s.rhs i).high (s.rhs i).low).value = (s.rhs i).value :=
  fastSum_exact hp (hs.2.2.1 i).1 (hs.2.2.1 i).2

end
end StableQRReconstruction
