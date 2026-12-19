import ConcreteSolver

/-! Local facts about the concrete definitions; no stability contracts are
assumed or asserted for the matrix trace. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem fastSum_words {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) : PairWords p (fastSum p a b) :=
  ⟨binaryRN_word hp _, binaryRN_word hp _⟩

theorem product_words {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) : PairWords p (product p a b) :=
  ⟨binaryRN_word hp _, binaryRN_word hp _⟩

theorem deferredCorrect_words {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (w v : WordPair) :
    PairWords p (deferredCorrect p α w v) :=
  ⟨binaryRN_word hp _, binaryRN_word hp _⟩

theorem correct_words {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (w v : WordPair) :
    PairWords p (correct p α w v) := fastSum_words hp _ _

theorem addProduct_words {p : ℕ} (hp : 1 ≤ p) (α a : ℝ) (v : WordPair) :
    PairWords p (addProduct p α a v) := fastSum_words hp _ _

theorem correctedQuotient_word {p : ℕ} (hp : 1 ≤ p) (a z : WordPair) :
    BinaryGridWord p (correctedQuotient p a z) := binaryRN_word hp _

/-- The branch guards themselves supply the high denominator's nonzeroness;
no assumption that a previously computed running pivot is nonzero is needed. -/
theorem selected_denominator_nonzero (a z : ℝ) (hz : z ≠ 0) :
    (if a ≠ 0 ∧ |a| ≥ |z| then a else z) ≠ 0 := by
  split_ifs with h
  · exact h.1
  · exact hz

theorem generate_zero_victim (p : ℕ) (ct cb : ℝ → ℤ) (a ell f g : ℝ) :
    generate p ct cb a ell 0 f g = ⟨.identity, 0, 0, 0, 0, f, g, ⟨a, ell⟩⟩ := by
  simp only [generate, ↓reduceIte]

theorem prefix_disabled_below_32 (D : Input) (hn : D.n < 32) :
    D.prefixEnabled = false := by
  cases he : D.prefixEnabled with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt hn (D.prefix_order he))

theorem maintained_weight_pos (policy : ℝ → ℤ) (f : ℝ) (hf : 0 < f) :
    0 < (maintainWeight policy f).1 :=
  mul_pos (zpow_pos (by norm_num) _) hf

theorem suffix_weight_positive (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (f g β : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let α := wordMul p (wordDiv p f g) β
    let h := wordFMA p α β 1
    0 < wordMul p f h ∧ 0 < wordMul p g h := by
  dsimp only
  have hr : 0 < wordDiv p f g := binaryRN_pos p hu (div_pos hf hg)
  have hs := binaryRN_mul_self_nonneg p hu.le (wordDiv p f g * β)
  have hα : 0 ≤ wordMul p (wordDiv p f g) β * β := by
    apply nonneg_of_mul_nonneg_left (b := wordDiv p f g) _ hr
    dsimp only [wordMul]
    nlinarith [hs]
  have hh : 0 < wordFMA p (wordMul p (wordDiv p f g) β) β 1 :=
    binaryRN_pos p hu (by linarith)
  exact ⟨binaryRN_pos p hu (mul_pos hf hh), binaryRN_pos p hu (mul_pos hg hh)⟩

theorem generate_weights_positive (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    0 < (generate p ct cb a ell z f g).topWeight ∧
      0 < (generate p ct cb a ell z f g).bottomWeight := by
  by_cases hz : z = 0
  · simpa only [generate, hz, ↓reduceIte] using And.intro hf hg
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hdec : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    have hs := suffix_weight_positive p hu f g
      (correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩) hf hg
    have hm := And.intro (maintained_weight_pos ct _ hs.1) (maintained_weight_pos cb _ hs.2)
    simpa only [generate, hz, hdec, ↓reduceIte] using hm
  · have hdec : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have hs := suffix_weight_positive p hu g f
      (correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩) hg hf
    have hm := And.intro (maintained_weight_pos ct _ hs.1) (maintained_weight_pos cb _ hs.2)
    simpa only [generate, hz, hdec, Bool.false_eq_true, ↓reduceIte] using hm

def PositiveWeights {n : ℕ} (s : SolverState n) : Prop := ∀ i, 0 < s.weight i

theorem haarMatrixGate_weights {n : ℕ} (p first last : ℕ) (s : SolverState n)
    (ij : Fin n × Fin n) : (haarMatrixGate p first last s ij).weight = s.weight := rfl

theorem haarRhsGate_positive {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (s : SolverState n) (hs : PositiveWeights s) (ij : Fin n × Fin n) :
    PositiveWeights (haarRhsGate p s ij) := by
  intro r
  change 0 < if r = ij.1 ∨ r = ij.2 then wordMul p 2 (s.weight ij.1) else s.weight r
  split_ifs
  · exact binaryRN_pos p hu (mul_pos (by norm_num) (hs ij.1))
  · exact hs r

theorem eliminateGate_positive {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (ji : Fin n × Fin n) : PositiveWeights (eliminateGate p ct cb s ji) := by
  intro r
  have hg := generate_weights_positive p hu ct cb (s.high ji.1 ji.1)
    (s.diagonalLow ji.1) (s.high ji.2 ji.1) (s.weight ji.1) (s.weight ji.2)
    (hs ji.1) (hs ji.2)
  simp only [eliminateGate]
  split
  · exact hs r
  · dsimp only
    split_ifs
    · exact hg.1
    · exact hg.2
    · exact hs r

/-- A generic list induction, applied below with preservation facts proved
for the literal updates. It is not an assumed execution invariant. -/
theorem fold_preserves {α β : Type*} (P : β → Prop) (f : β → α → β)
    (h : ∀ b a, P b → P (f b a)) (as : List α) (b : β) (hb : P b) :
    P (as.foldl f b) := by
  induction as generalizing b with
  | nil => exact hb
  | cons a as ih => exact ih (f b a) (h b a hb)

theorem haarPrefix_positive {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (s : SolverState n) (hs : PositiveWeights s) : PositiveWeights (haarPrefix p s) := by
  unfold haarPrefix
  apply fold_preserves PositiveWeights (haarRhsGate p)
      (fun b a hb => haarRhsGate_positive p hu b hb a)
  apply fold_preserves PositiveWeights _ _ _ s hs
  intro b tile hb
  apply fold_preserves PositiveWeights
    (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) _ _ b hb
  intro old ij hold
  exact hold

theorem terminal_weights_positive (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 12) : PositiveWeights (terminalState D k π) := by
  have hu' : binaryUnitRoundoff (D.q + 2) < 1 := by change D.u < 1; linarith
  unfold terminalState
  apply fold_preserves PositiveWeights _
    (fun b a hb => eliminateGate_positive _ hu' D.ct D.cb b hb a)
  have hp : PositiveWeights (prepare D k π) := by intro i; norm_num [prepare]
  split_ifs
  · exact haarPrefix_positive _ hu' _ hp
  · exact hp

theorem substitution_nonzero_coefficient {n : ℕ} (p : ℕ) (s : SolverState n)
    (σ : SkipZero) (v : SubstitutionState n) (i j : Fin n)
    (hij : i < j) (hnz : s.high i j ≠ 0) :
    (substitutionStep p s σ v j).rhs i =
      addProduct p (-(correctedQuotient p ⟨s.high j j, s.diagonalLow j⟩ (v.rhs j)))
        (s.high i j) (v.rhs i) := by
  simp only [substitutionStep, hij, hnz, and_false, ↓reduceIte]

theorem restore_permutation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (σ : SkipZero) (j : Fin D.n) :
    generalSolution D k π σ (π j) =
      triangularSolve (D.q + 2) (terminalState D k π) σ j := by
  simp only [generalSolution, Equiv.symm_apply_apply]

theorem terminalCompleted_iff {n : ℕ} (s : SolverState n) :
    terminalCompleted s ↔ ∀ i, s.high i i + s.diagonalLow i ≠ 0 ∧ s.high i i ≠ 0 := by
  simp only [terminalCompleted, virtualR, highR, le_refl, ↓reduceIte]

end
end StableQRReconstruction
