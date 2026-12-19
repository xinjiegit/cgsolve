import StateInvariants

/-! Actual reached lower zeros, independently of the upper projection highR. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem generate_identity_iff (p : ℕ) (ct cb : ℝ → ℤ) (a ell z f g : ℝ) :
    (generate p ct cb a ell z f g).form = .identity ↔ z = 0 := by
  by_cases hz : z = 0
  · simp only [generate, hz, ↓reduceIte]
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simp only [generate, hz, hd, ↓reduceIte, iff_false]
    intro h
    cases h
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    simp only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte, iff_false]
    intro h
    cases h

theorem eliminateGate_target_zero {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ji : Fin n × Fin n) (hji : ji.1 < ji.2) :
    (eliminateGate p ct cb s ji).high ji.2 ji.1 = 0 := by
  have hne := Ne.symm (ne_of_lt hji)
  by_cases hz : s.high ji.2 ji.1 = 0
  · simp only [eliminateGate, hz, generate_zero_victim, ↓reduceIte]
  · have hid : (generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
        (s.weight ji.1) (s.weight ji.2)).form ≠ .identity := by
      intro hid
      exact hz ((generate_identity_iff p ct cb _ _ _ _ _).mp hid)
    simp only [eliminateGate, hid, hne, lt_self_iff_false, ↓reduceIte]

theorem eliminateGate_earlier_column {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ji : Fin n × Fin n) (row col : Fin n) (hc : col < ji.1) :
    (eliminateGate p ct cb s ji).high row col = s.high row col := by
  simp only [eliminateGate]
  split
  · rfl
  · dsimp only
    split_ifs <;> rfl

theorem eliminateGate_other_row {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ji : Fin n × Fin n) (row col : Fin n) (hj : row ≠ ji.1) (hi : row ≠ ji.2) :
    (eliminateGate p ct cb s ji).high row col = s.high row col := by
  simp only [eliminateGate]
  split
  · rfl
  · simp only [hj, hi, ↓reduceIte]

def GateBefore {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem eliminationTrace_pairwise (n : ℕ) : (eliminationTrace n).Pairwise GateBefore := by
  unfold eliminationTrace
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    apply List.Pairwise.map
    · intro i k hik
      exact Or.inr ⟨rfl, hik⟩
    · exact (List.pairwise_lt_finRange n).filter _
  · apply (List.pairwise_lt_finRange n).imp
    intro j k hjk x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨l, _, rfl⟩
    exact Or.inl hjk

theorem fold_enforces_ordered {α β : Type*} (R : α → α → Prop) (P : α → β → Prop)
    (f : β → α → β) (hset : ∀ s a, P a (f s a))
    (hkeep : ∀ a b, R a b → ∀ s, P a s → P a (f s b))
    (as : List α) (horder : as.Pairwise R) (s : β) :
    ∀ a ∈ as, P a (as.foldl f s) := by
  induction as generalizing s with
  | nil => simp
  | cons b bs ih =>
    intro a ha
    have ho := List.pairwise_cons.mp horder
    rcases List.mem_cons.mp ha with hab | ha
    · subst a
      exact fold_preserves_of_mem (P b) f bs
        (fun old c hc h => hkeep b c (ho.1 c hc) old h) (f s b) (hset s b)
    · exact ih ho.2 (f s b) a ha

theorem eliminateGate_keeps_prior_zero {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (a b : Fin n × Fin n) (hab : GateBefore a b) (s : SolverState n)
    (hzero : a.1 < a.2 → s.high a.2 a.1 = 0) :
    a.1 < a.2 → (eliminateGate p ct cb s b).high a.2 a.1 = 0 := by
  intro ha
  rcases hab with hlt | ⟨heq, hlt⟩
  · rw [eliminateGate_earlier_column p ct cb s b a.2 a.1 hlt]
    exact hzero ha
  · have hj : a.2 ≠ b.1 := by rw [← heq]; exact Ne.symm (ne_of_lt ha)
    rw [eliminateGate_other_row p ct cb s b a.2 a.1 hj (ne_of_lt hlt)]
    exact hzero ha

theorem eliminationTrace_contains {n : ℕ} (j i : Fin n) (hji : j < i) :
    (j, i) ∈ eliminationTrace n := by
  simp only [eliminationTrace, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact ⟨j, List.mem_finRange j, i, ⟨List.mem_finRange i, by simpa⟩, rfl⟩

theorem elimination_upper {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n) :
    isUpper ((eliminationTrace n).foldl (eliminateGate p ct cb) s).high := by
  have h := fold_enforces_ordered GateBefore
    (fun ji (t : SolverState n) => ji.1 < ji.2 → t.high ji.2 ji.1 = 0)
    (eliminateGate p ct cb) (fun t ji hji => eliminateGate_target_zero p ct cb t ji hji)
    (eliminateGate_keeps_prior_zero p ct cb) (eliminationTrace n) (eliminationTrace_pairwise n) s
  intro i j hji
  exact h (j, i) (eliminationTrace_contains j i hji) hji

theorem terminal_upper (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    isUpper (terminalState D k π).high :=
  elimination_upper (D.q + 2) D.ct D.cb _

theorem terminal_highR_eq (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    highR (terminalState D k π) = (terminalState D k π).high := by
  funext i j
  unfold highR
  split_ifs with h
  · rfl
  · exact (terminal_upper D k π i j (lt_of_not_ge h)).symm

theorem eliminateGate_zero_victim {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ji : Fin n × Fin n) (hz : s.high ji.2 ji.1 = 0) :
    eliminateGate p ct cb s ji = s := by
  simp only [eliminateGate, hz, generate_zero_victim, ↓reduceIte]

theorem elimination_upper_bypass {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (hs : isUpper s.high) : (eliminationTrace n).foldl (eliminateGate p ct cb) s = s := by
  apply fold_preserves_of_mem (fun t => t = s) (eliminateGate p ct cb) (eliminationTrace n)
  · intro t ji hji ht
    rw [ht]
    exact eliminateGate_zero_victim p ct cb s ji (hs ji.2 ji.1 (eliminationTrace_order hji))
  · rfl

theorem terminal_upper_bypass (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hprefix : D.prefixEnabled = false) (hupper : isUpper (prepare D k π).high) :
    terminalState D k π = prepare D k π := by
  simp only [terminalState, hprefix, Bool.false_eq_true, ↓reduceIte]
  exact elimination_upper_bypass _ _ _ _ hupper

end
end StableQRReconstruction
