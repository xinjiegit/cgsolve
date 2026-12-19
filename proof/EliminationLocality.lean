import RhsTransport

/-! Exact locality and commutation of state-dependent elimination gates. No
linearity of coefficient selection is assumed. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

structure SolverRow (n : ℕ) where
  high : Vec n
  diagonalLow : ℝ
  rhs : WordPair
  weight : ℝ

def solverRows {n : ℕ} (s : SolverState n) : Fin n → SolverRow n :=
  fun i => ⟨s.high i, s.diagonalLow i, s.rhs i, s.weight i⟩

theorem solverRows_injective {n : ℕ} : Function.Injective (@solverRows n) := by
  intro s v h
  have hh : s.high = v.high := funext fun i => congrArg SolverRow.high (congrFun h i)
  have hd : s.diagonalLow = v.diagonalLow := funext fun i => congrArg SolverRow.diagonalLow (congrFun h i)
  have hr : s.rhs = v.rhs := funext fun i => congrArg SolverRow.rhs (congrFun h i)
  have hw : s.weight = v.weight := funext fun i => congrArg SolverRow.weight (congrFun h i)
  cases s
  cases v
  simp only [SolverState.mk.injEq]
  exact ⟨hh, hd, hr, hw⟩

theorem eliminateGate_other_complete_row {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (i : Fin n) (h1 : i ≠ ij.1) (h2 : i ≠ ij.2) :
    solverRows (eliminateGate p ct cb s ij) i = solverRows s i := by
  simp only [eliminateGate]
  split
  · rfl
  · simp only [solverRows, ite_eq_right h1, ite_eq_right h2]

theorem eliminateGate_pair_local {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s v : SolverState n) (ij : Fin n × Fin n)
    (h : readRows ij (solverRows s) = readRows ij (solverRows v)) :
    readRows ij (solverRows (eliminateGate p ct cb s ij)) =
      readRows ij (solverRows (eliminateGate p ct cb v ij)) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h0h : s.high ij.1 = v.high ij.1 := congrArg SolverRow.high h0
  have h1h : s.high ij.2 = v.high ij.2 := congrArg SolverRow.high h1
  have h0d : s.diagonalLow ij.1 = v.diagonalLow ij.1 := congrArg SolverRow.diagonalLow h0
  have h1d : s.diagonalLow ij.2 = v.diagonalLow ij.2 := congrArg SolverRow.diagonalLow h1
  have h0r : s.rhs ij.1 = v.rhs ij.1 := congrArg SolverRow.rhs h0
  have h1r : s.rhs ij.2 = v.rhs ij.2 := congrArg SolverRow.rhs h1
  have h0w : s.weight ij.1 = v.weight ij.1 := congrArg SolverRow.weight h0
  have h1w : s.weight ij.2 = v.weight ij.2 := congrArg SolverRow.weight h1
  funext i
  fin_cases i <;>
    simp only [eliminateGate, h0h, h1h, h0d, h0r, h1r, h0w, h1w]
  all_goals
    split
    · simp only [readRows, solverRows,
        h0h, h1h, h0d, h1d, h0r, h1r, h0w, h1w]
    · simp [readRows, solverRows, h0h, h1h, h1d]

theorem pairDisjoint_symm {n : ℕ} {ij kl : Fin n × Fin n} (h : PairDisjoint ij kl) : PairDisjoint kl ij :=
  ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

theorem eliminateGate_disjoint_reads {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij kl : Fin n × Fin n) (hd : PairDisjoint ij kl) :
    readRows kl (solverRows (eliminateGate p ct cb s ij)) = readRows kl (solverRows s) := by
  funext i
  fin_cases i
  · exact eliminateGate_other_complete_row p ct cb s ij kl.1 (Ne.symm hd.1) (Ne.symm hd.2.2.1)
  · exact eliminateGate_other_complete_row p ct cb s ij kl.2 (Ne.symm hd.2.1) (Ne.symm hd.2.2.2)

/-- Disjoint gates commute with their actual generated guards, coefficients,
retained lows, deferred RHS words and arbitrary pure maintenance policies. -/
theorem eliminateGate_disjoint_commute {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij kl : Fin n × Fin n) (hd : PairDisjoint ij kl) :
    eliminateGate p ct cb (eliminateGate p ct cb s ij) kl =
      eliminateGate p ct cb (eliminateGate p ct cb s kl) ij := by
  have hsym := pairDisjoint_symm hd
  have hkl := eliminateGate_pair_local p ct cb (eliminateGate p ct cb s ij) s kl
    (eliminateGate_disjoint_reads p ct cb s ij kl hd)
  have hij := eliminateGate_pair_local p ct cb (eliminateGate p ct cb s kl) s ij
    (eliminateGate_disjoint_reads p ct cb s kl ij hsym)
  apply solverRows_injective
  funext i
  by_cases h1 : i = ij.1
  · subst i
    rw [eliminateGate_other_complete_row p ct cb _ kl _ hd.1 hd.2.1]
    exact (congrFun hij 0).symm
  by_cases h2 : i = ij.2
  · subst i
    rw [eliminateGate_other_complete_row p ct cb _ kl _ hd.2.2.1 hd.2.2.2]
    exact (congrFun hij 1).symm
  by_cases h3 : i = kl.1
  · subst i
    rw [eliminateGate_other_complete_row p ct cb _ ij _ hsym.1 hsym.2.1]
    exact congrFun hkl 0
  by_cases h4 : i = kl.2
  · subst i
    rw [eliminateGate_other_complete_row p ct cb _ ij _ hsym.2.2.1 hsym.2.2.2]
    exact congrFun hkl 1
  rw [eliminateGate_other_complete_row p ct cb _ kl _ h3 h4,
    eliminateGate_other_complete_row p ct cb _ ij _ h1 h2,
    eliminateGate_other_complete_row p ct cb _ ij _ h1 h2,
    eliminateGate_other_complete_row p ct cb _ kl _ h3 h4]

def eliminationRank {n : ℕ} (ij : Fin n × Fin n) : ℕ := ij.1.val + ij.2.val - 1

theorem elimination_equal_rank_disjoint {n : ℕ} {ij kl : Fin n × Fin n}
    (hij : ij.1 < ij.2) (hkl : kl.1 < kl.2) (hne : ij ≠ kl)
    (hr : eliminationRank ij = eliminationRank kl) : PairDisjoint ij kl := by
  have hi : ij.1.val < ij.2.val := hij
  have hk : kl.1.val < kl.2.val := hkl
  dsimp [eliminationRank] at hr
  have hfirst : ij.1 ≠ kl.1 := by
    intro h
    have hv := congrArg Fin.val h
    have he : ij.2 = kl.2 := Fin.ext (by omega)
    exact hne (Prod.ext h he)
  have hlast : ij.2 ≠ kl.2 := by
    intro h
    have hv := congrArg Fin.val h
    exact hfirst (Fin.ext (by omega))
  exact ⟨hfirst, (by intro h; have := congrArg Fin.val h; omega),
    (by intro h; have := congrArg Fin.val h; omega), hlast⟩

theorem eliminationRank_lt {n : ℕ} {ij : Fin n × Fin n} (hij : ij.1 < ij.2) :
    eliminationRank ij < 2 * n - 3 := by
  have hi := ij.1.isLt
  have hj := ij.2.isLt
  have h : ij.1.val < ij.2.val := hij
  dsimp [eliminationRank]
  omega

end
end StableQRReconstruction
