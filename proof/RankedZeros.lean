import LayerRhsGrowth

/-! Reached structural zeros for the actual rank-layer execution. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem eliminationLayer_mem_iff {n t : ℕ} (ij : Fin n × Fin n) :
    ij ∈ eliminationLayer n t ↔ ij.1 < ij.2 ∧ eliminationRank ij = t := by
  constructor
  · intro h
    exact ⟨eliminationLayer_order h, of_decide_eq_true (List.mem_filter.mp h).2⟩
  · rintro ⟨hij, hr⟩
    apply List.mem_filter.mpr
    exact ⟨(rankedEliminationTrace_mem ij).mpr (eliminationTrace_contains _ _ hij), by simpa only [decide_eq_true_eq] using hr⟩

theorem eliminateGate_later_rank_entry {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ij : Fin n × Fin n) (col row : Fin n)
    (hij : ij.1 < ij.2) (hcr : col < row)
    (hr : eliminationRank (col, row) < eliminationRank ij) :
    (eliminateGate p ct cb s ij).high row col = s.high row col := by
  by_cases hj : row = ij.1
  · subst row
    exact eliminateGate_earlier_column p ct cb s ij _ col hcr
  by_cases hi : row = ij.2
  · subst row
    have hc : col < ij.1 := by
      change col.val < ij.1.val
      have ho : ij.1.val < ij.2.val := hij
      have hc' : col.val < ij.2.val := hcr
      dsimp [eliminationRank] at hr
      omega
    exact eliminateGate_earlier_column p ct cb s ij _ col hc
  exact eliminateGate_other_row p ct cb s ij row col hj hi

theorem layerState_reached_zero (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (t : ℕ) (col row : Fin D.n) (hcr : col < row) (hr : eliminationRank (col, row) < t) :
    (layerState D k π t).high row col = 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [layerState_succ]
    by_cases hprev : eliminationRank (col, row) < t
    · apply fold_preserves_of_mem (fun s : SolverState D.n => s.high row col = 0) _ _ _ _ (ih hprev)
      intro s ij hij hs
      rw [eliminateGate_later_rank_entry _ D.ct D.cb s ij col row (eliminationLayer_order hij) hcr]
      · exact hs
      · rw [(eliminationLayer_mem_iff ij).mp hij |>.2]
        exact hprev
    · have heq : eliminationRank (col, row) = t := by omega
      have hm := (eliminationLayer_mem_iff (col, row)).mpr ⟨hcr, heq⟩
      have hpair := eliminateFold_pair (D.q + 2) D.ct D.cb (eliminationLayer D.n t)
        (eliminationLayer_disjoint D.n t) (layerState D k π t) (col, row) hm
      have hh := congrArg (fun r : SolverRow D.n => r.high col) (congrFun hpair 1)
      change _ = (eliminateGate (D.q + 2) D.ct D.cb (layerState D k π t) (col, row)).high row col at hh
      exact hh.trans (eliminateGate_target_zero _ D.ct D.cb _ _ hcr)

theorem layerState_earlier_pair_zero (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (t : ℕ) (ij : Fin D.n × Fin D.n) (hij : ij ∈ eliminationLayer D.n t)
    (col : Fin D.n) (hc : col < ij.1) :
    (layerState D k π t).high ij.1 col = 0 ∧ (layerState D k π t).high ij.2 col = 0 := by
  have ho := (eliminationLayer_mem_iff ij).mp hij
  have hc' : col.val < ij.1.val := hc
  have hij' : ij.1.val < ij.2.val := ho.1
  have ht := ho.2
  dsimp [eliminationRank] at ht
  constructor
  · apply layerState_reached_zero D k π t col ij.1 hc
    dsimp [eliminationRank]
    omega
  · apply layerState_reached_zero D k π t col ij.2 (hc.trans ho.1)
    dsimp [eliminationRank]
    omega

theorem preparedPrefix_diagonal_smallLow (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    DiagonalSmallLow (D.q + 2) (preparedPrefix D k π) := by
  unfold preparedPrefix
  split
  · intro i
    have hz := congrFun (haarPrefix_diagonalLow (D.q + 2) (prepare D k π)) i
    change _ = 0 at hz
    change SmallLow (binaryUnitRoundoff (D.q + 2)) ⟨_, _⟩
    rw [hz]
    exact zero_low_smallLow _ _
  · intro i
    exact zero_low_smallLow _ _

theorem layerState_diagonal_smallLow (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) :
    DiagonalSmallLow (D.q + 2) (layerState D k π t) := by
  apply fold_preserves (DiagonalSmallLow (D.q + 2)) _ _ _ _ (preparedPrefix_diagonal_smallLow D k π)
  intro s rank hs
  apply fold_preserves_of_mem (DiagonalSmallLow (D.q + 2)) _ _ _ s hs
  intro v ij hij hv
  exact eliminateGate_diagonal_smallLow (by omega) D.ct D.cb v hv ij (eliminationLayer_order hij)

end
end StableQRReconstruction
