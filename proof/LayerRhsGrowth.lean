import EliminationLayer

/-! The manuscript's high/low recurrence on actual layer states, including the
complete prefix seed. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def layerState (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : SolverState D.n :=
  (List.range t).foldl (fun s rank => (eliminationLayer D.n rank).foldl
    (eliminateGate (D.q + 2) D.ct D.cb) s) (preparedPrefix D k π)

theorem layerState_zero (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    layerState D k π 0 = preparedPrefix D k π := rfl

theorem layerState_succ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) :
    layerState D k π (t + 1) = (eliminationLayer D.n t).foldl
      (eliminateGate (D.q + 2) D.ct D.cb) (layerState D k π t) := by
  simp only [layerState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem layerState_terminal (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    layerState D k π (2 * D.n - 3) = terminalState D k π := terminalState_layers D k π

theorem preparedPrefix_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    StoredWords (D.q + 2) (preparedPrefix D k π) := by
  unfold preparedPrefix
  split
  · exact haarPrefix_words (by omega) _ (prepared_words D k π)
  · exact prepared_words D k π

theorem layerState_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) :
    StoredWords (D.q + 2) (layerState D k π t) := by
  apply fold_preserves (StoredWords (D.q + 2)) _ _ _ _ (preparedPrefix_words D k π)
  intro s rank hs
  exact fold_preserves _ _ (fun v ij hv => eliminateGate_words (by omega) D.ct D.cb v hv ij) _ s hs

theorem layerState_positive (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) : PositiveWeights (layerState D k π t) := by
  apply fold_preserves PositiveWeights _ _ _ _ (preparedPrefix_positive D k π hu)
  intro s rank hs
  exact fold_preserves _ _ (fun v ij hv => eliminateGate_positive _ hu D.ct D.cb v hv ij) _ s hs

theorem eliminationLayer_order {n t : ℕ} {ij : Fin n × Fin n} (h : ij ∈ eliminationLayer n t) : ij.1 < ij.2 :=
  eliminationTrace_order ((rankedEliminationTrace_mem ij).mp (List.mem_filter.mp h).1)

theorem actual_layer_rhs_cone (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    let s := layerState D k π t
    let s' := layerState D k π (t + 1)
    let M := layerAction (D.q + 2) D.ct D.cb s (eliminationLayer D.n t)
    let h := physicalRhsHighAll s
    let l := physicalRhsLowAll s
    let hplus := physicalRhsHighAll s'
    let lplus := physicalRhsLowAll s'
    let au := 1 / (1 - D.u) ^ 2
    let β := D.u * (2 + D.u)
    let ru := au * (1 + D.u) ^ 2
    euclideanNorm (hplus - M h) ≤ au * β * euclideanNorm h ∧
    euclideanNorm ((hplus + lplus) - M (h + l)) ≤ au * β * (β * euclideanNorm h + euclideanNorm l) ∧
    euclideanNorm hplus ≤ ru * euclideanNorm h ∧
    euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h) := by
  simpa only [layerState_succ, Input.u] using elimination_layer_rhs_cone (by omega : 2 ≤ D.q + 2)
    hu D.ct D.cb (layerState D k π t) (layerState_words D k π t) (layerState_positive D k π hu t)
    (eliminationLayer D.n t) (eliminationLayer_disjoint D.n t) (fun _ h => eliminationLayer_order h)

theorem actual_rhs_high_low_growth (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    let H := fun j => euclideanNorm (physicalRhsHighAll (layerState D k π j))
    let Q := fun j => euclideanNorm (physicalRhsLowAll (layerState D k π j))
    let β := D.u * (2 + D.u)
    let r := (1 / (1 - D.u) ^ 2) * (1 + D.u) ^ 2
    H t ≤ r ^ t * H 0 ∧ Q t ≤ r ^ t * (Q 0 + (t : ℝ) * β * H 0) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  exact rhs_high_low_growth
    (fun j => euclideanNorm (physicalRhsHighAll (layerState D k π j)))
    (fun j => euclideanNorm (physicalRhsLowAll (layerState D k π j)))
    ((1 / (1 - D.u) ^ 2) * (1 + D.u) ^ 2) (D.u * (2 + D.u))
    (by positivity) (by positivity)
    (fun j => (actual_layer_rhs_cone D k π hu j).2.2.1)
    (fun j => (actual_layer_rhs_cone D k π hu j).2.2.2) t

theorem terminal_rhs_high_low_bounds (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 512) :
    let L := 2 * D.n - 3
    let P := (1 + D.u) ^ enabledHaarDepth D
    let β := D.u * (2 + D.u)
    let r := (1 / (1 - D.u) ^ 2) * (1 + D.u) ^ 2
    let B := euclideanNorm (physicalRhs (prepare D k π))
    euclideanNorm (physicalRhsHighAll (terminalState D k π)) ≤ r ^ L * (1 + D.u) * P * B ∧
    euclideanNorm (physicalRhsLowAll (terminalState D k π)) ≤
      r ^ L * (D.u + (L : ℝ) * β * (1 + D.u)) * P * B := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hg := actual_rhs_high_low_growth D k π (by linarith) (2 * D.n - 3)
  have hp := preparedPrefix_rhs_bounds D k π hu
  dsimp only at hg hp ⊢
  rw [layerState_terminal, layerState_zero] at hg
  have hr : 0 ≤ ((1 / (1 - D.u) ^ 2) * (1 + D.u) ^ 2) ^ (2 * D.n - 3) := by positivity
  have hh := mul_le_mul_of_nonneg_left hp.2.2.1 hr
  have hq := mul_le_mul_of_nonneg_left (add_le_add hp.2.2.2.1
    (mul_le_mul_of_nonneg_left hp.2.2.1
      (show 0 ≤ ((2 * D.n - 3 : ℕ) : ℝ) * (D.u * (2 + D.u)) by positivity))) hr
  constructor <;> nlinarith only [hg.1, hg.2, hh, hq]

end
end StableQRReconstruction
