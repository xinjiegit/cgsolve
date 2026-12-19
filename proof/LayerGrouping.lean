import EliminationSchedule

/-! Exact grouping into the manuscript's 2*n-3 disjoint rank layers. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem sorted_rank_partition {α : Type*} (rank : α → ℕ) (m : ℕ) (L : List α)
    (hs : L.Pairwise (fun a b => rank a ≤ rank b)) (hb : ∀ a ∈ L, rank a ≤ m) :
    L.filter (fun a => rank a < m) ++ L.filter (fun a => rank a = m) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hh := (List.pairwise_cons.mp hs).1
    have ht := (List.pairwise_cons.mp hs).2
    have hab := hb a List.mem_cons_self
    have htail := fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    by_cases ha : rank a < m
    · have hne : rank a ≠ m := by omega
      simp [ha, hne, ih ht htail]
    · have hae : rank a = m := by omega
      have hnone : L.filter (fun b => rank b < m) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb'
        have hh' := hh b hb'
        simp only [decide_eq_true_eq]
        omega
      have hall : L.filter (fun b => rank b = m) = L := by
        apply List.filter_eq_self.mpr
        intro b hb'
        have hh' := hh b hb'
        have hb'' := htail b hb'
        simp only [decide_eq_true_eq]
        omega
      simp [hae, hnone, hall]

theorem sorted_rank_groups {α : Type*} (rank : α → ℕ) (m : ℕ) (L : List α)
    (hs : L.Pairwise (fun a b => rank a ≤ rank b)) (hb : ∀ a ∈ L, rank a < m) :
    (List.range m).flatMap (fun t => L.filter (fun a => rank a = t)) = L := by
  induction m generalizing L with
  | zero =>
    have hnil : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact Nat.not_lt_zero _ (hb a ha)
    simp only [List.range_zero, List.flatMap_nil, hnil]
  | succ m ih =>
    let K := L.filter (fun a => rank a < m)
    have hK := ih K (hs.filter _) (by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2)
    have hfilter (t : ℕ) (ht : t < m) :
        L.filter (fun a => rank a = t) = K.filter (fun a => rank a = t) := by
      dsimp [K]
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases h : rank a = t
      · simp [h, ht]
      · simp [h]
    have hflat (ts : List ℕ) (hts : ∀ t ∈ ts, t < m) :
        ts.flatMap (fun t => L.filter (fun a => rank a = t)) =
        ts.flatMap (fun t => K.filter (fun a => rank a = t)) := by
      induction ts with
      | nil => rfl
      | cons t ts ih' =>
        rw [List.flatMap_cons, List.flatMap_cons, hfilter t (hts t List.mem_cons_self),
          ih' (fun q hq => hts q (List.mem_cons_of_mem _ hq))]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      hflat (List.range m) (fun _ h => List.mem_range.mp h), hK]
    exact sorted_rank_partition rank m L hs (fun a ha => Nat.le_of_lt_succ (hb a ha))

theorem elimination_layers_flatten (n : ℕ) :
    (List.range (2 * n - 3)).flatMap (eliminationLayer n) = rankedEliminationTrace n :=
  sorted_rank_groups eliminationRank (2 * n - 3) (rankedEliminationTrace n)
    (rankedEliminationTrace_sorted n) (fun _ h => rankedEliminationTrace_rank_bound h)

/-- This fold is proved equal to the literal serial interpreter, including all
state-dependent coefficient generation and arbitrary maintenance policies. -/
theorem elimination_layers_fold (n p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n) :
    (List.range (2 * n - 3)).foldl (fun v t =>
      (eliminationLayer n t).foldl (eliminateGate p ct cb) v) s =
      (eliminationTrace n).foldl (eliminateGate p ct cb) s := by
  rw [← List.foldl_flatMap, elimination_layers_flatten, rankedEliminationTrace_fold]

theorem terminalState_layers (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (List.range (2 * D.n - 3)).foldl (fun v t =>
      (eliminationLayer D.n t).foldl (eliminateGate (D.q + 2) D.ct D.cb) v) (preparedPrefix D k π) =
        terminalState D k π := by
  rw [elimination_layers_fold]
  rfl

end
end StableQRReconstruction
