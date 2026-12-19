import EliminationLocality

/-! Sorting by the manuscript's rank preserves the actual row program because
only disjoint row gates are moved across each other. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem elimination_rank_inversion_disjoint {n : ℕ} {a b : Fin n × Fin n}
    (ha : a.1 < a.2) (hb : b.1 < b.2) (hab : GateBefore a b)
    (hr : eliminationRank b < eliminationRank a) : PairDisjoint a b := by
  have horder : a.1.val < b.1.val ∨ (a.1.val = b.1.val ∧ a.2.val < b.2.val) := by
    rcases hab with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Fin.val h, h'⟩
  have ha' : a.1.val < a.2.val := ha
  have hb' : b.1.val < b.2.val := hb
  dsimp [eliminationRank] at hr
  constructor
  · intro h
    have := congrArg Fin.val h
    omega
  constructor
  · intro h
    have := congrArg Fin.val h
    omega
  constructor
  · intro h
    have := congrArg Fin.val h
    omega
  · intro h
    have := congrArg Fin.val h
    omega

theorem fold_orderedInsert_commuting {α S : Type*} (rank : α → ℕ) (step : S → α → S)
    (a : α) (L : List α)
    (hcomm : ∀ b ∈ L, rank b < rank a → ∀ s, step (step s b) a = step (step s a) b)
    (s : S) :
    (List.orderedInsert (fun x y => rank x ≤ rank y) a L).foldl step s = L.foldl step (step s a) := by
  induction L generalizing s with
  | nil => rfl
  | cons b L ih =>
    by_cases h : rank a ≤ rank b
    · simp only [List.orderedInsert_cons, h, ↓reduceIte, List.foldl_cons]
    · simp only [List.orderedInsert_cons, ite_eq_right h, List.foldl_cons]
      rw [ih (fun c hc => hcomm c (List.mem_cons_of_mem _ hc))]
      rw [hcomm b List.mem_cons_self (by omega)]

theorem elimination_insertionSort_fold {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise GateBefore)
    (hvalid : ∀ ij ∈ L, ij.1 < ij.2) (s : SolverState n) :
    (L.insertionSort (fun a b => eliminationRank a ≤ eliminationRank b)).foldl (eliminateGate p ct cb) s =
      L.foldl (eliminateGate p ct cb) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    rw [List.insertionSort_cons, fold_orderedInsert_commuting eliminationRank (eliminateGate p ct cb) a _]
    · exact ih ht (fun b hb => hvalid b (List.mem_cons_of_mem _ hb)) _
    · intro b hb hr v
      have hb' := (List.mem_insertionSort (fun a b => eliminationRank a ≤ eliminationRank b)).mp hb
      exact eliminateGate_disjoint_commute p ct cb v b a (pairDisjoint_symm
        (elimination_rank_inversion_disjoint (hvalid a List.mem_cons_self)
          (hvalid b (List.mem_cons_of_mem _ hb')) (hh b hb') hr))

def rankedEliminationTrace (n : ℕ) : List (Fin n × Fin n) :=
  (eliminationTrace n).insertionSort (fun a b => eliminationRank a ≤ eliminationRank b)

theorem rankedEliminationTrace_fold (n p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n) :
    (rankedEliminationTrace n).foldl (eliminateGate p ct cb) s =
      (eliminationTrace n).foldl (eliminateGate p ct cb) s :=
  elimination_insertionSort_fold p ct cb _ (eliminationTrace_pairwise n)
    (fun _ h => eliminationTrace_order h) s

theorem rankedEliminationTrace_mem {n : ℕ} (ij : Fin n × Fin n) :
    ij ∈ rankedEliminationTrace n ↔ ij ∈ eliminationTrace n := List.mem_insertionSort _

theorem rankedEliminationTrace_sorted (n : ℕ) :
    (rankedEliminationTrace n).Pairwise (fun a b => eliminationRank a ≤ eliminationRank b) := by
  exact List.pairwise_insertionSort _ _

def eliminationLayer (n t : ℕ) : List (Fin n × Fin n) :=
  (rankedEliminationTrace n).filter (fun ij => eliminationRank ij = t)

theorem eliminationTrace_nodup (n : ℕ) : (eliminationTrace n).Nodup := by
  apply (eliminationTrace_pairwise n).imp
  intro a b hab he
  subst b
  rcases hab with h | ⟨_, h⟩ <;> exact (lt_irrefl _ h)

theorem eliminationLayer_disjoint (n t : ℕ) : (eliminationLayer n t).Pairwise PairDisjoint := by
  have hn : (rankedEliminationTrace n).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.mpr (eliminationTrace_nodup n)
  apply (hn.filter _).imp_of_mem
  intro a b ha hb hne
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  exact elimination_equal_rank_disjoint
    (eliminationTrace_order ((rankedEliminationTrace_mem a).mp ha'.1))
    (eliminationTrace_order ((rankedEliminationTrace_mem b).mp hb'.1)) hne
    (by
      have haeq : eliminationRank a = t := of_decide_eq_true ha'.2
      have hbeq : eliminationRank b = t := of_decide_eq_true hb'.2
      exact haeq.trans hbeq.symm)

theorem rankedEliminationTrace_rank_bound {n : ℕ} {ij : Fin n × Fin n}
    (h : ij ∈ rankedEliminationTrace n) : eliminationRank ij < 2 * n - 3 :=
  eliminationRank_lt (eliminationTrace_order ((rankedEliminationTrace_mem ij).mp h))

theorem terminalState_ranked (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (rankedEliminationTrace D.n).foldl (eliminateGate (D.q + 2) D.ct D.cb) (preparedPrefix D k π) =
      terminalState D k π := by
  rw [rankedEliminationTrace_fold]
  rfl

end
end StableQRReconstruction
