import HaarStructure
import VectorBounds

/-! Reached root weights and normalized RHS pairs in the complete Haar forest.
All claims below refer to the literal folds in ConcreteSolver. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem haarPairs_nodup (n t : ℕ) : (haarPairs n t).Nodup := by
  unfold haarPairs
  apply List.Nodup.filterMap _ (List.nodup_finRange n)
  intro i j pair hi hj
  simp only [Option.mem_def] at hi hj
  split_ifs at hi with hb hk
  · split_ifs at hj with hb' hk'
    · have h1 := congrArg Prod.fst (Option.some.inj hi)
      have h2 := congrArg Prod.fst (Option.some.inj hj)
      exact h1.trans h2.symm

def PairDisjoint {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

theorem haarPairs_pairwise (n t : ℕ) : (haarPairs n t).Pairwise PairDisjoint := by
  have h := haarPairs_nodup n t
  exact h.imp_of_mem fun ha hb hne => haarPairs_disjoint ha hb hne

theorem haar_weight_fold_untouched {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (i : Fin n) (hi : ∀ pair ∈ L, i ≠ pair.1 ∧ i ≠ pair.2) :
    (L.foldl (haarRhsGate p) s).weight i = s.weight i := by
  induction L generalizing s with
  | nil => rfl
  | cons pair L ih =>
    rw [List.foldl_cons, ih _ (fun q hq => hi q (List.mem_cons_of_mem _ hq))]
    have h := hi pair List.mem_cons_self
    simp only [haarRhsGate, ite_eq_right (not_or.mpr h)]

theorem haar_weight_fold_pair {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (s : SolverState n) (pair : Fin n × Fin n) (hp : pair ∈ L) :
    (L.foldl (haarRhsGate p) s).weight pair.1 = wordMul p 2 (s.weight pair.1) ∧
    (L.foldl (haarRhsGate p) s).weight pair.2 = wordMul p 2 (s.weight pair.1) := by
  induction L generalizing s with
  | nil => simp only [List.not_mem_nil] at hp
  | cons q L ih =>
    have hhead := (List.pairwise_cons.mp hL).1
    have htail := (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp hp with he | hm
    · subst q
      have h1 : ∀ q ∈ L, pair.1 ≠ q.1 ∧ pair.1 ≠ q.2 := fun q hq =>
        ⟨(hhead q hq).1, (hhead q hq).2.1⟩
      have h2 : ∀ q ∈ L, pair.2 ≠ q.1 ∧ pair.2 ≠ q.2 := fun q hq =>
        ⟨(hhead q hq).2.2.1, (hhead q hq).2.2.2⟩
      rw [List.foldl_cons, haar_weight_fold_untouched p L _ _ h1,
        haar_weight_fold_untouched p L _ _ h2]
      simp only [haarRhsGate, true_or, or_true, ↓reduceIte, and_self]
    · have hh := hhead pair hm
      have he := ih htail (haarRhsGate p s q) hm
      rw [List.foldl_cons]
      simpa only [haarRhsGate, ite_eq_right (not_or.mpr ⟨Ne.symm hh.1, Ne.symm hh.2.2.1⟩)] using he

def haarRhsLevels {n : ℕ} (p : ℕ) (s : SolverState n) (t : ℕ) : SolverState n :=
  ((List.range t).flatMap (haarPairs n)).foldl (haarRhsGate p) s

theorem haarRhsLevels_zero {n : ℕ} (p : ℕ) (s : SolverState n) : haarRhsLevels p s 0 = s := rfl

theorem haarRhsLevels_succ {n : ℕ} (p : ℕ) (s : SolverState n) (t : ℕ) :
    haarRhsLevels p s (t + 1) = (haarPairs n t).foldl (haarRhsGate p) (haarRhsLevels p s t) := by
  simp only [haarRhsLevels, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.foldl_append]

theorem binaryRN_double_pow {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    wordMul p 2 ((2 : ℝ) ^ t) = (2 : ℝ) ^ (t + 1) := by
  rw [wordMul, ← pow_succ']
  apply binaryRN_exact
  simpa only [zpow_natCast] using binaryGridWord_zpow hp (t + 1 : ℕ)

/-- Every root of a complete block of length 2^t has the reached weight 2^t.
This includes both roots about to participate at level t. -/
theorem haar_active_root_weight {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : ∀ i, s.weight i = 1) (t : ℕ) (i : Fin n)
    (hroot : i.val % 2 ^ t = 0) (hcomplete : i.val + 2 ^ t ≤ n) :
    (haarRhsLevels p s t).weight i = (2 : ℝ) ^ t := by
  induction t generalizing i with
  | zero => simpa only [haarRhsLevels_zero, pow_zero] using hs i
  | succ t ih =>
    have ht : 0 < 2 ^ t := by positivity
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    have hroot' : i.val % 2 ^ t = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (by rw [hpow]; exact dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hroot))
    have hi := ih i hroot' (by rw [hpow] at hcomplete; omega)
    let k : Fin n := ⟨i.val + 2 ^ t, by rw [hpow] at hcomplete; omega⟩
    have hpair : (i, k) ∈ haarPairs n t := by
      apply (haarPairs_iff (i, k)).mpr
      exact ⟨by simpa only [hpow] using hroot, by simpa only [hpow] using hcomplete, rfl⟩
    rw [haarRhsLevels_succ, (haar_weight_fold_pair p _ (haarPairs_pairwise n t) _ (i, k) hpair).1,
      hi, binaryRN_double_pow hp]

theorem haar_participating_weights {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : ∀ i, s.weight i = 1) (t : ℕ) (pair : Fin n × Fin n) (hpair : pair ∈ haarPairs n t) :
    (haarRhsLevels p s t).weight pair.1 = (2 : ℝ) ^ t ∧
    (haarRhsLevels p s t).weight pair.2 = (2 : ℝ) ^ t := by
  have hh := (haarPairs_iff pair).mp hpair
  have hdiv : 2 ^ t ∣ pair.1.val := dvd_trans (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hh.1)
  have h1 := haar_active_root_weight hp s hs t pair.1 (Nat.mod_eq_zero_of_dvd hdiv)
    (by
      have : 0 < 2 ^ t := by positivity
      omega)
  have h2 := haar_active_root_weight hp s hs t pair.2
    (by rw [hh.2.2]; exact Nat.mod_eq_zero_of_dvd (dvd_add hdiv (dvd_refl _)))
    (by rw [hh.2.2]; omega)
  exact ⟨h1, h2⟩

def RhsSmallLow {n : ℕ} (p : ℕ) (s : SolverState n) : Prop :=
  ∀ i, SmallLow (binaryUnitRoundoff p) (s.rhs i)

theorem haarRhsGate_smallLow {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : RhsSmallLow p s) (pair : Fin n × Fin n) : RhsSmallLow p (haarRhsGate p s pair) := by
  intro i
  simp only [haarRhsGate]
  split_ifs <;> first | exact correct_smallLow hp _ _ _ | exact hs i

theorem haarRhsLevels_smallLow {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : RhsSmallLow p s) (t : ℕ) : RhsSmallLow p (haarRhsLevels p s t) :=
  fold_preserves (RhsSmallLow p) (haarRhsGate p) (fun s _ hs => haarRhsGate_smallLow hp s hs _)
    _ s hs

end
end StableQRReconstruction
