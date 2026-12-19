import PairNorms

/-! The actual disjoint layer and the fixed common map determined by its reached
coefficient records. Locality proves these are the records used by execution. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem eliminateFold_untouched {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (s : SolverState n) (i : Fin n)
    (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) :
    solverRows (L.foldl (eliminateGate p ct cb) s) i = solverRows s i := by
  induction L generalizing s with
  | nil => rfl
  | cons ij L ih =>
    rw [List.foldl_cons, ih _ (fun kl hkl => hi kl (List.mem_cons_of_mem _ hkl))]
    exact eliminateGate_other_complete_row p ct cb s ij i (hi ij List.mem_cons_self).1 (hi ij List.mem_cons_self).2

theorem eliminateFold_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint) (s : SolverState n)
    (ij : Fin n × Fin n) (hij : ij ∈ L) :
    readRows ij (solverRows (L.foldl (eliminateGate p ct cb) s)) =
      readRows ij (solverRows (eliminateGate p ct cb s ij)) := by
  induction L generalizing s with
  | nil => simp only [List.not_mem_nil] at hij
  | cons kl L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp hij with he | hm
    · subst kl
      rw [List.foldl_cons]
      funext i
      fin_cases i
      · exact eliminateFold_untouched p ct cb L _ ij.1 (fun kl hkl => ⟨(hh kl hkl).1, (hh kl hkl).2.1⟩)
      · exact eliminateFold_untouched p ct cb L _ ij.2 (fun kl hkl => ⟨(hh kl hkl).2.2.1, (hh kl hkl).2.2.2⟩)
    · rw [List.foldl_cons, ih ht _ hm]
      exact eliminateGate_pair_local p ct cb _ _ ij (eliminateGate_disjoint_reads p ct cb s kl ij (hh ij hm))

def layerPairMap {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n) (ij : Fin n × Fin n) : Vec 2 → Vec 2 :=
  physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2)

def layerAction {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (L : List (Fin n × Fin n)) (x : Vec n) : Vec n :=
  L.foldl (fun v ij => pairAction (layerPairMap p ct cb s ij) ij v) x

theorem layerAction_add {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (L : List (Fin n × Fin n)) (x y : Vec n) :
    layerAction p ct cb s L (x + y) = layerAction p ct cb s L x + layerAction p ct cb s L y := by
  induction L generalizing x y with
  | nil => rfl
  | cons ij L ih =>
    simp only [layerAction, List.foldl_cons]
    have hf (a b : Vec 2) : layerPairMap p ct cb s ij (a + b) =
        layerPairMap p ct cb s ij a + layerPairMap p ct cb s ij b := physicalForward_add _ _ _ a b
    rw [pairAction_add _ hf]
    exact ih _ _

theorem layerAction_norm {n : ℕ} (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint)
    (hd : ∀ ij ∈ L, ij.1 < ij.2) (x : Vec n) :
    euclideanNorm (layerAction p ct cb s L x) ≤ (1 / (1 - binaryUnitRoundoff p) ^ 2) * euclideanNorm x := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hau : 1 ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith
  apply disjoint_pair_map_norm_bound L hL (fun ij hij => ne_of_lt (hd ij hij)) _ _ _ hau
  · exact pairAction_fold_untouched (layerPairMap p ct cb s) L x
  · intro ij hij
    rw [layerAction, pairAction_fold_pair _ L hL x ij hij (ne_of_lt (hd ij hij))]
    exact generated_physical_norm_bound p hu1 ct cb _ _ _ _ _ (hs _) (hs _) _

theorem eliminateFold_physical_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint) (s : SolverState n)
    (ij : Fin n × Fin n) (hij : ij ∈ L) :
    restrictPair ij (physicalRhsHighAll (L.foldl (eliminateGate p ct cb) s)) =
      physicalRhsHigh (eliminateGate p ct cb s ij) ij ∧
    restrictPair ij (physicalRhsLowAll (L.foldl (eliminateGate p ct cb) s)) =
      physicalRhsLow (eliminateGate p ct cb s ij) ij := by
  have he := eliminateFold_pair p ct cb L hL s ij hij
  constructor
  · funext i
    have h := congrArg (fun r : SolverRow n => r.rhs.high / Real.sqrt r.weight) (congrFun he i)
    fin_cases i <;> exact h
  · funext i
    have h := congrArg (fun r : SolverRow n => r.rhs.low / Real.sqrt r.weight) (congrFun he i)
    fin_cases i <;> exact h

/-- Equations (48)-(49) at one actual disjoint layer, with no pair-count factor
and no SmallLow premise on the deferred RHS. -/
theorem elimination_layer_rhs_cone {n p : ℕ} (hp : 2 ≤ p) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hsw : StoredWords p s) (hs : PositiveWeights s)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 < ij.2) :
    let h := physicalRhsHighAll s
    let l := physicalRhsLowAll s
    let hplus := physicalRhsHighAll (L.foldl (eliminateGate p ct cb) s)
    let lplus := physicalRhsLowAll (L.foldl (eliminateGate p ct cb) s)
    let M := layerAction p ct cb s L
    let Δ := hplus - M h
    let ε := (hplus + lplus) - M (h + l)
    let u := binaryUnitRoundoff p
    let au := 1 / (1 - u) ^ 2
    let β := u * (2 + u)
    let ru := au * (1 + u) ^ 2
    euclideanNorm Δ ≤ au * β * euclideanNorm h ∧
    euclideanNorm ε ≤ au * β * (β * euclideanNorm h + euclideanNorm l) ∧
    euclideanNorm hplus ≤ ru * euclideanNorm h ∧
    euclideanNorm lplus ≤ ru * (euclideanNorm l + β * euclideanNorm h) := by
  let h := physicalRhsHighAll s
  let l := physicalRhsLowAll s
  let hplus := physicalRhsHighAll (L.foldl (eliminateGate p ct cb) s)
  let lplus := physicalRhsLowAll (L.foldl (eliminateGate p ct cb) s)
  let M := layerAction p ct cb s L
  let Δ := hplus - M h
  let ε := (hplus + lplus) - M (h + l)
  let u := binaryUnitRoundoff p
  let au := 1 / (1 - u) ^ 2
  let β := u * (2 + u)
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have ha : 0 ≤ au := by dsimp [au]; positivity
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hdistinct := fun ij hij => ne_of_lt (hd ij hij)
  have hoff (i) (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) : Δ i = 0 ∧ ε i = 0 := by
    have hr := eliminateFold_untouched p ct cb L s i hi
    have hh := congrArg (fun r : SolverRow n => r.rhs.high / Real.sqrt r.weight) hr
    have hl := congrArg (fun r : SolverRow n => r.rhs.low / Real.sqrt r.weight) hr
    have hx := pairAction_fold_untouched (layerPairMap p ct cb s) L h i hi
    have hy := pairAction_fold_untouched (layerPairMap p ct cb s) L (h + l) i hi
    change hplus i = h i at hh
    change lplus i = l i at hl
    change M h i = h i at hx
    change M (h + l) i = (h + l) i at hy
    change hplus i - M h i = 0 ∧ (hplus + lplus) i - M (h + l) i = 0
    simp only [Pi.add_apply, hh, hl, hx, hy, sub_self, and_self]
  have hpair (ij) (hij : ij ∈ L) :
      euclideanNorm (restrictPair ij Δ) ≤ au * β * euclideanNorm (restrictPair ij h) ∧
      euclideanNorm (restrictPair ij ε) ≤ au * β *
        (β * euclideanNorm (restrictPair ij h) + euclideanNorm (restrictPair ij l)) := by
    have hpairs := eliminateFold_physical_pair p ct cb L hL s ij hij
    have hmap (x : Vec n) : restrictPair ij (M x) = layerPairMap p ct cb s ij (restrictPair ij x) :=
      pairAction_fold_pair _ L hL x ij hij (hdistinct ij hij)
    have hadd : restrictPair ij (hplus + lplus) = restrictPair ij hplus + restrictPair ij lplus := by
      funext i
      fin_cases i <;> rfl
    have hin : restrictPair ij (h + l) = physicalRhsHigh s ij + physicalRhsLow s ij := by
      funext i
      fin_cases i <;> rfl
    have hc := eliminateGate_rhs_cone hp hu1 ct cb s hsw hs ij (hd ij hij)
    dsimp [Δ, ε]
    rw [restrictPair_sub, restrictPair_sub, hadd, hpairs.1, hpairs.2, hmap, hmap, hin]
    exact ⟨hc.1, hc.2.1⟩
  have hD : euclideanNorm Δ ≤ au * β * euclideanNorm h :=
    disjoint_pair_norm_bound L hL hdistinct Δ h (au * β) (mul_nonneg ha hb)
      (fun i hi => (hoff i hi).1) (fun ij hij => (hpair ij hij).1)
  have hE : euclideanNorm ε ≤ au * β * (β * euclideanNorm h + euclideanNorm l) := by
    have hh := disjoint_pair_two_source_bound L hL hdistinct ε h l (au * β * β) (au * β)
      (by positivity) (by positivity) (fun i hi => (hoff i hi).2) (by
        intro ij hij
        nlinarith only [(hpair ij hij).2])
    nlinarith only [hh]
  have hMh := layerAction_norm p hu1 ct cb s hs L hL hd h
  have hMl := layerAction_norm p hu1 ct cb s hs L hL hd l
  change euclideanNorm (M h) ≤ au * euclideanNorm h at hMh
  change euclideanNorm (M l) ≤ au * euclideanNorm l at hMl
  have hid : hplus = M h + Δ := by dsimp [Δ]; abel
  have hlid : lplus = M l - Δ + ε := by
    dsimp [Δ, ε]
    rw [show M (h + l) = M h + M l from layerAction_add p ct cb s L h l]
    abel
  have ht := euclideanNorm_add_le (M h) Δ
  rw [← hid] at ht
  have htl := euclideanNorm_add_le (M l - Δ) ε
  rw [← hlid] at htl
  have hsub := euclideanNorm_sub_le (M l) Δ
  refine ⟨hD, hE, ?_, ?_⟩
  · change euclideanNorm hplus ≤ au * (1 + u) ^ 2 * euclideanNorm h
    dsimp [β] at hD
    nlinarith only [ht, hMh, hD]
  · change euclideanNorm lplus ≤ au * (1 + u) ^ 2 * (euclideanNorm l + β * euclideanNorm h)
    dsimp [β] at hD hE ⊢
    nlinarith only [htl, hsub, hMl, hD, hE]

end
end StableQRReconstruction
