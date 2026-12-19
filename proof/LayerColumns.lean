import ColumnTransitions
import RankedZeros

/-! Disjoint aggregation of the concrete retained matrix-column defects. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def rowColumnValue {n : ℕ} (row col : Fin n) (r : SolverRow n) : ℝ :=
  (r.high col + if row = col then r.diagonalLow else 0) / Real.sqrt r.weight

theorem eliminateFold_retained_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint) (s : SolverState n)
    (ij : Fin n × Fin n) (hij : ij ∈ L) (col : Fin n) :
    restrictPair ij (retainedColumn (L.foldl (eliminateGate p ct cb) s) col) =
      restrictPair ij (retainedColumn (eliminateGate p ct cb s ij) col) := by
  have he := eliminateFold_pair p ct cb L hL s ij hij
  funext i
  fin_cases i
  · exact congrArg (rowColumnValue ij.1 col) (congrFun he 0)
  · exact congrArg (rowColumnValue ij.2 col) (congrFun he 1)

theorem elimination_layer_column_bound {n p : ℕ} (hp : 2 ≤ p)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : StoredWords p s) (hw : PositiveWeights s)
    (hl : DiagonalSmallLow p s) (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint)
    (hd : ∀ ij ∈ L, ij.1 < ij.2) (col : Fin n)
    (hzero : ∀ ij ∈ L, col < ij.1 → s.high ij.1 col = 0 ∧ s.high ij.2 col = 0)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ ij ∈ L, gateColumnCharge (binaryUnitRoundoff p) ij col ≤ q) :
    let x := retainedColumn s col
    let y := retainedColumn (L.foldl (eliminateGate p ct cb) s) col
    let M := layerAction p ct cb s L
    let a := 1 / (1 - binaryUnitRoundoff p) ^ 2
    euclideanNorm (y - M x) ≤ a * binaryUnitRoundoff p * q * euclideanNorm x ∧
      euclideanNorm y ≤ a * (1 + binaryUnitRoundoff p * q) * euclideanNorm x := by
  let x := retainedColumn s col
  let y := retainedColumn (L.foldl (eliminateGate p ct cb) s) col
  let M := layerAction p ct cb s L
  let a := 1 / (1 - binaryUnitRoundoff p) ^ 2
  let e := y - M x
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hu1 : binaryUnitRoundoff p < 1 := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdistinct := fun ij hij => ne_of_lt (hd ij hij)
  have hoff (i) (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) : e i = 0 := by
    have hr := eliminateFold_untouched p ct cb L s i hi
    have hv := congrArg (rowColumnValue i col) hr
    have hm := pairAction_fold_untouched (layerPairMap p ct cb s) L x i hi
    change y i = x i at hv
    change M x i = x i at hm
    change y i - M x i = 0
    rw [hv, hm, sub_self]
  have hpair (ij) (hij : ij ∈ L) :
      euclideanNorm (restrictPair ij e) ≤ a * binaryUnitRoundoff p * q * euclideanNorm (restrictPair ij x) := by
    have hpairs := eliminateFold_retained_pair p ct cb L hL s ij hij col
    have hmap : restrictPair ij (M x) = layerPairMap p ct cb s ij (restrictPair ij x) :=
      pairAction_fold_pair _ L hL x ij hij (hdistinct ij hij)
    have hc := eliminateGate_column_pair_bound hp ct cb s hs hw hl ij (hd ij hij) col (hzero ij hij) hcap
    dsimp only [e]
    rw [restrictPair_sub, hpairs, hmap]
    apply hc.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq ij hij) (mul_nonneg ha hu0)) (euclideanNorm_nonneg _)
  have he := disjoint_pair_norm_bound L hL hdistinct e x (a * binaryUnitRoundoff p * q)
    (mul_nonneg (mul_nonneg ha hu0) hq0) hoff hpair
  have hm := layerAction_norm p hu1 ct cb s hw L hL hd x
  have hid : y = M x + e := by dsimp [e]; abel
  have ht := euclideanNorm_add_le (M x) e
  rw [← hid] at ht
  refine ⟨he, ?_⟩
  change euclideanNorm y ≤ a * (1 + binaryUnitRoundoff p * q) * euclideanNorm x
  change euclideanNorm (M x) ≤ a * euclideanNorm x at hm
  nlinarith only [ht, he, hm]

end
end StableQRReconstruction
