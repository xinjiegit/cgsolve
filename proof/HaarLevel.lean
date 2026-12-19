import RowPairs

/-! Whole-level error bounds from literal row kernels and disjointness. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem map_pair_literal {α β : Type*} (f : α → β) (a b : α) :
    (fun i : Fin 2 => f (![a, b] i)) = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

def observeHaarRows {n : ℕ} (obs : HaarRow n → ℝ) (s : SolverState n) : Vec n :=
  fun i => obs (haarRows s i)

theorem haar_level_transfer {n : ℕ} (p t : ℕ) (s : SolverState n)
    (obs : HaarRow n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hlocal : ∀ ij ∈ haarPairs n t,
      euclideanNorm ((fun i => obs (haarRowKernel p (readRows ij (haarRows s)) i)) -
        haarExact (restrictPair ij (observeHaarRows obs s))) ≤
      c * euclideanNorm (restrictPair ij (observeHaarRows obs s))) :
    let x := observeHaarRows obs s
    let y := observeHaarRows obs ((haarPairs n t).foldl (haarJointGate p) s)
    euclideanNorm (y - haarExactForest (haarPairs n t) x) ≤ c * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + c) * euclideanNorm x := by
  let L := haarPairs n t
  let x := observeHaarRows obs s
  let y := observeHaarRows obs (L.foldl (haarJointGate p) s)
  have hd : ∀ ij ∈ L, ij.1 ≠ ij.2 := fun _ h => ne_of_lt (haarPairs_order h)
  have hn := haarExactForest_norm L hd x
  have he : euclideanNorm (y - haarExactForest L x) ≤ c * euclideanNorm x := by
    apply disjoint_pair_norm_bound L (haarPairs_pairwise n t) hd _ _ c hc
    · intro i hi
      have hy := congrArg obs (haarJointFold_untouched p L s i hi)
      have hx := pairAction_fold_untouched (fun _ => haarExact) L x i hi
      change y i - haarExactForest L x i = 0
      dsimp [y, observeHaarRows]
      rw [hy]
      exact sub_eq_zero.mpr hx.symm
    · intro ij hij
      have hrows := haarJointFold_pair p L (haarPairs_pairwise n t) s ij hij (hd ij hij)
      have hy : restrictPair ij y = fun i => obs (haarRowKernel p (readRows ij (haarRows s)) i) := by
        funext i
        have h := congrArg obs (congrFun hrows i)
        fin_cases i <;> exact h
      have hx := pairAction_fold_pair (fun _ => haarExact) L (haarPairs_pairwise n t) x ij hij (hd ij hij)
      rw [restrictPair_sub, hy]
      change euclideanNorm (_ - restrictPair ij (L.foldl (fun v kl => pairAction haarExact kl v) x)) ≤ _
      rw [hx]
      exact hlocal ij hij
  have ht := euclideanNorm_add_le (haarExactForest L x) (y - haarExactForest L x)
  rw [add_sub_cancel, hn] at ht
  exact ⟨he, by nlinarith only [he, ht]⟩

theorem haar_level_column {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n) (t : ℕ)
    (hw : ∀ ij ∈ haarPairs n t, s.weight ij.1 = (2 : ℝ) ^ t ∧ s.weight ij.2 = (2 : ℝ) ^ t)
    (j : Fin n) :
    let x := physicalColumn s j
    let y := physicalColumn ((haarPairs n t).foldl (haarJointGate p) s) j
    euclideanNorm (y - haarExactForest (haarPairs n t) x) ≤ binaryUnitRoundoff p * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) * euclideanNorm x := by
  apply haar_level_transfer p t s (fun r => r.high j / Real.sqrt r.weight)
    (binaryUnitRoundoff p) (binaryUnitRoundoff_pos p).le
  intro ij hij
  have hw' := hw ij hij
  have he := (haar_matrix_gate_defect p ((2 : ℝ) ^ t) (by positivity)
    (s.high ij.1 j) (s.high ij.2 j)).1
  simp only [haarRowKernel, readRows, haarRows, observeHaarRows, restrictPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, hw'.1, hw'.2, binaryRN_double_pow hp,
    pow_succ'] at he ⊢
  convert he using 1
  congr 1
  congr 1
  funext i
  fin_cases i <;> rfl

theorem haar_level_rhs {n p : ℕ} (hp : 2 ≤ p) (hu : binaryUnitRoundoff p ≤ 1 / 512)
    (s : SolverState n) (t : ℕ) (hsw : StoredWords p s) (hsl : RhsSmallLow p s)
    (hw : ∀ ij ∈ haarPairs n t, s.weight ij.1 = (2 : ℝ) ^ t ∧ s.weight ij.2 = (2 : ℝ) ^ t) :
    let x := physicalRhs s
    let y := physicalRhs ((haarPairs n t).foldl (haarJointGate p) s)
    euclideanNorm (y - haarExactForest (haarPairs n t) x) ≤
      10 * binaryUnitRoundoff p ^ 2 * euclideanNorm x ∧
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) * euclideanNorm x := by
  have he := haar_level_transfer p t s (fun r => r.rhs.value / Real.sqrt r.weight)
    (10 * binaryUnitRoundoff p ^ 2) (by positivity) (by
      intro ij hij
      have hw' := hw ij hij
      have hh := (haar_rhs_gate_defect hp hu ((2 : ℝ) ^ t) (by positivity)
        (s.rhs ij.1) (s.rhs ij.2) (hsw.2.2.1 _) (hsw.2.2.1 _) (hsl _) (hsl _)).1
      simp only [haarRowKernel, readRows, haarRows, observeHaarRows, restrictPair,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw'.1, hw'.2, binaryRN_double_pow (by omega : 1 ≤ p),
        pow_succ'] at hh ⊢
      convert hh using 1
      congr 1
      congr 1
      funext i
      fin_cases i <;> rfl)
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hc : 10 * binaryUnitRoundoff p ^ 2 ≤ binaryUnitRoundoff p := by nlinarith
  have hscale := mul_le_mul_of_nonneg_right hc (euclideanNorm_nonneg (physicalRhs s))
  have hg : euclideanNorm (physicalRhs ((haarPairs n t).foldl (haarJointGate p) s)) ≤
      (1 + 10 * binaryUnitRoundoff p ^ 2) * euclideanNorm (physicalRhs s) := he.2
  exact ⟨he.1, by nlinarith only [hg, hscale]⟩

end
end StableQRReconstruction
