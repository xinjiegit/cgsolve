import HaarMatrixTransport

/-! Full-dimensional deferred RHS cone and its scalar recurrence. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem supported_pair_norm {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (e : Vec n) (hoff : ∀ i, i ≠ ij.1 → i ≠ ij.2 → e i = 0) :
    euclideanNorm e = euclideanNorm (restrictPair ij e) := by
  have he : e = replacePair ij 0 (restrictPair ij e) := by
    funext i
    by_cases h1 : i = ij.1
    · subst i
      simp only [replacePair, restrictPair, ↓reduceIte, Matrix.cons_val_zero]
    by_cases h2 : i = ij.2
    · subst i
      simp only [replacePair, restrictPair, ite_eq_right h1, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [replacePair, ite_eq_right h1, ite_eq_right h2, Pi.zero_apply, hoff i h1 h2]
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
  conv_lhs => rw [he, replacePair_sq ij hne]
  have hz : restrictPair ij (0 : Vec n) = 0 := by funext i; fin_cases i <;> rfl
  simp only [hz, euclideanNorm_zero]
  ring

theorem restrictPair_norm_le {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (restrictPair ij x) ≤ euclideanNorm x :=
  (sq_le_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp (restrictPair_sq_le ij hne x)

theorem eliminateGate_other_rhs_weight {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (i : Fin n) (h1 : i ≠ ij.1) (h2 : i ≠ ij.2) :
    (eliminateGate p ct cb s ij).rhs i = s.rhs i ∧
    (eliminateGate p ct cb s ij).weight i = s.weight i := by
  simp only [eliminateGate]
  split
  · exact ⟨rfl, rfl⟩
  · simp only [ite_eq_right h1, ite_eq_right h2, and_self]

theorem executionMatrix_other {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (x : Vec n) (i : Fin n) (h1 : i ≠ ij.1) (h2 : i ≠ ij.2) :
    (executionMatrix p ct cb s ij).mulVec x i = x i := by
  rw [executionMatrix, embeddedMatrix_mulVec]
  simp only [pairAction, replacePair, ite_eq_right h1, ite_eq_right h2]

theorem executionMatrix_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) (x : Vec n) :
    restrictPair ij ((executionMatrix p ct cb s ij).mulVec x) =
      physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2) (restrictPair ij x) := by
  rw [executionMatrix, embeddedMatrix_mulVec, pairAction, restrict_replacePair ij hne, physicalMatrix_mulVec]

def actualHighDefect {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : Vec n :=
  physicalRhsHighAll (eliminateGate p ct cb s ij) -
    (executionMatrix p ct cb s ij).mulVec (physicalRhsHighAll s)

theorem actualHighDefect_norm_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) :
    euclideanNorm (actualHighDefect p ct cb s ij) = euclideanNorm
      (physicalRhsHigh (eliminateGate p ct cb s ij) ij -
        physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2) (physicalRhsHigh s ij)) := by
  rw [supported_pair_norm ij hne _ (by
    intro i h1 h2
    have ho := eliminateGate_other_rhs_weight p ct cb s ij i h1 h2
    simp only [actualHighDefect, Pi.sub_apply, executionMatrix_other p ct cb s ij _ i h1 h2,
      physicalRhsHighAll, ho.1, ho.2, sub_self]), actualHighDefect, restrictPair_sub, executionMatrix_pair p ct cb s ij hne]
  rfl

theorem actualRhsDefect_norm_pair {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) :
    euclideanNorm (actualRhsDefect p ct cb s ij) = euclideanNorm
      ((physicalRhsHigh (eliminateGate p ct cb s ij) ij + physicalRhsLow (eliminateGate p ct cb s ij) ij) -
        physicalForward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2)
          (physicalRhsHigh s ij + physicalRhsLow s ij)) := by
  rw [supported_pair_norm ij hne _ (by
    intro i h1 h2
    have ho := eliminateGate_other_rhs_weight p ct cb s ij i h1 h2
    simp only [actualRhsDefect, Pi.sub_apply, executionMatrix_other p ct cb s ij _ i h1 h2,
      physicalRhs, ho.1, ho.2, sub_self]), actualRhsDefect, restrictPair_sub, executionMatrix_pair p ct cb s ij hne]
  have hr (v : SolverState n) : restrictPair ij (physicalRhs v) = physicalRhsHigh v ij + physicalRhsLow v ij := by
    funext i
    fin_cases i <;> simp [restrictPair, physicalRhs, physicalRhsHigh, physicalRhsLow, WordPair.value, add_div]
  rw [hr, hr]

theorem eliminateGate_global_rhs_cone {n p : ℕ} (hp : 2 ≤ p) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : StoredWords p s) (hw : PositiveWeights s)
    (ij : Fin n × Fin n) (hij : ij.1 < ij.2) :
    let u := binaryUnitRoundoff p
    let au := 1 / (1 - u) ^ 2
    let β := u * (2 + u)
    let ru := au * (1 + u) ^ 2
    let H := euclideanNorm (physicalRhsHighAll s)
    let Q := euclideanNorm (physicalRhsLowAll s)
    euclideanNorm (actualHighDefect p ct cb s ij) ≤ au * β * H ∧
    euclideanNorm (actualRhsDefect p ct cb s ij) ≤ au * β * (β * H + Q) ∧
    euclideanNorm (physicalRhsHighAll (eliminateGate p ct cb s ij)) ≤ ru * H ∧
    euclideanNorm (physicalRhsLowAll (eliminateGate p ct cb s ij)) ≤ ru * (Q + β * H) := by
  let u := binaryUnitRoundoff p
  let au := 1 / (1 - u) ^ 2
  let β := u * (2 + u)
  let H := euclideanNorm (physicalRhsHighAll s)
  let Q := euclideanNorm (physicalRhsLowAll s)
  let M := executionMatrix p ct cb s ij
  let D := actualHighDefect p ct cb s ij
  let E := actualRhsDefect p ct cb s ij
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have ha : 0 ≤ au := by dsimp [au]; positivity
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hlocal := eliminateGate_rhs_cone hp hu1 ct cb s hs hw ij hij
  have hH : euclideanNorm (physicalRhsHigh s ij) ≤ H := restrictPair_norm_le ij (ne_of_lt hij) (physicalRhsHighAll s)
  have hQ : euclideanNorm (physicalRhsLow s ij) ≤ Q := restrictPair_norm_le ij (ne_of_lt hij) (physicalRhsLowAll s)
  have hD : euclideanNorm D ≤ au * β * H := by
    change euclideanNorm (actualHighDefect p ct cb s ij) ≤ _
    rw [actualHighDefect_norm_pair p ct cb s ij (ne_of_lt hij)]
    exact hlocal.1.trans (mul_le_mul_of_nonneg_left hH (mul_nonneg ha hb))
  have hE : euclideanNorm E ≤ au * β * (β * H + Q) := by
    change euclideanNorm (actualRhsDefect p ct cb s ij) ≤ _
    rw [actualRhsDefect_norm_pair p ct cb s ij (ne_of_lt hij)]
    exact hlocal.2.1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hH hb) hQ) (mul_nonneg ha hb))
  have hM := (execution_operatorNorm_bounds p hu1 ct cb s hw ij hij).1
  have hMh : euclideanNorm (M.mulVec (physicalRhsHighAll s)) ≤ au * H :=
    (mulVec_norm_le M _).trans (mul_le_mul_of_nonneg_right hM (euclideanNorm_nonneg _))
  have hMl : euclideanNorm (M.mulVec (physicalRhsLowAll s)) ≤ au * Q :=
    (mulVec_norm_le M _).trans (mul_le_mul_of_nonneg_right hM (euclideanNorm_nonneg _))
  have hh : physicalRhsHighAll (eliminateGate p ct cb s ij) = M.mulVec (physicalRhsHighAll s) + D := by
    dsimp [M, D, actualHighDefect]
    abel
  have hl : physicalRhsLowAll (eliminateGate p ct cb s ij) = M.mulVec (physicalRhsLowAll s) - D + E := by
    dsimp [M, D, E, actualHighDefect, actualRhsDefect]
    rw [← physicalRhs_high_add_low s, ← physicalRhs_high_add_low (eliminateGate p ct cb s ij), Matrix.mulVec_add]
    abel
  have hhi := euclideanNorm_add_le (M.mulVec (physicalRhsHighAll s)) D
  rw [← hh] at hhi
  have hlo := euclideanNorm_add_le (M.mulVec (physicalRhsLowAll s) - D) E
  rw [← hl] at hlo
  have htri := euclideanNorm_sub_le (M.mulVec (physicalRhsLowAll s)) D
  refine ⟨hD, hE, ?_, ?_⟩
  · change _ ≤ au * (1 + u) ^ 2 * H
    dsimp [β] at hD
    nlinarith only [hhi, hMh, hD]
  · change _ ≤ au * (1 + u) ^ 2 * (Q + β * H)
    dsimp [β] at hD hE ⊢
    nlinarith only [hlo, htri, hMl, hD, hE]

/-- The manuscript's coupled scalar induction, with arbitrary depth. -/
theorem rhs_high_low_growth (H Q : ℕ → ℝ) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ β)
    (hH : ∀ t, H (t + 1) ≤ r * H t)
    (hQ : ∀ t, Q (t + 1) ≤ r * (Q t + β * H t)) (t : ℕ) :
    H t ≤ r ^ t * H 0 ∧ Q t ≤ r ^ t * (Q 0 + (t : ℝ) * β * H 0) := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, le_refl, and_self]
  | succ t ih =>
    have hh := mul_le_mul_of_nonneg_left ih.1 hr
    have hq := mul_le_mul_of_nonneg_left
      (add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 hb)) hr
    rw [pow_succ, Nat.cast_succ]
    constructor <;> nlinarith only [hH t, hQ t, hh, hq]

end
end StableQRReconstruction
