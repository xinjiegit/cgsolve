import LayerRhsGrowth

/-! Forward/inverse matrices of each actual disjoint layer and their common
operator-norm bounds. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def matrixTrace {α : Type*} {n : ℕ} (F : α → Mat n) (L : List α) : Mat n :=
  L.foldl (fun A a => F a * A) 1

theorem matrixTrace_nil {α : Type*} {n : ℕ} (F : α → Mat n) : matrixTrace F [] = 1 := rfl

theorem matrixTrace_acc {α : Type*} {n : ℕ} (F : α → Mat n) (L : List α) (A : Mat n) :
    L.foldl (fun B a => F a * B) A = matrixTrace F L * A := by
  induction L generalizing A with
  | nil => simp only [List.foldl_nil, matrixTrace, Matrix.one_mul]
  | cons a L ih =>
    have hc : matrixTrace F (a :: L) = matrixTrace F L * F a := by
      change L.foldl (fun B a => F a * B) (F a * 1) = _
      rw [Matrix.mul_one]
      exact ih (F a)
    rw [List.foldl_cons, hc]
    exact (ih (F a * A)).trans (Matrix.mul_assoc _ _ _).symm

theorem matrixTrace_cons {α : Type*} {n : ℕ} (F : α → Mat n) (a : α) (L : List α) :
    matrixTrace F (a :: L) = matrixTrace F L * F a := by
  rw [matrixTrace, List.foldl_cons, Matrix.mul_one, matrixTrace_acc]

theorem matrixTrace_append {α : Type*} {n : ℕ} (F : α → Mat n) (L K : List α) :
    matrixTrace F (L ++ K) = matrixTrace F K * matrixTrace F L := by
  rw [matrixTrace, List.foldl_append, matrixTrace_acc]
  rfl

theorem matrixTrace_inverse {α : Type*} {n : ℕ} (F G : α → Mat n) (L : List α)
    (h : ∀ a ∈ L, G a * F a = 1 ∧ F a * G a = 1) :
    matrixTrace G L.reverse * matrixTrace F L = 1 ∧
    matrixTrace F L * matrixTrace G L.reverse = 1 := by
  induction L with
  | nil => simp [matrixTrace]
  | cons a L ih =>
    have hi := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    simp only [List.reverse_cons, matrixTrace_append, matrixTrace_cons, matrixTrace_nil, Matrix.one_mul]
    constructor
    · calc
        _ = G a * (matrixTrace G L.reverse * matrixTrace F L) * F a := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hi.1, Matrix.mul_one, ha.1]
    · calc
        _ = matrixTrace F L * (F a * G a) * matrixTrace G L.reverse := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ha.2, Matrix.mul_one, hi.2]

theorem matrixTrace_mulVec {α : Type*} {n : ℕ} (F : α → Mat n) (L : List α) (x : Vec n) :
    (matrixTrace F L).mulVec x = L.foldl (fun v a => (F a).mulVec v) x := by
  induction L generalizing x with
  | nil => simp [matrixTrace]
  | cons a L ih => rw [matrixTrace_cons, ← Matrix.mulVec_mulVec, ih, List.foldl_cons]

def layerForwardMatrix {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (L : List (Fin n × Fin n)) : Mat n := matrixTrace (executionMatrix p ct cb s) L

def layerInverseMatrix {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (L : List (Fin n × Fin n)) : Mat n := matrixTrace (executionInverse p ct cb s) L.reverse

theorem layerForwardMatrix_mulVec {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (L : List (Fin n × Fin n)) (x : Vec n) :
    (layerForwardMatrix p ct cb s L).mulVec x = layerAction p ct cb s L x := by
  rw [layerForwardMatrix, matrixTrace_mulVec]
  simp only [executionMatrix, embeddedMatrix_mulVec, pairAction, physicalMatrix_mulVec,
    layerAction, layerPairMap]

theorem layer_matrices_inverse {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (L : List (Fin n × Fin n)) (hd : ∀ ij ∈ L, ij.1 < ij.2) :
    layerInverseMatrix p ct cb s L * layerForwardMatrix p ct cb s L = 1 ∧
    layerForwardMatrix p ct cb s L * layerInverseMatrix p ct cb s L = 1 :=
  matrixTrace_inverse _ _ L (fun ij hij => execution_matrix_inverse p hu ct cb s hs ij (hd ij hij))

theorem layer_matrices_norm {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 < ij.2) :
    operatorNorm (layerForwardMatrix p ct cb s L) ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 ∧
    operatorNorm (layerInverseMatrix p ct cb s L) ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hau : 1 ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith
  constructor
  · apply operatorNorm_le_of_bound _ _ (by positivity)
    intro x
    rw [layerForwardMatrix_mulVec]
    exact layerAction_norm p hu ct cb s hs L hL hd x
  · apply operatorNorm_le_of_bound _ _ (by positivity)
    intro x
    rw [layerInverseMatrix, matrixTrace_mulVec]
    let G := fun ij => physicalBackward (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2)
    have he : L.reverse.foldl (fun v ij => (executionInverse p ct cb s ij).mulVec v) x =
        L.reverse.foldl (fun v ij => pairAction (G ij) ij v) x := by
      simp only [executionInverse, embeddedMatrix_mulVec, pairAction, physicalInverseMatrix_mulVec, G]
    rw [he]
    have hrev : L.reverse.Pairwise PairDisjoint := List.pairwise_reverse.mpr (hL.imp (fun h => pairDisjoint_symm h))
    have hdrev := fun ij hij => hd ij (List.mem_reverse.mp hij)
    apply disjoint_pair_map_norm_bound L.reverse hrev (fun ij hij => ne_of_lt (hdrev ij hij)) _ _ _ hau
    · exact pairAction_fold_untouched G L.reverse x
    · intro ij hij
      rw [pairAction_fold_pair G L.reverse hrev x ij hij (ne_of_lt (hdrev ij hij))]
      exact generated_inverse_norm_bound p hu ct cb _ _ _ _ _ (hs _) (hs _) _

theorem operatorNorm_mul_le {n : ℕ} (A B : Mat n) : operatorNorm (A * B) ≤ operatorNorm A * operatorNorm B := by
  apply operatorNorm_le_of_bound _ _ (mul_nonneg (operatorNorm_nonneg A) (operatorNorm_nonneg B))
  intro x
  rw [← Matrix.mulVec_mulVec]
  have h1 := mulVec_norm_le A (B.mulVec x)
  have h2 := mul_le_mul_of_nonneg_left (mulVec_norm_le B x) (operatorNorm_nonneg A)
  nlinarith only [h1, h2]

end
end StableQRReconstruction
