import MatrixAllowance

/-! The nonsingularity implication in §4.4. The scalar premise M*K < 1 is
explicit here; discharging it from the endpoint premises remains separate. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

theorem mulVec_norm_le_frobenius {n : ℕ} (A : Mat n) (x : Vec n) :
    euclideanNorm (A.mulVec x) ≤ frobeniusNorm A * euclideanNorm x := by
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg _) (euclideanNorm_nonneg _))).mp
  simp only [euclideanNorm_sq, mul_pow, frobeniusNorm_sq, Finset.sum_mul, Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Finset.sum_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

theorem operatorNorm_le_frobenius {n : ℕ} (A : Mat n) : operatorNorm A ≤ frobeniusNorm A :=
  operatorNorm_le_of_bound A _ (frobeniusNorm_nonneg A) (mulVec_norm_le_frobenius A)

theorem perturbed_matrix_injective {n : ℕ} (A B E : Mat n) (hBA : B * A = 1)
    {m : ℝ} (hE : frobeniusNorm E ≤ m * frobeniusNorm A)
    (hsmall : m * (operatorNorm B * frobeniusNorm A) < 1) :
    Function.Injective (A + E).mulVec := by
  have hker (x : Vec n) (hx : (A + E).mulVec x = 0) : x = 0 := by
    have hid : x = -B.mulVec (E.mulVec x) := by
      have hh := congrArg (fun y => B.mulVec y) hx
      rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hn : euclideanNorm x ≤ operatorNorm B * frobeniusNorm E * euclideanNorm x := by
      calc
        euclideanNorm x = euclideanNorm (B.mulVec (E.mulVec x)) := by
          calc
            _ = euclideanNorm (-B.mulVec (E.mulVec x)) := congrArg euclideanNorm hid
            _ = _ := euclideanNorm_neg _
        _ ≤ operatorNorm B * euclideanNorm (E.mulVec x) := mulVec_norm_le _ _
        _ ≤ operatorNorm B * (frobeniusNorm E * euclideanNorm x) :=
          mul_le_mul_of_nonneg_left (mulVec_norm_le_frobenius E x) (operatorNorm_nonneg B)
        _ = _ := by ring
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (operatorNorm_nonneg B))
      (euclideanNorm_nonneg x)
    by_contra hz
    have hp := (euclideanNorm_pos_iff x).mpr hz
    have hs := mul_lt_mul_of_pos_right hsmall hp
    nlinarith only [hn, he, hs]
  intro x y hxy
  have hz : (A + E).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) hz)

theorem terminal_physical_upper (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (physicalRetainedMatrix (terminalState D k π)).IsUpperTriangular := by
  intro i j hji
  have hne : i ≠ j := Ne.symm (ne_of_lt hji)
  simp only [physicalRetainedMatrix, terminal_upper D k π i j hji, hne, ↓reduceIte,
    add_zero, zero_div]

theorem terminal_completed_of_matrixAllowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1)
    (hM : matrixAllowance D * conditionQuantity D Ainv < 1) :
    terminalCompleted (terminalState D k π) := by
  let A := physicalHighMatrix (prepare D k π)
  let B := preparedInverse D k π Ainv
  let E := layeredMatrixPerturbation D k π
  let R := physicalRetainedMatrix (terminalState D k π)
  have hBA0 : B * A = 1 := by
    dsimp [A, B]
    rw [prepared_physical_matrix]
    exact prepared_inverse_left D k π Ainv hBA
  have hK : operatorNorm B * frobeniusNorm A = conditionQuantity D Ainv := by
    dsimp [A, B]
    rw [prepared_physical_matrix]
    exact prepared_conditionQuantity D k π Ainv
  have hAE := perturbed_matrix_injective A B E hBA0
    (layered_matrix_allowance D k π hcap Ainv hBA hsmall) (by rwa [hK])
  have hR : Function.Injective R.mulVec := by
    intro x y hxy
    apply hAE
    have hh := congrArg (fun z => (layeredCompleteInverse D k π).mulVec z) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hh
    have hid : layeredCompleteInverse D k π * R = A + E := by
      dsimp [R, A, E, layeredMatrixPerturbation]
      abel
    rwa [hid] at hh
  have hdet : R.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det R).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hR) |>.ne_zero
  have htri : R.IsUpperTriangular := terminal_physical_upper D k π
  rw [Matrix.det_of_isUpperTriangular htri] at hdet
  apply (terminalCompleted_iff_retained D k π (by linarith)).mpr
  intro i hz
  have hii : R i i = 0 := by
    dsimp [R, physicalRetainedMatrix]
    simp only [ite_true, hz, zero_div]
  exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hii)

end
end StableQRReconstruction
