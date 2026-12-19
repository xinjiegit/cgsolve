import RhsAllowance

/-! Exact geometry of the actual dyadic preparation and column restoration.
These are observations of `prepare`, not an alternative executed solver. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators

theorem euclideanNorm_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Vec n) :
    euclideanNorm (fun i => x (π i)) = euclideanNorm x := by
  unfold euclideanNorm
  rw [Equiv.sum_comp π (fun i => x i ^ 2)]

theorem frobeniusNorm_smul {n : ℕ} (a : ℝ) (A : Mat n) :
    frobeniusNorm (a • A) = |a| * frobeniusNorm A := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobeniusNorm_nonneg _))).mp
  simp only [frobeniusNorm_sq, Matrix.smul_apply, smul_eq_mul, mul_pow, sq_abs,
    Finset.mul_sum]

theorem frobeniusNorm_column_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Mat n) :
    frobeniusNorm (fun i j => A i (π j)) = frobeniusNorm A := by
  unfold frobeniusNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp π (fun j => A i j ^ 2)

theorem operatorNorm_row_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Mat n) :
    operatorNorm (fun i j => A (π i) j) = operatorNorm A := by
  unfold operatorNorm
  congr 1
  ext r
  have he : ∀ x : Vec n, euclideanNorm (Matrix.mulVec (fun i j => A (π i) j) x) =
      euclideanNorm (A.mulVec x) := fun x => euclideanNorm_permute π (A.mulVec x)
  simp only [Set.mem_ofPred_eq, he]

theorem operatorNorm_smul {n : ℕ} (a : ℝ) (A : Mat n) :
    operatorNorm (a • A) = |a| * operatorNorm A := by
  have he : euclideanMap (a • A) = a • euclideanMap A := by
    ext x i
    simp [euclideanMap, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [operatorNorm_eq_norm, he, norm_smul, Real.norm_eq_abs, operatorNorm_eq_norm]

def preparedInverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) : Mat D.n := fun i j => ((2 : ℝ) ^ k)⁻¹ * Ainv (π i) j

theorem prepared_physical_matrix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    physicalHighMatrix (prepare D k π) = (prepare D k π).high := by
  ext i j
  simp [physicalHighMatrix, physicalColumn, prepare]

theorem prepared_physical_rhs (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    physicalRhs (prepare D k π) = (2 : ℝ) ^ k • D.b := by
  ext i
  simp [physicalRhs, prepare, WordPair.value]

theorem prepared_inverse_left (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) :
    preparedInverse D k π Ainv * (prepare D k π).high = 1 := by
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  ext i j
  have hh := congrFun (congrFun hBA (π i)) (π j)
  change (∑ x, (((2 : ℝ) ^ k)⁻¹ * Ainv (π i) x) *
    ((2 : ℝ) ^ k * D.A x (π j))) = (1 : Mat D.n) i j
  simpa [Matrix.mul_apply, hk, mul_assoc, mul_left_comm, Matrix.one_apply] using hh

theorem prepared_inverse_right (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) :
    (prepare D k π).high * preparedInverse D k π Ainv = 1 := by
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  ext i j
  have hh := congrFun (congrFun hAB i) j
  change (∑ x, (2 : ℝ) ^ k * D.A i (π x) *
    (((2 : ℝ) ^ k)⁻¹ * Ainv (π x) j)) = (1 : Mat D.n) i j
  calc
    (∑ x, (2 : ℝ) ^ k * D.A i (π x) * (((2 : ℝ) ^ k)⁻¹ * Ainv (π x) j)) =
        ∑ x, D.A i (π x) * Ainv (π x) j := by
      apply Finset.sum_congr rfl
      intro x _
      field_simp
    _ = ∑ x, D.A i x * Ainv x j := Equiv.sum_comp π (fun x => D.A i x * Ainv x j)
    _ = (1 : Mat D.n) i j := hh

theorem prepared_frobeniusNorm (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    frobeniusNorm (prepare D k π).high = (2 : ℝ) ^ k * frobeniusNorm D.A := by
  calc
    _ = |(2 : ℝ) ^ k| * frobeniusNorm (fun i j => D.A i (π j)) :=
      frobeniusNorm_smul ((2 : ℝ) ^ k) (fun i j => D.A i (π j))
    _ = _ := by rw [frobeniusNorm_column_permute, abs_of_pos (zpow_pos (by norm_num) k)]

theorem prepared_inverse_operatorNorm (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) :
    operatorNorm (preparedInverse D k π Ainv) = ((2 : ℝ) ^ k)⁻¹ * operatorNorm Ainv := by
  calc
    _ = |((2 : ℝ) ^ k)⁻¹| * operatorNorm (fun i j => Ainv (π i) j) :=
      operatorNorm_smul (((2 : ℝ) ^ k)⁻¹) (fun i j => Ainv (π i) j)
    _ = _ := by rw [operatorNorm_row_permute, abs_of_pos (inv_pos.mpr (zpow_pos (by norm_num) k))]

theorem prepared_conditionQuantity (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) :
    operatorNorm (preparedInverse D k π Ainv) * frobeniusNorm (prepare D k π).high =
      conditionQuantity D Ainv := by
  rw [prepared_inverse_operatorNorm, prepared_frobeniusNorm]
  unfold conditionQuantity
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp

theorem prepared_exact_solution (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) :
    (preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π)) =
      fun i => (Ainv.mulVec D.b) (π i) := by
  rw [prepared_physical_rhs]
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  ext i
  simp [Matrix.mulVec, dotProduct, preparedInverse, hk, mul_assoc, mul_left_comm]

theorem restoration_relative_error {n : ℕ} (π : Equiv.Perm (Fin n)) (y x : Vec n) :
    euclideanNorm ((fun i => y (π.symm i)) - x) / euclideanNorm x =
      euclideanNorm (y - fun i => x (π i)) / euclideanNorm (fun i => x (π i)) := by
  rw [euclideanNorm_permute]
  congr 1
  have he := euclideanNorm_permute π ((fun i => y (π.symm i)) - x)
  change euclideanNorm ((fun i => y (π.symm i)) - x) =
    euclideanNorm (fun i => y i - x (π i))
  simpa only [Pi.sub_apply, Equiv.symm_apply_apply] using he.symm

theorem generalSolution_prepared_relative_error (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (Ainv : Mat D.n) :
    euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) /
        euclideanNorm (Ainv.mulVec D.b) =
      euclideanNorm (triangularSolve (D.q + 2) (terminalState D k π) σ -
        (preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π))) /
      euclideanNorm ((preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π))) := by
  rw [prepared_exact_solution]
  exact restoration_relative_error π _ _

theorem prepared_rhs_norm (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    euclideanNorm (physicalRhs (prepare D k π)) = (2 : ℝ) ^ k * euclideanNorm D.b := by
  rw [prepared_physical_rhs, euclideanNorm_smul, abs_of_pos (zpow_pos (by norm_num) k)]

theorem prepared_rhs_nonzero (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hb : D.b ≠ 0) : physicalRhs (prepare D k π) ≠ 0 := by
  rw [prepared_physical_rhs]
  exact smul_ne_zero (zpow_ne_zero _ (by norm_num)) hb

/-- Exact undoing of preparation on the already proved common-map RHS defect. -/
def originalRhsPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Vec D.n :=
  ((2 : ℝ) ^ k)⁻¹ • layeredRhsPerturbation D k π

theorem original_rhs_allowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 512) :
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b := by
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h := mul_le_mul_of_nonneg_left (layered_rhs_allowance D k π hu)
    (inv_pos.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) k)).le
  rw [prepared_rhs_norm] at h
  unfold originalRhsPerturbation
  rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr (zpow_pos (by norm_num) k))]
  calc
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * (rhsAllowance D * ((2 : ℝ) ^ k * euclideanNorm D.b)) := h
    _ = _ := by field_simp

theorem original_rhs_allowance_allOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 1024) :
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b :=
  original_rhs_allowance D k π (by linarith)

theorem original_rhs_allowance_largeOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    euclideanNorm (originalRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm D.b :=
  original_rhs_allowance_allOrder D k π (largeOrder_binary_edge D Ainv hBA hn hsmall)

theorem euclideanNorm_pos_iff {n : ℕ} (x : Vec n) : 0 < euclideanNorm x ↔ x ≠ 0 := by
  simp only [euclideanNorm_eq_norm, norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]

theorem exact_solution_nonzero (D : Input) (Ainv : Mat D.n)
    (hAB : D.A * Ainv = 1) (hb : D.b ≠ 0) : Ainv.mulVec D.b ≠ 0 := by
  intro hz
  have h := congrArg (fun x => D.A.mulVec x) hz
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact hb h

theorem exact_solution_norm_pos (D : Input) (Ainv : Mat D.n)
    (hAB : D.A * Ainv = 1) (hb : D.b ≠ 0) : 0 < euclideanNorm (Ainv.mulVec D.b) :=
  (euclideanNorm_pos_iff _).mpr (exact_solution_nonzero D Ainv hAB hb)

theorem prepared_solution_norm_pos (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hb : D.b ≠ 0) :
    0 < euclideanNorm ((preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π))) := by
  rw [prepared_exact_solution, euclideanNorm_permute]
  exact exact_solution_norm_pos D Ainv hAB hb

end
end StableQRReconstruction
