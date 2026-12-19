import MatrixTransport
import PreparationGeometry

/-! Equations (46)-(47), for the actual retained matrix and the same complete
transport used for the deferred RHS. No matrix-error contract is assumed. -/
namespace StableQRReconstruction
noncomputable section

def matrixAllowance (D : Input) : ℝ :=
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  ((L : ℝ) + 3 / 7 + (H : ℝ)) * D.u * a ^ 2 * W ^ (L - 1) * (1 + D.u) ^ H

def matrixGrowthAllowance (D : Input) : ℝ :=
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  W ^ (2 * D.n - 3) * (1 + D.u) ^ enabledHaarDepth D

theorem matrixAllowance_nonneg (D : Input) : 0 ≤ matrixAllowance D := by
  have hu := (binaryUnitRoundoff_pos (D.q + 2)).le
  unfold matrixAllowance Input.u
  positivity

theorem matrixGrowthAllowance_nonneg (D : Input) : 0 ≤ matrixGrowthAllowance D := by
  have hu := (binaryUnitRoundoff_pos (D.q + 2)).le
  unfold matrixGrowthAllowance Input.u
  positivity

/-- Bernoulli's product estimate has no depth restriction, even when H*u ≥ 1. -/
theorem prefix_product_bound {u : ℝ} (hu : 0 ≤ u) (H : ℕ) :
    (1 - (H : ℝ) * u) * (1 + u) ^ H ≤ 1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hh : 0 ≤ ((H : ℝ) + 1) * u ^ 2 * (1 + u) ^ H := by positivity
    rw [Nat.cast_succ, pow_succ]
    nlinarith only [ih, hh]

theorem prefix_power_defect {u : ℝ} (hu : 0 ≤ u) (H : ℕ) :
    (1 + u) ^ H - 1 ≤ (H : ℝ) * u * (1 + u) ^ H := by
  nlinarith only [prefix_product_bound hu H]

theorem retainedColumn_prefix_eq (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (j : Fin D.n) :
    retainedColumn (preparedPrefix D k π) j = physicalColumn (preparedPrefix D k π) j := by
  unfold retainedColumn
  rw [preparedPrefix_retained_eq_high]
  rfl

theorem layered_matrix_column_allowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) (j : Fin D.n) :
    euclideanNorm (fun i => layeredMatrixPerturbation D k π i j) ≤
      matrixAllowance D * euclideanNorm (physicalColumn (prepare D k π) j) := by
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  let P := (1 + D.u) ^ H
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  let J := (L : ℝ) + 3 / 7
  let B := euclideanNorm (physicalColumn (prepare D k π) j)
  let Qinv := haarMatrixOfTrace (enabledHaarTrace D).reverse
  let d := (inverseLayerPrefix D k π L).mulVec (retainedColumn (terminalState D k π) j) -
    retainedColumn (preparedPrefix D k π) j
  let pref := Qinv.mulVec (retainedColumn (preparedPrefix D k π) j) - physicalColumn (prepare D k π) j
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hB : 0 ≤ B := euclideanNorm_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have ha : 1 ≤ a := (matrix_growth_base D (by linarith)).1
  have hW : 1 ≤ W := (matrix_growth_base D (by linarith)).2
  have hf : 1 ≤ a ^ 2 * W ^ (L - 1) := by
    have hh := mul_le_mul (show 1 ≤ a ^ 2 by nlinarith) (one_le_pow₀ hW : 1 ≤ W ^ (L - 1))
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    simpa only [one_mul] using hh
  have hcoef : 0 ≤ J * D.u * a ^ 2 * W ^ (L - 1) := by dsimp [J]; positivity
  have hseed := preparedPrefix_column_bounds D k π j
  dsimp only at hseed
  have hbase := layer_column_transport_bound D k π hcap Ainv hBA hsmall j
  change euclideanNorm d ≤ J * D.u * a ^ 2 * W ^ (L - 1) *
    euclideanNorm (retainedColumn (preparedPrefix D k π) j) at hbase
  have hd : euclideanNorm d ≤ J * D.u * a ^ 2 * W ^ (L - 1) * (P * B) := by
    apply hbase.trans
    apply mul_le_mul_of_nonneg_left _ hcoef
    rw [retainedColumn_prefix_eq]
    exact hseed.1
  have hid : (fun i => layeredMatrixPerturbation D k π i j) = Qinv.mulVec d + pref := by
    change ((layeredCompleteInverse D k π).mulVec (retainedColumn (terminalState D k π) j) -
      physicalColumn (prepare D k π) j) = _
    dsimp [layeredCompleteInverse, Qinv, d, pref, L]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have hn : euclideanNorm (Qinv.mulVec d) = euclideanNorm d :=
    haarMatrixOfTrace_isometry _ (fun ij hij => enabledHaarTrace_order D ij (List.mem_reverse.mp hij)) d
  have hpref : euclideanNorm pref ≤ (P - 1) * B := by
    dsimp [pref, Qinv]
    rw [retainedColumn_prefix_eq, haarMatrixOfTrace_mulVec]
    exact hseed.2
  have hp := mul_le_mul_of_nonneg_right (prefix_power_defect hu0 H) hB
  have hfh := mul_le_mul_of_nonneg_right hf (show 0 ≤ (H : ℝ) * D.u * P * B by positivity)
  have ht := euclideanNorm_add_le (Qinv.mulVec d) pref
  rw [← hid, hn] at ht
  change _ ≤ (J + (H : ℝ)) * D.u * a ^ 2 * W ^ (L - 1) * P * B
  change (P - 1) * B ≤ (H : ℝ) * D.u * P * B at hp
  nlinarith only [ht, hd, hpref, hp, hfh]

theorem layered_matrix_allowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    frobeniusNorm (layeredMatrixPerturbation D k π) ≤
      matrixAllowance D * frobeniusNorm (physicalHighMatrix (prepare D k π)) :=
  frobeniusNorm_column_bound _ _ _ (matrixAllowance_nonneg D)
    (layered_matrix_column_allowance D k π hcap Ainv hBA hsmall)

theorem layered_complete_inverse_norm (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    operatorNorm (layeredCompleteInverse D k π) ≤ (1 / (1 - D.u) ^ 2) ^ (2 * D.n - 3) := by
  apply (operatorNorm_mul_le _ _).trans
  have hq := haarMatrixOfTrace_operatorNorm_le (enabledHaarTrace D).reverse
    (fun ij hij => enabledHaarTrace_order D ij (List.mem_reverse.mp hij))
  have hh := mul_le_mul hq (inverseLayerPrefix_norm D k π hu (2 * D.n - 3))
    (operatorNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using hh

theorem layered_matrix_coupled_column_growth (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (j : Fin D.n) :
    operatorNorm (layeredCompleteInverse D k π) * euclideanNorm (retainedColumn (terminalState D k π) j) ≤
      matrixGrowthAllowance D * euclideanNorm (physicalColumn (prepare D k π) j) := by
  let a := 1 / (1 - D.u) ^ 2
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  let L := 2 * D.n - 3
  let P := (1 + D.u) ^ enabledHaarDepth D
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hg := actual_column_growth D k π hcap L j
  rw [layerState_terminal] at hg
  have hh := mul_le_mul (layered_complete_inverse_norm D k π (by linarith)) hg
    (euclideanNorm_nonneg _) (pow_nonneg ha L)
  have he : a ^ L * (a * (1 + 10 / 7 * D.u)) ^ L = W ^ L := by
    rw [← mul_pow]
    congr 1
    dsimp [W]
    ring
  change _ ≤ a ^ L * ((a * (1 + 10 / 7 * D.u)) ^ L *
    euclideanNorm (retainedColumn (preparedPrefix D k π) j)) at hh
  rw [← mul_assoc, he, retainedColumn_prefix_eq] at hh
  have hs := mul_le_mul_of_nonneg_left (preparedPrefix_column_bounds D k π j).1 (pow_nonneg hW L)
  change _ ≤ W ^ L * P * _
  nlinarith only [hh, hs]

theorem layered_matrix_coupled_growth (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) :
    operatorNorm (layeredCompleteInverse D k π) * frobeniusNorm (physicalRetainedMatrix (terminalState D k π)) ≤
      matrixGrowthAllowance D * frobeniusNorm (physicalHighMatrix (prepare D k π)) := by
  have hh := frobeniusNorm_column_bound
    (operatorNorm (layeredCompleteInverse D k π) • physicalRetainedMatrix (terminalState D k π))
    (physicalHighMatrix (prepare D k π)) (matrixGrowthAllowance D) (matrixGrowthAllowance_nonneg D) (by
      intro j
      change euclideanNorm (operatorNorm (layeredCompleteInverse D k π) • retainedColumn (terminalState D k π) j) ≤ _
      rw [euclideanNorm_smul, abs_of_nonneg (operatorNorm_nonneg _)]
      exact layered_matrix_coupled_column_growth D k π hcap j)
  rwa [frobeniusNorm_smul, abs_of_nonneg (operatorNorm_nonneg _)] at hh

/-- Undo only the exact common preparation scale. Permuting columns preserves
this Frobenius bound and may be done separately. -/
def originalMatrixPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  ((2 : ℝ) ^ k)⁻¹ • layeredMatrixPerturbation D k π

theorem original_matrix_allowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    frobeniusNorm (originalMatrixPerturbation D k π) ≤ matrixAllowance D * frobeniusNorm D.A := by
  have hk : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (layered_matrix_allowance D k π hcap Ainv hBA hsmall)
    (inv_pos.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) k)).le
  rw [prepared_physical_matrix, prepared_frobeniusNorm] at hh
  unfold originalMatrixPerturbation
  rw [frobeniusNorm_smul, abs_of_pos (inv_pos.mpr (zpow_pos (by norm_num) k))]
  calc
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * (matrixAllowance D * ((2 : ℝ) ^ k * frobeniusNorm D.A)) := hh
    _ = _ := by field_simp

theorem original_matrix_allowance_allOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 1024) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    frobeniusNorm (originalMatrixPerturbation D k π) ≤ matrixAllowance D * frobeniusNorm D.A :=
  original_matrix_allowance D k π (by linarith) Ainv hBA hsmall

theorem original_matrix_allowance_largeOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) (hn : 32 ≤ D.n)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    frobeniusNorm (originalMatrixPerturbation D k π) ≤ matrixAllowance D * frobeniusNorm D.A :=
  original_matrix_allowance D k π (largeOrder_roundoff_lt D Ainv hBA hn hsmall).le Ainv hBA hsmall

end
end StableQRReconstruction
