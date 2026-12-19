import LayerRhsTransport

/-! The explicit RHS allowance (34), derived for the concrete complete prefix
and actual layered elimination. This is not the final forward-error theorem. -/
namespace StableQRReconstruction
noncomputable section

def layeredCompleteForward (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  forwardLayerPrefix D k π (2 * D.n - 3) * haarMatrixOfTrace (enabledHaarTrace D)

def layeredCompleteInverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  haarMatrixOfTrace (enabledHaarTrace D).reverse * inverseLayerPrefix D k π (2 * D.n - 3)

theorem layered_complete_inverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    layeredCompleteInverse D k π * layeredCompleteForward D k π = 1 ∧
    layeredCompleteForward D k π * layeredCompleteInverse D k π = 1 := by
  have ht := layerPrefix_inverse D k π hu (2 * D.n - 3)
  have hq := haarMatrixOfTrace_inverse (enabledHaarTrace D) (enabledHaarTrace_order D)
  constructor
  · change (_ * _) * (_ * _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseLayerPrefix D k π (2 * D.n - 3)),
      ht.1, Matrix.one_mul, hq.1]
  · change (_ * _) * (_ * _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (haarMatrixOfTrace (enabledHaarTrace D)),
      hq.2, Matrix.one_mul, ht.2]

def layeredRhsPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Vec D.n :=
  (layeredCompleteInverse D k π).mulVec (physicalRhs (terminalState D k π)) - physicalRhs (prepare D k π)

def layeredMatrixPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  layeredCompleteInverse D k π * physicalRetainedMatrix (terminalState D k π) - physicalHighMatrix (prepare D k π)

theorem layered_common_factorization (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    physicalRetainedMatrix (terminalState D k π) = layeredCompleteForward D k π *
      (physicalHighMatrix (prepare D k π) + layeredMatrixPerturbation D k π) ∧
    physicalRhs (terminalState D k π) = (layeredCompleteForward D k π).mulVec
      (physicalRhs (prepare D k π) + layeredRhsPerturbation D k π) := by
  have hi := (layered_complete_inverse D k π hu).2
  constructor
  · rw [layeredMatrixPerturbation, add_sub_cancel, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  · rw [layeredRhsPerturbation, add_sub_cancel, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

/-- The manuscript's g, with its full arbitrary-depth dependence. -/
def rhsAllowance (D : Input) : ℝ :=
  let u := D.u
  let H := enabledHaarDepth D
  let L := 2 * D.n - 3
  let P := (1 + u) ^ H
  let a := 1 / (1 - u) ^ 2
  let β := u * (2 + u)
  let V := a ^ 2 * (1 + u) ^ 2
  P * (20 * (H : ℝ) * u ^ 2 + a ^ 2 * β * V ^ (L - 1) *
    ((L : ℝ) * u + β * (1 + u) * (L : ℝ) * ((L : ℝ) + 1) / 2))

/-- Equation (50)'s RHS perturbation estimate. Every prefix and suffix error
used here has been derived from the literal rounded execution. -/
theorem layered_rhs_allowance (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 512) :
    euclideanNorm (layeredRhsPerturbation D k π) ≤ rhsAllowance D * euclideanNorm (physicalRhs (prepare D k π)) := by
  let L := 2 * D.n - 3
  let H := enabledHaarDepth D
  let P := (1 + D.u) ^ H
  let a := 1 / (1 - D.u) ^ 2
  let β := D.u * (2 + D.u)
  let V := a ^ 2 * (1 + D.u) ^ 2
  let B := euclideanNorm (physicalRhs (prepare D k π))
  let Qinv := haarMatrixOfTrace (enabledHaarTrace D).reverse
  let d := (inverseLayerPrefix D k π L).mulVec (physicalRhs (terminalState D k π)) - physicalRhs (preparedPrefix D k π)
  let pref := Qinv.mulVec (physicalRhs (preparedPrefix D k π)) - physicalRhs (prepare D k π)
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hB : 0 ≤ B := euclideanNorm_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hfac : 0 ≤ a ^ 2 * β * V ^ (L - 1) := by positivity
  have hbase := layer_rhs_transport_bound D k π (by linarith) L
  have hseed := preparedPrefix_rhs_bounds D k π hu
  dsimp only at hbase hseed
  have hVr : a * (a * (1 + D.u) ^ 2) = V := by dsimp [V]; ring
  change euclideanNorm ((inverseLayerPrefix D k π L).mulVec (physicalRhs (layerState D k π L)) -
    physicalRhs (preparedPrefix D k π)) ≤ a ^ 2 * β * (a * (a * (1 + D.u) ^ 2)) ^ (L - 1) *
    ((L : ℝ) * euclideanNorm (physicalRhsLowAll (preparedPrefix D k π)) +
      β * euclideanNorm (physicalRhsHighAll (preparedPrefix D k π)) * (L : ℝ) * ((L : ℝ) + 1) / 2) at hbase
  rw [hVr, show layerState D k π L = terminalState D k π from layerState_terminal D k π] at hbase
  have hlo := mul_le_mul_of_nonneg_left hseed.2.2.2.1 (show 0 ≤ (L : ℝ) by positivity)
  have hhi := mul_le_mul_of_nonneg_left hseed.2.2.1
    (show 0 ≤ β * (L : ℝ) * ((L : ℝ) + 1) / 2 by positivity)
  have hsum : (L : ℝ) * euclideanNorm (physicalRhsLowAll (preparedPrefix D k π)) +
      β * euclideanNorm (physicalRhsHighAll (preparedPrefix D k π)) * (L : ℝ) * ((L : ℝ) + 1) / 2 ≤
      ((L : ℝ) * D.u + β * (1 + D.u) * (L : ℝ) * ((L : ℝ) + 1) / 2) * P * B := by
    change _ ≤ (L : ℝ) * (D.u * P * B) at hlo
    change _ ≤ (β * (L : ℝ) * ((L : ℝ) + 1) / 2) * ((1 + D.u) * P * B) at hhi
    nlinarith only [hlo, hhi]
  have hd : euclideanNorm d ≤ a ^ 2 * β * V ^ (L - 1) *
      (((L : ℝ) * D.u + β * (1 + D.u) * (L : ℝ) * ((L : ℝ) + 1) / 2) * P * B) :=
    hbase.trans (mul_le_mul_of_nonneg_left hsum hfac)
  have hid : layeredRhsPerturbation D k π = Qinv.mulVec d + pref := by
    dsimp [layeredRhsPerturbation, layeredCompleteInverse, Qinv, d, pref, L]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have hn : euclideanNorm (Qinv.mulVec d) = euclideanNorm d :=
    haarMatrixOfTrace_isometry _ (fun ij hij => enabledHaarTrace_order D ij (List.mem_reverse.mp hij)) d
  have hpref : euclideanNorm pref ≤ 20 * (H : ℝ) * D.u ^ 2 * P * B := by
    have hh := hseed.2.1
    rw [← haarMatrixOfTrace_mulVec] at hh
    exact hh
  have ht := euclideanNorm_add_le (Qinv.mulVec d) pref
  rw [← hid, hn] at ht
  change _ ≤ P * (20 * (H : ℝ) * D.u ^ 2 + a ^ 2 * β * V ^ (L - 1) *
    ((L : ℝ) * D.u + β * (1 + D.u) * (L : ℝ) * ((L : ℝ) + 1) / 2)) * B
  nlinarith only [ht, hd, hpref]

/-- Exact final FastSum normalization contributes no new RHS error. -/
theorem terminal_normalized_rhs_exact (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (fun i => (fastSum (D.q + 2) ((terminalState D k π).rhs i).high
      ((terminalState D k π).rhs i).low).value / Real.sqrt ((terminalState D k π).weight i)) =
      physicalRhs (terminalState D k π) := by
  funext i
  rw [fastSum_exact (by omega : 1 ≤ D.q + 2) ((terminal_words D k π).2.2.1 i).1
    ((terminal_words D k π).2.2.1 i).2]
  rfl

end
end StableQRReconstruction
