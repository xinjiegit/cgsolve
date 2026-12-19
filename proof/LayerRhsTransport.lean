import LayerMatrices

/-! Actual inverse-prefix transport of the deferred RHS, using the reached
layer maps and their proved norms. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

def actualLayerMatrix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : Mat D.n :=
  layerForwardMatrix (D.q + 2) D.ct D.cb (layerState D k π t) (eliminationLayer D.n t)

def actualLayerInverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : Mat D.n :=
  layerInverseMatrix (D.q + 2) D.ct D.cb (layerState D k π t) (eliminationLayer D.n t)

def inverseLayerPrefix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : Mat D.n :=
  matrixTrace (actualLayerInverse D k π) (List.range t).reverse

def forwardLayerPrefix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : Mat D.n :=
  matrixTrace (actualLayerMatrix D k π) (List.range t)

theorem actualLayer_inverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    actualLayerInverse D k π t * actualLayerMatrix D k π t = 1 ∧
    actualLayerMatrix D k π t * actualLayerInverse D k π t = 1 :=
  layer_matrices_inverse _ hu D.ct D.cb _ (layerState_positive D k π hu t) _
    (fun _ h => eliminationLayer_order h)

theorem actualLayer_norms (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    operatorNorm (actualLayerMatrix D k π t) ≤ 1 / (1 - D.u) ^ 2 ∧
    operatorNorm (actualLayerInverse D k π t) ≤ 1 / (1 - D.u) ^ 2 :=
  layer_matrices_norm _ hu D.ct D.cb _ (layerState_positive D k π hu t) _
    (eliminationLayer_disjoint _ _) (fun _ h => eliminationLayer_order h)

theorem inverseLayerPrefix_succ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) :
    inverseLayerPrefix D k π (t + 1) = inverseLayerPrefix D k π t * actualLayerInverse D k π t := by
  simp only [inverseLayerPrefix, List.range_succ, List.reverse_append, List.reverse_singleton,
    matrixTrace_append, matrixTrace_cons, matrixTrace_nil, Matrix.one_mul]

theorem layerPrefix_inverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    inverseLayerPrefix D k π t * forwardLayerPrefix D k π t = 1 ∧
    forwardLayerPrefix D k π t * inverseLayerPrefix D k π t = 1 :=
  matrixTrace_inverse _ _ _ (fun j _ => actualLayer_inverse D k π hu j)

theorem inverseLayerPrefix_step_cancel (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    inverseLayerPrefix D k π (t + 1) * actualLayerMatrix D k π t = inverseLayerPrefix D k π t := by
  rw [inverseLayerPrefix_succ, Matrix.mul_assoc, (actualLayer_inverse D k π hu t).1, Matrix.mul_one]

theorem inverseLayerPrefix_norm (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    operatorNorm (inverseLayerPrefix D k π t) ≤ (1 / (1 - D.u) ^ 2) ^ t := by
  have ha : 0 ≤ 1 / (1 - D.u) ^ 2 := by positivity
  induction t with
  | zero =>
    change operatorNorm (1 : Mat D.n) ≤ 1
    apply operatorNorm_le_of_bound _ _ (by norm_num)
    intro x
    simp only [Matrix.one_mulVec, one_mul, le_refl]
  | succ t ih =>
    rw [inverseLayerPrefix_succ, pow_succ]
    apply (operatorNorm_mul_le _ _).trans
    exact mul_le_mul ih (actualLayer_norms D k π hu t).2 (operatorNorm_nonneg _) (pow_nonneg ha _)

def layerRhsDefect (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (t : ℕ) : Vec D.n :=
  physicalRhs (layerState D k π (t + 1)) - (actualLayerMatrix D k π t).mulVec (physicalRhs (layerState D k π t))

theorem actual_layer_rhs_defect (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    let a := 1 / (1 - D.u) ^ 2
    let β := D.u * (2 + D.u)
    let r := a * (1 + D.u) ^ 2
    let H0 := euclideanNorm (physicalRhsHighAll (preparedPrefix D k π))
    let Q0 := euclideanNorm (physicalRhsLowAll (preparedPrefix D k π))
    euclideanNorm (layerRhsDefect D k π t) ≤ a * β * r ^ t * (Q0 + ((t : ℝ) + 1) * β * H0) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have he := (actual_layer_rhs_cone D k π hu t).2.1
  have hg := actual_rhs_high_low_growth D k π hu t
  dsimp only at hg he ⊢
  rw [layerState_zero] at hg
  rw [physicalRhs_high_add_low, physicalRhs_high_add_low] at he
  rw [← layerForwardMatrix_mulVec] at he
  change euclideanNorm (layerRhsDefect D k π t) ≤ _ at he
  have hb : 0 ≤ D.u * (2 + D.u) := by positivity
  have ha : 0 ≤ 1 / (1 - D.u) ^ 2 := by positivity
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hg.1 hb) hg.2
  have hscale := mul_le_mul_of_nonneg_left hsum (mul_nonneg ha hb)
  nlinarith only [he, hscale]

theorem layer_rhs_telescope_step (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) :
    (inverseLayerPrefix D k π (t + 1)).mulVec (physicalRhs (layerState D k π (t + 1))) -
      physicalRhs (preparedPrefix D k π) =
    ((inverseLayerPrefix D k π t).mulVec (physicalRhs (layerState D k π t)) -
      physicalRhs (preparedPrefix D k π)) +
    (inverseLayerPrefix D k π (t + 1)).mulVec (layerRhsDefect D k π t) := by
  rw [layerRhsDefect, Matrix.mulVec_sub, Matrix.mulVec_mulVec, inverseLayerPrefix_step_cancel D k π hu]
  abel

theorem layer_rhs_transport_sum (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (L : ℕ) :
    let a := 1 / (1 - D.u) ^ 2
    let β := D.u * (2 + D.u)
    let r := a * (1 + D.u) ^ 2
    let H0 := euclideanNorm (physicalRhsHighAll (preparedPrefix D k π))
    let Q0 := euclideanNorm (physicalRhsLowAll (preparedPrefix D k π))
    euclideanNorm ((inverseLayerPrefix D k π L).mulVec (physicalRhs (layerState D k π L)) -
      physicalRhs (preparedPrefix D k π)) ≤
    ∑ t ∈ Finset.range L, a ^ 2 * β * (a * r) ^ t * (Q0 + ((t : ℝ) + 1) * β * H0) := by
  let a := 1 / (1 - D.u) ^ 2
  let β := D.u * (2 + D.u)
  let r := a * (1 + D.u) ^ 2
  let H0 := euclideanNorm (physicalRhsHighAll (preparedPrefix D k π))
  let Q0 := euclideanNorm (physicalRhsLowAll (preparedPrefix D k π))
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hH : 0 ≤ H0 := euclideanNorm_nonneg _
  have hQ : 0 ≤ Q0 := euclideanNorm_nonneg _
  change _ ≤ ∑ t ∈ Finset.range L, a ^ 2 * β * (a * r) ^ t * (Q0 + ((t : ℝ) + 1) * β * H0)
  have hterm (t : ℕ) : euclideanNorm ((inverseLayerPrefix D k π (t + 1)).mulVec (layerRhsDefect D k π t)) ≤
      a ^ 2 * β * (a * r) ^ t * (Q0 + ((t : ℝ) + 1) * β * H0) := by
    have hm := mulVec_norm_le (inverseLayerPrefix D k π (t + 1)) (layerRhsDefect D k π t)
    have hh := mul_le_mul (inverseLayerPrefix_norm D k π hu (t + 1))
      (actual_layer_rhs_defect D k π hu t) (euclideanNorm_nonneg _) (pow_nonneg ha _)
    change _ ≤ a ^ (t + 1) * (a * β * r ^ t * (Q0 + ((t : ℝ) + 1) * β * H0)) at hh
    rw [pow_succ] at hh
    rw [mul_pow a r t]
    nlinarith only [hm, hh]
  induction L with
  | zero => simp [inverseLayerPrefix, matrixTrace, layerState_zero, euclideanNorm_zero]
  | succ L ih =>
    rw [layer_rhs_telescope_step D k π hu, Finset.sum_range_succ]
    exact (euclideanNorm_add_le _ _).trans (add_le_add ih (hterm L))

theorem rhs_transport_majorant {a β V H Q : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ β)
    (hV : 1 ≤ V) (hH : 0 ≤ H) (hQ : 0 ≤ Q) (L : ℕ) :
    (∑ t ∈ Finset.range L, a ^ 2 * β * V ^ t * (Q + ((t : ℝ) + 1) * β * H)) ≤
      a ^ 2 * β * V ^ (L - 1) * ((L : ℝ) * Q + β * H * (L : ℝ) * ((L : ℝ) + 1) / 2) := by
  have hsum : (∑ t ∈ Finset.range L, (Q + ((t : ℝ) + 1) * β * H)) =
      (L : ℝ) * Q + β * H * (L : ℝ) * ((L : ℝ) + 1) / 2 := by
    induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have ht' : t ≤ L - 1 := by have := Finset.mem_range.mp ht; omega
  have hp : V ^ t ≤ V ^ (L - 1) := pow_le_pow_right₀ hV ht'
  have hc : 0 ≤ a ^ 2 * β * (Q + ((t : ℝ) + 1) * β * H) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hp hc]

theorem layer_rhs_transport_bound (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (L : ℕ) :
    let a := 1 / (1 - D.u) ^ 2
    let β := D.u * (2 + D.u)
    let r := a * (1 + D.u) ^ 2
    let H0 := euclideanNorm (physicalRhsHighAll (preparedPrefix D k π))
    let Q0 := euclideanNorm (physicalRhsLowAll (preparedPrefix D k π))
    euclideanNorm ((inverseLayerPrefix D k π L).mulVec (physicalRhs (layerState D k π L)) -
      physicalRhs (preparedPrefix D k π)) ≤
      a ^ 2 * β * (a * r) ^ (L - 1) * ((L : ℝ) * Q0 + β * H0 * (L : ℝ) * ((L : ℝ) + 1) / 2) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 1 ≤ 1 / (1 - D.u) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith
  apply (layer_rhs_transport_sum D k π hu L).trans
  apply rhs_transport_majorant (by positivity) (by positivity) _ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)
  have hsq : 1 ≤ (1 + D.u) ^ 2 := by nlinarith
  have haa := mul_le_mul ha ha (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have hh := mul_le_mul haa hsq (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  nlinarith only [hh]

end
end StableQRReconstruction
