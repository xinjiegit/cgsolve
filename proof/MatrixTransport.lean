import ColumnLifetimes
import LayerRhsTransport

/-! Actual retained-column growth and inverse-prefix transport. The scalar
majorants are derived from the concrete layer transitions and their lifetimes. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

def layerColumnDefect (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (t : ℕ) (j : Fin D.n) : Vec D.n :=
  retainedColumn (layerState D k π (t + 1)) j -
    (actualLayerMatrix D k π t).mulVec (retainedColumn (layerState D k π t) j)

theorem matrix_growth_base (D : Input) (hu : D.u < 1) :
    1 ≤ 1 / (1 - D.u) ^ 2 ∧
    1 ≤ (1 / (1 - D.u) ^ 2) ^ 2 * (1 + 10 / 7 * D.u) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 1 ≤ 1 / (1 - D.u) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith
  refine ⟨ha, ?_⟩
  have haa : 1 ≤ (1 / (1 - D.u) ^ 2) ^ 2 := by nlinarith
  have hh := mul_le_mul haa (show 1 ≤ 1 + 10 / 7 * D.u by linarith)
    (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  simpa only [one_mul] using hh

theorem actual_column_growth (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (t : ℕ) (j : Fin D.n) :
    let a := 1 / (1 - D.u) ^ 2
    let r := a * (1 + 10 / 7 * D.u)
    euclideanNorm (retainedColumn (layerState D k π t) j) ≤
      r ^ t * euclideanNorm (retainedColumn (preparedPrefix D k π) j) := by
  let a := 1 / (1 - D.u) ^ 2
  let r := a * (1 + 10 / 7 * D.u)
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change _ ≤ r ^ t * _
  induction t with
  | zero => simp only [layerState_zero, pow_zero, one_mul, le_refl]
  | succ t ih =>
    have hb := (actual_layer_column_bounds D k π hcap t j).2
    have hq := matrixCharge_le (n := D.n) (t := t) (k := j.val) hu0 hcap
    have hm : a * (1 + D.u * matrixCharge D.n D.u t j.val) ≤ r := by
      have hh := mul_le_mul_of_nonneg_left hq hu0
      dsimp [r]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) ha
    have hx := mul_le_mul_of_nonneg_right hm
      (euclideanNorm_nonneg (retainedColumn (layerState D k π t) j))
    have hy := mul_le_mul_of_nonneg_left ih hr
    rw [pow_succ]
    nlinarith only [hb, hx, hy]

theorem actual_layer_column_defect (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (t : ℕ) (j : Fin D.n) :
    let a := 1 / (1 - D.u) ^ 2
    let r := a * (1 + 10 / 7 * D.u)
    euclideanNorm (layerColumnDefect D k π t j) ≤
      a * D.u * matrixCharge D.n D.u t j.val * r ^ t *
        euclideanNorm (retainedColumn (preparedPrefix D k π) j) := by
  have he := (actual_layer_column_bounds D k π hcap t j).1
  dsimp only at he ⊢
  rw [← layerForwardMatrix_mulVec] at he
  change euclideanNorm (layerColumnDefect D k π t j) ≤ _ at he
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hq := matrixCharge_nonneg (n := D.n) (t := t) (k := j.val) hu0
  have hh := mul_le_mul_of_nonneg_left (actual_column_growth D k π hcap t j)
    (show 0 ≤ 1 / (1 - D.u) ^ 2 * D.u * matrixCharge D.n D.u t j.val by positivity)
  nlinarith only [he, hh]

theorem layer_column_telescope_step (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) (t : ℕ) (j : Fin D.n) :
    (inverseLayerPrefix D k π (t + 1)).mulVec (retainedColumn (layerState D k π (t + 1)) j) -
      retainedColumn (preparedPrefix D k π) j =
    ((inverseLayerPrefix D k π t).mulVec (retainedColumn (layerState D k π t) j) -
      retainedColumn (preparedPrefix D k π) j) +
    (inverseLayerPrefix D k π (t + 1)).mulVec (layerColumnDefect D k π t j) := by
  rw [layerColumnDefect, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    inverseLayerPrefix_step_cancel D k π hu]
  abel

theorem layer_column_transport_sum (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (L : ℕ) (j : Fin D.n) :
    let a := 1 / (1 - D.u) ^ 2
    let W := a ^ 2 * (1 + 10 / 7 * D.u)
    let B := euclideanNorm (retainedColumn (preparedPrefix D k π) j)
    euclideanNorm ((inverseLayerPrefix D k π L).mulVec (retainedColumn (layerState D k π L) j) -
      retainedColumn (preparedPrefix D k π) j) ≤
      ∑ t ∈ Finset.range L, a ^ 2 * D.u * matrixCharge D.n D.u t j.val * W ^ t * B := by
  let a := 1 / (1 - D.u) ^ 2
  let r := a * (1 + 10 / 7 * D.u)
  let W := a ^ 2 * (1 + 10 / 7 * D.u)
  let B := euclideanNorm (retainedColumn (preparedPrefix D k π) j)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hWr : W = a * r := by dsimp [W, r]; ring
  have hterm (t : ℕ) :
      euclideanNorm ((inverseLayerPrefix D k π (t + 1)).mulVec (layerColumnDefect D k π t j)) ≤
        a ^ 2 * D.u * matrixCharge D.n D.u t j.val * W ^ t * B := by
    have hm := mulVec_norm_le (inverseLayerPrefix D k π (t + 1)) (layerColumnDefect D k π t j)
    have hh := mul_le_mul (inverseLayerPrefix_norm D k π (by linarith) (t + 1))
      (actual_layer_column_defect D k π hcap t j) (euclideanNorm_nonneg _) (pow_nonneg ha _)
    change _ ≤ a ^ (t + 1) * (a * D.u * matrixCharge D.n D.u t j.val * r ^ t * B) at hh
    rw [pow_succ] at hh
    rw [hWr, mul_pow]
    nlinarith only [hm, hh]
  change _ ≤ ∑ t ∈ Finset.range L, a ^ 2 * D.u * matrixCharge D.n D.u t j.val * W ^ t * B
  induction L with
  | zero => simp [inverseLayerPrefix, matrixTrace, layerState_zero, euclideanNorm_zero]
  | succ L ih =>
    rw [layer_column_telescope_step D k π (by linarith), Finset.sum_range_succ]
    exact (euclideanNorm_add_le _ _).trans (add_le_add ih (hterm L))

theorem column_transport_majorant {a u W B : ℝ} (hu : 0 ≤ u) (hW : 1 ≤ W)
    (hB : 0 ≤ B) (L : ℕ) (q : ℕ → ℝ) (hq : ∀ t, 0 ≤ q t) :
    (∑ t ∈ Finset.range L, a ^ 2 * u * q t * W ^ t * B) ≤
      a ^ 2 * u * W ^ (L - 1) * (∑ t ∈ Finset.range L, q t) * B := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have ht' : t ≤ L - 1 := by have := Finset.mem_range.mp ht; omega
  have hp := pow_le_pow_right₀ hW ht'
  have hqt := hq t
  have hc : 0 ≤ a ^ 2 * u * q t * B := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hp hc]

theorem layer_column_transport_bound (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) (j : Fin D.n) :
    let L := 2 * D.n - 3
    let a := 1 / (1 - D.u) ^ 2
    let W := a ^ 2 * (1 + 10 / 7 * D.u)
    let J := (L : ℝ) + 3 / 7
    euclideanNorm ((inverseLayerPrefix D k π L).mulVec (retainedColumn (terminalState D k π) j) -
      retainedColumn (preparedPrefix D k π) j) ≤
      J * D.u * a ^ 2 * W ^ (L - 1) * euclideanNorm (retainedColumn (preparedPrefix D k π) j) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hW := (matrix_growth_base D (by linarith)).2
  have hh := (layer_column_transport_sum D k π hcap (2 * D.n - 3) j).trans
    (column_transport_majorant hu0 hW (euclideanNorm_nonneg _) (2 * D.n - 3)
      (fun t => matrixCharge D.n D.u t j.val) (fun _ => matrixCharge_nonneg hu0))
  rw [layerState_terminal] at hh
  have hq := (matrixCharge_sum_bound D.order_ge_two j.isLt hu0 hcap).trans
    (add_le_add_right (matrix_charge_budget D Ainv hBA hcap hsmall) ((2 * D.n - 3 : ℕ) : ℝ))
  have hnorm := euclideanNorm_nonneg (retainedColumn (preparedPrefix D k π) j)
  have hc := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (1 / (1 - D.u) ^ 2) ^ 2 * D.u *
      ((1 / (1 - D.u) ^ 2) ^ 2 * (1 + 10 / 7 * D.u)) ^ (2 * D.n - 3 - 1) *
        euclideanNorm (retainedColumn (preparedPrefix D k π) j) by positivity)
  dsimp only
  nlinarith only [hh, hc]

theorem layer_column_coupled_growth (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (t : ℕ) (j : Fin D.n) :
    let a := 1 / (1 - D.u) ^ 2
    let W := a ^ 2 * (1 + 10 / 7 * D.u)
    operatorNorm (inverseLayerPrefix D k π t) *
      euclideanNorm (retainedColumn (layerState D k π t) j) ≤
      W ^ t * euclideanNorm (retainedColumn (preparedPrefix D k π) j) := by
  have hh := mul_le_mul (inverseLayerPrefix_norm D k π (by linarith) t)
    (actual_column_growth D k π hcap t j) (euclideanNorm_nonneg _) (by positivity)
  dsimp only at hh ⊢
  have he : (1 / (1 - D.u) ^ 2) ^ t *
      (1 / (1 - D.u) ^ 2 * (1 + 10 / 7 * D.u)) ^ t =
      ((1 / (1 - D.u) ^ 2) ^ 2 * (1 + 10 / 7 * D.u)) ^ t := by
    rw [← mul_pow]
    congr 1
    ring
  simpa only [← mul_assoc, he] using hh

end
end StableQRReconstruction
