import CommonMap
import NormFacts

/-! Physical-coordinate observations of the actual generated common map.
Square roots and the explicit inverse are proof observations, not solver nodes. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators

def physicalForward (r : GateRecord) (f g : ℝ) (x : Vec 2) : Vec 2 :=
  ![((2 : ℝ) ^ r.topShift * gateTopTarget r (Real.sqrt f * x 0) (Real.sqrt g * x 1)) /
      Real.sqrt r.topWeight,
    ((2 : ℝ) ^ r.bottomShift * gateBottomTarget r (Real.sqrt f * x 0) (Real.sqrt g * x 1)) /
      Real.sqrt r.bottomWeight]

def physicalBackward (r : GateRecord) (f g : ℝ) (x : Vec 2) : Vec 2 :=
  ![gateInverseTop r (Real.sqrt r.topWeight * x 0 / (2 : ℝ) ^ r.topShift)
      (Real.sqrt r.bottomWeight * x 1 / (2 : ℝ) ^ r.bottomShift) / Real.sqrt f,
    gateInverseBottom r (Real.sqrt r.topWeight * x 0 / (2 : ℝ) ^ r.topShift)
      (Real.sqrt r.bottomWeight * x 1 / (2 : ℝ) ^ r.bottomShift) / Real.sqrt g]

def physicalMatrix (r : GateRecord) (f g : ℝ) : Mat 2 :=
  !![((2 : ℝ) ^ r.topShift / Real.sqrt r.topWeight) * gateTopTarget r (Real.sqrt f) 0,
      ((2 : ℝ) ^ r.topShift / Real.sqrt r.topWeight) * gateTopTarget r 0 (Real.sqrt g);
    ((2 : ℝ) ^ r.bottomShift / Real.sqrt r.bottomWeight) * gateBottomTarget r (Real.sqrt f) 0,
      ((2 : ℝ) ^ r.bottomShift / Real.sqrt r.bottomWeight) * gateBottomTarget r 0 (Real.sqrt g)]

theorem physicalMatrix_mulVec (r : GateRecord) (f g : ℝ) (x : Vec 2) :
    (physicalMatrix r f g).mulVec x = physicalForward r f g x := by
  funext i
  fin_cases i <;> cases h : r.form <;>
    simp [physicalMatrix, physicalForward, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      gateTopTarget, gateBottomTarget, h] <;> ring

theorem physicalForward_sq (r : GateRecord) (f g : ℝ) (hfnew : 0 < r.topWeight)
    (hgnew : 0 < r.bottomWeight) (x : Vec 2) :
    euclideanNorm (physicalForward r f g x) ^ 2 =
      weightedEnergy r.topWeight r.bottomWeight
        ((2 : ℝ) ^ r.topShift * gateTopTarget r (Real.sqrt f * x 0) (Real.sqrt g * x 1))
        ((2 : ℝ) ^ r.bottomShift * gateBottomTarget r (Real.sqrt f * x 0) (Real.sqrt g * x 1)) := by
  rw [euclideanNorm_sq, Fin.sum_univ_two]
  simp only [physicalForward, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
    Real.sq_sqrt hfnew.le, Real.sq_sqrt hgnew.le, weightedEnergy]

theorem physicalInput_energy (f g : ℝ) (hf : 0 < f) (hg : 0 < g) (x : Vec 2) :
    weightedEnergy f g (Real.sqrt f * x 0) (Real.sqrt g * x 1) = euclideanNorm x ^ 2 := by
  rw [euclideanNorm_sq, Fin.sum_univ_two]
  simp only [weightedEnergy, mul_pow, Real.sq_sqrt hf.le, Real.sq_sqrt hg.le,
    mul_div_cancel_left₀ _ (ne_of_gt hf), mul_div_cancel_left₀ _ (ne_of_gt hg)]

theorem generated_physical_energy (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) (x : Vec 2) :
    let r := generate p ct cb a ell z f g
    (1 - binaryUnitRoundoff p) ^ 4 * euclideanNorm x ^ 2 ≤
        euclideanNorm (physicalForward r f g x) ^ 2 ∧
      (1 - binaryUnitRoundoff p) ^ 4 * euclideanNorm (physicalForward r f g x) ^ 2 ≤
        euclideanNorm x ^ 2 := by
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have he := generated_energy_bounds p hu1 ct cb a ell z f g
    (Real.sqrt f * x 0) (Real.sqrt g * x 1) hf hg
  dsimp only at he
  rw [physicalInput_energy f g hf hg x, ← physicalForward_sq _ f g hw.1 hw.2 x] at he
  exact he

theorem norm_bound_of_energy {u X Y : ℝ} (hu : u < 1) (hX : 0 ≤ X) (_hY : 0 ≤ Y)
    (he : (1 - u) ^ 4 * Y ^ 2 ≤ X ^ 2) : Y ≤ (1 / (1 - u) ^ 2) * X := by
  have hb : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith)
  have hlin : (1 - u) ^ 2 * Y ≤ X := by
    nlinarith only [he, hX]
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hb).mpr
  nlinarith only [hlin]

theorem generated_physical_norm_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) (x : Vec 2) :
    euclideanNorm (physicalForward (generate p ct cb a ell z f g) f g x) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * euclideanNorm x :=
  norm_bound_of_energy hu1 (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)
    (generated_physical_energy p hu1 ct cb a ell z f g hf hg x).2

theorem operatorNorm_le_of_bound {n : ℕ} (A : Mat n) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : Vec n, euclideanNorm (A.mulVec x) ≤ C * euclideanNorm x) : operatorNorm A ≤ C := by
  rw [operatorNorm_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hx := h (WithLp.ofLp x)
  simpa only [euclideanNorm_eq_norm, ← euclideanMap_apply, WithLp.toLp_ofLp] using hx

theorem generated_operatorNorm_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    operatorNorm (physicalMatrix (generate p ct cb a ell z f g) f g) ≤
      1 / (1 - binaryUnitRoundoff p) ^ 2 := by
  apply operatorNorm_le_of_bound _ _ (by positivity)
  intro x
  rw [physicalMatrix_mulVec]
  exact generated_physical_norm_bound p hu1 ct cb a ell z f g hf hg x

theorem physical_left_inverse (r : GateRecord) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hfnew : 0 < r.topWeight) (hgnew : 0 < r.bottomWeight)
    (hdet : 1 + r.alpha * r.beta ≠ 0) (x : Vec 2) :
    physicalBackward r f g (physicalForward r f g x) = x := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  have hsF : Real.sqrt r.topWeight ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfnew)
  have hsG : Real.sqrt r.bottomWeight ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgnew)
  have hcancel : ∀ (k : ℤ) (W v : ℝ), W ≠ 0 → W * ((2 : ℝ) ^ k * v / W) / (2 : ℝ) ^ k = v := by
    intro k W v hW
    field_simp
  have he := gate_targets_left_inverse r hdet (Real.sqrt f * x 0) (Real.sqrt g * x 1)
  funext i
  fin_cases i <;> simp only [physicalBackward, physicalForward, Matrix.cons_val_zero,
    Matrix.cons_val_one, hcancel _ _ _ hsF, hcancel _ _ _ hsG, he.1, he.2,
    mul_div_cancel_left₀ _ hsf, mul_div_cancel_left₀ _ hsg] <;> rfl

theorem physical_right_inverse (r : GateRecord) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hfnew : 0 < r.topWeight) (hgnew : 0 < r.bottomWeight)
    (hdet : 1 + r.alpha * r.beta ≠ 0) (x : Vec 2) :
    physicalForward r f g (physicalBackward r f g x) = x := by
  have hsf : Real.sqrt f ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf)
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  have hsF : Real.sqrt r.topWeight ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfnew)
  have hsG : Real.sqrt r.bottomWeight ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgnew)
  have hcancel : ∀ (k : ℤ) (W v : ℝ), W ≠ 0 → (2 : ℝ) ^ k * (W * v / (2 : ℝ) ^ k) / W = v := by
    intro k W v hW
    field_simp
  have hmul : ∀ W v : ℝ, W ≠ 0 → W * (v / W) = v := by
    intro W v hW
    field_simp
  have he := gate_targets_right_inverse r hdet (Real.sqrt r.topWeight * x 0 / (2 : ℝ) ^ r.topShift)
    (Real.sqrt r.bottomWeight * x 1 / (2 : ℝ) ^ r.bottomShift)
  funext i
  fin_cases i <;> simp only [physicalBackward, physicalForward, Matrix.cons_val_zero,
    Matrix.cons_val_one, hmul _ _ hsf, hmul _ _ hsg, he.1, he.2,
    hcancel _ _ _ hsF, hcancel _ _ _ hsG] <;> rfl

theorem generated_inverse_norm_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) (x : Vec 2) :
    euclideanNorm (physicalBackward (generate p ct cb a ell z f g) f g x) ≤
      (1 / (1 - binaryUnitRoundoff p) ^ 2) * euclideanNorm x := by
  let r := generate p ct cb a ell z f g
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have hd := generated_determinant_positive p hu1 ct cb a ell z f g hf hg
  have he := (generated_physical_energy p hu1 ct cb a ell z f g hf hg (physicalBackward r f g x)).1
  rw [physical_right_inverse r f g hf hg hw.1 hw.2 (ne_of_gt hd)] at he
  exact norm_bound_of_energy hu1 (euclideanNorm_nonneg _) (euclideanNorm_nonneg _) he

def physicalInverseMatrix (r : GateRecord) (f g : ℝ) : Mat 2 :=
  !![gateInverseTop r (Real.sqrt r.topWeight / (2 : ℝ) ^ r.topShift) 0 / Real.sqrt f,
      gateInverseTop r 0 (Real.sqrt r.bottomWeight / (2 : ℝ) ^ r.bottomShift) / Real.sqrt f;
    gateInverseBottom r (Real.sqrt r.topWeight / (2 : ℝ) ^ r.topShift) 0 / Real.sqrt g,
      gateInverseBottom r 0 (Real.sqrt r.bottomWeight / (2 : ℝ) ^ r.bottomShift) / Real.sqrt g]

theorem physicalInverseMatrix_mulVec (r : GateRecord) (f g : ℝ) (x : Vec 2) :
    (physicalInverseMatrix r f g).mulVec x = physicalBackward r f g x := by
  funext i
  fin_cases i <;> cases h : r.form <;>
    simp [physicalInverseMatrix, physicalBackward, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      gateInverseTop, gateInverseBottom, h] <;> ring

theorem generated_matrix_inverse (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    physicalInverseMatrix r f g * physicalMatrix r f g = 1 ∧
      physicalMatrix r f g * physicalInverseMatrix r f g = 1 := by
  let r := generate p ct cb a ell z f g
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have hd := generated_determinant_positive p hu1 ct cb a ell z f g hf hg
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, physicalMatrix_mulVec, physicalInverseMatrix_mulVec,
      Matrix.one_mulVec]
    exact physical_left_inverse r f g hf hg hw.1 hw.2 (ne_of_gt hd) _
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, physicalInverseMatrix_mulVec, physicalMatrix_mulVec,
      Matrix.one_mulVec]
    exact physical_right_inverse r f g hf hg hw.1 hw.2 (ne_of_gt hd) _

theorem generated_inverse_operatorNorm_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    operatorNorm (physicalInverseMatrix (generate p ct cb a ell z f g) f g) ≤
      1 / (1 - binaryUnitRoundoff p) ^ 2 := by
  apply operatorNorm_le_of_bound _ _ (by positivity)
  intro x
  rw [physicalInverseMatrix_mulVec]
  exact generated_inverse_norm_bound p hu1 ct cb a ell z f g hf hg x

def sparseMask (swap : Bool) (M : Mat 2) : Mat 2 :=
  if swap then !![0, M 0 1; M 1 0, 0] else !![M 0 0, 0; 0, M 1 1]

theorem sparseMask_operatorNorm_le (swap : Bool) (M : Mat 2) :
    operatorNorm (sparseMask swap M) ≤ operatorNorm M := by
  let C := operatorNorm M
  have hC : 0 ≤ C := operatorNorm_nonneg M
  have hcol : ∀ j : Fin 2, M 0 j ^ 2 + M 1 j ^ 2 ≤ C ^ 2 := by
    intro j
    have hn := mulVec_norm_le M (Pi.single j 1)
    rw [euclideanNorm_single, mul_one] at hn
    have hs := (sq_le_sq₀ (euclideanNorm_nonneg _) hC).mpr hn
    rw [euclideanNorm_sq, Matrix.mulVec_single_one, Fin.sum_univ_two] at hs
    exact hs
  have hentry : ∀ i j : Fin 2, M i j ^ 2 ≤ C ^ 2 := by
    intro i j
    fin_cases i
    · change M 0 j ^ 2 ≤ C ^ 2
      nlinarith only [hcol j, sq_nonneg (M 1 j)]
    · change M 1 j ^ 2 ≤ C ^ 2
      nlinarith only [hcol j, sq_nonneg (M 0 j)]
  apply operatorNorm_le_of_bound _ _ hC
  intro x
  have hs : euclideanNorm ((sparseMask swap M).mulVec x) ^ 2 ≤ C ^ 2 * euclideanNorm x ^ 2 := by
    rw [euclideanNorm_sq, euclideanNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases swap
    · have h0 := mul_le_mul_of_nonneg_right (hentry 0 0) (sq_nonneg (x 0))
      have h1 := mul_le_mul_of_nonneg_right (hentry 1 1) (sq_nonneg (x 1))
      simp only [sparseMask, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
      nlinarith only [h0, h1]
    · have h0 := mul_le_mul_of_nonneg_right (hentry 1 0) (sq_nonneg (x 0))
      have h1 := mul_le_mul_of_nonneg_right (hentry 0 1) (sq_nonneg (x 1))
      simp only [sparseMask, ↓reduceIte, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
      nlinarith only [h0, h1]
  have hright : 0 ≤ C * euclideanNorm x := mul_nonneg hC (euclideanNorm_nonneg x)
  nlinarith only [hs, euclideanNorm_nonneg ((sparseMask swap M).mulVec x), hright]

def productPhysicalMatrix (r : GateRecord) (f g : ℝ) : Mat 2 :=
  match r.form with
  | .identity => 0
  | .ordinary => sparseMask true (physicalMatrix r f g)
  | .exchanged => sparseMask false (physicalMatrix r f g)

theorem generated_product_operatorNorm_bound (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    operatorNorm (productPhysicalMatrix (generate p ct cb a ell z f g) f g) ≤
      1 / (1 - binaryUnitRoundoff p) ^ 2 := by
  have hm := generated_operatorNorm_bound p hu1 ct cb a ell z f g hf hg
  unfold productPhysicalMatrix
  split
  · apply operatorNorm_le_of_bound _ _ (by positivity)
    intro x
    simp only [Matrix.zero_mulVec, euclideanNorm, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    positivity
  · exact (sparseMask_operatorNorm_le true _).trans hm
  · exact (sparseMask_operatorNorm_le false _).trans hm

end
end StableQRReconstruction
