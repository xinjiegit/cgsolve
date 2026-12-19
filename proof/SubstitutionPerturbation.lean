import SubstitutionResidual

/-! An explicit coefficient perturbation constructed from the actual row
residuals. Its entries, equation and scaled Frobenius bound are all proved. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def signedUnit (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signedUnit_abs (x : ℝ) : |signedUnit x| = 1 := by
  unfold signedUnit
  split_ifs <;> norm_num

theorem signedUnit_mul (x : ℝ) : signedUnit x * x = |x| := by
  unfold signedUnit
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

def rowResidual {n : ℕ} (R : Mat n) (y c : Vec n) (i : Fin n) : ℝ := R.mulVec y i - c i

def rowMass {n : ℕ} (R : Mat n) (y : Vec n) (i : Fin n) : ℝ := ∑ j, |R i j * y j|

def residualCorrection {n : ℕ} (R : Mat n) (y c : Vec n) : Mat n :=
  fun i j => -(rowResidual R y c i / rowMass R y i) * signedUnit (R i j * y j) * R i j

theorem rowMass_nonneg {n : ℕ} (R : Mat n) (y : Vec n) (i : Fin n) : 0 ≤ rowMass R y i := by
  unfold rowMass
  positivity

theorem residualCorrection_properties {n : ℕ} (R : Mat n) (y c : Vec n) {γ : ℝ} (hγ : 0 ≤ γ)
    (he : ∀ i, |rowResidual R y c i| ≤ γ * rowMass R y i) :
    (R + residualCorrection R y c).mulVec y = c ∧
      ∀ i j, |residualCorrection R y c i j| ≤ γ * |R i j| := by
  have hquot (i : Fin n) : |rowResidual R y c i / rowMass R y i| ≤ γ := by
    by_cases hz : rowMass R y i = 0
    · simpa only [hz, div_zero, abs_zero] using hγ
    · rw [abs_div, abs_of_nonneg (rowMass_nonneg R y i)]
      exact (div_le_iff₀ (lt_of_le_of_ne (rowMass_nonneg R y i) (Ne.symm hz))).mpr (he i)
  constructor
  · funext i
    have hid : (residualCorrection R y c).mulVec y i = -rowResidual R y c i := by
      have hentry (j : Fin n) : residualCorrection R y c i j * y j =
          -(rowResidual R y c i / rowMass R y i) * |R i j * y j| := by
        dsimp [residualCorrection]
        rw [← signedUnit_mul (R i j * y j)]
        ring
      change (∑ j, residualCorrection R y c i j * y j) = _
      simp_rw [hentry]
      rw [← Finset.mul_sum]
      change -(rowResidual R y c i / rowMass R y i) * rowMass R y i = _
      by_cases hz : rowMass R y i = 0
      · have hr : rowResidual R y c i = 0 := by
          have hh := he i
          rw [hz, mul_zero] at hh
          exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
        simp only [hz, hr, div_zero, neg_zero, zero_mul]
      · field_simp
    rw [Matrix.add_mulVec]
    change R.mulVec y i + (residualCorrection R y c).mulVec y i = c i
    rw [hid]
    dsimp [rowResidual]
    ring
  · intro i j
    simp only [residualCorrection, abs_mul, abs_neg, signedUnit_abs, mul_one]
    exact mul_le_mul_of_nonneg_right (hquot i) (abs_nonneg _)

theorem residualCorrection_zero {n : ℕ} (R : Mat n) (y c : Vec n) (i j : Fin n) (h : R i j = 0) :
    residualCorrection R y c i j = 0 := by simp only [residualCorrection, h, mul_zero]

def scaleMatrixRows {n : ℕ} (w : Vec n) (A : Mat n) : Mat n := fun i j => w i * A i j

theorem frobeniusNorm_entry_bound {n : ℕ} (A B : Mat n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c * |B i j|) : frobeniusNorm A ≤ c * frobeniusNorm B := by
  apply frobeniusNorm_column_bound A B c hc
  intro j
  have hh := euclideanNorm_component_bound (x := fun i => B i j) (y := fun i => B i j)
    hc (le_refl (0 : ℝ)) (fun i => by simpa only [zero_mul, add_zero] using h i j)
  simpa only [zero_mul, add_zero] using hh

theorem scaled_frobenius_entry_bound {n : ℕ} (w : Vec n) (A B : Mat n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c * |B i j|) :
    frobeniusNorm (scaleMatrixRows w A) ≤ c * frobeniusNorm (scaleMatrixRows w B) := by
  apply frobeniusNorm_entry_bound _ _ hc
  intro i j
  exact scaled_abs_bound (h i j)

theorem frobeniusNorm_mul_bound {n : ℕ} (A B : Mat n) :
    frobeniusNorm (A * B) ≤ operatorNorm A * frobeniusNorm B :=
  frobeniusNorm_column_bound _ _ _ (operatorNorm_nonneg A) (fun j => mulVec_norm_le A (fun i => B i j))

theorem frobeniusNorm_eq_flat_norm {n : ℕ} (A : Mat n) :
    frobeniusNorm A = ‖(WithLp.toLp 2 (fun ij : Fin n × Fin n => A ij.1 ij.2) : EuclideanSpace ℝ (Fin n × Fin n))‖ := by
  simp only [frobeniusNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]

theorem frobeniusNorm_add_le {n : ℕ} (A B : Mat n) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  simp only [frobeniusNorm_eq_flat_norm]
  exact norm_add_le (WithLp.toLp 2 (fun ij : Fin n × Fin n => A ij.1 ij.2))
    (WithLp.toLp 2 (fun ij : Fin n × Fin n => B ij.1 ij.2))

def terminalSubstitutionCorrection (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Mat D.n :=
  let s := terminalState D k π
  residualCorrection (virtualR s) (triangularSolve (D.q + 2) s σ) (fun i => (s.rhs i).value)

theorem terminal_substitution_perturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1)
    (hcomplete : terminalCompleted (terminalState D k π)) :
    let s := terminalState D k π
    let F := terminalSubstitutionCorrection D k π σ
    (virtualR s + F).mulVec (triangularSolve (D.q + 2) s σ) = (fun i => (s.rhs i).value) ∧
      (∀ i j, |F i j| ≤ substitutionAllowance D * |virtualR s i j|) ∧
      F.IsUpperTriangular ∧
      ∀ w : Vec D.n, frobeniusNorm (scaleMatrixRows w F) ≤
        substitutionAllowance D * frobeniusNorm (scaleMatrixRows w (virtualR s)) := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hd : 0 < 1 - 3 * D.u := by linarith
  have hγ : 0 ≤ substitutionAllowance D := by unfold substitutionAllowance; positivity
  have hh := residualCorrection_properties (virtualR (terminalState D k π))
    (triangularSolve (D.q + 2) (terminalState D k π) σ) (fun i => ((terminalState D k π).rhs i).value) hγ
    (substitution_row_residual D k π σ hcap hnu hcomplete)
  refine ⟨hh.1, hh.2, ?_, fun w => scaled_frobenius_entry_bound w _ _ hγ hh.2⟩
  intro i j hji
  apply residualCorrection_zero
  have hne : i ≠ j := Ne.symm (ne_of_lt hji)
  have hij : ¬ i ≤ j := by change j < i at hji; exact not_le.mpr hji
  simp only [virtualR, highR, ite_eq_right hij, ite_eq_right hne, add_zero]

end
end StableQRReconstruction
