import ScalarProof

/-! Facts about the original explicit Euclidean/Frobenius norms.
No entrywise matrix norm is substituted for the target's operator norm. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators

def euclideanMap {n : ℕ} (A : Mat n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem euclideanNorm_eq_norm {n : ℕ} (x : Vec n) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by
  simp only [euclideanNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem euclideanMap_apply {n : ℕ} (A : Mat n) (x : Vec n) :
    euclideanMap A (WithLp.toLp 2 x) = WithLp.toLp 2 (A.mulVec x) := rfl

theorem operatorNorm_eq_norm {n : ℕ} (A : Mat n) : operatorNorm A = ‖euclideanMap A‖ := by
  have hset : {r : ℝ | ∃ x : Vec n, euclideanNorm x ≤ 1 ∧ r = euclideanNorm (A.mulVec x)} =
      (fun x => ‖euclideanMap A x‖) '' Metric.closedBall 0 1 := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right, ← euclideanNorm_eq_norm] using hx
      · dsimp only
        rw [euclideanMap_apply, ← euclideanNorm_eq_norm]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.ofLp x, ?_, ?_⟩
      · simpa only [euclideanNorm_eq_norm, WithLp.toLp_ofLp, Metric.mem_closedBall,
          dist_zero_right] using hx
      · rw [euclideanNorm_eq_norm, ← euclideanMap_apply, WithLp.toLp_ofLp]
  unfold operatorNorm
  rw [hset, ContinuousLinearMap.sSup_unitClosedBall_eq_norm]

theorem operatorNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ operatorNorm A := by
  rw [operatorNorm_eq_norm]
  exact norm_nonneg _

theorem euclideanNorm_nonneg {n : ℕ} (x : Vec n) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

theorem frobeniusNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

theorem euclideanNorm_sq {n : ℕ} (x : Vec n) : euclideanNorm x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem frobeniusNorm_sq {n : ℕ} (A : Mat n) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mulVec_norm_le {n : ℕ} (A : Mat n) (x : Vec n) :
    euclideanNorm (A.mulVec x) ≤ operatorNorm A * euclideanNorm x := by
  rw [operatorNorm_eq_norm, euclideanNorm_eq_norm, euclideanNorm_eq_norm, ← euclideanMap_apply]
  exact (euclideanMap A).le_opNorm _

theorem euclideanNorm_single {n : ℕ} (j : Fin n) :
    euclideanNorm (Pi.single j (1 : ℝ)) = 1 := by
  simp [euclideanNorm, Pi.single_apply]

theorem inverse_mul_column {n : ℕ} (A B : Mat n) (hBA : B * A = 1) (j : Fin n) :
    B.mulVec (fun i => A i j) = Pi.single j 1 := by
  funext i
  have he := congrFun (congrFun hBA i) j
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using he

theorem sqrt_order_le_condition {n : ℕ} (A B : Mat n) (hBA : B * A = 1) :
    Real.sqrt (n : ℝ) ≤ operatorNorm B * frobeniusNorm A := by
  have hcol : ∀ j : Fin n, 1 ≤ operatorNorm B * euclideanNorm (fun i => A i j) := by
    intro j
    have hh := mulVec_norm_le B (fun i => A i j)
    rwa [inverse_mul_column A B hBA j, euclideanNorm_single] at hh
  have hsq : ∀ j : Fin n, (1 : ℝ) ≤ operatorNorm B ^ 2 * euclideanNorm (fun i => A i j) ^ 2 := by
    intro j
    nlinarith only [hcol j, sq_nonneg (operatorNorm B * euclideanNorm (fun i => A i j) - 1)]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hsq j)
  have hcols : (∑ j : Fin n, euclideanNorm (fun i => A i j) ^ 2) = frobeniusNorm A ^ 2 := by
    simp only [euclideanNorm_sq, frobeniusNorm_sq]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, hcols] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hn := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hp := mul_nonneg (operatorNorm_nonneg B) (frobeniusNorm_nonneg A)
  have hs := Real.sqrt_nonneg (n : ℝ)
  nlinarith only [hsum, hn, hp, hs]

theorem conditionQuantity_lower (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1) :
    Real.sqrt (D.n : ℝ) ≤ conditionQuantity D Ainv :=
  sqrt_order_le_condition D.A Ainv hBA

theorem largeOrder_roundoff_lt (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 32 ≤ D.n) (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    D.u < 1 / 512 := by
  have hK := conditionQuantity_lower D Ainv hBA
  have hnreal : (32 : ℝ) ≤ D.n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show 0 ≤ (D.n : ℝ) by positivity)
  have hsq : (4 : ℝ) ≤ Real.sqrt (D.n : ℝ) := by nlinarith [Real.sqrt_nonneg (D.n : ℝ)]
  have hu : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hKu := mul_le_mul_of_nonneg_left (hsq.trans hK) (show 0 ≤ 4 * (D.n : ℝ) * D.u by positivity)
  have hnu := mul_le_mul_of_nonneg_right hnreal hu
  nlinarith only [hsmall, hKu, hnu]

theorem largeOrder_internal_domain (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 32 ≤ D.n) (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    D.u ≤ 1 / 12 := by
  have h := largeOrder_roundoff_lt D Ainv hBA hn hsmall
  linarith

theorem binary_roundoff_edge {p : ℕ} (hu : binaryUnitRoundoff p < 1 / 512) :
    binaryUnitRoundoff p ≤ 1 / 1024 := by
  have h9 : (1 / 512 : ℝ) = (2 : ℝ) ^ (-9 : ℤ) := by norm_num
  have h10 : (1 / 1024 : ℝ) = (2 : ℝ) ^ (-10 : ℤ) := by norm_num
  rw [binaryUnitRoundoff, h9] at hu
  have hp := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hu
  rw [binaryUnitRoundoff, h10]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem largeOrder_binary_edge (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hn : 32 ≤ D.n) (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    D.u ≤ 1 / 1024 :=
  binary_roundoff_edge (largeOrder_roundoff_lt D Ainv hBA hn hsmall)

end
end StableQRReconstruction
