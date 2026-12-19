import FullPerturbation

/-! End-to-end general-only endpoints for the concrete rounded program.
No combined/structural endpoint or finite-IEEE correspondence is asserted. -/
namespace StableQRReconstruction
noncomputable section

/-- Ordinary norm reasoning for an explicitly supplied perturbed equation.
The concrete caller below constructs its E and eb from actual execution. -/
theorem perturbed_system_forward_bound {n : ℕ} (A B E : Mat n) (b eb y : Vec n)
    (hBA : B * A = 1) (hAB : A * B = 1) (hb : b ≠ 0) {η g : ℝ}
    (hη : 0 ≤ η) (hg : 0 ≤ g)
    (hsystem : (A + E).mulVec y = b + eb)
    (hE : frobeniusNorm E ≤ η * frobeniusNorm A)
    (heb : euclideanNorm eb ≤ g * euclideanNorm b)
    (hsmall : η * (operatorNorm B * frobeniusNorm A) < 1) :
    euclideanNorm (y - B.mulVec b) / euclideanNorm (B.mulVec b) ≤
      (η * (operatorNorm B * frobeniusNorm A) + g * (operatorNorm B * frobeniusNorm A)) /
        (1 - η * (operatorNorm B * frobeniusNorm A)) := by
  let x := B.mulVec b
  let K := operatorNorm B * frobeniusNorm A
  have hK : 0 ≤ K := mul_nonneg (operatorNorm_nonneg B) (frobeniusNorm_nonneg A)
  have hx : A.mulVec x = b := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hxnz : x ≠ 0 := by intro hz; rw [hz, Matrix.mulVec_zero] at hx; exact hb hx.symm
  have hxpos : 0 < euclideanNorm x := (euclideanNorm_pos_iff x).mpr hxnz
  have hid : y - x = B.mulVec (eb - E.mulVec y) := by
    have hh := congrArg (fun z => B.mulVec z) hsystem
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hBA, Matrix.one_mulVec] at hh
    rw [Matrix.mulVec_sub]
    change y + B.mulVec (E.mulVec y) = x + B.mulVec eb at hh
    linear_combination hh
  have hbn : euclideanNorm b ≤ frobeniusNorm A * euclideanNorm x := by
    rw [← hx]
    exact mulVec_norm_le_frobenius A x
  have ht : euclideanNorm (y - x) ≤ operatorNorm B * (euclideanNorm eb + euclideanNorm (E.mulVec y)) := by
    calc
      _ = euclideanNorm (B.mulVec (eb - E.mulVec y)) := congrArg euclideanNorm hid
      _ ≤ operatorNorm B * euclideanNorm (eb - E.mulVec y) := mulVec_norm_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (euclideanNorm_sub_le _ _) (operatorNorm_nonneg B)
  have hEb := (mulVec_norm_le_frobenius E y).trans
    (mul_le_mul_of_nonneg_right hE (euclideanNorm_nonneg y))
  have hebb := heb.trans (mul_le_mul_of_nonneg_left hbn hg)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hebb hEb) (operatorNorm_nonneg B)
  have he : euclideanNorm (y - x) ≤ η * K * euclideanNorm y + g * K * euclideanNorm x := by
    dsimp [K]
    nlinarith only [ht, hs]
  have hy : euclideanNorm y ≤ euclideanNorm (y - x) + euclideanNorm x := by
    have hh := euclideanNorm_add_le (y - x) x
    rwa [sub_add_cancel] at hh
  have hys := mul_le_mul_of_nonneg_left hy (mul_nonneg hη hK)
  change euclideanNorm (y - x) / euclideanNorm x ≤ (η * K + g * K) / (1 - η * K)
  apply (div_le_iff₀ hxpos).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by change η * K < 1 at hsmall; linarith : 0 < 1 - η * K)).mpr
  nlinarith only [he, hys]

theorem general_prepared_forward_allOrder (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (Ainv : Mat D.n) (hAB : D.A * Ainv = 1) (hBA : Ainv * D.A = 1) (hb : D.b ≠ 0)
    (hcap : D.u ≤ 1 / 1024)
    (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    euclideanNorm (triangularSolve (D.q + 2) (terminalState D k π) σ -
      (preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π))) /
      euclideanNorm ((preparedInverse D k π Ainv).mulVec (physicalRhs (prepare D k π))) ≤
      (4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) /
        (1 - 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv) := by
  have hs := actual_prepared_perturbation_allOrder D k π σ Ainv hBA hcap hsmall
  have hBA0 : preparedInverse D k π Ainv * physicalHighMatrix (prepare D k π) = 1 := by
    rw [prepared_physical_matrix]
    exact prepared_inverse_left D k π Ainv hBA
  have hAB0 : physicalHighMatrix (prepare D k π) * preparedInverse D k π Ainv = 1 := by
    rw [prepared_physical_matrix]
    exact prepared_inverse_right D k π Ainv hAB
  have hK : operatorNorm (preparedInverse D k π Ainv) * frobeniusNorm (physicalHighMatrix (prepare D k π)) =
      conditionQuantity D Ainv := by
    rw [prepared_physical_matrix]
    exact prepared_conditionQuantity D k π Ainv
  have hηsmall := totalMatrixAllowance_small_allOrder D Ainv hBA hcap hsmall
  have hforward := perturbed_system_forward_bound (physicalHighMatrix (prepare D k π)) (preparedInverse D k π Ainv)
    (totalMatrixPerturbation D k π σ) (physicalRhs (prepare D k π)) (layeredRhsPerturbation D k π)
    (triangularSolve (D.q + 2) (terminalState D k π) σ) hBA0 hAB0 (prepared_rhs_nonzero D k π hb)
    (totalMatrixAllowance_nonneg D (by linarith)) (rhsAllowance_nonneg D) hs.2.1 hs.2.2.1 hs.2.2.2
    (by rwa [hK])
  rw [hK] at hforward
  exact hforward.trans (joint_fraction_comparison (rhsAllowance_nonneg D) (conditionQuantity_nonneg D Ainv)
    hsmall hηsmall (endpoint_joint_allowance D Ainv hBA hcap hsmall))

/-- The original primary target, with every original premise and conclusion. -/
theorem general_all_order_coefficient_four :
    general_all_order_coefficient_four_statement concreteProgram := by
  apply concrete_general_all_order_iff.mp
  intro D k π σ Ainv hAB hBA hb hcap hsmall
  refine ⟨allOrder_internal_domain D hcap, ?_, ?_⟩
  · exact terminal_completed_allOrder D k π Ainv hBA hcap hsmall
  · change euclideanNorm (generalSolution D k π σ - Ainv.mulVec D.b) / euclideanNorm (Ainv.mulVec D.b) ≤ _
    rw [generalSolution_prepared_relative_error]
    exact general_prepared_forward_allOrder D k π σ Ainv hAB hBA hb hcap hsmall

/-- The original large-order target has no independent precision premise. -/
theorem general_coefficient_four : general_coefficient_four_statement concreteProgram := by
  apply concrete_general_large_order_iff.mp
  intro D k π σ Ainv hAB hBA hb hn hsmall
  exact (concrete_general_all_order_iff.mpr general_all_order_coefficient_four)
    D k π σ Ainv hAB hBA hb (largeOrder_binary_edge D Ainv hBA hn hsmall) hsmall

end
end StableQRReconstruction
