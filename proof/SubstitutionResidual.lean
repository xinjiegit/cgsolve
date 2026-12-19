import SubstitutionAccumulation

/-! The actual retained solve's componentwise residual. This route proves the
same gamma_3 coefficient allowance directly, without postulating factors. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

theorem quotient_residual_product_bound {u d Z : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 512)
    (he : |d - Z| ≤ (u + 13 * u ^ 2) * |Z|) : |d - Z| ≤ 2 * u * |d| := by
  have hc : u + 13 * u ^ 2 ≤ (3 / 2) * u := by nlinarith
  have he' := he.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg Z))
  have hz : |Z| ≤ |d - Z| + |d| := by
    have hh := abs_sub_le Z d 0
    simpa only [sub_zero, abs_sub_comm Z d, add_comm] using hh
  have hzz := mul_le_mul_of_nonneg_left hz (show 0 ≤ (3 / 2) * u by positivity)
  have hm : 0 ≤ (u / 2 - 3 * u ^ 2) * |d| := mul_nonneg (by nlinarith) (abs_nonneg _)
  have hd : 0 < 1 - (3 / 2) * u := by linarith
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [he', hzz, hm]

theorem virtualR_row_identity {n : ℕ} (s : SolverState n) (y : Vec n) (i : Fin n) :
    (virtualR s).mulVec y i = (s.high i i + s.diagonalLow i) * y i - ∑ j, substitutionTerm s y i j := by
  have he (j : Fin n) : virtualR s i j * y j =
      (if j = i then (s.high i i + s.diagonalLow i) * y i else 0) - substitutionTerm s y i j := by
    by_cases hij : i = j
    · subst j
      simp [virtualR, highR, substitutionTerm]
    · by_cases hlt : i < j
      · simp only [virtualR, highR, substitutionTerm, ite_eq_left hlt.le, ite_eq_right hij,
          ite_eq_right (Ne.symm hij), ite_eq_left hlt, add_zero, zero_sub]
        ring
      · have hle : ¬i ≤ j := by omega
        simp only [virtualR, highR, substitutionTerm, ite_eq_right hle, ite_eq_right hij,
          ite_eq_right (Ne.symm hij), ite_eq_right hlt, add_zero, zero_mul, sub_zero]
  change (∑ j, virtualR s i j * y j) = _
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem virtualR_row_mass {n : ℕ} (s : SolverState n) (y : Vec n) (i : Fin n) :
    (∑ j, |virtualR s i j * y j|) = |(s.high i i + s.diagonalLow i) * y i| + ∑ j, |substitutionTerm s y i j| := by
  have he (j : Fin n) : |virtualR s i j * y j| =
      (if j = i then |(s.high i i + s.diagonalLow i) * y i| else 0) + |substitutionTerm s y i j| := by
    by_cases hij : i = j
    · subst j
      simp [virtualR, highR, substitutionTerm]
    · by_cases hlt : i < j
      · simp only [virtualR, highR, substitutionTerm, ite_eq_left hlt.le, ite_eq_right hij,
          ite_eq_right (Ne.symm hij), ite_eq_left hlt, add_zero, zero_add, neg_mul, abs_neg, abs_mul]
        ring
      · have hle : ¬i ≤ j := by omega
        simp only [virtualR, highR, substitutionTerm, ite_eq_right hle, ite_eq_right hij,
          ite_eq_right (Ne.symm hij), ite_eq_right hlt, add_zero, zero_mul, abs_zero]
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem substitution_row_residual (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1)
    (hcomplete : terminalCompleted (terminalState D k π)) (i : Fin D.n) :
    let s := terminalState D k π
    let y := triangularSolve (D.q + 2) s σ
    |(virtualR s).mulVec y i - (s.rhs i).value| ≤
      substitutionAllowance D * ∑ j, |virtualR s i j * y j| := by
  let s := terminalState D k π
  let y := triangularSolve (D.q + 2) s σ
  let Z := ((substitutionFinal (D.q + 2) s σ).rhs i).value
  let c := (s.rhs i).value
  let d := (s.high i i + s.diagonalLow i) * y i
  let b := ∑ j, |substitutionTerm s y i j|
  let T := ∑ j, substitutionTerm s y i j
  let e := (virtualR s).mulVec y i - c
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha := substitution_row_accumulator D k π σ hcap hnu i
  change |Z - (c + T)| ≤ D.u * (|c| + b) at ha
  have hi := (substitutionFinal_invariant (by omega : 1 ≤ D.q + 2) s (terminal_words D k π) σ).1 i
  have hq := correctedQuotient_residual (terminal_diagonal_smallLow D k π i) hi.2
    (hcomplete i).2 hcap
  rw [← substitutionFinal_quotient] at hq
  have hdZ : |d - Z| ≤ 2 * D.u * |d| := by
    apply quotient_residual_product_bound hu0 hcap
    simpa only [d, Z, y, s, Input.u, WordPair.value, mul_comm] using hq
  have hid : e = (d - Z) + (Z - (c + T)) := by
    dsimp [e]
    rw [virtualR_row_identity]
    dsimp [d, c, T]
    ring
  have he : |e| ≤ 2 * D.u * |d| + D.u * (|c| + b) := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hdZ ha)
  have hc : |c| ≤ |d| + b + |e| := by
    have heq : c = (d - T) - e := by
      dsimp [e]
      rw [virtualR_row_identity]
      dsimp [d, c, T]
      ring
    calc
      _ = |(d - T) - e| := congrArg abs heq
      _ ≤ |d| + |T| + |e| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
      _ ≤ |d| + b + |e| := by
        have hh : |T| ≤ b := Finset.abs_sum_le_sum_abs _ _
        linarith
  have hcu := mul_le_mul_of_nonneg_left hc hu0
  have hmargin : 0 ≤ D.u * (b + 2 * |e|) := by positivity
  have hden : 0 < 1 - 3 * D.u := by linarith
  change |e| ≤ _
  rw [virtualR_row_mass]
  change |e| ≤ (3 * D.u / (1 - 3 * D.u)) * (|d| + b)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [he, hcu, hmargin]

end
end StableQRReconstruction
