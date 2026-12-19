import ConcreteSolver

/-! Checked scalar endpoint and basic exact identities. No matrix endpoint
is asserted in this file. Conditional small-low lemmas do not assert that
the actual matrix trace satisfies SmallLow. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem fastSum_word_zero (p : ℕ) {b : ℝ} (hb : BinaryGridWord p b) :
    fastSum p b 0 = ⟨b, 0⟩ := by
  have hfirst : decide (|b| ≥ |(0 : ℝ)|) = true := by simp
  simp only [fastSum, hfirst, ↓reduceIte, wordAdd, wordSub, add_zero,
    binaryRN_exact p hb, sub_self, binaryRN_zero]

theorem scalarSolve_eq_rounded_division (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (hb : BinaryGridWord p b) : scalarSolve p a b σ = binaryRN p (b / a) := by
  simp only [scalarSolve, fastSum_word_zero p hb, wordAdd, add_zero,
    binaryRN_exact p hb, wordDiv]

theorem scalar_relative_error (p : ℕ) (a b : ℝ) (σ : SkipZero)
    (ha : a ≠ 0) (hb : b ≠ 0) (hword : BinaryGridWord p b) :
    |scalarSolve p a b σ - b / a| / |b / a| ≤ binaryUnitRoundoff p := by
  rw [scalarSolve_eq_rounded_division p a b σ hword]
  apply (div_le_iff₀ (abs_pos.mpr (div_ne_zero hb ha))).mpr
  exact binaryRN_error p (b / a)

theorem one_order_clean : one_order_clean_statement concreteProgram := by
  intro p a b σ ha hb hword hsmall
  change |scalarSolve p a b σ - b / a| / |b / a| ≤ _
  apply (scalar_relative_error p a b σ ha hb hword).trans
  have hu := binaryUnitRoundoff_pos p
  apply (le_div_iff₀ (by linarith : 0 < 1 - 4 * binaryUnitRoundoff p)).mpr
  nlinarith [sq_nonneg (binaryUnitRoundoff p)]

theorem allOrder_internal_domain (D : Input) (hu : D.u ≤ 1 / 1024) : D.u ≤ 1 / 12 := by
  linarith

theorem prepared_matrix_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (i j) :
    BinaryGridWord (D.q + 2) ((prepare D k π).high i j) :=
  binaryGridWord_scale (D.matrix_words i (π j)) k

theorem prepared_rhs_words (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (i) :
    PairWords (D.q + 2) ((prepare D k π).rhs i) :=
  ⟨binaryGridWord_scale (D.rhs_words i) k, binaryGridWord_zero _⟩

theorem pair_scale_value (k : ℤ) (v : WordPair) :
    (v.scale k).value = (2 : ℝ) ^ k * v.value := by
  simp only [WordPair.scale, WordPair.value]
  ring

theorem pair_scale_smallLow (k : ℤ) (u : ℝ) (v : WordPair) (h : SmallLow u v) :
    SmallLow u (v.scale k) := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  change |(2 : ℝ) ^ k * v.low| ≤ u * |(v.scale k).value|
  rw [pair_scale_value, abs_mul, abs_mul, abs_of_pos hk]
  have hscaled := mul_le_mul_of_nonneg_left h hk.le
  nlinarith [hscaled]

theorem pair_scale_words (k : ℤ) (p : ℕ) (v : WordPair) (h : PairWords p v) :
    PairWords p (v.scale k) :=
  ⟨binaryGridWord_scale h.1 k, binaryGridWord_scale h.2 k⟩

theorem smallLow_high_nonzero (u : ℝ) (v : WordPair)
    (hu : u < 1) (h : SmallLow u v) (hv : v.value ≠ 0) : v.high ≠ 0 := by
  intro hz
  have he : v.value = v.low := by simp only [WordPair.value, hz, zero_add]
  have hp := abs_pos.mpr hv
  change |v.low| ≤ u * |v.value| at h
  rw [← he] at h
  nlinarith

theorem maintenance_physical_identity (k : ℤ) (f x : ℝ) :
    ((2 : ℝ) ^ k * x) / Real.sqrt ((2 : ℝ) ^ (2 * k) * f) = x / Real.sqrt f := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  have hp : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_ofNat]
  rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hk)]
  field_simp

end
end StableQRReconstruction

#print axioms StableQRReconstruction.one_order_clean
#print axioms StableQRReconstruction.scalar_relative_error
