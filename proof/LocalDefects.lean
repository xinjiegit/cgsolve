import PhysicalMap
import Triangularity

/-! Local FMA column defects under the actual common coefficient record. -/
namespace StableQRReconstruction
noncomputable section

def gateComputedTop (p : ℕ) (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => v
  | .ordinary => wordFMA p r.alpha w v
  | .exchanged => wordFMA p r.alpha v w

def gateComputedBottom (p : ℕ) (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => w
  | .ordinary => wordFMA p (-r.beta) v w
  | .exchanged => wordFMA p r.beta w (-v)

theorem gateComputedTop_error (p : ℕ) (r : GateRecord) (v w : ℝ) :
    |gateComputedTop p r v w - gateTopTarget r v w| ≤
      binaryUnitRoundoff p * |gateTopTarget r v w| := by
  cases h : r.form
  · simp only [gateComputedTop, gateTopTarget, h, sub_self, abs_zero]
    exact mul_nonneg (binaryUnitRoundoff_pos p).le (abs_nonneg _)
  · simpa only [gateComputedTop, gateTopTarget, h, wordFMA, add_comm] using
      binaryRN_error p (r.alpha * w + v)
  · simpa only [gateComputedTop, gateTopTarget, h, wordFMA, add_comm] using
      binaryRN_error p (r.alpha * v + w)

theorem gateComputedBottom_error (p : ℕ) (r : GateRecord) (v w : ℝ) :
    |gateComputedBottom p r v w - gateBottomTarget r v w| ≤
      binaryUnitRoundoff p * |gateBottomTarget r v w| := by
  cases h : r.form
  · simp only [gateComputedBottom, gateBottomTarget, h, sub_self, abs_zero]
    exact mul_nonneg (binaryUnitRoundoff_pos p).le (abs_nonneg _)
  · simpa only [gateComputedBottom, gateBottomTarget, h, wordFMA, sub_eq_add_neg, neg_mul, add_comm] using
      binaryRN_error p ((-r.beta) * v + w)
  · simpa only [gateComputedBottom, gateBottomTarget, h, wordFMA, sub_eq_add_neg] using
      binaryRN_error p (r.beta * w + -v)

theorem scaled_component_error {u e x : ℝ} (h : |e| ≤ u * |x|) (k : ℤ) :
    |(2 : ℝ) ^ k * e| ≤ u * |(2 : ℝ) ^ k * x| := by
  rw [abs_mul, abs_mul]
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg ((2 : ℝ) ^ k))
  nlinarith only [hh]

theorem weightedEnergy_component_error {u f g x y e d : ℝ}
    (hu : 0 ≤ u) (hf : 0 < f) (hg : 0 < g)
    (he : |e| ≤ u * |x|) (hd : |d| ≤ u * |y|) :
    weightedEnergy f g e d ≤ u ^ 2 * weightedEnergy f g x y := by
  have he2 := (sq_le_sq₀ (abs_nonneg e) (mul_nonneg hu (abs_nonneg x))).mpr he
  have hd2 := (sq_le_sq₀ (abs_nonneg d) (mul_nonneg hu (abs_nonneg y))).mpr hd
  simp only [mul_pow, sq_abs] at he2 hd2
  have he3 := div_le_div_of_nonneg_right he2 hf.le
  have hd3 := div_le_div_of_nonneg_right hd2 hg.le
  dsimp [weightedEnergy]
  rw [mul_div_assoc] at he3 hd3
  nlinarith only [he3, hd3]

theorem generated_fma_column_defect (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * (gateComputedTop p r v w - gateTopTarget r v w))
      ((2 : ℝ) ^ r.bottomShift * (gateComputedBottom p r v w - gateBottomTarget r v w)) ≤
        binaryUnitRoundoff p ^ 2 * weightedEnergy f g v w := by
  let r := generate p ct cb a ell z f g
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have he := weightedEnergy_component_error (binaryUnitRoundoff_pos p).le hw.1 hw.2
    (scaled_component_error (gateComputedTop_error p r v w) r.topShift)
    (scaled_component_error (gateComputedBottom_error p r v w) r.bottomShift)
  have hm := (generated_energy_bounds p hu1 ct cb a ell z f g v w hf hg).2
  have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ (1 - binaryUnitRoundoff p) ^ 4 by positivity)
  have ht := mul_le_mul_of_nonneg_left hm (sq_nonneg (binaryUnitRoundoff p))
  nlinarith only [hs, ht]

theorem eliminateGate_trailing_outputs {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (s : SolverState n) (ji : Fin n × Fin n) (col : Fin n)
    (hji : ji.1 < ji.2) (hcol : ji.1 < col) (hci : col ≠ ji.2) :
    let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
      (s.weight ji.1) (s.weight ji.2)
    (eliminateGate p ct cb s ji).high ji.1 col =
        (2 : ℝ) ^ r.topShift * gateComputedTop p r (s.high ji.1 col) (s.high ji.2 col) ∧
      (eliminateGate p ct cb s ji).high ji.2 col =
        (2 : ℝ) ^ r.bottomShift * gateComputedBottom p r (s.high ji.1 col) (s.high ji.2 col) := by
  by_cases hz : s.high ji.2 ji.1 = 0
  · simp only [eliminateGate, hz, generate_zero_victim, ↓reduceIte, gateComputedTop,
      gateComputedBottom, zpow_zero, one_mul]
    exact ⟨True.intro, True.intro⟩
  let r := generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2)
  have hr : generate p ct cb (s.high ji.1 ji.1) (s.diagonalLow ji.1) (s.high ji.2 ji.1)
    (s.weight ji.1) (s.weight ji.2) = r := rfl
  have hid : r.form ≠ .identity := by
    intro h
    exact hz ((generate_identity_iff p ct cb _ _ _ _ _).mp h)
  simp only [eliminateGate, hr, ite_eq_right hid]
  cases hform : r.form
  · exact False.elim (hid hform)
  · simp [hform, gateComputedTop, gateComputedBottom,
      Ne.symm (ne_of_lt hji), not_lt_of_gt hcol, ne_of_gt hcol, hci]
  · simp [hform, gateComputedTop, gateComputedBottom,
      Ne.symm (ne_of_lt hji), not_lt_of_gt hcol, ne_of_gt hcol, hci]

/-- The exact scalar quadrature in Lemma 3.11. The physical pivot assembly
still has to supply the two squared-error contributions. -/
theorem pivot_charge_quadrature {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 512) :
    49 * u ^ 4 + (u + 13 * u ^ 2) ^ 2 ≤ ((1 + 14 * u) * u) ^ 2 := by
  have hc : 0 ≤ 2 - 22 * u := by linarith
  have h := mul_nonneg (pow_nonneg hu0 3) hc
  nlinarith only [h]

/-- The exact scalar quadrature in Lemma 3.12; no matrix error contract
is inferred or assumed by this arithmetic lemma. -/
theorem victim_charge_quadrature {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 512) :
    (u + 7 * u ^ 2 * (1 + u)) ^ 2 + 49 * u ^ 4 ≤ ((1 + 8 * u) * u) ^ 2 := by
  have h2 : u ^ 2 ≤ (1 / 512 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h3 : u ^ 3 ≤ (1 / 512 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have hc : 0 ≤ 2 - 48 * u - 98 * u ^ 2 - 49 * u ^ 3 := by
    nlinarith only [hu, h2, h3]
  have h := mul_nonneg (pow_nonneg hu0 3) hc
  nlinarith only [h]

end
end StableQRReconstruction
