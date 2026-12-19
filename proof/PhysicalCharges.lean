import DeferredRHS

/-! Sharp physical column charges for the literal generator and diagonal kernels.
All weights and coefficients below are the actually generated values. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def gateBottomBudget (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => |w|
  | .ordinary => |w| + |r.beta| * |v|
  | .exchanged => |v| + |r.beta| * |w|

theorem absolute_linear_budget {A B d f g v w : ℝ}
    (h : ∀ x y : ℝ, d * (A * x + B * y) ^ 2 ≤ weightedEnergy f g x y) :
    d * (|A| * |v| + |B| * |w|) ^ 2 ≤ weightedEnergy f g v w := by
  let x := if A < 0 then -|v| else |v|
  let y := if B < 0 then -|w| else |w|
  have hx : A * x = |A| * |v| := by
    dsimp [x]
    split_ifs with hA
    · rw [abs_of_neg hA]; ring
    · rw [abs_of_nonneg (le_of_not_gt hA)]
  have hy : B * y = |B| * |w| := by
    dsimp [y]
    split_ifs with hB
    · rw [abs_of_neg hB]; ring
    · rw [abs_of_nonneg (le_of_not_gt hB)]
  have hE : weightedEnergy f g x y = weightedEnergy f g v w := by
    dsimp [weightedEnergy, x, y]
    split_ifs <;> simp only [neg_sq, sq_abs]
  simpa only [hx, hy, hE] using h x y

theorem generated_row_budget_energy (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    (1 - binaryUnitRoundoff p) ^ 4 *
        ((2 : ℝ) ^ r.topShift * gateTopBudget r v w) ^ 2 / r.topWeight ≤ weightedEnergy f g v w ∧
    (1 - binaryUnitRoundoff p) ^ 4 *
        ((2 : ℝ) ^ r.bottomShift * gateBottomBudget r v w) ^ 2 / r.bottomWeight ≤ weightedEnergy f g v w := by
  let r := generate p ct cb a ell z f g
  have hw := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have hfnew : 0 < r.topWeight := hw.1
  have hgnew : 0 < r.bottomWeight := hw.2
  have htop (x y : ℝ) :
      ((1 - binaryUnitRoundoff p) ^ 4 * ((2 : ℝ) ^ r.topShift) ^ 2 / r.topWeight) *
        (gateTopTarget r 1 0 * x + gateTopTarget r 0 1 * y) ^ 2 ≤ weightedEnergy f g x y := by
    have he := (generated_energy_bounds p hu1 ct cb a ell z f g x y hf hg).2
    change (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * gateTopTarget r x y)
      ((2 : ℝ) ^ r.bottomShift * gateBottomTarget r x y) ≤ _ at he
    have hn : 0 ≤ (1 - binaryUnitRoundoff p) ^ 4 *
        (((2 : ℝ) ^ r.bottomShift * gateBottomTarget r x y) ^ 2 / r.bottomWeight) := by positivity
    have ht : gateTopTarget r 1 0 * x + gateTopTarget r 0 1 * y = gateTopTarget r x y := by
      cases hr : r.form <;> simp [gateTopTarget, hr]
      ring
    rw [ht]
    simp only [weightedEnergy, mul_pow, div_eq_mul_inv] at he hn ⊢
    nlinarith only [he, hn]
  have hbot (x y : ℝ) :
      ((1 - binaryUnitRoundoff p) ^ 4 * ((2 : ℝ) ^ r.bottomShift) ^ 2 / r.bottomWeight) *
        (gateBottomTarget r 1 0 * x + gateBottomTarget r 0 1 * y) ^ 2 ≤ weightedEnergy f g x y := by
    have he := (generated_energy_bounds p hu1 ct cb a ell z f g x y hf hg).2
    change (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * gateTopTarget r x y)
      ((2 : ℝ) ^ r.bottomShift * gateBottomTarget r x y) ≤ _ at he
    have hn : 0 ≤ (1 - binaryUnitRoundoff p) ^ 4 *
        (((2 : ℝ) ^ r.topShift * gateTopTarget r x y) ^ 2 / r.topWeight) := by positivity
    have ht : gateBottomTarget r 1 0 * x + gateBottomTarget r 0 1 * y = gateBottomTarget r x y := by
      cases hr : r.form <;> simp [gateBottomTarget, hr] <;> ring
    rw [ht]
    simp only [weightedEnergy, mul_pow, div_eq_mul_inv] at he hn ⊢
    nlinarith only [he, hn]
  have ht := absolute_linear_budget (v := v) (w := w) htop
  have hb := absolute_linear_budget (v := v) (w := w) hbot
  have et : |gateTopTarget r 1 0| * |v| + |gateTopTarget r 0 1| * |w| = gateTopBudget r v w := by
    cases hr : r.form <;> simp [gateTopTarget, gateTopBudget, hr, add_comm]
  have eb : |gateBottomTarget r 1 0| * |v| + |gateBottomTarget r 0 1| * |w| = gateBottomBudget r v w := by
    cases hr : r.form <;> simp [gateBottomTarget, gateBottomBudget, hr, add_comm]
  rw [et] at ht
  rw [eb] at hb
  constructor
  · simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using ht
  · simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using hb

theorem budget_error_energy {d c B e E : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (he : |e| ≤ c * B) (hbudget : d * B ^ 2 ≤ E) : d * e ^ 2 ≤ c ^ 2 * E := by
  have hs := (sq_le_sq₀ (abs_nonneg e) (mul_nonneg hc hB)).mpr he
  rw [sq_abs, mul_pow] at hs
  have h1 := mul_le_mul_of_nonneg_left hs hd
  have h2 := mul_le_mul_of_nonneg_left hbudget (sq_nonneg c)
  nlinarith only [h1, h2]

theorem correct_high_error_seven {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w) (hvlow : SmallLow (binaryUnitRoundoff p) v)
    (hcap : binaryUnitRoundoff p ≤ 1 / 12) :
    |(correct p α w v).high - (v.value + α * w.value)| ≤
      (binaryUnitRoundoff p + 7 * binaryUnitRoundoff p ^ 2 * (1 + binaryUnitRoundoff p)) *
        (|v.value| + |α| * |w.value|) := by
  have hu := (binaryUnitRoundoff_pos p).le
  have he := correct_high_error hp hα hw hv hwlow hvlow
  have hc := correctConstant_le_seven hu hcap
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ (1 + binaryUnitRoundoff p) *
    binaryUnitRoundoff p ^ 2 * (|v.value| + |α| * |w.value|) by positivity)
  nlinarith only [he, hh]

theorem diagonalUpdate_errors {p : ℕ} (hp : 2 ≤ p) (r : GateRecord)
    (hid : r.form ≠ .identity) (v wh wl : ℝ)
    (hα : BinaryGridWord p r.alpha) (hβ : BinaryGridWord p r.beta)
    (hv : BinaryGridWord p v) (hw : PairWords p ⟨wh, wl⟩)
    (hsmall : SmallLow (binaryUnitRoundoff p) ⟨wh, wl⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 12) :
    |(diagonalUpdate p r v wh wl).1 - gateTopTarget r v (wh + wl)| ≤
      (binaryUnitRoundoff p + 7 * binaryUnitRoundoff p ^ 2 * (1 + binaryUnitRoundoff p)) *
        gateTopBudget r v (wh + wl) ∧
    |(diagonalUpdate p r v wh wl).2.value - gateBottomTarget r v (wh + wl)| ≤
      7 * binaryUnitRoundoff p ^ 2 * gateBottomBudget r v (wh + wl) := by
  have hvp : PairWords p ⟨v, 0⟩ := ⟨hv, binaryGridWord_zero p⟩
  have hvn : PairWords p ⟨-v, 0⟩ := ⟨binaryGridWord_neg hv, binaryGridWord_zero p⟩
  cases hr : r.form
  · exact False.elim (hid hr)
  · have ht := correct_high_error_seven hp hα hw hvp hsmall (zero_low_smallLow p v) hcap
    have hb := correct_error_seven hp (binaryGridWord_neg hβ) hvp hw
      (zero_low_smallLow p v) hsmall hcap
    constructor
    · simpa only [diagonalUpdate, hr, ↓reduceIte, gateTopTarget, gateTopBudget,
        WordPair.value, add_zero] using ht
    · simpa only [diagonalUpdate, hr, ↓reduceIte, gateBottomTarget, gateBottomBudget,
        WordPair.value, add_zero, abs_neg, sub_eq_add_neg, neg_mul] using hb
  · have ht := correct_high_error_seven hp hα hvp hw (zero_low_smallLow p v) hsmall hcap
    have hb := correct_error_seven hp hβ hw hvn hsmall (zero_low_smallLow p (-v)) hcap
    constructor
    · simpa only [diagonalUpdate, hr, reduceCtorEq, ↓reduceIte,
        gateTopTarget, gateTopBudget, WordPair.value, add_zero] using ht
    · simpa only [diagonalUpdate, hr, reduceCtorEq, ↓reduceIte, gateBottomTarget,
        gateBottomBudget, WordPair.value, add_zero, abs_neg, sub_eq_add_neg, add_comm] using hb

theorem gateTopBudget_nonneg (r : GateRecord) (v w : ℝ) : 0 ≤ gateTopBudget r v w := by
  cases h : r.form <;> simp only [gateTopBudget, h] <;> positivity

theorem gateBottomBudget_nonneg (r : GateRecord) (v w : ℝ) : 0 ≤ gateBottomBudget r v w := by
  cases h : r.form <;> simp only [gateBottomBudget, h] <;> positivity

theorem generated_diagonal_defect {p : ℕ} (hp : 2 ≤ p) (ct cb : ℝ → ℤ)
    (a ell z f g v wh wl : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hap : PairWords p ⟨a, ell⟩) (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (hv : BinaryGridWord p v) (hw : PairWords p ⟨wh, wl⟩)
    (hsmall : SmallLow (binaryUnitRoundoff p) ⟨wh, wl⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) (hz : z ≠ 0) :
    let r := generate p ct cb a ell z f g
    (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * ((diagonalUpdate p r v wh wl).1 - gateTopTarget r v (wh + wl)))
      ((2 : ℝ) ^ r.bottomShift * ((diagonalUpdate p r v wh wl).2.value - gateBottomTarget r v (wh + wl))) ≤
      ((1 + 8 * binaryUnitRoundoff p) * binaryUnitRoundoff p) ^ 2 * weightedEnergy f g v (wh + wl) := by
  let r := generate p ct cb a ell z f g
  let u := binaryUnitRoundoff p
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hu1 : binaryUnitRoundoff p < 1 := by linarith
  have hwnew := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have hF : 0 < r.topWeight := hwnew.1
  have hG : 0 < r.bottomWeight := hwnew.2
  have hwords := generate_words (by omega : 1 ≤ p) ct cb a ell z f g hap hfw hgw
  have hid : r.form ≠ .identity := fun h => hz ((generate_identity_iff p ct cb a ell z f g).mp h)
  have he := diagonalUpdate_errors hp r hid v wh wl hwords.1 hwords.2.1 hv hw hsmall (by linarith)
  have hbud := generated_row_budget_energy p hu1 ct cb a ell z f g v (wh + wl) hf hg
  let dt := (1 - u) ^ 4 * ((2 : ℝ) ^ r.topShift) ^ 2 / r.topWeight
  let db := (1 - u) ^ 4 * ((2 : ℝ) ^ r.bottomShift) ^ 2 / r.bottomWeight
  have htbud : dt * gateTopBudget r v (wh + wl) ^ 2 ≤ weightedEnergy f g v (wh + wl) := by
    dsimp only [dt]
    simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using hbud.1
  have hbbud : db * gateBottomBudget r v (wh + wl) ^ 2 ≤ weightedEnergy f g v (wh + wl) := by
    dsimp only [db]
    simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using hbud.2
  have ht := budget_error_energy (show 0 ≤ dt by dsimp [dt]; positivity)
    (show 0 ≤ u + 7 * u ^ 2 * (1 + u) by positivity)
    (gateTopBudget_nonneg r v (wh + wl)) he.1 htbud
  have hb := budget_error_energy (show 0 ≤ db by dsimp [db]; positivity)
    (show 0 ≤ 7 * u ^ 2 by positivity)
    (gateBottomBudget_nonneg r v (wh + wl)) he.2 hbbud
  have hE : 0 ≤ weightedEnergy f g v (wh + wl) := by unfold weightedEnergy; positivity
  have hq := mul_le_mul_of_nonneg_right (victim_charge_quadrature hu hcap) hE
  change (1 - u) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * ((diagonalUpdate p r v wh wl).1 - gateTopTarget r v (wh + wl)))
      ((2 : ℝ) ^ r.bottomShift * ((diagonalUpdate p r v wh wl).2.value - gateBottomTarget r v (wh + wl))) ≤ _
  dsimp only [dt, db] at ht hb
  simp only [weightedEnergy, mul_pow, div_eq_mul_inv] at ht hb hq ⊢
  nlinarith only [ht, hb, hq]

theorem generated_bottom_weight_lower {p : ℕ} (hp : 1 ≤ p)
    (hu1 : binaryUnitRoundoff p < 1) (ct cb : ℝ → ℤ) (a ell z f g : ℝ)
    (hf : 0 < f) (hg : 0 < g) (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (hz : z ≠ 0) :
    let r := generate p ct cb a ell z f g
    ((2 : ℝ) ^ r.bottomShift) ^ 2 * (if a ≠ 0 ∧ |a| ≥ |z| then g else f) ≤ r.bottomWeight := by
  have hpow (e : ℤ) : (2 : ℝ) ^ (2 * e) = ((2 : ℝ) ^ e) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_ofNat]
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    have hs := (suffix_weights_nondecreasing hp hu1 f g
      (correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩) hf hg hfw hgw).2.2
    simp only [generate, hz, hd, ↓reduceIte, maintainWeight, hpow, ite_eq_left ho]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have hs := (suffix_weights_nondecreasing hp hu1 g f
      (correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩) hg hf hgw hfw).2.2
    simp only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte, maintainWeight, hpow, ite_eq_right ho]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem scaled_weight_component {u s F g z : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (_hF : 0 < F) (hg : 0 < g) (hs : s ≠ 0) (hw : s ^ 2 * g ≤ F) :
    ((1 - u) ^ 4 * s ^ 2 / F) * |z| ^ 2 ≤ z ^ 2 / g := by
  have hC : (1 - u) ^ 4 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u)
      (by linarith : 1 - u ≤ 1) 4
  have h1 : (s * z) ^ 2 / F ≤ (s * z) ^ 2 / (s ^ 2 * g) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hs) hg) hw
  have h2 : (s * z) ^ 2 / (s ^ 2 * g) = z ^ 2 / g := by field_simp
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 - u) ^ 4 by positivity)
  have h4 := mul_le_mul_of_nonneg_right hC (show 0 ≤ z ^ 2 / g by positivity)
  simp only [one_mul] at h4
  simp only [sq_abs, mul_pow, div_eq_mul_inv] at h3 h4 ⊢
  nlinarith only [h3, h4]

theorem generated_pivot_defect {p : ℕ} (hp : 2 ≤ p) (ct cb : ℝ → ℤ)
    (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hap : PairWords p ⟨a, ell⟩) (hzword : BinaryGridWord p z)
    (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g)
    (hsmall : SmallLow (binaryUnitRoundoff p) ⟨a, ell⟩)
    (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    let r := generate p ct cb a ell z f g
    (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * (r.pivot.value - gateTopTarget r (a + ell) z))
      ((2 : ℝ) ^ r.bottomShift * (-gateBottomTarget r (a + ell) z)) ≤
      ((1 + 14 * binaryUnitRoundoff p) * binaryUnitRoundoff p) ^ 2 * weightedEnergy f g (a + ell) z := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hu1 : binaryUnitRoundoff p < 1 := by linarith
  by_cases hz : z = 0
  · have he : 0 ≤ ((1 + 14 * binaryUnitRoundoff p) * binaryUnitRoundoff p) ^ 2 *
        weightedEnergy f g (a + ell) 0 := by unfold weightedEnergy; positivity
    simpa [generate, hz, gateTopTarget, gateBottomTarget, WordPair.value, weightedEnergy] using he
  let r := generate p ct cb a ell z f g
  let u := binaryUnitRoundoff p
  have hwnew := generate_weights_positive p hu1 ct cb a ell z f g hf hg
  have hF : 0 < r.topWeight := hwnew.1
  have hG : 0 < r.bottomWeight := hwnew.2
  let dt := (1 - u) ^ 4 * ((2 : ℝ) ^ r.topShift) ^ 2 / r.topWeight
  let db := (1 - u) ^ 4 * ((2 : ℝ) ^ r.bottomShift) ^ 2 / r.bottomWeight
  have hbud := (generated_row_budget_energy p hu1 ct cb a ell z f g (a + ell) z hf hg).1
  have htbud : dt * gateTopBudget r (a + ell) z ^ 2 ≤ weightedEnergy f g (a + ell) z := by
    dsimp only [dt]
    simpa only [mul_pow, div_mul_eq_mul_div, mul_assoc] using hbud
  have ht := budget_error_energy (show 0 ≤ dt by dsimp [dt]; positivity)
    (show 0 ≤ 7 * u ^ 2 by positivity) (gateTopBudget_nonneg r (a + ell) z)
    (generated_pivot_error hp ct cb a ell z f g hap hzword hsmall (by linarith)) htbud
  have hweight := generated_bottom_weight_lower (by omega : 1 ≤ p) hu1 ct cb a ell z f g hf hg hfw hgw hz
  have hcomp : db * (if a ≠ 0 ∧ |a| ≥ |z| then |z| else |a + ell|) ^ 2 ≤
      weightedEnergy f g (a + ell) z := by
    by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
    · rw [ite_eq_left ho] at hweight ⊢
      have hh := scaled_weight_component hu0 hu1 hG hg (zpow_ne_zero _ (by norm_num)) hweight (z := z)
      change db * |z| ^ 2 ≤ z ^ 2 / g at hh
      dsimp [weightedEnergy]
      linarith [div_nonneg (sq_nonneg (a + ell)) hf.le]
    · rw [ite_eq_right ho] at hweight ⊢
      have hh := scaled_weight_component hu0 hu1 hG hf (zpow_ne_zero _ (by norm_num)) hweight (z := a + ell)
      change db * |a + ell| ^ 2 ≤ (a + ell) ^ 2 / f at hh
      dsimp [weightedEnergy]
      linarith [div_nonneg (sq_nonneg z) hg.le]
  have hsel : 0 ≤ if a ≠ 0 ∧ |a| ≥ |z| then |z| else |a + ell| := by split_ifs <;> positivity
  have hb := budget_error_energy (show 0 ≤ db by dsimp [db]; positivity)
    (show 0 ≤ u + 13 * u ^ 2 by positivity) hsel
    (generated_forced_zero_residual ct cb a ell z f g hsmall hz hcap) hcomp
  have hE : 0 ≤ weightedEnergy f g (a + ell) z := by unfold weightedEnergy; positivity
  have hq := mul_le_mul_of_nonneg_right (pivot_charge_quadrature hu0 hcap) hE
  change (1 - u) ^ 4 * weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * (r.pivot.value - gateTopTarget r (a + ell) z))
      ((2 : ℝ) ^ r.bottomShift * (-gateBottomTarget r (a + ell) z)) ≤ _
  dsimp only [dt, db] at ht hb
  simp only [weightedEnergy, mul_pow, neg_sq, div_eq_mul_inv] at ht hb hq ⊢
  nlinarith only [ht, hb, hq]

end
end StableQRReconstruction
