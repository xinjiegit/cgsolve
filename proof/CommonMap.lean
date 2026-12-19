import KernelBounds

/-! The energy estimate for the literal ordinary coefficient suffix.
The exchanged suffix is obtained by swapping its old inputs and weights and
negating its second exact target, never by commuting negation with rounding. -/
namespace StableQRReconstruction
noncomputable section

theorem exists_rounding_factor (p : ℕ) (x : ℝ) :
    ∃ δ : ℝ, |δ| ≤ binaryUnitRoundoff p ∧ binaryRN p x = x * (1 + δ) := by
  by_cases hx : x = 0
  · exact ⟨0, by simpa using (binaryUnitRoundoff_pos p).le, by simp [hx]⟩
  refine ⟨(binaryRN p x - x) / x, ?_, ?_⟩
  · rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (binaryRN_error p x)
  · field_simp
    ring

theorem two_rounding_factors_bounds {u d e : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (hd : |d| ≤ u) (he : |e| ≤ u) :
    (1 - u) ^ 2 ≤ (1 + d) * (1 + e) ∧
      (1 - u) ^ 2 * ((1 + d) * (1 + e)) ≤ 1 := by
  have hd' := abs_le.mp hd
  have he' := abs_le.mp he
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 1 + d := by linarith
  have hlo := mul_le_mul (show 1 - u ≤ 1 + d by linarith)
    (show 1 - u ≤ 1 + e by linarith) h1 h2
  have hhi := mul_le_mul (show 1 + d ≤ 1 + u by linarith)
    (show 1 + e ≤ 1 + u by linarith) (by linarith : 0 ≤ 1 + e) (by positivity : 0 ≤ 1 + u)
  constructor
  · nlinarith only [hlo]
  · have hscaled := mul_le_mul_of_nonneg_left hhi (sq_nonneg (1 - u))
    have hsq : u ^ 2 ≤ 1 := by nlinarith
    have hfour := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hsq)
    nlinarith only [hscaled, hfour, sq_nonneg u]

theorem weighted_energy_comparison {X Y Q₁ Q₂ s t b : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbt : b ≤ t) (hbt1 : b * t ≤ 1)
    (hid : Q₁ + t * Q₂ = s * (X + t * Y)) :
    b * s * (X + Y) ≤ Q₁ + Q₂ ∧ b * (Q₁ + Q₂) ≤ s * (X + Y) := by
  rcases le_total t 1 with ht | ht
  · have hq := mul_le_mul_of_nonneg_right ht hQ₂
    have hx := mul_le_mul_of_nonneg_right hb1 hX
    have hy := mul_le_mul_of_nonneg_right hbt hY
    have hlow := mul_le_mul_of_nonneg_left (add_le_add hx hy) hs
    have hbq := mul_le_mul_of_nonneg_right hbt (add_nonneg hQ₁ hQ₂)
    have htq := mul_le_mul_of_nonneg_right ht hQ₁
    have hty := mul_le_mul_of_nonneg_right ht hY
    have hupp := mul_le_mul_of_nonneg_left hty hs
    constructor <;> nlinarith only [hid, hq, hlow, hbq, htq, hupp]
  · have hq := mul_le_mul_of_nonneg_right ht hQ₂
    have hx := mul_le_mul_of_nonneg_right hb1 hX
    have hy := mul_le_mul_of_nonneg_right hbt1 hY
    have hupp := mul_le_mul_of_nonneg_left (add_le_add hx hy) hs
    have hbq := mul_le_mul_of_nonneg_left hq hb
    have hq1 := mul_le_mul_of_nonneg_right hb1 hQ₁
    have hq2 := mul_le_mul_of_nonneg_right hbt1 hQ₂
    have hty := mul_le_mul_of_nonneg_right ht hY
    have hlow := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hty hs) hb
    constructor <;> nlinarith only [hid, hupp, hbq, hq1, hq2, hlow]

theorem energy_denominator_comparison {E Q₁ Q₂ s b d₁ d₂ : ℝ}
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hs : 0 < s) (hb : 0 < b)
    (hd₁ : b ≤ d₁) (hd₂ : b ≤ d₂) (hbd₁ : b * d₁ ≤ 1) (hbd₂ : b * d₂ ≤ 1)
    (hlo : b * s * E ≤ Q₁ + Q₂) (hhi : b * (Q₁ + Q₂) ≤ s * E) :
    b ^ 2 * E ≤ Q₁ / (s * d₁) + Q₂ / (s * d₂) ∧
      b ^ 2 * (Q₁ / (s * d₁) + Q₂ / (s * d₂)) ≤ E := by
  have hd₁p : 0 < d₁ := hb.trans_le hd₁
  have hd₂p : 0 < d₂ := hb.trans_le hd₂
  have hlow₁ : b * Q₁ ≤ Q₁ / d₁ := by
    apply (le_div_iff₀ hd₁p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hbd₁ hQ₁]
  have hlow₂ : b * Q₂ ≤ Q₂ / d₂ := by
    apply (le_div_iff₀ hd₂p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hbd₂ hQ₂]
  have hupp₁ : b * (Q₁ / d₁) ≤ Q₁ := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd₁p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd₁ hQ₁]
  have hupp₂ : b * (Q₂ / d₂) ≤ Q₂ := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd₂p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd₂ hQ₂]
  have heq : Q₁ / (s * d₁) + Q₂ / (s * d₂) = (Q₁ / d₁ + Q₂ / d₂) / s := by
    field_simp
  rw [heq]
  constructor
  · apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hlo hb.le
    nlinarith only [hh, hlow₁, hlow₂]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left (add_le_add hupp₁ hupp₂) hb.le
    nlinarith only [hh, hhi]

def weightedEnergy (f g v w : ℝ) : ℝ := v ^ 2 / f + w ^ 2 / g

theorem suffix_energy_bounds (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (f g β v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let α := wordMul p (wordDiv p f g) β
    let h := wordFMA p α β 1
    let fnew := wordMul p f h
    let gnew := wordMul p g h
    (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy f g v w ≤
        weightedEnergy fnew gnew (v + α * w) (w - β * v) ∧
      (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy fnew gnew (v + α * w) (w - β * v) ≤
        weightedEnergy f g v w := by
  let u := binaryUnitRoundoff p
  let ρ := wordDiv p f g
  let α := wordMul p ρ β
  let h := wordFMA p α β 1
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  obtain ⟨δρ, hδρ, eρ⟩ := exists_rounding_factor p (f / g)
  obtain ⟨δα, hδα, eα⟩ := exists_rounding_factor p (ρ * β)
  obtain ⟨δh, hδh, eh⟩ := exists_rounding_factor p (α * β + 1)
  obtain ⟨δf, hδf, ef⟩ := exists_rounding_factor p (f * h)
  obtain ⟨δg, hδg, eg⟩ := exists_rounding_factor p (g * h)
  let t := (1 + δρ) * (1 + δα)
  let d₁ := (1 + δh) * (1 + δf)
  let d₂ := (1 + δh) * (1 + δg)
  let b := (1 - u) ^ 2
  let s := 1 + t * (f / g) * β ^ 2
  have hb : 0 < b := sq_pos_of_pos (by dsimp [u]; linarith)
  have hb1 : b ≤ 1 := by dsimp [b]; nlinarith
  have ht := two_rounding_factors_bounds hu hu1 hδρ hδα
  have hd₁ := two_rounding_factors_bounds hu hu1 hδh hδf
  have hd₂ := two_rounding_factors_bounds hu hu1 hδh hδg
  change b ≤ t ∧ b * t ≤ 1 at ht
  change b ≤ d₁ ∧ b * d₁ ≤ 1 at hd₁
  change b ≤ d₂ ∧ b * d₂ ≤ 1 at hd₂
  have htpos : 0 < t := hb.trans_le ht.1
  have hs : 0 < s := by dsimp [s]; positivity
  have hα : α = t * (f / g) * β := by
    change ρ = (f / g) * (1 + δρ) at eρ
    change α = ρ * β * (1 + δα) at eα
    rw [eα, eρ]
    dsimp [t]
    ring
  have hsource : α * β + 1 = s := by rw [hα]; dsimp [s]; ring
  have hfnew : wordMul p f h = f * s * d₁ := by
    change h = (α * β + 1) * (1 + δh) at eh
    change wordMul p f h = f * h * (1 + δf) at ef
    rw [ef, eh, hsource]
    dsimp [d₁]
    ring
  have hgnew : wordMul p g h = g * s * d₂ := by
    change h = (α * β + 1) * (1 + δh) at eh
    change wordMul p g h = g * h * (1 + δg) at eg
    rw [eg, eh, hsource]
    dsimp [d₂]
    ring
  let X := v ^ 2 / f
  let Y := w ^ 2 / g
  let Q₁ := (v + α * w) ^ 2 / f
  let Q₂ := (w - β * v) ^ 2 / g
  have hX : 0 ≤ X := div_nonneg (sq_nonneg _) hf.le
  have hY : 0 ≤ Y := div_nonneg (sq_nonneg _) hg.le
  have hQ₁ : 0 ≤ Q₁ := div_nonneg (sq_nonneg _) hf.le
  have hQ₂ : 0 ≤ Q₂ := div_nonneg (sq_nonneg _) hg.le
  have hid : Q₁ + t * Q₂ = s * (X + t * Y) := by
    dsimp [Q₁, Q₂, X, Y, s]
    rw [hα]
    field_simp
    ring
  have hcompare := weighted_energy_comparison hX hY hQ₁ hQ₂ hs.le hb.le hb1 ht.1 ht.2 hid
  have hfinal := energy_denominator_comparison hQ₁ hQ₂ hs hb hd₁.1 hd₂.1 hd₁.2 hd₂.2
    hcompare.1 hcompare.2
  have hout : weightedEnergy (wordMul p f h) (wordMul p g h) (v + α * w) (w - β * v) =
      Q₁ / (s * d₁) + Q₂ / (s * d₂) := by
    rw [hfnew, hgnew]
    dsimp [weightedEnergy, Q₁, Q₂]
    field_simp
  change (1 - u) ^ 4 * weightedEnergy f g v w ≤
      weightedEnergy (wordMul p f h) (wordMul p g h) (v + α * w) (w - β * v) ∧
    (1 - u) ^ 4 * weightedEnergy (wordMul p f h) (wordMul p g h) (v + α * w) (w - β * v) ≤ _
  rw [hout]
  have hbpow : (1 - u) ^ 4 = b ^ 2 := by dsimp [b]; ring
  rw [hbpow]
  exact hfinal

theorem weightedEnergy_dyadic (k l : ℤ) (f g v w : ℝ) :
    weightedEnergy ((2 : ℝ) ^ (2 * k) * f) ((2 : ℝ) ^ (2 * l) * g)
      ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ l * w) = weightedEnergy f g v w := by
  have hpow : ∀ e : ℤ, (2 : ℝ) ^ (2 * e) = ((2 : ℝ) ^ e) ^ 2 := by
    intro e
    rw [mul_comm, zpow_mul, zpow_ofNat]
  unfold weightedEnergy
  rw [hpow, hpow, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))),
    mul_div_mul_left _ _ (pow_ne_zero 2 (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)))]

def gateTopTarget (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => v
  | .ordinary => v + r.alpha * w
  | .exchanged => w + r.alpha * v

def gateBottomTarget (r : GateRecord) (v w : ℝ) : ℝ :=
  match r.form with
  | .identity => w
  | .ordinary => w - r.beta * v
  | .exchanged => r.beta * w - v

theorem generated_energy_bounds (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g v w : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    let Eout := weightedEnergy r.topWeight r.bottomWeight
      ((2 : ℝ) ^ r.topShift * gateTopTarget r v w)
      ((2 : ℝ) ^ r.bottomShift * gateBottomTarget r v w)
    (1 - binaryUnitRoundoff p) ^ 4 * weightedEnergy f g v w ≤ Eout ∧
      (1 - binaryUnitRoundoff p) ^ 4 * Eout ≤ weightedEnergy f g v w := by
  by_cases hz : z = 0
  · simp only [generate, hz, ↓reduceIte, gateTopTarget, gateBottomTarget, zpow_zero, one_mul]
    have hu := (binaryUnitRoundoff_pos p).le
    have hs : (1 - binaryUnitRoundoff p) ^ 2 ≤ 1 := by nlinarith
    have hfour : (1 - binaryUnitRoundoff p) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (1 - binaryUnitRoundoff p)]
    have hE : 0 ≤ weightedEnergy f g v w := add_nonneg (div_nonneg (sq_nonneg _) hf.le)
      (div_nonneg (sq_nonneg _) hg.le)
    have hh := mul_le_mul_of_nonneg_right hfour hE
    simpa only [one_mul] using And.intro hh hh
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simpa only [generate, hz, hd, ↓reduceIte, gateTopTarget, gateBottomTarget, maintainWeight,
      weightedEnergy_dyadic] using
      suffix_energy_bounds p hu1 f g (correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩) v w hf hg
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    have he := suffix_energy_bounds p hu1 g f (correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩) w v hg hf
    have hneg : ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 := by intros; ring
    simp only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte, gateTopTarget,
      gateBottomTarget, maintainWeight, weightedEnergy_dyadic]
    simpa only [weightedEnergy, hneg v, add_comm (w ^ 2 / g)] using he

theorem suffix_determinant_positive (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (f g β : ℝ) (hf : 0 < f) (hg : 0 < g) :
    0 < 1 + wordMul p (wordDiv p f g) β * β := by
  have hr : 0 < wordDiv p f g := binaryRN_pos p hu1 (div_pos hf hg)
  have hs := binaryRN_mul_self_nonneg p hu1.le (wordDiv p f g * β)
  have hα : 0 ≤ wordMul p (wordDiv p f g) β * β := by
    apply nonneg_of_mul_nonneg_left (b := wordDiv p f g) _ hr
    dsimp only [wordMul]
    nlinarith only [hs]
  linarith

theorem suffix_weights_nondecreasing {p : ℕ} (hp : 1 ≤ p) (hu1 : binaryUnitRoundoff p < 1)
    (f g β : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hfw : BinaryGridWord p f) (hgw : BinaryGridWord p g) :
    let α := wordMul p (wordDiv p f g) β
    let h := wordFMA p α β 1
    1 ≤ h ∧ f ≤ wordMul p f h ∧ g ≤ wordMul p g h := by
  let α := wordMul p (wordDiv p f g) β
  have hr : 0 < wordDiv p f g := binaryRN_pos p hu1 (div_pos hf hg)
  have hs := binaryRN_mul_self_nonneg p hu1.le (wordDiv p f g * β)
  have hab : 0 ≤ α * β := by
    apply nonneg_of_mul_nonneg_left (b := wordDiv p f g) _ hr
    dsimp only [α, wordMul]
    nlinarith only [hs]
  have hh : 1 ≤ wordFMA p α β 1 := by
    have hm := binaryRN_monotone hp (show (1 : ℝ) ≤ α * β + 1 by linarith)
    rwa [binaryRN_exact p (binaryGridWord_one hp)] at hm
  have hfm := binaryRN_monotone hp (show f ≤ f * wordFMA p α β 1 by nlinarith)
  have hgm := binaryRN_monotone hp (show g ≤ g * wordFMA p α β 1 by nlinarith)
  rw [binaryRN_exact p hfw] at hfm
  rw [binaryRN_exact p hgw] at hgm
  exact ⟨hh, hfm, hgm⟩

theorem generated_determinant_positive (p : ℕ) (hu1 : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (a ell z f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    let r := generate p ct cb a ell z f g
    0 < 1 + r.alpha * r.beta := by
  by_cases hz : z = 0
  · simp only [generate, hz, ↓reduceIte, mul_zero, add_zero, zero_lt_one]
  by_cases ho : a ≠ 0 ∧ |a| ≥ |z|
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = true := by simp only [decide_eq_true_eq]; exact ho
    simpa only [generate, hz, hd, ↓reduceIte] using suffix_determinant_positive p hu1 f g
      (correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩) hf hg
  · have hd : decide (a ≠ 0 ∧ |a| ≥ |z|) = false := by simp only [decide_eq_false_iff_not]; exact ho
    simpa only [generate, hz, hd, Bool.false_eq_true, ↓reduceIte] using
      suffix_determinant_positive p hu1 g f (correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩) hg hf

def gateInverseTop (r : GateRecord) (x y : ℝ) : ℝ :=
  match r.form with
  | .identity => x
  | .ordinary => (x - r.alpha * y) / (1 + r.alpha * r.beta)
  | .exchanged => (r.beta * x - y) / (1 + r.alpha * r.beta)

def gateInverseBottom (r : GateRecord) (x y : ℝ) : ℝ :=
  match r.form with
  | .identity => y
  | .ordinary => (r.beta * x + y) / (1 + r.alpha * r.beta)
  | .exchanged => (x + r.alpha * y) / (1 + r.alpha * r.beta)

theorem gate_targets_left_inverse (r : GateRecord) (hdet : 1 + r.alpha * r.beta ≠ 0)
    (v w : ℝ) :
    gateInverseTop r (gateTopTarget r v w) (gateBottomTarget r v w) = v ∧
      gateInverseBottom r (gateTopTarget r v w) (gateBottomTarget r v w) = w := by
  have hdet' : 1 + r.beta * r.alpha ≠ 0 := by simpa only [mul_comm] using hdet
  cases h : r.form <;> simp only [gateTopTarget, gateBottomTarget, gateInverseTop,
    gateInverseBottom, h]
  · exact ⟨True.intro, True.intro⟩
  · constructor <;> field_simp [hdet, hdet'] <;> ring
  · constructor <;> field_simp [hdet, hdet'] <;> ring

theorem gate_targets_right_inverse (r : GateRecord) (hdet : 1 + r.alpha * r.beta ≠ 0)
    (v w : ℝ) :
    gateTopTarget r (gateInverseTop r v w) (gateInverseBottom r v w) = v ∧
      gateBottomTarget r (gateInverseTop r v w) (gateInverseBottom r v w) = w := by
  have hdet' : 1 + r.beta * r.alpha ≠ 0 := by simpa only [mul_comm] using hdet
  cases h : r.form <;> simp only [gateTopTarget, gateBottomTarget, gateInverseTop,
    gateInverseBottom, h]
  · exact ⟨True.intro, True.intro⟩
  · constructor <;> field_simp [hdet, hdet'] <;> ring
  · constructor <;> field_simp [hdet, hdet'] <;> ring

end
end StableQRReconstruction
