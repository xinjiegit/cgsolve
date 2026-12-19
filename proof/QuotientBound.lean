import KernelBounds

/-! Residual bound for the actual six-node retained-pair quotient.
The proof uses exact rational envelopes; it executes no numerical experiments. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem rounded_division_residual (p : ℕ) (x y : ℝ) (hy : y ≠ 0) :
    |binaryRN p (x / y) * y - x| ≤ binaryUnitRoundoff p * |x| := by
  have he := mul_le_mul_of_nonneg_right (binaryRN_error p (x / y)) (abs_nonneg y)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hy, abs_div] at he
  have hr : binaryUnitRoundoff p * (|x| / |y|) * |y| = binaryUnitRoundoff p * |x| := by
    field_simp
  rwa [hr] at he

theorem rounded_division_abs (p : ℕ) (x y : ℝ) (hy : y ≠ 0) :
    |binaryRN p (x / y) * y| ≤ (1 + binaryUnitRoundoff p) * |x| := by
  have he := rounded_division_residual p x y hy
  have ht := abs_add_le (binaryRN p (x / y) * y - x) x
  rw [sub_add_cancel] at ht
  nlinarith only [he, ht]

theorem smallLow_value_le_high {u : ℝ} {a : WordPair}
    (hu : u ≤ 1 / 512) (ha : SmallLow u a) : |a.value| ≤ (101 / 100 : ℝ) * |a.high| := by
  have hh := (smallLow_high_bounds ha).1
  have hs := mul_le_mul_of_nonneg_right hu (abs_nonneg a.value)
  have hh0 := abs_nonneg a.high
  nlinarith only [hh, hs, hh0]

theorem correctedQuotient_graph (p : ℕ) (a z : WordPair) :
    correctedQuotient p a z =
      let q := binaryRN p (z.high / a.high)
      let r := binaryRN p (z.high - q * a.high)
      let t := binaryRN p (z.low - q * a.low)
      binaryRN p (q + binaryRN p (binaryRN p (r + t) / a.high)) := by
  simp only [correctedQuotient, wordDiv, wordFMA, wordAdd, neg_mul, sub_eq_add_neg,
    add_comm z.high, add_comm z.low]

theorem correctedQuotient_residual {p : ℕ} {a z : WordPair}
    (ha : SmallLow (binaryUnitRoundoff p) a) (hz : SmallLow (binaryUnitRoundoff p) z)
    (hah : a.high ≠ 0) (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    |correctedQuotient p a z * a.value - z.value| ≤
      (binaryUnitRoundoff p + 13 * binaryUnitRoundoff p ^ 2) * |z.value| := by
  let u := binaryUnitRoundoff p
  let q := binaryRN p (z.high / a.high)
  let r₀ := z.high - q * a.high
  let t₀ := z.low - q * a.low
  let R := z.value - q * a.value
  let r := binaryRN p r₀
  let t := binaryRN p t₀
  let s := binaryRN p (r + t)
  let d := binaryRN p (s / a.high)
  let b₀ := q + d
  let Z := |z.value|
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hZ : 0 ≤ Z := abs_nonneg _
  have hcap' : u ≤ 1 / 512 := hcap
  have hpoly : (1 + u) ^ 2 ≤ (513 / 512 : ℝ) ^ 2 := by nlinarith
  have hpoly101 : (1 + u) ^ 2 ≤ (101 / 100 : ℝ) := by nlinarith
  have h2u : 2 + u ≤ (201 / 100 : ℝ) := by linarith
  have h1u : 1 + u ≤ (101 / 100 : ℝ) := by linarith
  have hzh : |z.high| ≤ (1 + u) * Z := (smallLow_high_bounds hz).2
  have hzh101 : |z.high| ≤ (101 / 100 : ℝ) * Z :=
    hzh.trans (mul_le_mul_of_nonneg_right h1u hZ)
  have hqah : |q * a.high| ≤ (1 + u) ^ 2 * Z := by
    have hh := rounded_division_abs p z.high a.high hah
    have hs := mul_le_mul_of_nonneg_left hzh (show 0 ≤ 1 + u by positivity)
    change |q * a.high| ≤ (1 + u) * |z.high| at hh
    nlinarith only [hh, hs]
  have hqal : |q * a.low| ≤ u * |q * a.value| := by
    have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg q)
    simp only [abs_mul]
    change |q| * |a.low| ≤ |q| * (u * |a.value|) at hh
    nlinarith only [hh]
  have hqa : |q * a.value| ≤ (101 / 100 : ℝ) * Z := by
    have ht : |q * a.value| ≤ |q * a.high| + |q * a.low| := by
      simpa only [WordPair.value, mul_add] using abs_add_le (q * a.high) (q * a.low)
    have hqh := hqah.trans (mul_le_mul_of_nonneg_right hpoly hZ)
    have hql := hqal.trans (mul_le_mul_of_nonneg_right hcap' (abs_nonneg (q * a.value)))
    nlinarith only [ht, hqh, hql, hZ]
  have hr0 : |r₀| ≤ (101 / 100 : ℝ) * u * Z := by
    have he := rounded_division_residual p z.high a.high hah
    rw [abs_sub_comm] at he
    change |r₀| ≤ u * |z.high| at he
    have hs := mul_le_mul_of_nonneg_left hzh101 hu
    nlinarith only [he, hs]
  have ht0 : |t₀| ≤ (201 / 100 : ℝ) * u * Z := by
    have ht := abs_sub z.low (q * a.low)
    have hq := hqal.trans (mul_le_mul_of_nonneg_left hqa hu)
    change |z.low| ≤ u * Z at hz
    change |t₀| ≤ |z.low| + |q * a.low| at ht
    nlinarith only [ht, hq, hz]
  have hrt0 : |r₀| + |t₀| ≤ (151 / 50 : ℝ) * u * Z := by
    linarith only [hr0, ht0]
  have hR : R = r₀ + t₀ := by dsimp [R, r₀, t₀, WordPair.value]; ring
  have heps : |r + t - R| ≤ (151 / 50 : ℝ) * u ^ 2 * Z := by
    have ht : |r + t - R| ≤ |r - r₀| + |t - t₀| := by
      rw [hR, show r + t - (r₀ + t₀) = (r - r₀) + (t - t₀) by ring]
      exact abs_add_le _ _
    have hr := binaryRN_error p r₀
    have htt := binaryRN_error p t₀
    have hs := mul_le_mul_of_nonneg_left hrt0 hu
    change |r - r₀| ≤ u * |r₀| at hr
    change |t - t₀| ≤ u * |t₀| at htt
    nlinarith only [ht, hr, htt, hs]
  have hrt : |r + t| ≤ (101 / 100 : ℝ) * (151 / 50 : ℝ) * u * Z := by
    have hh : |r + t| ≤ (1 + u) * (|r₀| + |t₀|) := by
      have ht := abs_add_le r t
      have hr := binaryRN_abs_le p r₀
      have htt := binaryRN_abs_le p t₀
      change |r| ≤ (1 + u) * |r₀| at hr
      change |t| ≤ (1 + u) * |t₀| at htt
      nlinarith only [ht, hr, htt]
    have hs := mul_le_mul_of_nonneg_left hrt0 (show 0 ≤ 1 + u by positivity)
    have hc := mul_le_mul_of_nonneg_right h1u (show 0 ≤ (151 / 50 : ℝ) * u * Z by positivity)
    nlinarith only [hh, hs, hc]
  have hsabs : |s| ≤ (1 + u) * |r + t| := binaryRN_abs_le p _
  have hdah : |d * a.high| ≤ (101 / 100 : ℝ) * |r + t| := by
    have hh := rounded_division_abs p s a.high hah
    change |d * a.high| ≤ (1 + u) * |s| at hh
    have hs := mul_le_mul_of_nonneg_left hsabs (show 0 ≤ 1 + u by positivity)
    have hc := mul_le_mul_of_nonneg_right hpoly101 (abs_nonneg (r + t))
    nlinarith only [hh, hs, hc]
  have hdres : |d * a.high - (r + t)| ≤ (201 / 100 : ℝ) * u * |r + t| := by
    have ht := abs_sub_le (d * a.high) s (r + t)
    have hd := rounded_division_residual p s a.high hah
    have hs := binaryRN_error p (r + t)
    have hsm := mul_le_mul_of_nonneg_left hsabs hu
    have hc := mul_le_mul_of_nonneg_right h2u (show 0 ≤ u * |r + t| by positivity)
    change |d * a.high - s| ≤ u * |s| at hd
    change |s - (r + t)| ≤ u * |r + t| at hs
    nlinarith only [ht, hd, hs, hsm, hc]
  have hal : |a.low| ≤ (101 / 100 : ℝ) * u * |a.high| := by
    have hav := smallLow_value_le_high hcap ha
    have hs := mul_le_mul_of_nonneg_left hav hu
    change |a.low| ≤ u * |a.value| at ha
    nlinarith only [ha, hs]
  have hdal : |d * a.low| ≤ (101 / 100 : ℝ) ^ 2 * u * |r + t| := by
    have hh := mul_le_mul_of_nonneg_left hal (abs_nonneg d)
    have hs := mul_le_mul_of_nonneg_left hdah (show 0 ≤ (101 / 100 : ℝ) * u by positivity)
    simp only [abs_mul] at hh hs ⊢
    nlinarith only [hh, hs]
  let C : ℝ := (151 / 50) * ((201 / 100) * (101 / 100) + 1 + (101 / 100) ^ 3)
  have hb0 : |b₀ * a.value - z.value| ≤ C * u ^ 2 * Z := by
    have hid : b₀ * a.value - z.value =
        (d * a.high - (r + t)) + (r + t - R) + d * a.low := by
      dsimp [b₀, R, WordPair.value]
      ring
    have ht : |b₀ * a.value - z.value| ≤
        |d * a.high - (r + t)| + |r + t - R| + |d * a.low| := by
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hds := hdres.trans (mul_le_mul_of_nonneg_left hrt (show 0 ≤ (201 / 100 : ℝ) * u by positivity))
    have hls := hdal.trans (mul_le_mul_of_nonneg_left hrt (show 0 ≤ (101 / 100 : ℝ) ^ 2 * u by positivity))
    dsimp [C]
    nlinarith only [ht, hds, heps, hls]
  have hround : |binaryRN p b₀ * a.value - b₀ * a.value| ≤ u * |b₀ * a.value| := by
    rw [← sub_mul, abs_mul, abs_mul]
    have he := mul_le_mul_of_nonneg_right (binaryRN_error p b₀) (abs_nonneg a.value)
    change |binaryRN p b₀ - b₀| * |a.value| ≤ u * |b₀| * |a.value| at he
    nlinarith only [he]
  have hbmag : |b₀ * a.value| ≤ |b₀ * a.value - z.value| + Z := by
    simpa only [sub_add_cancel] using abs_add_le (b₀ * a.value - z.value) z.value
  have hfinal := abs_sub_le (binaryRN p b₀ * a.value) (b₀ * a.value) z.value
  have hmag := mul_le_mul_of_nonneg_left hbmag hu
  have hbs := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 1 + u by positivity)
  have hC : (1 + u) * C ≤ 13 := by
    dsimp [C]
    nlinarith only [hcap']
  have hCs := mul_le_mul_of_nonneg_right hC (show 0 ≤ u ^ 2 * Z by positivity)
  rw [correctedQuotient_graph]
  change |binaryRN p b₀ * a.value - z.value| ≤ (u + 13 * u ^ 2) * Z
  nlinarith only [hfinal, hround, hmag, hb0, hbs, hCs]

theorem smallLow_value_nonzero {u : ℝ} {a : WordPair}
    (ha : SmallLow u a) (hah : a.high ≠ 0) : a.value ≠ 0 := by
  intro hz
  change |a.low| ≤ u * |a.value| at ha
  rw [hz, abs_zero, mul_zero] at ha
  have hl := abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
  exact hah (by simpa only [WordPair.value, hl, add_zero] using hz)

theorem correctedQuotient_relative {p : ℕ} {a z : WordPair}
    (ha : SmallLow (binaryUnitRoundoff p) a) (hz : SmallLow (binaryUnitRoundoff p) z)
    (hah : a.high ≠ 0) (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    |correctedQuotient p a z - z.value / a.value| ≤
      (binaryUnitRoundoff p + 13 * binaryUnitRoundoff p ^ 2) * |z.value / a.value| := by
  have hA := smallLow_value_nonzero ha hah
  have he := correctedQuotient_residual ha hz hah hcap
  have hid : correctedQuotient p a z - z.value / a.value =
      (correctedQuotient p a z * a.value - z.value) / a.value := by field_simp
  rw [hid, abs_div, abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (abs_nonneg _)

theorem correctedQuotient_zero {p : ℕ} {a z : WordPair}
    (ha : SmallLow (binaryUnitRoundoff p) a) (hz : SmallLow (binaryUnitRoundoff p) z)
    (hah : a.high ≠ 0) (hcap : binaryUnitRoundoff p ≤ 1 / 512) (hZ : z.value = 0) :
    correctedQuotient p a z = 0 := by
  have he := correctedQuotient_residual ha hz hah hcap
  rw [hZ, sub_zero, abs_zero, mul_zero] at he
  exact (mul_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))).resolve_right
    (smallLow_value_nonzero ha hah)

theorem correctedQuotient_abs_lt_two {p : ℕ} {a z : WordPair}
    (ha : SmallLow (binaryUnitRoundoff p) a) (hz : SmallLow (binaryUnitRoundoff p) z)
    (hah : a.high ≠ 0) (hcap : binaryUnitRoundoff p ≤ 1 / 512)
    (hsel : |z.high| ≤ |a.high|) : |correctedQuotient p a z| < 2 := by
  let u := binaryUnitRoundoff p
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hc : u ≤ 1 / 512 := hcap
  have herr : u + 13 * u ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
  have hAval := smallLow_value_nonzero ha hah
  have hA : 0 < |a.value| := abs_pos.mpr hAval
  have hzh := smallLow_value_le_high hcap hz
  have hahigh := (smallLow_high_bounds ha).2
  have h1 : 1 + u ≤ (101 / 100 : ℝ) := by linarith
  have hZ : |z.value| ≤ (101 / 100 : ℝ) ^ 2 * |a.value| := by
    have hs := mul_le_mul_of_nonneg_left hsel (by norm_num : (0 : ℝ) ≤ 101 / 100)
    have hh := mul_le_mul_of_nonneg_left hahigh (by norm_num : (0 : ℝ) ≤ 101 / 100)
    have hc1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (101 / 100 : ℝ) * |a.value| by positivity)
    change |a.high| ≤ (1 + u) * |a.value| at hahigh
    nlinarith only [hzh, hs, hh, hc1]
  have he := correctedQuotient_residual ha hz hah hcap
  have hs := mul_le_mul_of_nonneg_right herr (abs_nonneg z.value)
  have ht := abs_add_le (correctedQuotient p a z * a.value - z.value) z.value
  rw [sub_add_cancel, abs_mul] at ht
  change |correctedQuotient p a z * a.value - z.value| ≤ (u + 13 * u ^ 2) * |z.value| at he
  have hβ : |correctedQuotient p a z| * |a.value| ≤ (101 / 100 : ℝ) ^ 3 * |a.value| := by
    nlinarith only [he, hs, ht, hZ]
  have : |correctedQuotient p a z| ≤ (101 / 100 : ℝ) ^ 3 :=
    (mul_le_mul_iff_left₀ hA).mp (by simpa only [mul_comm] using hβ)
  linarith

theorem two_factors_of_residual {u L Z : ℝ} (hu : 0 ≤ u) (hcap : u ≤ 1 / 512)
    (he : |L - Z| ≤ (u + 13 * u ^ 2) * |Z|) :
    ∃ δs δd : ℝ, |δs| ≤ u ∧ |δd| ≤ u ∧ L = Z * (1 + δs) * (1 + δd) := by
  by_cases hz : Z = 0
  · rw [hz, sub_zero, abs_zero, mul_zero] at he
    have hL := abs_eq_zero.mp (le_antisymm he (abs_nonneg L))
    exact ⟨0, 0, by simpa, by simpa, by simp [hz, hL]⟩
  let θ := (L - Z) / Z
  have hcoeff : u + 13 * u ^ 2 ≤ (3 / 2 : ℝ) * u := by nlinarith
  have hθ : |θ| ≤ (3 / 2 : ℝ) * u := by
    dsimp [θ]
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hz)).mpr
    exact he.trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg Z))
  have hθlo := (abs_le.mp hθ).1
  have hden : (3 / 2 : ℝ) ≤ 2 + θ := by linarith
  have hdenpos : 0 < 2 + θ := by linarith
  refine ⟨θ / 2, θ / (2 + θ), ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  · rw [abs_div, abs_of_pos hdenpos]
    apply (div_le_iff₀ hdenpos).mpr
    exact hθ.trans (by nlinarith only [mul_le_mul_of_nonneg_left hden hu])
  · have hfac : (1 + θ / 2) * (1 + θ / (2 + θ)) = 1 + θ := by
      field_simp
      nlinarith [ne_of_gt hdenpos]
    rw [mul_assoc, hfac]
    dsimp [θ]
    field_simp
    ring

theorem correctedQuotient_two_factors {p : ℕ} {a z : WordPair}
    (ha : SmallLow (binaryUnitRoundoff p) a) (hz : SmallLow (binaryUnitRoundoff p) z)
    (hah : a.high ≠ 0) (hcap : binaryUnitRoundoff p ≤ 1 / 512) :
    ∃ δs δd : ℝ, |δs| ≤ binaryUnitRoundoff p ∧ |δd| ≤ binaryUnitRoundoff p ∧
      a.value * correctedQuotient p a z = z.value * (1 + δs) * (1 + δd) := by
  have he := correctedQuotient_residual ha hz hah hcap
  rw [mul_comm (correctedQuotient p a z)] at he
  exact two_factors_of_residual (binaryUnitRoundoff_pos p).le hcap he

end
end StableQRReconstruction
