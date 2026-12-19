import ErrorFreeTransforms

/-! Local error estimates derived from the literal rounded kernel nodes.
No execution-level stability or transport contract is assumed. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem binaryRN_abs_le (p : ℕ) (x : ℝ) :
    |binaryRN p x| ≤ (1 + binaryUnitRoundoff p) * |x| := by
  have ht := abs_add_le (binaryRN p x - x) x
  rw [sub_add_cancel] at ht
  have he := binaryRN_error p x
  nlinarith

theorem rounded_two_level_error (p : ℕ) (x y : ℝ) :
    |binaryRN p (binaryRN p x + binaryRN p y) - (x + y)| ≤
      binaryUnitRoundoff p * (2 + binaryUnitRoundoff p) * (|x| + |y|) := by
  let u := binaryUnitRoundoff p
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have h1 := abs_sub_le (binaryRN p (binaryRN p x + binaryRN p y))
    (binaryRN p x + binaryRN p y) (x + y)
  have h2 : |binaryRN p x + binaryRN p y - (x + y)| ≤
      |binaryRN p x - x| + |binaryRN p y - y| := by
    rw [show binaryRN p x + binaryRN p y - (x + y) =
      (binaryRN p x - x) + (binaryRN p y - y) by ring]
    exact abs_add_le _ _
  have hm : |binaryRN p x + binaryRN p y| ≤ (1 + u) * (|x| + |y|) := by
    have ht := abs_add_le (binaryRN p x) (binaryRN p y)
    have hx := binaryRN_abs_le p x
    have hy := binaryRN_abs_le p y
    dsimp [u]
    nlinarith
  have h3 := (binaryRN_error p (binaryRN p x + binaryRN p y)).trans
    (mul_le_mul_of_nonneg_left hm hu)
  have hx := binaryRN_error p x
  have hy := binaryRN_error p y
  change _ ≤ u * (2 + u) * (|x| + |y|)
  change _ ≤ u * |x| at hx
  change _ ≤ u * |y| at hy
  change _ ≤ u * ((1 + u) * (|x| + |y|)) at h3
  nlinarith only [h1, h2, h3, hx, hy]

theorem correct_defect_identity {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v) :
    let P := product p α w.high
    let S := fastSum p v.high P.high
    let t := α * w.low + v.low
    (correct p α w v).value - (v.value + α * w.value) =
      binaryRN p (binaryRN p (P.low + S.low) + binaryRN p t) - (P.low + S.low + t) := by
  have hp1 : 1 ≤ p := by omega
  have hP := product_exact hp hα hw.1
  have hS := fastSum_exact hp1 hv.1 (product_words hp1 α w.high).1
  rw [correct_value hp1]
  dsimp only
  change (product p α w.high).high + (product p α w.high).low = α * w.high at hP
  change (fastSum p v.high (product p α w.high).high).high +
    (fastSum p v.high (product p α w.high).high).low =
    v.high + (product p α w.high).high at hS
  simp only [deferredCorrect, WordPair.value, wordAdd, wordFMA]
  nlinarith only [hP, hS]

theorem correct_residual_sum_bound {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w)
    (hvlow : SmallLow (binaryUnitRoundoff p) v) :
    let P := product p α w.high
    let S := fastSum p v.high P.high
    |P.low| + |S.low| + |α * w.low + v.low| ≤
      binaryUnitRoundoff p * (3 + 3 * binaryUnitRoundoff p + binaryUnitRoundoff p ^ 2) *
        (|v.value| + |α| * |w.value|) := by
  let u := binaryUnitRoundoff p
  let P := product p α w.high
  let S := fastSum p v.high P.high
  let C := |α| * |w.value|
  have hp1 : 1 ≤ p := by omega
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have h1u : 0 ≤ 1 + u := by positivity
  have hwh := (smallLow_high_bounds hwlow).2
  have hvh := (smallLow_high_bounds hvlow).2
  have hprod : |α * w.high| ≤ (1 + u) * C := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hwh (abs_nonneg α)
    dsimp [u, C]
    nlinarith only [hh]
  have hPval : P.value = α * w.high := product_exact hp hα hw.1
  have hPlow := product_smallLow hp hα hw.1
  change |P.low| ≤ u * |P.value| at hPlow
  rw [hPval] at hPlow
  have hE : |P.low| ≤ u * (1 + u) * C := by
    exact hPlow.trans (by nlinarith only [mul_le_mul_of_nonneg_left hprod hu])
  have hPhi : |P.high| ≤ (1 + u) ^ 2 * C := by
    have hh := binaryRN_abs_le p (α * w.high)
    change |P.high| ≤ (1 + u) * |α * w.high| at hh
    have hscale := mul_le_mul_of_nonneg_left hprod h1u
    nlinarith only [hh, hscale]
  have hSval : S.value = v.high + P.high := fastSum_exact hp1 hv.1 (product_words hp1 _ _).1
  have hSlow := fastSum_smallLow hp1 hv.1 (product_words hp1 α w.high).1
  change |S.low| ≤ u * |S.value| at hSlow
  rw [hSval] at hSlow
  have hsum : |v.high + P.high| ≤ (1 + u) * |v.value| + (1 + u) ^ 2 * C :=
    (abs_add_le _ _).trans (add_le_add hvh hPhi)
  have hR : |S.low| ≤ u * ((1 + u) * |v.value| + (1 + u) ^ 2 * C) :=
    hSlow.trans (mul_le_mul_of_nonneg_left hsum hu)
  have ht : |α * w.low + v.low| ≤ u * (|v.value| + C) := by
    have hh := abs_add_le (α * w.low) v.low
    rw [abs_mul] at hh
    have hs := mul_le_mul_of_nonneg_left hwlow (abs_nonneg α)
    change |α| * |w.low| ≤ |α| * (u * |w.value|) at hs
    change |v.low| ≤ u * |v.value| at hvlow
    dsimp [C]
    nlinarith only [hh, hs, hvlow]
  change |P.low| + |S.low| + |α * w.low + v.low| ≤
    u * (3 + 3 * u + u ^ 2) * (|v.value| + C)
  have hmargin := mul_nonneg (mul_nonneg hu (sq_nonneg (1 + u))) (abs_nonneg v.value)
  nlinarith only [hE, hR, ht, hmargin]

def correctConstant (u : ℝ) : ℝ := (2 + u) * (3 + 3 * u + u ^ 2)

theorem correct_error {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w)
    (hvlow : SmallLow (binaryUnitRoundoff p) v) :
    |(correct p α w v).value - (v.value + α * w.value)| ≤
      correctConstant (binaryUnitRoundoff p) * binaryUnitRoundoff p ^ 2 *
        (|v.value| + |α| * |w.value|) := by
  let u := binaryUnitRoundoff p
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  let P := product p α w.high
  let S := fastSum p v.high P.high
  let t := α * w.low + v.low
  rw [correct_defect_identity hp hα hw hv]
  have he := rounded_two_level_error p (P.low + S.low) t
  have hs := correct_residual_sum_bound hp hα hw hv hwlow hvlow
  have hsum : |P.low + S.low| + |t| ≤
      u * (3 + 3 * u + u ^ 2) * (|v.value| + |α| * |w.value|) :=
    (add_le_add (abs_add_le P.low S.low) (le_refl |t|)).trans hs
  have hfac : 0 ≤ u * (2 + u) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hfac
  change _ ≤ u * (2 + u) * (|P.low + S.low| + |t|) at he
  exact he.trans (by dsimp [correctConstant, u] at hscaled ⊢; nlinarith only [hscaled])

theorem correctConstant_le_seven {u : ℝ} (hu : 0 ≤ u) (hcap : u ≤ 1 / 12) :
    correctConstant u ≤ 7 := by
  have hs : u ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by nlinarith
  have hc : u ^ 3 ≤ (1 / 12 : ℝ) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hs hu]
  dsimp [correctConstant]
  nlinarith

theorem normalized_high_error {p : ℕ} {v : WordPair} (hv : v.high = binaryRN p v.value)
    (X : ℝ) : |v.high - X| ≤ binaryUnitRoundoff p * |X| +
      (1 + binaryUnitRoundoff p) * |v.value - X| := by
  have hu := (binaryUnitRoundoff_pos p).le
  have he := binaryRN_error p v.value
  rw [← hv] at he
  have ht := abs_sub_le v.high v.value X
  have hmag : |v.value| ≤ |v.value - X| + |X| := by
    simpa only [sub_add_cancel] using abs_add_le (v.value - X) X
  have hs := mul_le_mul_of_nonneg_left hmag hu
  nlinarith only [he, ht, hs]

theorem correct_high_error {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w)
    (hvlow : SmallLow (binaryUnitRoundoff p) v) :
    |(correct p α w v).high - (v.value + α * w.value)| ≤
      (binaryUnitRoundoff p + (1 + binaryUnitRoundoff p) *
        correctConstant (binaryUnitRoundoff p) * binaryUnitRoundoff p ^ 2) *
        (|v.value| + |α| * |w.value|) := by
  have hu := (binaryUnitRoundoff_pos p).le
  have he := correct_error hp hα hw hv hwlow hvlow
  have hh := normalized_high_error (correct_normalized (by omega : 1 ≤ p) α w v)
    (v.value + α * w.value)
  have hx : |v.value + α * w.value| ≤ |v.value| + |α| * |w.value| := by
    simpa only [abs_mul] using abs_add_le v.value (α * w.value)
  have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + binaryUnitRoundoff p by positivity)
  have hxs := mul_le_mul_of_nonneg_left hx hu
  nlinarith only [hh, hs, hxs]

theorem deferredCorrect_error {p : ℕ} (hp : 2 ≤ p) {α : ℝ} {w v : WordPair}
    (hα : BinaryGridWord p α) (hw : PairWords p w) (hv : PairWords p v)
    (hwlow : SmallLow (binaryUnitRoundoff p) w)
    (hvlow : SmallLow (binaryUnitRoundoff p) v) :
    |(deferredCorrect p α w v).value - (v.value + α * w.value)| ≤
      correctConstant (binaryUnitRoundoff p) * binaryUnitRoundoff p ^ 2 *
        (|v.value| + |α| * |w.value|) := by
  rw [← correct_value (by omega : 1 ≤ p)]
  exact correct_error hp hα hw hv hwlow hvlow

theorem rounded_sequential_error (p : ℕ) (x y : ℝ) :
    |binaryRN p (binaryRN p x + y) - (x + y)| ≤
      binaryUnitRoundoff p * (2 + binaryUnitRoundoff p) * |x| +
        binaryUnitRoundoff p * |y| := by
  let u := binaryUnitRoundoff p
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have ht := abs_sub_le (binaryRN p (binaryRN p x + y)) (binaryRN p x + y) (x + y)
  rw [show binaryRN p x + y - (x + y) = binaryRN p x - x by ring] at ht
  have hm : |binaryRN p x + y| ≤ (1 + u) * |x| + |y| :=
    (abs_add_le _ _).trans (add_le_add (binaryRN_abs_le p x) (le_refl |y|))
  have h1 := (binaryRN_error p (binaryRN p x + y)).trans (mul_le_mul_of_nonneg_left hm hu)
  have h2 := binaryRN_error p x
  change _ ≤ u * |x| at h2
  change _ ≤ u * ((1 + u) * |x| + |y|) at h1
  change _ ≤ u * (2 + u) * |x| + u * |y|
  nlinarith only [ht, h1, h2]

theorem addProduct_eq_correct {p : ℕ} {α a : ℝ} {v : WordPair} (hv : PairWords p v) :
    addProduct p α a v = correct p α ⟨a, 0⟩ v := by
  simp only [addProduct, correct, deferredCorrect, wordFMA, mul_zero, zero_add,
    binaryRN_exact p hv.2]

theorem addProduct_error {p : ℕ} (hp : 2 ≤ p) {α a : ℝ} {v : WordPair}
    (hα : BinaryGridWord p α) (ha : BinaryGridWord p a) (hv : PairWords p v)
    (hvlow : SmallLow (binaryUnitRoundoff p) v) :
    |(addProduct p α a v).value - (v.value + α * a)| ≤
      (2 + binaryUnitRoundoff p) ^ 2 * binaryUnitRoundoff p ^ 2 *
        (|v.value| + |α * a|) := by
  let u := binaryUnitRoundoff p
  let P := product p α a
  let S := fastSum p v.high P.high
  have hp1 : 1 ≤ p := by omega
  have hu : 0 ≤ u := (binaryUnitRoundoff_pos p).le
  have hPval : P.value = α * a := product_exact hp hα ha
  have hPlow := product_smallLow hp hα ha
  change |P.low| ≤ u * |P.value| at hPlow
  rw [hPval] at hPlow
  have hPhi : |P.high| ≤ (1 + u) * |α * a| := binaryRN_abs_le p _
  have hSlow := fastSum_smallLow hp1 hv.1 (product_words hp1 α a).1
  change |S.low| ≤ u * |S.value| at hSlow
  have hSval : S.value = v.high + P.high := fastSum_exact hp1 hv.1 (product_words hp1 _ _).1
  rw [hSval] at hSlow
  have hsum : |v.high + P.high| ≤ (1 + u) * |v.value| + (1 + u) * |α * a| :=
    (abs_add_le _ _).trans (add_le_add (smallLow_high_bounds hvlow).2 hPhi)
  have hR := hSlow.trans (mul_le_mul_of_nonneg_left hsum hu)
  have hER : |P.low + S.low| ≤ u * ((1 + u) * |v.value| + (2 + u) * |α * a|) := by
    have ht := abs_add_le P.low S.low
    nlinarith only [ht, hPlow, hR]
  rw [addProduct_eq_correct hv]
  have hid := correct_defect_identity hp hα (show PairWords p ⟨a, 0⟩ from
    ⟨ha, binaryGridWord_zero p⟩) hv
  dsimp only at hid
  rw [show (⟨a, 0⟩ : WordPair).value = a by simp [WordPair.value]] at hid
  simp only [mul_zero, zero_add, binaryRN_exact p hv.2] at hid
  rw [hid]
  have herr := rounded_sequential_error p (P.low + S.low) v.low
  have hf : 0 ≤ u * (2 + u) := by positivity
  have hs := mul_le_mul_of_nonneg_left hER hf
  have hvls := mul_le_mul_of_nonneg_left hvlow hu
  have hmargin := mul_nonneg (mul_nonneg (sq_nonneg u) (show 0 ≤ 1 + u by positivity))
    (abs_nonneg v.value)
  change |v.low| ≤ u * |v.value| at hvlow
  change u * |v.low| ≤ u * (u * |v.value|) at hvls
  change _ ≤ u * (2 + u) * |P.low + S.low| + u * |v.low| at herr
  change _ ≤ (2 + u) ^ 2 * u ^ 2 * (|v.value| + |α * a|)
  nlinarith only [herr, hs, hvls, hmargin]

theorem addProductConstant_le_five {u : ℝ} (hu : 0 ≤ u) (hcap : u ≤ 1 / 12) :
    (2 + u) ^ 2 ≤ 5 := by nlinarith

end
end StableQRReconstruction
