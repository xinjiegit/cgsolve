import ExecutionFacts
import GridArithmetic

/-! Exactness of the executed rounded EFT graphs (manuscript Lemmas 3.2–3.3). -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem product_residual_word {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    BinaryGridWord p (a * b - binaryRN p (a * b)) := by
  by_cases ha0 : a = 0
  · simp [ha0, binaryGridWord_zero]
  by_cases hb0 : b = 0
  · simp [hb0, binaryGridWord_zero]
  have hp1 : 1 ≤ p := by omega
  let k := binaryExponent a
  let m := binaryExponent b
  let d := k + m - 2 * (p : ℤ) + 2
  have ha' := binaryExponent_spec ha0
  have hb' := binaryExponent_spec hb0
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hg : OnGrid d (a * b) := by
    convert onGrid_mul (word_on_own_grid ha) (word_on_own_grid hb) using 1
    dsimp [d, k, m]
    omega
  have hlo : (2 : ℝ) ^ (k + m) ≤ |a * b| := by
    rw [abs_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul ha'.1 hb'.1 (by positivity) (abs_nonneg _)
  have he : k + m ≤ binaryExponent (a * b) := by
    have hh := hlo.trans_lt (binaryExponent_spec hab0).2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hh
    omega
  have hP : (2 : ℝ) ^ (k + m) ≤ |binaryRN p (a * b)| :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he).trans
      (binaryRN_binade_lower hp1 hab0)
  have hPg : OnGrid d (binaryRN p (a * b)) :=
    onGrid_refine (word_on_grid_of_magnitude (binaryRN_word hp1 _) hP)
      (by dsimp [d]; omega)
  apply grid_word_of_bound (onGrid_sub hg hPg)
  have hhi : |a * b| < (2 : ℝ) ^ (k + m + 2) := by
    have hh := mul_lt_mul ha'.2 hb'.2.le (abs_pos.mpr hb0)
      (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (binaryExponent a + 1)))
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    have hex : binaryExponent a + 1 + (binaryExponent b + 1) = k + m + 2 := by
      dsimp [k, m]
      omega
    rw [hex] at hh
    simpa only [abs_mul] using hh
  have herr := binaryRN_error p (a * b)
  rw [abs_sub_comm] at herr
  have hu := mul_lt_mul_of_pos_left hhi (binaryUnitRoundoff_pos p)
  have hexp : binaryUnitRoundoff p * (2 : ℝ) ^ (k + m + 2) =
      (2 : ℝ) ^ (d + (p : ℤ)) := by
    unfold binaryUnitRoundoff
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    dsimp [d]
    omega
  rw [hexp] at hu
  exact herr.trans_lt hu

theorem product_exact {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    (product p a b).value = a * b := by
  have he := binaryRN_exact p (product_residual_word hp ha hb)
  simpa [product, wordMul, wordFMA, WordPair.value, sub_eq_add_neg] using
    (show binaryRN p (a * b) + binaryRN p (a * b - binaryRN p (a * b)) = a * b by
      rw [he]; ring)

theorem word_half {p : ℕ} {a : ℝ} (ha : BinaryGridWord p a) :
    BinaryGridWord p (a / 2) := by
  simpa [div_eq_mul_inv, mul_comm] using binaryGridWord_scale ha (-1)

theorem word_twice {p : ℕ} {a : ℝ} (ha : BinaryGridWord p a) :
    BinaryGridWord p (2 * a) := by
  simpa using binaryGridWord_scale ha 1

theorem fastSum_ordered_exact {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) (hab : |b| ≤ |a|) :
    let s := binaryRN p (a + b)
    s + binaryRN p (b - binaryRN p (s - a)) = a + b := by
  dsimp only
  by_cases hsmall : |a + b| ≤ |a| / 2
  · have htri : |a| ≤ |a + b| + |b| := by
      simpa only [add_sub_cancel_right] using abs_sub (a + b) b
    have hw : BinaryGridWord p (a + b) := by
      have hh := binary_sterbenz ha (binaryGridWord_neg hb)
        (show |a - -b| ≤ min |a| |-b| by
          rw [sub_neg_eq_add, abs_neg, le_min_iff]
          constructor <;> nlinarith [abs_nonneg a])
      simpa only [sub_neg_eq_add] using hh
    rw [binaryRN_exact p hw, show a + b - a = b by ring, binaryRN_exact p hb]
    simp
  have hlarge : |a| / 2 < |a + b| := lt_of_not_ge hsmall
  have ha0 : a ≠ 0 := by
    intro hz
    have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hz] using hab) (abs_nonneg b))
    simp [hz, hb0] at hlarge
  let s := binaryRN p (a + b)
  have hbounds : |s - a| ≤ min |s| |a| ∧ |s| ≤ 2 * |a| ∧ s ≠ 0 := by
    have hbabs := abs_le.mp hab
    rcases lt_or_gt_of_ne ha0 with han | hap
    · rw [abs_of_neg han] at hab hlarge hbabs
      have hsum : a + b ≤ 0 := by linarith
      rw [abs_of_nonpos hsum] at hlarge
      have hl := binaryRN_monotone hp (show 2 * a ≤ a + b by linarith)
      have hu := binaryRN_monotone hp (show a + b ≤ a / 2 by linarith)
      rw [binaryRN_exact p (word_twice ha)] at hl
      rw [binaryRN_exact p (word_half ha)] at hu
      change 2 * a ≤ s at hl
      change s ≤ a / 2 at hu
      have hsneg : s < 0 := by linarith
      rw [abs_of_neg hsneg, abs_of_neg han, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ne_of_lt hsneg⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · linarith
    · rw [abs_of_pos hap] at hab hlarge hbabs
      have hsum : 0 ≤ a + b := by linarith
      rw [abs_of_nonneg hsum] at hlarge
      have hl := binaryRN_monotone hp (show a / 2 ≤ a + b by linarith)
      have hu := binaryRN_monotone hp (show a + b ≤ 2 * a by linarith)
      rw [binaryRN_exact p (word_half ha)] at hl
      rw [binaryRN_exact p (word_twice ha)] at hu
      change a / 2 ≤ s at hl
      change s ≤ 2 * a at hu
      have hspos : 0 < s := by linarith
      rw [abs_of_pos hspos, abs_of_pos hap, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ne_of_gt hspos⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · linarith
  have hzword := binary_sterbenz (binaryRN_word hp (a + b)) ha hbounds.1
  have hres : |b - (s - a)| ≤ |b| := by
    have he := binaryRN_nearest hp (a + b) a ha
    have hleft : b - (s - a) = -(s - (a + b)) := by ring
    have hright : a - (a + b) = -b := by ring
    rw [hright, abs_neg] at he
    rw [hleft, abs_neg]
    exact he
  have hrword : BinaryGridWord p (b - (s - a)) := by
    by_cases hz : s - a = 0
    · simpa only [hz, sub_zero] using hb
    have hspace := word_separation (binaryRN_word hp (a + b)) ha hbounds.2.2
      hbounds.2.1 (sub_ne_zero.mp hz)
    have he := binaryRN_output_spacing_error hp hbounds.2.2
    have hleft : b - (s - a) = -(s - (a + b)) := by ring
    have herr : |b - (s - a)| ≤ gridSpacing p s / 2 := by
      rw [hleft, abs_neg]
      exact he
    exact binary_sterbenz hb hzword (le_min hres (herr.trans hspace))
  change s + binaryRN p (b - binaryRN p (s - a)) = a + b
  rw [binaryRN_exact p hzword, binaryRN_exact p hrword]
  ring

theorem fastSum_exact {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    (fastSum p a b).value = a + b := by
  by_cases hab : |b| ≤ |a|
  · simpa [fastSum, WordPair.value, wordAdd, wordSub, hab] using
      fastSum_ordered_exact hp ha hb hab
  · have hba : |a| ≤ |b| := le_of_lt (lt_of_not_ge hab)
    simpa [fastSum, WordPair.value, wordAdd, wordSub, hab, add_comm] using
      fastSum_ordered_exact hp hb ha hba

theorem fastSum_normalized {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    (fastSum p a b).high = binaryRN p (fastSum p a b).value := by
  rw [fastSum_exact hp ha hb]
  rfl

theorem normalized_smallLow {p : ℕ} {v : WordPair}
    (hv : v.high = binaryRN p v.value) : SmallLow (binaryUnitRoundoff p) v := by
  have hl : v.low = -(binaryRN p v.value - v.value) := by
    rw [← hv, WordPair.value]
    ring
  change |v.low| ≤ binaryUnitRoundoff p * |v.value|
  rw [hl, abs_neg]
  exact binaryRN_error p v.value

theorem fastSum_smallLow {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    SmallLow (binaryUnitRoundoff p) (fastSum p a b) :=
  normalized_smallLow (fastSum_normalized hp ha hb)

theorem product_normalized {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    (product p a b).high = binaryRN p (product p a b).value := by
  rw [product_exact hp ha hb]
  rfl

theorem product_smallLow {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : BinaryGridWord p a) (hb : BinaryGridWord p b) :
    SmallLow (binaryUnitRoundoff p) (product p a b) :=
  normalized_smallLow (product_normalized hp ha hb)

theorem correct_value {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (w v : WordPair) :
    (correct p α w v).value = (deferredCorrect p α w v).value :=
  fastSum_exact hp (deferredCorrect_words hp α w v).1 (deferredCorrect_words hp α w v).2

theorem correct_normalized {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (w v : WordPair) :
    (correct p α w v).high = binaryRN p (correct p α w v).value :=
  fastSum_normalized hp (deferredCorrect_words hp α w v).1 (deferredCorrect_words hp α w v).2

theorem correct_smallLow {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (w v : WordPair) :
    SmallLow (binaryUnitRoundoff p) (correct p α w v) :=
  normalized_smallLow (correct_normalized hp α w v)

theorem addProduct_smallLow {p : ℕ} (hp : 1 ≤ p) (α a : ℝ) (v : WordPair) :
    SmallLow (binaryUnitRoundoff p) (addProduct p α a v) :=
  fastSum_smallLow hp (binaryRN_word hp _) (binaryRN_word hp _)

theorem smallLow_high_bounds {u : ℝ} {v : WordPair} (hv : SmallLow u v) :
    (1 - u) * |v.value| ≤ |v.high| ∧ |v.high| ≤ (1 + u) * |v.value| := by
  have he : v.high = v.value - v.low := by simp [WordPair.value]
  have hlo := abs_sub_abs_le_abs_sub v.value v.low
  have hhi := abs_sub v.value v.low
  change |v.low| ≤ u * |v.value| at hv
  rw [← he] at hlo hhi
  constructor <;> nlinarith

end
end StableQRReconstruction
