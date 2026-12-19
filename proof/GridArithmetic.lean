import BinaryRounding

/-! Dyadic lattice arguments for the unchanged binary word and rounding model.
The lattice predicates below contain only integer witnesses, never error bounds. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def OnGrid (e : ℤ) (x : ℝ) : Prop := ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ e

theorem onGrid_zero (e : ℤ) : OnGrid e 0 := ⟨0, by simp⟩

theorem onGrid_refine {e f : ℤ} {x : ℝ} (hx : OnGrid e x) (hfe : f ≤ e) :
    OnGrid f x := by
  rcases hx with ⟨m, hm⟩
  refine ⟨m * 2 ^ (e - f).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hfe), mul_assoc,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  exact hm

theorem onGrid_neg {e : ℤ} {x : ℝ} (hx : OnGrid e x) : OnGrid e (-x) := by
  rcases hx with ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  rw [Int.cast_neg, neg_mul, hm]

theorem onGrid_sub {e : ℤ} {x y : ℝ} (hx : OnGrid e x) (hy : OnGrid e y) :
    OnGrid e (x - y) := by
  rcases hx with ⟨m, hm⟩
  rcases hy with ⟨k, hk⟩
  refine ⟨m - k, ?_⟩
  rw [Int.cast_sub, sub_mul, hm, hk]

theorem onGrid_mul {e f : ℤ} {x y : ℝ} (hx : OnGrid e x) (hy : OnGrid f y) :
    OnGrid (e + f) (x * y) := by
  rcases hx with ⟨m, hm⟩
  rcases hy with ⟨k, hk⟩
  refine ⟨m * k, ?_⟩
  rw [Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hm, hk]
  ring

theorem grid_word_of_bound {p : ℕ} {e : ℤ} {x : ℝ} (hx : OnGrid e x)
    (hb : |x| < (2 : ℝ) ^ (e + (p : ℤ))) : BinaryGridWord p x := by
  rcases hx with ⟨m, hm⟩
  have he := zpow_pos (by norm_num : (0 : ℝ) < 2) e
  have hmabs : |(m : ℝ)| < (2 : ℝ) ^ p := by
    rw [hm, abs_mul, abs_of_pos he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast] at hb
    nlinarith
  rw [hm]
  exact binaryGridWord_of_significand p m e hmabs

theorem binaryExponent_le_of_abs_le {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : |x| ≤ |y|) : binaryExponent x ≤ binaryExponent y := by
  have hx' := binaryExponent_spec hx
  have hy' := binaryExponent_spec hy
  have hlt : binaryExponent x < binaryExponent y + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (hx'.1.trans_lt (hxy.trans_lt hy'.2))
  omega

theorem word_on_own_grid {p : ℕ} {x : ℝ} (hx : BinaryGridWord p x) :
    OnGrid (binaryExponent x - (p : ℤ) + 1) x := by
  rcases hx with hz | ⟨e, m, hlo, hhi, hm⟩
  · rw [hz]; exact onGrid_zero _
  · have hnz : x ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hlo
      exact (not_le_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) e)) hlo
    have he := binade_unique (binaryExponent_spec hnz) ⟨hlo, hhi⟩
    rw [he]
    exact ⟨m, hm⟩

theorem word_on_grid_of_magnitude {p : ℕ} {x : ℝ} {e : ℤ}
    (hx : BinaryGridWord p x) (he : (2 : ℝ) ^ e ≤ |x|) :
    OnGrid (e - (p : ℤ) + 1) x := by
  have hnz : x ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at he
    exact (not_le_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) e)) he
  have hb := binaryExponent_spec hnz
  have he' : e < binaryExponent x + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (he.trans_lt hb.2)
  exact onGrid_refine (word_on_own_grid hx) (by omega)

theorem binary_sterbenz {p : ℕ} {x y : ℝ} (hx : BinaryGridWord p x)
    (hy : BinaryGridWord p y) (hxy : |x - y| ≤ min |x| |y|) :
    BinaryGridWord p (x - y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_sub]
    exact binaryGridWord_neg hy
  by_cases hy0 : y = 0
  · simpa only [hy0, sub_zero] using hx
  let e := min (binaryExponent x) (binaryExponent y)
  have gx : OnGrid (e - (p : ℤ) + 1) x :=
    onGrid_refine (word_on_own_grid hx) (by dsimp [e]; omega)
  have gy : OnGrid (e - (p : ℤ) + 1) y :=
    onGrid_refine (word_on_own_grid hy) (by dsimp [e]; omega)
  apply grid_word_of_bound (onGrid_sub gx gy)
  rw [show e - (p : ℤ) + 1 + (p : ℤ) = e + 1 by omega]
  rcases le_total (binaryExponent x) (binaryExponent y) with he | he
  · have heq : e = binaryExponent x := min_eq_left he
    rw [heq]
    exact (hxy.trans (min_le_left _ _)).trans_lt (binaryExponent_spec hx0).2
  · have heq : e = binaryExponent y := min_eq_right he
    rw [heq]
    exact (hxy.trans (min_le_right _ _)).trans_lt (binaryExponent_spec hy0).2

theorem binaryRN_optimal_on_grid (p : ℕ) {x v : ℝ} (hx : x ≠ 0)
    (hv : OnGrid (binaryExponent x - (p : ℤ) + 1) v) :
    |binaryRN p x - x| ≤ |v - x| := by
  rcases hv with ⟨m, hm⟩
  have hs := gridSpacing_pos p x
  have he := mul_le_mul_of_nonneg_right (nearestEvenInt_optimal (x / gridSpacing p x) m) hs.le
  have hmul : ∀ a : ℝ, |a - x / gridSpacing p x| * gridSpacing p x =
      |a * gridSpacing p x - x| := by
    intro a
    conv_lhs => rhs; rw [← abs_of_pos hs]
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hs)]
  rw [hmul, hmul] at he
  simpa only [binaryRN, ite_eq_right hx, hm, gridSpacing] using he

theorem binaryRN_nearest {p : ℕ} (hp : 1 ≤ p) (x v : ℝ)
    (hv : BinaryGridWord p v) : |binaryRN p x - x| ≤ |v - x| := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hvbig : (2 : ℝ) ^ binaryExponent x ≤ |v|
  · exact binaryRN_optimal_on_grid p hx (word_on_grid_of_magnitude hv hvbig)
  have hvsmall : |v| < (2 : ℝ) ^ binaryExponent x := lt_of_not_ge hvbig
  have hxlo := (binaryExponent_spec hx).1
  have hpowgrid : OnGrid (binaryExponent x - (p : ℤ) + 1)
      ((2 : ℝ) ^ binaryExponent x) :=
    onGrid_refine (e := binaryExponent x) ⟨1, by simp⟩ (by omega)
  have hrev : |x| - |v| ≤ |v - x| := by
    have hh := abs_sub_abs_le_abs_sub x v
    simpa only [abs_sub_comm v x] using hh
  rcases le_total 0 x with hxpos | hxneg
  · have he := binaryRN_optimal_on_grid p hx hpowgrid
    have hdiff : |(2 : ℝ) ^ binaryExponent x - x| = |x| - (2 : ℝ) ^ binaryExponent x := by
      rw [abs_of_nonneg hxpos] at hxlo ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hdiff] at he
    linarith

  · have he := binaryRN_optimal_on_grid p hx (onGrid_neg hpowgrid)
    have hdiff : |-(2 : ℝ) ^ binaryExponent x - x| = |x| - (2 : ℝ) ^ binaryExponent x := by
      rw [abs_of_nonpos hxneg] at hxlo ⊢
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hdiff] at he
    linarith

theorem binaryRN_monotone {p : ℕ} (hp : 1 ≤ p) : Monotone (binaryRN p) := by
  intro x y hxy
  rcases lt_or_eq_of_le hxy with hlt | rfl
  · by_contra hn
    have hst : binaryRN p y < binaryRN p x := lt_of_not_ge hn
    have hx := binaryRN_nearest hp x (binaryRN p y) (binaryRN_word hp y)
    have hy := binaryRN_nearest hp y (binaryRN p x) (binaryRN_word hp x)
    have hx2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hx
    have hy2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hy
    simp only [sq_abs] at hx2 hy2
    nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hlt)]
  · exact le_rfl

theorem binaryGridWord_zpow {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    BinaryGridWord p ((2 : ℝ) ^ e) := by
  simpa using binaryGridWord_scale (binaryGridWord_one hp) e

theorem binaryRN_spacing_error (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |binaryRN p x - x| ≤ gridSpacing p x / 2 := by
  have hs := gridSpacing_pos p x
  have he := mul_le_mul_of_nonneg_right (nearestEvenInt_error (x / gridSpacing p x)) hs.le
  conv_lhs at he => rhs; rw [← abs_of_pos hs]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hs)] at he
  simpa [binaryRN, hx, mul_comm, div_eq_mul_inv] using he

theorem binaryRN_binade_lower {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    (2 : ℝ) ^ binaryExponent x ≤ |binaryRN p x| := by
  have hlo := (binaryExponent_spec hx).1
  have hw := binaryGridWord_zpow hp (binaryExponent x)
  rcases le_total 0 x with hpos | hneg
  · rw [abs_of_nonneg hpos] at hlo
    have h := binaryRN_monotone hp hlo
    rw [binaryRN_exact p hw] at h
    exact h.trans (le_abs_self _)
  · rw [abs_of_nonpos hneg] at hlo
    have h := binaryRN_monotone hp (show x ≤ -(2 : ℝ) ^ binaryExponent x by linarith)
    rw [binaryRN_exact p (binaryGridWord_neg hw)] at h
    have ha := neg_le_abs (binaryRN p x)
    linarith

theorem binaryRN_output_spacing_error {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hs : binaryRN p x ≠ 0) :
    |binaryRN p x - x| ≤ gridSpacing p (binaryRN p x) / 2 := by
  have hx : x ≠ 0 := by intro hz; simp [hz] at hs
  have hlow := binaryRN_binade_lower hp hx
  have hhigh := (binaryExponent_spec hs).2
  have hexp : binaryExponent x < binaryExponent (binaryRN p x) + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlow.trans_lt hhigh)
  have hspace : gridSpacing p x ≤ gridSpacing p (binaryRN p x) := by
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  exact (binaryRN_spacing_error p hx).trans (by linarith)

theorem onGrid_abs_lower {e : ℤ} {x : ℝ} (hx : OnGrid e x) (hnz : x ≠ 0) :
    (2 : ℝ) ^ e ≤ |x| := by
  rcases hx with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by intro hz; simp [hz] at hm; exact hnz hm
  have hmi : (1 : ℤ) ≤ |m| := by
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hmr : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmi
  rw [hm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) e]

theorem word_separation {p : ℕ} {s a : ℝ} (hs : BinaryGridWord p s)
    (ha : BinaryGridWord p a) (hs0 : s ≠ 0) (hsa : |s| ≤ 2 * |a|) (hne : s ≠ a) :
    gridSpacing p s / 2 ≤ |s - a| := by
  let e := binaryExponent s
  have hlow := (binaryExponent_spec hs0).1
  have hpow : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hag : OnGrid (e - (p : ℤ)) a := by
    have hbound : (2 : ℝ) ^ (e - 1) ≤ |a| := by
      change (2 : ℝ) ^ e ≤ |s| at hlow
      rw [hpow] at hlow
      linarith
    have hh := word_on_grid_of_magnitude ha hbound
    convert hh using 1
    omega
  have hsg : OnGrid (e - (p : ℤ)) s :=
    onGrid_refine (word_on_own_grid hs) (by dsimp [e]; omega)
  have hdiff := onGrid_abs_lower (onGrid_sub hsg hag) (sub_ne_zero.mpr hne)
  have heq : gridSpacing p s / 2 = (2 : ℝ) ^ (e - (p : ℤ)) := by
    unfold gridSpacing
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
      mul_div_cancel_right₀ _ (by norm_num)]
  rw [heq]
  exact hdiff

end
end StableQRReconstruction
