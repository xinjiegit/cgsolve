import NormFacts
import KernelBounds

/-! Euclidean norm estimates for literal componentwise rounding.
The scaling here is an exact observation after stored-coordinate rounding. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators

theorem euclideanNorm_add_le {n : ℕ} (x y : Vec n) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem euclideanNorm_neg {n : ℕ} (x : Vec n) :
    euclideanNorm (-x) = euclideanNorm x := by
  simp only [euclideanNorm, Pi.neg_apply, neg_sq]

theorem euclideanNorm_sub_le {n : ℕ} (x y : Vec n) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  simpa only [sub_eq_add_neg, euclideanNorm_neg] using euclideanNorm_add_le x (-y)

theorem euclideanNorm_smul {n : ℕ} (a : ℝ) (x : Vec n) :
    euclideanNorm (a • x) = |a| * euclideanNorm x := by
  simp only [euclideanNorm_eq_norm]
  exact norm_smul a (WithLp.toLp 2 x)

theorem euclideanNorm_abs {n : ℕ} (x : Vec n) :
    euclideanNorm (fun i => |x i|) = euclideanNorm x := by
  simp only [euclideanNorm, sq_abs]

theorem euclideanNorm_mono_abs {n : ℕ} {x y : Vec n}
    (h : ∀ i, |x i| ≤ |y i|) : euclideanNorm x ≤ euclideanNorm y := by
  have hs : euclideanNorm x ^ 2 ≤ euclideanNorm y ^ 2 := by
    simp only [euclideanNorm_sq]
    exact Finset.sum_le_sum fun i _ => (sq_le_sq).mpr (h i)
  exact (sq_le_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp hs

theorem euclideanNorm_component_bound {n : ℕ} {e x y : Vec n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, |e i| ≤ a * |x i| + b * |y i|) :
    euclideanNorm e ≤ a * euclideanNorm x + b * euclideanNorm y := by
  let X : Vec n := fun i => |x i|
  let Y : Vec n := fun i => |y i|
  have hm : euclideanNorm e ≤ euclideanNorm (a • X + b • Y) := by
    apply euclideanNorm_mono_abs
    intro i
    change |e i| ≤ abs (a * |x i| + b * |y i|)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg ha (abs_nonneg (x i)))
      (mul_nonneg hb (abs_nonneg (y i))))]
    exact h i
  have ht := euclideanNorm_add_le (a • X) (b • Y)
  rw [euclideanNorm_smul, euclideanNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb,
    euclideanNorm_abs, euclideanNorm_abs] at ht
  exact hm.trans ht

def scaleComponents {n : ℕ} (c x : Vec n) : Vec n := fun i => c i * x i

theorem scaled_abs_bound {e x a c : ℝ} (h : |e| ≤ a * |x|) :
    |c * e| ≤ a * |c * x| := by
  simp only [abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg c)]

theorem scaled_abs_bound_two {e x y a b c : ℝ}
    (h : |e| ≤ a * |x| + b * |y|) :
    |c * e| ≤ a * |c * x| + b * |c * y| := by
  simp only [abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg c)]

end
end StableQRReconstruction
