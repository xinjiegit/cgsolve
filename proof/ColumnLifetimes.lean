import LayerColumns

/-! The manuscript's index-based column lifetimes and charge budget (37)-(41).
The majorant is connected below to the actual layer-column transition. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def columnLifetime (n k : ℕ) : ℕ := if k + 1 < n then n + k - 1 else 2 * n - 3

def matrixCharge (n : ℕ) (u : ℝ) (t k : ℕ) : ℝ :=
  (if t < columnLifetime n k then 1 else 0) +
  (if 2 * k ≤ t ∧ t < n + k - 1 then 14 * u else 0) +
  (if k - 1 ≤ t ∧ t < 2 * k - 1 then 8 * u else 0)

theorem columnLifetime_le {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n) : columnLifetime n k ≤ 2 * n - 3 := by
  unfold columnLifetime
  split_ifs <;> omega

theorem matrixCharge_nonneg {n t k : ℕ} {u : ℝ} (hu : 0 ≤ u) : 0 ≤ matrixCharge n u t k := by
  unfold matrixCharge
  split_ifs <;> positivity

theorem matrixCharge_le {n t k : ℕ} {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ 1 / 512) :
    matrixCharge n u t k ≤ 10 / 7 := by
  have hdis : ¬(2 * k ≤ t ∧ t < n + k - 1) ∨ ¬(k - 1 ≤ t ∧ t < 2 * k - 1) := by omega
  unfold matrixCharge
  split_ifs <;> first | omega | linarith

theorem gateColumnCharge_le_matrixCharge {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (ij : Fin n × Fin n) (hij : ij.1 < ij.2) (col : Fin n) :
    gateColumnCharge u ij col ≤ matrixCharge n u (eliminationRank ij) col.val := by
  have hjn := ij.1.isLt
  have hin := ij.2.isLt
  have hkn := col.isLt
  have hji : ij.1.val < ij.2.val := hij
  by_cases hc : col < ij.1
  · simp only [gateColumnCharge, hc, ↓reduceIte]
    exact matrixCharge_nonneg hu
  have hkc : ij.1.val ≤ col.val := le_of_not_gt hc
  have hactive : eliminationRank ij < columnLifetime n col.val := by
    dsimp [eliminationRank, columnLifetime]
    split_ifs <;> omega
  by_cases hj : col = ij.1
  · have he : col.val = ij.1.val := congrArg Fin.val hj
    have hp : 2 * col.val ≤ eliminationRank ij ∧ eliminationRank ij < n + col.val - 1 := by
      dsimp [eliminationRank]
      omega
    simp only [gateColumnCharge, ite_eq_right hc, ite_eq_left hj, matrixCharge, ite_eq_left hactive, ite_eq_left hp]
    split_ifs <;> linarith
  by_cases hi : col = ij.2
  · have he : col.val = ij.2.val := congrArg Fin.val hi
    have hv : col.val - 1 ≤ eliminationRank ij ∧ eliminationRank ij < 2 * col.val - 1 := by
      dsimp [eliminationRank]
      omega
    simp only [gateColumnCharge, ite_eq_right hc, ite_eq_right hj, ite_eq_left hi, matrixCharge, ite_eq_left hactive, ite_eq_left hv]
    split_ifs <;> linarith
  simp only [gateColumnCharge, hc, hj, hi, matrixCharge, hactive, ↓reduceIte]
  split_ifs <;> linarith

theorem matrixCharge_sum {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) (u : ℝ) :
    (∑ t ∈ Finset.range (2 * n - 3), matrixCharge n u t k) =
      (columnLifetime n k : ℝ) + (n - k - 1 : ℕ) * (14 * u) + (k : ℝ) * (8 * u) := by
  have hd := columnLifetime_le hn hk
  have ha : (Finset.range (2 * n - 3)).filter (fun t => t < columnLifetime n k) =
      Finset.range (columnLifetime n k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hp : (Finset.range (2 * n - 3)).filter (fun t => 2 * k ≤ t ∧ t < n + k - 1) =
      Finset.Ico (2 * k) (n + k - 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hv : (Finset.range (2 * n - 3)).filter (fun t => k - 1 ≤ t ∧ t < 2 * k - 1) =
      Finset.Ico (k - 1) (2 * k - 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hpcount : n + k - 1 - 2 * k = n - k - 1 := by omega
  have hvcount : (2 * k - 1) - (k - 1) = k := by omega
  simp only [matrixCharge, Finset.sum_add_distrib, ← Finset.sum_filter, ha, hp, hv,
    Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, mul_one, hpcount, hvcount]

theorem matrixCharge_sum_bound {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 512) :
    (∑ t ∈ Finset.range (2 * n - 3), matrixCharge n u t k) ≤
      ((2 * n - 3 : ℕ) : ℝ) + (8 * (n : ℝ) - 2) * u := by
  rw [matrixCharge_sum hn hk]
  have hpk : (n - k - 1 : ℕ) + k + 1 = n := by omega
  have hpkr : ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hpk
  by_cases hlast : k + 1 < n
  · have hp : (1 : ℝ) ≤ (n - k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n - k - 1 by omega)
    have he : columnLifetime n k + (n - k - 1) = (2 * n - 3) + 1 := by
      simp only [columnLifetime, hlast, ↓reduceIte]
      omega
    have her : (columnLifetime n k : ℝ) + (n - k - 1 : ℕ) = ((2 * n - 3 : ℕ) : ℝ) + 1 := by exact_mod_cast he
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (show 6 * u - 1 ≤ 0 by linarith)
    have hpku := congrArg (fun x : ℝ => x * u) hpkr
    nlinarith only [hm, hpku, her]
  · have hp : n - k - 1 = 0 := by omega
    simp only [columnLifetime, hlast, ↓reduceIte, hp, Nat.cast_zero, zero_mul, add_zero]
    simp only [hp, Nat.cast_zero, zero_add] at hpkr
    nlinarith only [hpkr, hu0]

theorem matrix_charge_budget (D : Input) (Ainv : Mat D.n) (hBA : Ainv * D.A = 1)
    (hcap : D.u ≤ 1 / 512) (hsmall : 4 * (D.n : ℝ) * D.u * conditionQuantity D Ainv < 1) :
    (8 * (D.n : ℝ) - 2) * D.u ≤ 3 / 7 := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  by_cases hn : 25 ≤ D.n
  · have hn' : (25 : ℝ) ≤ D.n := by exact_mod_cast hn
    have hs := Real.sq_sqrt (show 0 ≤ (D.n : ℝ) by positivity)
    have h5 : (5 : ℝ) ≤ Real.sqrt (D.n : ℝ) := by nlinarith [Real.sqrt_nonneg (D.n : ℝ)]
    have hK := h5.trans (conditionQuantity_lower D Ainv hBA)
    have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ 4 * (D.n : ℝ) * D.u by positivity)
    nlinarith only [hsmall, hh, hu0]
  · have hn' : (D.n : ℝ) ≤ 24 := by exact_mod_cast (show D.n ≤ 24 by omega)
    have hh := mul_le_mul_of_nonneg_right hn' hu0
    nlinarith only [hh, hcap, hu0]

theorem actual_layer_column_bounds (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hcap : D.u ≤ 1 / 512) (t : ℕ) (col : Fin D.n) :
    let x := retainedColumn (layerState D k π t) col
    let y := retainedColumn (layerState D k π (t + 1)) col
    let M := layerAction (D.q + 2) D.ct D.cb (layerState D k π t) (eliminationLayer D.n t)
    let a := 1 / (1 - D.u) ^ 2
    euclideanNorm (y - M x) ≤ a * D.u * matrixCharge D.n D.u t col.val * euclideanNorm x ∧
      euclideanNorm y ≤ a * (1 + D.u * matrixCharge D.n D.u t col.val) * euclideanNorm x := by
  have hu0 : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  simpa only [layerState_succ, Input.u] using elimination_layer_column_bound (by omega : 2 ≤ D.q + 2)
    D.ct D.cb (layerState D k π t) (layerState_words D k π t) (layerState_positive D k π (by linarith) t)
    (layerState_diagonal_smallLow D k π t) (eliminationLayer D.n t) (eliminationLayer_disjoint D.n t)
    (fun _ h => eliminationLayer_order h) col (fun ij hij hc => layerState_earlier_pair_zero D k π t ij hij col hc)
    hcap (matrixCharge D.n D.u t col.val) (matrixCharge_nonneg hu0) (by
      intro ij hij
      have hh := gateColumnCharge_le_matrixCharge D.order_ge_two hu0 ij (eliminationLayer_order hij) col
      rw [((eliminationLayer_mem_iff ij).mp hij).2] at hh
      exact hh)

end
end StableQRReconstruction
