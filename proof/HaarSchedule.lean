import HaarSeed

/-! Exact correspondence between independent column tiles/RHS passes and the
consecutive joint states used in the prefix proof. This changes no rounding. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def highColumn {n : ℕ} (s : SolverState n) (j : Fin n) : Vec n := fun i => s.high i j

def haarStoredPair (p : ℕ) (x : Vec 2) : Vec 2 :=
  ![wordAdd p (x 0) (x 1), wordSub p (x 0) (x 1)]

def haarStoredTrace {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n)) (x : Vec n) : Vec n :=
  L.foldl (fun v ij => pairAction (haarStoredPair p) ij v) x

theorem haarMatrixGate_column {n : ℕ} (p first last : ℕ) (s : SolverState n)
    (ij : Fin n × Fin n) (j : Fin n) :
    highColumn (haarMatrixGate p first last s ij) j =
      if first ≤ j.val ∧ j.val < last then pairAction (haarStoredPair p) ij (highColumn s j)
      else highColumn s j := by
  by_cases h : first ≤ j.val ∧ j.val < last
  · funext i
    simp [highColumn, haarMatrixGate, h, pairAction, replacePair, haarStoredPair, restrictPair]
  · funext i
    simp [highColumn, haarMatrixGate, h]

theorem haarMatrixFold_column {n : ℕ} (p first last : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (j : Fin n) :
    highColumn (L.foldl (haarMatrixGate p first last) s) j =
      if first ≤ j.val ∧ j.val < last then haarStoredTrace p L (highColumn s j) else highColumn s j := by
  induction L generalizing s with
  | nil => split_ifs <;> rfl
  | cons ij L ih =>
    rw [List.foldl_cons, ih, haarMatrixGate_column]
    split_ifs <;> rfl

theorem haarJointFold_column {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (j : Fin n) :
    highColumn (L.foldl (haarJointGate p) s) j = haarStoredTrace p L (highColumn s j) := by
  induction L generalizing s with
  | nil => rfl
  | cons ij L ih =>
    rw [List.foldl_cons, ih]
    have hg : highColumn (haarJointGate p s ij) j = pairAction (haarStoredPair p) ij (highColumn s j) := by
      change highColumn (haarMatrixGate p 0 n s ij) j = _
      rw [haarMatrixGate_column, ite_eq_left ⟨Nat.zero_le _, j.isLt⟩]
    rw [hg]
    rfl

theorem haar_tiles_column {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (t : ℕ) (j : Fin n) :
    highColumn ((List.range t).foldl (fun state tile =>
      L.foldl (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) state) s) j =
    if j.val < 16 * t then haarStoredTrace p L (highColumn s j) else highColumn s j := by
  induction t with
  | zero => simp only [List.range_zero, List.foldl_nil, mul_zero, Nat.not_lt_zero, ↓reduceIte]
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, haarMatrixFold_column, ih]
    have hj := j.isLt
    split_ifs <;> first | rfl | omega

theorem haar_matrix_pass_preserves {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (t : ℕ) :
    let v := (List.range t).foldl (fun state tile =>
      L.foldl (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) state) s
    v.rhs = s.rhs ∧ v.weight = s.weight ∧ v.diagonalLow = s.diagonalLow := by
  apply fold_preserves (fun v => v.rhs = s.rhs ∧ v.weight = s.weight ∧ v.diagonalLow = s.diagonalLow)
    _ _ _ s ⟨rfl, rfl, rfl⟩
  intro v tile hv
  apply fold_preserves (fun w => w.rhs = s.rhs ∧ w.weight = s.weight ∧ w.diagonalLow = s.diagonalLow)
    (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) _ L v hv
  intro w ij hw
  exact hw

theorem haarRhsFold_high {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n)) (s : SolverState n) :
    (L.foldl (haarRhsGate p) s).high = s.high := by
  apply fold_preserves (fun v => v.high = s.high) _ _ _ s rfl
  intro v ij hv
  exact hv

theorem haarJointFold_diagonal {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n)) (s : SolverState n) :
    (L.foldl (haarJointGate p) s).diagonalLow = s.diagonalLow := by
  apply fold_preserves (fun v => v.diagonalLow = s.diagonalLow) _ _ _ s rfl
  intro v ij hv
  exact hv

theorem haarRhsFold_diagonal {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n)) (s : SolverState n) :
    (L.foldl (haarRhsGate p) s).diagonalLow = s.diagonalLow := by
  apply fold_preserves (fun v => v.diagonalLow = s.diagonalLow) _ _ _ s rfl
  intro v ij hv
  exact hv

/-- Exact schedule equivalence: the tiled prefix and independent RHS pass
produce the same complete state as the joint complete-forest fold. -/
theorem haarPrefix_eq_joint {n : ℕ} (p : ℕ) (s : SolverState n) :
    haarPrefix p s = haarJointLevels p s (Nat.log2 n) := by
  let L := haarTrace n
  let matrix := (List.range ((n + 15) / 16)).foldl (fun state tile =>
    L.foldl (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) state) s
  have hm := haar_matrix_pass_preserves p L s ((n + 15) / 16)
  change matrix.rhs = s.rhs ∧ matrix.weight = s.weight ∧ matrix.diagonalLow = s.diagonalLow at hm
  have hrw := haarJointFold_rhs_weight p L s matrix hm.1.symm hm.2.1.symm
  have hh : (L.foldl (haarRhsGate p) matrix).high = (L.foldl (haarJointGate p) s).high := by
    rw [haarRhsFold_high]
    funext i j
    have ht := haar_tiles_column p L s ((n + 15) / 16) j
    have hj := j.isLt
    rw [ite_eq_left (by omega : j.val < 16 * ((n + 15) / 16))] at ht
    have hc := haarJointFold_column p L s j
    exact congrFun (ht.trans hc.symm) i
  have hd : (L.foldl (haarRhsGate p) matrix).diagonalLow = (L.foldl (haarJointGate p) s).diagonalLow := by
    rw [haarRhsFold_diagonal, haarJointFold_diagonal, hm.2.2]
  change L.foldl (haarRhsGate p) matrix = L.foldl (haarJointGate p) s
  cases hleft : L.foldl (haarRhsGate p) matrix
  cases hright : L.foldl (haarJointGate p) s
  simp only [hleft, hright] at hh hd hrw
  simp only [SolverState.mk.injEq]
  exact ⟨hh, hd, hrw.1.symm, hrw.2.symm⟩

end
end StableQRReconstruction
