import HaarLevel

/-! The complete consecutive prefix states and their actual seed bounds. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def haarJointLevels {n : ℕ} (p : ℕ) (s : SolverState n) (t : ℕ) : SolverState n :=
  ((List.range t).flatMap (haarPairs n)).foldl (haarJointGate p) s

theorem haarJointLevels_zero {n : ℕ} (p : ℕ) (s : SolverState n) : haarJointLevels p s 0 = s := rfl

theorem haarJointLevels_succ {n : ℕ} (p : ℕ) (s : SolverState n) (t : ℕ) :
    haarJointLevels p s (t + 1) = (haarPairs n t).foldl (haarJointGate p) (haarJointLevels p s t) := by
  simp only [haarJointLevels, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.foldl_append]

theorem haarJointFold_rhs_weight {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s v : SolverState n) (hr : s.rhs = v.rhs) (hw : s.weight = v.weight) :
    (L.foldl (haarJointGate p) s).rhs = (L.foldl (haarRhsGate p) v).rhs ∧
    (L.foldl (haarJointGate p) s).weight = (L.foldl (haarRhsGate p) v).weight := by
  induction L generalizing s v with
  | nil => exact ⟨hr, hw⟩
  | cons ij L ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    · simp only [haarJointGate, haarRhsGate, haarMatrixGate, hr]
    · simp only [haarJointGate, haarRhsGate, haarMatrixGate, hw]

theorem haarJointLevels_weights {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : ∀ i, s.weight i = 1) (t : ℕ) :
    ∀ ij ∈ haarPairs n t, (haarJointLevels p s t).weight ij.1 = (2 : ℝ) ^ t ∧
      (haarJointLevels p s t).weight ij.2 = (2 : ℝ) ^ t := by
  intro ij hij
  have he := (haarJointFold_rhs_weight p ((List.range t).flatMap (haarPairs n)) s s rfl rfl).2
  change (haarJointLevels p s t).weight = (haarRhsLevels p s t).weight at he
  rw [he]
  exact haar_participating_weights hp s hs t ij hij

theorem haarJointLevels_words {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : StoredWords p s) (t : ℕ) : StoredWords p (haarJointLevels p s t) := by
  apply fold_preserves (StoredWords p) (haarJointGate p) _ _ s hs
  intro v ij hv
  exact haarRhsGate_words hp _ (haarMatrixGate_words hp 0 n v hv ij) ij

theorem haarJointLevels_smallLow {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : RhsSmallLow p s) (t : ℕ) : RhsSmallLow p (haarJointLevels p s t) := by
  have he := (haarJointFold_rhs_weight p ((List.range t).flatMap (haarPairs n)) s s rfl rfl).1
  change (haarJointLevels p s t).rhs = (haarRhsLevels p s t).rhs at he
  intro i
  rw [he]
  exact haarRhsLevels_smallLow hp s hs t i

def haarExactLevels {n : ℕ} (t : ℕ) (x : Vec n) : Vec n :=
  haarExactForest ((List.range t).flatMap (haarPairs n)) x

theorem haarExactLevels_succ {n : ℕ} (t : ℕ) (x : Vec n) :
    haarExactLevels (t + 1) x = haarExactForest (haarPairs n t) (haarExactLevels t x) := by
  simp only [haarExactLevels, haarExactForest, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.foldl_append]

theorem haar_level_difference {n : ℕ} (t : ℕ) (x y : Vec n) :
    euclideanNorm (haarExactForest (haarPairs n t) x - haarExactForest (haarPairs n t) y) =
      euclideanNorm (x - y) := by
  rw [← haarExactForest_sub]
  exact haarExactForest_norm _ (fun _ h => ne_of_lt (haarPairs_order h)) _

/-- The telescope uses consecutive actual states. The local premises of this
algebraic lemma are discharged below by the proved literal Haar level bounds. -/
theorem haar_consecutive_transport {n : ℕ} (v : ℕ → Vec n) (u c : ℝ)
    (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hg : ∀ t, euclideanNorm (v (t + 1)) ≤ (1 + u) * euclideanNorm (v t))
    (he : ∀ t, euclideanNorm (v (t + 1) - haarExactForest (haarPairs n t) (v t)) ≤
      c * euclideanNorm (v t)) (H : ℕ) :
    euclideanNorm (v H) ≤ (1 + u) ^ H * euclideanNorm (v 0) ∧
    euclideanNorm (v H - haarExactLevels H (v 0)) ≤
      c * (H : ℝ) * (1 + u) ^ H * euclideanNorm (v 0) := by
  induction H with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, haarExactLevels,
      List.range_zero, List.flatMap_nil, haarExactForest, List.foldl_nil, sub_self,
      euclideanNorm_zero, le_refl, and_self]
  | succ H ih =>
    have h1u : 0 ≤ 1 + u := by positivity
    have hnorm := (hg H).trans (mul_le_mul_of_nonneg_left ih.1 h1u)
    have herr := mul_le_mul_of_nonneg_left ih.1 hc
    have ht := euclideanNorm_add_le
      (v (H + 1) - haarExactForest (haarPairs n H) (v H))
      (haarExactForest (haarPairs n H) (v H) - haarExactForest (haarPairs n H) (haarExactLevels H (v 0)))
    rw [sub_add_sub_cancel, haar_level_difference, ← haarExactLevels_succ] at ht
    have hpow : (1 + u) ^ H ≤ (1 + u) ^ (H + 1) := by
      rw [pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg h1u H) hu]
    have hscale := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ c * ((H : ℝ) + 1) * euclideanNorm (v 0) from
        mul_nonneg (by positivity) (euclideanNorm_nonneg _))
    constructor
    · simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hnorm
    · rw [Nat.cast_succ]
      nlinarith only [ht, he H, herr, ih.2, hscale]

theorem haar_consecutive_matrix_transport {n : ℕ} (v : ℕ → Vec n) (u : ℝ) (hu : 0 ≤ u)
    (hg : ∀ t, euclideanNorm (v (t + 1)) ≤ (1 + u) * euclideanNorm (v t))
    (he : ∀ t, euclideanNorm (v (t + 1) - haarExactForest (haarPairs n t) (v t)) ≤
      u * euclideanNorm (v t)) (H : ℕ) :
    euclideanNorm (v H - haarExactLevels H (v 0)) ≤ ((1 + u) ^ H - 1) * euclideanNorm (v 0) := by
  have hn := fun t => (haar_consecutive_transport v u u hu hu hg he t).1
  induction H with
  | zero => simp [haarExactLevels, haarExactForest, euclideanNorm_zero]
  | succ H ih =>
    have ht := euclideanNorm_add_le
      (v (H + 1) - haarExactForest (haarPairs n H) (v H))
      (haarExactForest (haarPairs n H) (v H) - haarExactForest (haarPairs n H) (haarExactLevels H (v 0)))
    rw [sub_add_sub_cancel, haar_level_difference, ← haarExactLevels_succ] at ht
    have hs := mul_le_mul_of_nonneg_left (hn H) hu
    rw [pow_succ]
    nlinarith only [ht, he H, hs, ih]

theorem haarJoint_column_seed {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hw : ∀ i, s.weight i = 1) (H : ℕ) (j : Fin n) :
    let x := physicalColumn s j
    let y := physicalColumn (haarJointLevels p s H) j
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) ^ H * euclideanNorm x ∧
    euclideanNorm (y - haarExactLevels H x) ≤
      ((1 + binaryUnitRoundoff p) ^ H - 1) * euclideanNorm x := by
  let v := fun t => physicalColumn (haarJointLevels p s t) j
  have hstep (t : ℕ) := haar_level_column hp (haarJointLevels p s t) t
    (haarJointLevels_weights hp s hw t) j
  have hg (t : ℕ) : euclideanNorm (v (t + 1)) ≤ (1 + binaryUnitRoundoff p) * euclideanNorm (v t) := by
    simpa only [v, haarJointLevels_succ] using (hstep t).2
  have he (t : ℕ) : euclideanNorm (v (t + 1) - haarExactForest (haarPairs n t) (v t)) ≤
      binaryUnitRoundoff p * euclideanNorm (v t) := by
    simpa only [v, haarJointLevels_succ] using (hstep t).1
  exact ⟨(haar_consecutive_transport v _ _ (binaryUnitRoundoff_pos p).le
    (binaryUnitRoundoff_pos p).le hg he H).1,
    haar_consecutive_matrix_transport v _ (binaryUnitRoundoff_pos p).le hg he H⟩

theorem haarJoint_rhs_seed {n p : ℕ} (hp : 2 ≤ p) (hu : binaryUnitRoundoff p ≤ 1 / 512)
    (s : SolverState n) (hsw : StoredWords p s) (hsl : RhsSmallLow p s)
    (hw : ∀ i, s.weight i = 1) (H : ℕ) :
    let x := physicalRhs s
    let y := physicalRhs (haarJointLevels p s H)
    euclideanNorm y ≤ (1 + binaryUnitRoundoff p) ^ H * euclideanNorm x ∧
    euclideanNorm (y - haarExactLevels H x) ≤
      10 * (H : ℝ) * binaryUnitRoundoff p ^ 2 * (1 + binaryUnitRoundoff p) ^ H * euclideanNorm x := by
  let v := fun t => physicalRhs (haarJointLevels p s t)
  have hp1 : 1 ≤ p := by omega
  have hstep (t : ℕ) := haar_level_rhs hp hu (haarJointLevels p s t) t
    (haarJointLevels_words hp1 s hsw t) (haarJointLevels_smallLow hp1 s hsl t)
    (haarJointLevels_weights hp1 s hw t)
  have hg (t : ℕ) : euclideanNorm (v (t + 1)) ≤ (1 + binaryUnitRoundoff p) * euclideanNorm (v t) := by
    simpa only [v, haarJointLevels_succ] using (hstep t).2
  have he (t : ℕ) : euclideanNorm (v (t + 1) - haarExactForest (haarPairs n t) (v t)) ≤
      10 * binaryUnitRoundoff p ^ 2 * euclideanNorm (v t) := by
    simpa only [v, haarJointLevels_succ] using (hstep t).1
  have h := haar_consecutive_transport v _ _ (binaryUnitRoundoff_pos p).le (by positivity) hg he H
  constructor
  · exact h.1
  · simpa only [v, haarJointLevels_zero, mul_assoc, mul_comm, mul_left_comm] using h.2

end
end StableQRReconstruction
