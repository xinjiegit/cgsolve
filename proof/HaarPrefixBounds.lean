import HaarSchedule

/-! Lemma 3.17 for the literal tiled prefix, including the common inverse map
and the separate high/low seed norms. -/
namespace StableQRReconstruction
noncomputable section

def physicalRhsHighAll {n : ℕ} (s : SolverState n) : Vec n :=
  fun i => (s.rhs i).high / Real.sqrt (s.weight i)

def physicalRhsLowAll {n : ℕ} (s : SolverState n) : Vec n :=
  fun i => (s.rhs i).low / Real.sqrt (s.weight i)

theorem physicalRhs_high_add_low {n : ℕ} (s : SolverState n) :
    physicalRhsHighAll s + physicalRhsLowAll s = physicalRhs s := by
  funext i
  simp only [physicalRhsHighAll, physicalRhsLowAll, physicalRhs, WordPair.value, Pi.add_apply, add_div]

theorem physicalRhs_smallLow_norms {n p : ℕ} (s : SolverState n) (hs : RhsSmallLow p s) :
    euclideanNorm (physicalRhsHighAll s) ≤ (1 + binaryUnitRoundoff p) * euclideanNorm (physicalRhs s) ∧
    euclideanNorm (physicalRhsLowAll s) ≤ binaryUnitRoundoff p * euclideanNorm (physicalRhs s) := by
  have hbound {a : ℝ} (ha : 0 ≤ a) (select : WordPair → ℝ)
      (h : ∀ i, |select (s.rhs i)| ≤ a * |(s.rhs i).value|) :
      euclideanNorm (fun i => select (s.rhs i) / Real.sqrt (s.weight i)) ≤ a * euclideanNorm (physicalRhs s) := by
    have he := euclideanNorm_component_bound (e := fun i => select (s.rhs i) / Real.sqrt (s.weight i))
      (x := physicalRhs s) (y := physicalRhs s) ha (le_refl (0 : ℝ)) (by
        intro i
        simpa only [physicalRhs, div_eq_mul_inv, mul_comm, zero_mul, add_zero] using
          scaled_abs_bound (c := (Real.sqrt (s.weight i))⁻¹) (h i))
    simpa only [zero_mul, add_zero] using he
  exact ⟨hbound (by have := (binaryUnitRoundoff_pos p).le; positivity)
    WordPair.high (fun i => (smallLow_high_bounds (hs i)).2),
    hbound (binaryUnitRoundoff_pos p).le WordPair.low hs⟩

theorem haarPrefix_smallLow {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hs : RhsSmallLow p s) : RhsSmallLow p (haarPrefix p s) := by
  rw [haarPrefix_eq_joint]
  exact haarJointLevels_smallLow hp s hs _

theorem haarPrefix_column_bounds {n p : ℕ} (hp : 1 ≤ p) (s : SolverState n)
    (hw : ∀ i, s.weight i = 1) (j : Fin n) :
    let H := Nat.log2 n
    let P := (1 + binaryUnitRoundoff p) ^ H
    let x := physicalColumn s j
    let y := physicalColumn (haarPrefix p s) j
    euclideanNorm y ≤ P * euclideanNorm x ∧
    euclideanNorm (haarExactForest (haarTrace n).reverse y - x) ≤ (P - 1) * euclideanNorm x := by
  have h := haarJoint_column_seed hp s hw (Nat.log2 n) j
  rw [← haarPrefix_eq_joint] at h
  have hi := haarExactForest_transport_distance (haarTrace n)
    (fun _ hmem => ne_of_lt (haarTrace_order hmem)) (physicalColumn s j) (physicalColumn (haarPrefix p s) j)
  dsimp only
  rw [hi]
  exact h

theorem haarPrefix_rhs_bounds {n p : ℕ} (hp : 2 ≤ p) (hu : binaryUnitRoundoff p ≤ 1 / 512)
    (s : SolverState n) (hsw : StoredWords p s) (hsl : RhsSmallLow p s)
    (hw : ∀ i, s.weight i = 1) :
    let H := Nat.log2 n
    let P := (1 + binaryUnitRoundoff p) ^ H
    let x := physicalRhs s
    let y := physicalRhs (haarPrefix p s)
    euclideanNorm y ≤ P * euclideanNorm x ∧
    euclideanNorm (haarExactForest (haarTrace n).reverse y - x) ≤
      20 * (H : ℝ) * binaryUnitRoundoff p ^ 2 * P * euclideanNorm x ∧
    euclideanNorm (physicalRhsHighAll (haarPrefix p s)) ≤ (1 + binaryUnitRoundoff p) * P * euclideanNorm x ∧
    euclideanNorm (physicalRhsLowAll (haarPrefix p s)) ≤ binaryUnitRoundoff p * P * euclideanNorm x ∧
    RhsSmallLow p (haarPrefix p s) := by
  have h := haarJoint_rhs_seed hp hu s hsw hsl hw (Nat.log2 n)
  rw [← haarPrefix_eq_joint] at h
  have hi := haarExactForest_transport_distance (haarTrace n)
    (fun _ hmem => ne_of_lt (haarTrace_order hmem)) (physicalRhs s) (physicalRhs (haarPrefix p s))
  have hsmall := haarPrefix_smallLow (by omega : 1 ≤ p) s hsl
  have hparts := physicalRhs_smallLow_norms (haarPrefix p s) hsmall
  have hu0 := (binaryUnitRoundoff_pos p).le
  dsimp only
  refine ⟨h.1, ?_, ?_, ?_, hsmall⟩
  · rw [hi]
    apply h.2.trans
    have hh : 0 ≤ (Nat.log2 n : ℝ) * binaryUnitRoundoff p ^ 2 *
        (1 + binaryUnitRoundoff p) ^ Nat.log2 n * euclideanNorm (physicalRhs s) :=
      mul_nonneg (by positivity) (euclideanNorm_nonneg _)
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 1 + binaryUnitRoundoff p by positivity)
    nlinarith only [hparts.1, hh]
  · have hh := mul_le_mul_of_nonneg_left h.1 hu0
    nlinarith only [hparts.2, hh]

/-- Disabled prefixes have zero depth and the identity observation map. -/
def preparedPrefix (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : SolverState D.n :=
  if D.prefixEnabled then haarPrefix (D.q + 2) (prepare D k π) else prepare D k π

def enabledHaarTrace (D : Input) : List (Fin D.n × Fin D.n) :=
  if D.prefixEnabled then haarTrace D.n else []

def enabledHaarDepth (D : Input) : ℕ := if D.prefixEnabled then Nat.log2 D.n else 0

theorem preparedPrefix_column_bounds (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (j : Fin D.n) :
    let P := (1 + D.u) ^ enabledHaarDepth D
    let x := physicalColumn (prepare D k π) j
    let y := physicalColumn (preparedPrefix D k π) j
    euclideanNorm y ≤ P * euclideanNorm x ∧
    euclideanNorm (haarExactForest (enabledHaarTrace D).reverse y - x) ≤ (P - 1) * euclideanNorm x := by
  cases hb : D.prefixEnabled
  · simp [preparedPrefix, enabledHaarDepth, enabledHaarTrace, hb, haarExactForest, euclideanNorm_zero]
  · simpa only [Input.u, preparedPrefix, enabledHaarDepth, enabledHaarTrace, hb, ↓reduceIte] using
      haarPrefix_column_bounds (by omega : 1 ≤ D.q + 2) (prepare D k π) (fun _ => rfl) j

theorem preparedPrefix_rhs_bounds (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u ≤ 1 / 512) :
    let H := enabledHaarDepth D
    let P := (1 + D.u) ^ H
    let x := physicalRhs (prepare D k π)
    let y := physicalRhs (preparedPrefix D k π)
    euclideanNorm y ≤ P * euclideanNorm x ∧
    euclideanNorm (haarExactForest (enabledHaarTrace D).reverse y - x) ≤
      20 * (H : ℝ) * D.u ^ 2 * P * euclideanNorm x ∧
    euclideanNorm (physicalRhsHighAll (preparedPrefix D k π)) ≤ (1 + D.u) * P * euclideanNorm x ∧
    euclideanNorm (physicalRhsLowAll (preparedPrefix D k π)) ≤ D.u * P * euclideanNorm x ∧
    RhsSmallLow (D.q + 2) (preparedPrefix D k π) := by
  have hsmall : RhsSmallLow (D.q + 2) (prepare D k π) := fun i => zero_low_smallLow _ _
  cases hb : D.prefixEnabled
  · have hparts := physicalRhs_smallLow_norms (prepare D k π) hsmall
    simpa only [Input.u, preparedPrefix, enabledHaarDepth, enabledHaarTrace, hb, Bool.false_eq_true,
      ↓reduceIte, pow_zero, one_mul, mul_one, Nat.cast_zero, mul_zero, zero_mul,
      List.reverse_nil, haarExactForest, List.foldl_nil, sub_self, euclideanNorm_zero,
      le_refl, true_and] using And.intro hparts.1 (And.intro hparts.2 hsmall)
  · simpa only [Input.u, preparedPrefix, enabledHaarDepth, enabledHaarTrace, hb, ↓reduceIte] using
      haarPrefix_rhs_bounds (by omega : 2 ≤ D.q + 2) hu (prepare D k π)
        (prepared_words D k π) hsmall (fun _ => rfl)

theorem frobeniusNorm_sq_columns {n : ℕ} (A : Mat n) :
    frobeniusNorm A ^ 2 = ∑ j, euclideanNorm (fun i => A i j) ^ 2 := by
  simp only [frobeniusNorm_sq, euclideanNorm_sq]
  exact Finset.sum_comm

theorem frobeniusNorm_column_bound {n : ℕ} (A B : Mat n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, euclideanNorm (fun i => A i j) ≤ c * euclideanNorm (fun i => B i j)) :
    frobeniusNorm A ≤ c * frobeniusNorm B := by
  apply (sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg hc (frobeniusNorm_nonneg _))).mp
  simp only [mul_pow, frobeniusNorm_sq_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hs := (sq_le_sq₀ (euclideanNorm_nonneg _)
    (mul_nonneg hc (euclideanNorm_nonneg _))).mpr (h j)
  simpa only [mul_pow] using hs

def physicalHighMatrix {n : ℕ} (s : SolverState n) : Mat n := fun i j => physicalColumn s j i

def inverseHaarMatrix {n : ℕ} (L : List (Fin n × Fin n)) (A : Mat n) : Mat n :=
  fun i j => haarExactForest L.reverse (fun k => A k j) i

theorem preparedPrefix_frobenius_bounds (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    let P := (1 + D.u) ^ enabledHaarDepth D
    let A := physicalHighMatrix (prepare D k π)
    let C := physicalHighMatrix (preparedPrefix D k π)
    frobeniusNorm C ≤ P * frobeniusNorm A ∧
    frobeniusNorm (inverseHaarMatrix (enabledHaarTrace D) C - A) ≤ (P - 1) * frobeniusNorm A := by
  have hu : 0 ≤ D.u := (binaryUnitRoundoff_pos _).le
  have hP : 1 ≤ (1 + D.u) ^ enabledHaarDepth D := one_le_pow₀ (by linarith)
  constructor
  · exact frobeniusNorm_column_bound _ _ _ (by positivity)
      (fun j => (preparedPrefix_column_bounds D k π j).1)
  · exact frobeniusNorm_column_bound _ _ _ (by linarith)
      (fun j => (preparedPrefix_column_bounds D k π j).2)

end
end StableQRReconstruction
