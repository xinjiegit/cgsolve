import LayerGrouping

/-! Disjoint aggregation of the two-source RHS bound, without a dimension or
pair-count factor. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

def pairNormVector {n : ℕ} (L : List (Fin n × Fin n)) (x : Vec n) : Vec L.length :=
  fun i => euclideanNorm (restrictPair (L.get i) x)

theorem pairNormVector_sq_cons {n : ℕ} (ij : Fin n × Fin n) (L : List (Fin n × Fin n)) (x : Vec n) :
    euclideanNorm (pairNormVector (ij :: L) x) ^ 2 =
      euclideanNorm (restrictPair ij x) ^ 2 + euclideanNorm (pairNormVector L x) ^ 2 := by
  rw [euclideanNorm_sq]
  simp only [pairNormVector, List.length_cons]
  rw [Fin.sum_univ_succ]
  change euclideanNorm (restrictPair ij x) ^ 2 + (∑ i, pairNormVector L x i ^ 2) = _
  rw [euclideanNorm_sq (pairNormVector L x)]

theorem pairNormVector_replace_disjoint {n : ℕ} (ij : Fin n × Fin n) (L : List (Fin n × Fin n))
    (hd : ∀ kl ∈ L, PairDisjoint ij kl) (x : Vec n) (y : Vec 2) :
    pairNormVector L (replacePair ij x y) = pairNormVector L x := by
  funext i
  unfold pairNormVector
  rw [restrictPair_replace_disjoint ij (L.get i) (hd _ (List.get_mem L i))]

theorem pairNormVector_energy {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (pairNormVector L x) ^ 2 ≤ euclideanNorm x ^ 2 := by
  induction L generalizing x with
  | nil => simp [pairNormVector, euclideanNorm]
  | cons ij L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    have he := ih ht (fun kl hkl => hd kl (List.mem_cons_of_mem _ hkl)) (replacePair ij x 0)
    rw [pairNormVector_replace_disjoint ij L hh, replacePair_sq ij (hd ij List.mem_cons_self),
      euclideanNorm_zero] at he
    rw [pairNormVector_sq_cons]
    nlinarith only [he]

theorem pairNormVector_norm_le {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (pairNormVector L x) ≤ euclideanNorm x :=
  (sq_le_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp (pairNormVector_energy L hL hd x)

theorem pairNormVector_supported_energy {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2) (e : Vec n)
    (hoff : ∀ i, (∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) → e i = 0) :
    euclideanNorm (pairNormVector L e) ^ 2 = euclideanNorm e ^ 2 := by
  induction L generalizing e with
  | nil =>
    have he : e = 0 := by funext i; exact hoff i (by simp)
    simp [he, pairNormVector, euclideanNorm]
  | cons ij L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    have he := ih ht (fun kl hkl => hd kl (List.mem_cons_of_mem _ hkl)) (replacePair ij e 0) (by
      intro i hi
      by_cases h1 : i = ij.1
      · simp [replacePair, h1]
      by_cases h2 : i = ij.2
      · simp [replacePair, h2]
      simp only [replacePair, ite_eq_right h1, ite_eq_right h2]
      exact hoff i (by
        intro kl hkl
        rcases List.mem_cons.mp hkl with rfl | hm
        · exact ⟨h1, h2⟩
        · exact hi kl hm))
    rw [pairNormVector_replace_disjoint ij L hh, replacePair_sq ij (hd ij List.mem_cons_self),
      euclideanNorm_zero] at he
    rw [pairNormVector_sq_cons]
    nlinarith only [he]

theorem disjoint_pair_two_source_bound {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2)
    (e h l : Vec n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hoff : ∀ i, (∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) → e i = 0)
    (hlocal : ∀ ij ∈ L, euclideanNorm (restrictPair ij e) ≤
      a * euclideanNorm (restrictPair ij h) + b * euclideanNorm (restrictPair ij l)) :
    euclideanNorm e ≤ a * euclideanNorm h + b * euclideanNorm l := by
  have he : euclideanNorm (pairNormVector L e) = euclideanNorm e :=
    (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
      (pairNormVector_supported_energy L hL hd e hoff)
  have hpair := euclideanNorm_component_bound (e := pairNormVector L e)
    (x := pairNormVector L h) (y := pairNormVector L l) ha hb (by
      intro i
      simp only [pairNormVector, abs_of_nonneg (euclideanNorm_nonneg _)]
      exact hlocal _ (List.get_mem L i))
  rw [he] at hpair
  exact hpair.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pairNormVector_norm_le L hL hd h) ha)
    (mul_le_mul_of_nonneg_left (pairNormVector_norm_le L hL hd l) hb))

theorem disjoint_pair_map_norm_bound {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2)
    (y x : Vec n) (c : ℝ) (hc : 1 ≤ c)
    (hoff : ∀ i, (∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) → y i = x i)
    (hlocal : ∀ ij ∈ L, euclideanNorm (restrictPair ij y) ≤ c * euclideanNorm (restrictPair ij x)) :
    euclideanNorm y ≤ c * euclideanNorm x := by
  have hc0 : 0 ≤ c := by linarith
  suffices hs : euclideanNorm y ^ 2 ≤ c ^ 2 * euclideanNorm x ^ 2 by
    exact (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg hc0 (euclideanNorm_nonneg _))).mp
      (by simpa only [mul_pow] using hs)
  induction L generalizing y x with
  | nil =>
    have he : y = x := funext fun i => hoff i (by simp)
    rw [he]
    nlinarith only [mul_nonneg (show 0 ≤ c ^ 2 - 1 by nlinarith) (sq_nonneg (euclideanNorm x))]
  | cons ij L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    have he := ih ht (fun kl hkl => hd kl (List.mem_cons_of_mem _ hkl))
      (replacePair ij y 0) (replacePair ij x 0) (by
        intro i hi
        by_cases h1 : i = ij.1
        · simp only [replacePair, h1, ↓reduceIte]
        by_cases h2 : i = ij.2
        · simp only [replacePair, h2, ↓reduceIte]
        simp only [replacePair, ite_eq_right h1, ite_eq_right h2]
        exact hoff i (by
          intro kl hkl
          rcases List.mem_cons.mp hkl with rfl | hm
          · exact ⟨h1, h2⟩
          · exact hi kl hm)) (by
        intro kl hkl
        rw [restrictPair_replace_disjoint ij kl (hh kl hkl), restrictPair_replace_disjoint ij kl (hh kl hkl)]
        exact hlocal kl (List.mem_cons_of_mem _ hkl))
    rw [replacePair_sq ij (hd ij List.mem_cons_self), replacePair_sq ij (hd ij List.mem_cons_self),
      euclideanNorm_zero] at he
    have hhead := (sq_le_sq₀ (euclideanNorm_nonneg _)
      (mul_nonneg hc0 (euclideanNorm_nonneg _))).mpr (hlocal ij List.mem_cons_self)
    rw [mul_pow] at hhead
    nlinarith only [he, hhead]

end
end StableQRReconstruction
