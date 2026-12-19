import PairEmbedding

/-! Summation over the actual disjoint pairs of a complete Haar level. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

theorem euclideanNorm_zero {n : ℕ} : euclideanNorm (0 : Vec n) = 0 := by
  simp [euclideanNorm]

theorem restrictPair_sub {n : ℕ} (ij : Fin n × Fin n) (x y : Vec n) :
    restrictPair ij (x - y) = restrictPair ij x - restrictPair ij y := by
  funext i
  fin_cases i <;> rfl

theorem restrictPair_replace_disjoint {n : ℕ} (ij kl : Fin n × Fin n)
    (h : PairDisjoint ij kl) (x : Vec n) (y : Vec 2) :
    restrictPair kl (replacePair ij x y) = restrictPair kl x := by
  funext i
  fin_cases i <;>
    simp [restrictPair, replacePair, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]

/-- Disjoint pair charges sum in squared Euclidean norm; untouched components
have zero defect. No numerical property of a solver is assumed by this algebra. -/
theorem disjoint_pair_energy_bound {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2)
    (e x : Vec n) (c : ℝ) (_hc : 0 ≤ c)
    (hoff : ∀ i, (∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) → e i = 0)
    (hlocal : ∀ ij ∈ L, euclideanNorm (restrictPair ij e) ^ 2 ≤
      c ^ 2 * euclideanNorm (restrictPair ij x) ^ 2) :
    euclideanNorm e ^ 2 ≤ c ^ 2 * euclideanNorm x ^ 2 := by
  induction L generalizing e x with
  | nil =>
    have he : e = 0 := by funext i; exact hoff i (by simp)
    rw [he, euclideanNorm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  | cons ij L ih =>
    have ht := (List.pairwise_cons.mp hL).2
    have hhead := (List.pairwise_cons.mp hL).1
    let e' := replacePair ij e 0
    let x' := replacePair ij x 0
    have he' (kl) (hkl : kl ∈ L) : restrictPair kl e' = restrictPair kl e :=
      restrictPair_replace_disjoint ij kl (hhead kl hkl) e 0
    have hx' (kl) (hkl : kl ∈ L) : restrictPair kl x' = restrictPair kl x :=
      restrictPair_replace_disjoint ij kl (hhead kl hkl) x 0
    have hi := ih ht (fun kl hkl => hd kl (List.mem_cons_of_mem _ hkl)) e' x'
      (by
        intro i hnot
        dsimp [e', replacePair]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact hoff i (by
            intro kl hkl
            rcases List.mem_cons.mp hkl with rfl | hm
            · exact ⟨h1, h2⟩
            · exact hnot kl hm))
      (by
        intro kl hkl
        rw [he' kl hkl, hx' kl hkl]
        exact hlocal kl (List.mem_cons_of_mem _ hkl))
    dsimp [e', x'] at hi
    rw [replacePair_sq ij (hd ij List.mem_cons_self),
      replacePair_sq ij (hd ij List.mem_cons_self), euclideanNorm_zero] at hi
    have hh := hlocal ij List.mem_cons_self
    nlinarith only [hi, hh]

theorem disjoint_pair_norm_bound {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (hd : ∀ ij ∈ L, ij.1 ≠ ij.2)
    (e x : Vec n) (c : ℝ) (hc : 0 ≤ c)
    (hoff : ∀ i, (∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) → e i = 0)
    (hlocal : ∀ ij ∈ L, euclideanNorm (restrictPair ij e) ≤
      c * euclideanNorm (restrictPair ij x)) :
    euclideanNorm e ≤ c * euclideanNorm x := by
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg hc (euclideanNorm_nonneg _))).mp
  rw [mul_pow]
  apply disjoint_pair_energy_bound L hL hd e x c hc hoff
  intro ij hij
  have h := (sq_le_sq₀ (euclideanNorm_nonneg _)
    (mul_nonneg hc (euclideanNorm_nonneg _))).mpr (hlocal ij hij)
  simpa only [mul_pow] using h

theorem pairAction_fold_untouched {n : ℕ} (F : (Fin n × Fin n) → Vec 2 → Vec 2)
    (L : List (Fin n × Fin n)) (x : Vec n) (i : Fin n)
    (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) :
    (L.foldl (fun v ij => pairAction (F ij) ij v) x) i = x i := by
  induction L generalizing x with
  | nil => rfl
  | cons ij L ih =>
    rw [List.foldl_cons, ih _ (fun kl hkl => hi kl (List.mem_cons_of_mem _ hkl))]
    have h := hi ij List.mem_cons_self
    simp only [pairAction, replacePair, ite_eq_right h.1, ite_eq_right h.2]

theorem pairAction_fold_pair {n : ℕ} (F : (Fin n × Fin n) → Vec 2 → Vec 2)
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint)
    (x : Vec n) (ij : Fin n × Fin n) (hij : ij ∈ L) (hne : ij.1 ≠ ij.2) :
    restrictPair ij (L.foldl (fun v kl => pairAction (F kl) kl v) x) = F ij (restrictPair ij x) := by
  induction L generalizing x with
  | nil => simp only [List.not_mem_nil] at hij
  | cons kl L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp hij with he | hm
    · subst kl
      have h1 := pairAction_fold_untouched F L (pairAction (F ij) ij x) ij.1
        (fun kl hkl => ⟨(hh kl hkl).1, (hh kl hkl).2.1⟩)
      have h2 := pairAction_fold_untouched F L (pairAction (F ij) ij x) ij.2
        (fun kl hkl => ⟨(hh kl hkl).2.2.1, (hh kl hkl).2.2.2⟩)
      rw [List.foldl_cons]
      change ![_, _] = _
      rw [h1, h2]
      exact restrict_replacePair ij hne x _
    · rw [List.foldl_cons, ih ht _ hm]
      exact congrArg (F ij) (restrictPair_replace_disjoint kl ij (hh ij hm) x _)

end
end StableQRReconstruction
