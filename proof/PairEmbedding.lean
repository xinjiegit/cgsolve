import HaarLocal

/-! Exact coordinate embedding. This module only observes real vectors; none of
these exact linear maps replace a rounded solver operation. -/
namespace StableQRReconstruction
noncomputable section
open scoped BigOperators Classical

def restrictPair {n : ℕ} (ij : Fin n × Fin n) (x : Vec n) : Vec 2 := ![x ij.1, x ij.2]

def replacePair {n : ℕ} (ij : Fin n × Fin n) (x : Vec n) (y : Vec 2) : Vec n :=
  fun i => if i = ij.1 then y 0 else if i = ij.2 then y 1 else x i

theorem restrict_replacePair {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (x : Vec n) (y : Vec 2) : restrictPair ij (replacePair ij x y) = y := by
  funext i
  fin_cases i <;> simp [restrictPair, replacePair, Ne.symm hne]

theorem replacePair_same {n : ℕ} (ij : Fin n × Fin n) (x : Vec n) :
    replacePair ij x (restrictPair ij x) = x := by
  funext i
  simp only [replacePair, restrictPair, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> simp_all only

theorem replacePair_twice {n : ℕ} (ij : Fin n × Fin n) (x : Vec n) (y z : Vec 2) :
    replacePair ij (replacePair ij x y) z = replacePair ij x z := by
  funext i
  simp only [replacePair]
  split_ifs <;> rfl

theorem replacePair_sq {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (x : Vec n) (y : Vec 2) :
    euclideanNorm (replacePair ij x y) ^ 2 =
      euclideanNorm x ^ 2 - euclideanNorm (restrictPair ij x) ^ 2 + euclideanNorm y ^ 2 := by
  have he (i : Fin n) : (replacePair ij x y i) ^ 2 = x i ^ 2 +
      (if i = ij.1 then y 0 ^ 2 - x ij.1 ^ 2 else 0) +
      (if i = ij.2 then y 1 ^ 2 - x ij.2 ^ 2 else 0) := by
    by_cases h1 : i = ij.1
    · subst i
      simp only [replacePair, ↓reduceIte, ite_eq_right hne]
      ring
    by_cases h2 : i = ij.2
    · subst i
      simp only [replacePair, ite_eq_right h1, ↓reduceIte]
      ring
    simp only [replacePair, ite_eq_right h1, ite_eq_right h2, add_zero]
  simp only [euclideanNorm_sq, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, restrictPair, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

def pairAction {n : ℕ} (F : Vec 2 → Vec 2) (ij : Fin n × Fin n) (x : Vec n) : Vec n :=
  replacePair ij x (F (restrictPair ij x))

theorem pairAction_norm {n : ℕ} (F : Vec 2 → Vec 2)
    (hF : ∀ x, euclideanNorm (F x) = euclideanNorm x)
    (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (pairAction F ij x) = euclideanNorm x := by
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
  rw [pairAction, replacePair_sq ij hne, hF]
  ring

theorem pairAction_inverse {n : ℕ} (F G : Vec 2 → Vec 2) (hFG : ∀ x, G (F x) = x)
    (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) (x : Vec n) :
    pairAction G ij (pairAction F ij x) = x := by
  simp only [pairAction, restrict_replacePair ij hne, hFG, replacePair_twice, replacePair_same]

theorem pairAction_add {n : ℕ} (F : Vec 2 → Vec 2)
    (hF : ∀ x y, F (x + y) = F x + F y) (ij : Fin n × Fin n) (x y : Vec n) :
    pairAction F ij (x + y) = pairAction F ij x + pairAction F ij y := by
  have hr : restrictPair ij (x + y) = restrictPair ij x + restrictPair ij y := by
    funext i
    fin_cases i <;> rfl
  simp only [pairAction, hr, hF]
  funext i
  simp only [replacePair, Pi.add_apply]
  split_ifs <;> rfl

theorem pairAction_sub {n : ℕ} (F : Vec 2 → Vec 2)
    (hF : ∀ x y, F (x - y) = F x - F y) (ij : Fin n × Fin n) (x y : Vec n) :
    pairAction F ij (x - y) = pairAction F ij x - pairAction F ij y := by
  have hr : restrictPair ij (x - y) = restrictPair ij x - restrictPair ij y := by
    funext i
    fin_cases i <;> rfl
  simp only [pairAction, hr, hF]
  funext i
  simp only [replacePair, Pi.sub_apply]
  split_ifs <;> rfl

theorem haarExact_add (x y : Vec 2) : haarExact (x + y) = haarExact x + haarExact y := by
  funext i
  fin_cases i <;> simp [haarExact] <;> ring

theorem haarExact_sub (x y : Vec 2) : haarExact (x - y) = haarExact x - haarExact y := by
  funext i
  fin_cases i <;> simp [haarExact] <;> ring

def haarExactForest {n : ℕ} (L : List (Fin n × Fin n)) (x : Vec n) : Vec n :=
  L.foldl (fun v ij => pairAction haarExact ij v) x

theorem haarExactForest_norm {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (haarExactForest L x) = euclideanNorm x := by
  induction L generalizing x with
  | nil => rfl
  | cons ij L ih =>
    rw [haarExactForest, List.foldl_cons]
    rw [show L.foldl (fun v ij => pairAction haarExact ij v) (pairAction haarExact ij x) =
      haarExactForest L (pairAction haarExact ij x) from rfl]
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)),
      pairAction_norm haarExact haarExact_norm ij (hL ij List.mem_cons_self)]

theorem haarExactForest_sub {n : ℕ} (L : List (Fin n × Fin n)) (x y : Vec n) :
    haarExactForest L (x - y) = haarExactForest L x - haarExactForest L y := by
  induction L generalizing x y with
  | nil => rfl
  | cons ij L ih =>
    simp only [haarExactForest, List.foldl_cons, pairAction_sub haarExact haarExact_sub]
    exact ih _ _

theorem haarExactForest_inverse {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) (x : Vec n) :
    haarExactForest L.reverse (haarExactForest L x) = x := by
  induction L generalizing x with
  | nil => rfl
  | cons ij L ih =>
    simp only [haarExactForest, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show L.reverse.foldl (fun v ij => pairAction haarExact ij v)
      (L.foldl (fun v ij => pairAction haarExact ij v) (pairAction haarExact ij x)) =
        pairAction haarExact ij x from ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _]
    exact pairAction_inverse haarExact haarExact haarExact_involutive ij (hL ij List.mem_cons_self) x

theorem haarExactForest_transport_distance {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) (x y : Vec n) :
    euclideanNorm (haarExactForest L.reverse y - x) = euclideanNorm (y - haarExactForest L x) := by
  calc
    _ = euclideanNorm (haarExactForest L.reverse y -
        haarExactForest L.reverse (haarExactForest L x)) := by rw [haarExactForest_inverse L hL]
    _ = euclideanNorm (haarExactForest L.reverse (y - haarExactForest L x)) := by
      rw [haarExactForest_sub]
    _ = _ := haarExactForest_norm L.reverse (fun q hq => hL q (List.mem_reverse.mp hq)) _

end
end StableQRReconstruction
