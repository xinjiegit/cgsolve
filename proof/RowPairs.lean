import DisjointPairs

/-! Pure locality of disjoint row updates, for arbitrary row data. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

def readRows {α : Type*} {n : ℕ} (ij : Fin n × Fin n) (s : Fin n → α) : Fin 2 → α :=
  ![s ij.1, s ij.2]

def writeRows {α : Type*} {n : ℕ} (ij : Fin n × Fin n) (s : Fin n → α) (v : Fin 2 → α) : Fin n → α :=
  fun i => if i = ij.1 then v 0 else if i = ij.2 then v 1 else s i

def applyRows {α : Type*} {n : ℕ} (F : (Fin 2 → α) → (Fin 2 → α))
    (ij : Fin n × Fin n) (s : Fin n → α) : Fin n → α := writeRows ij s (F (readRows ij s))

theorem read_writeRows {α : Type*} {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (s : Fin n → α) (v : Fin 2 → α) : readRows ij (writeRows ij s v) = v := by
  funext i
  fin_cases i <;> simp [readRows, writeRows, Ne.symm hne]

theorem read_writeRows_disjoint {α : Type*} {n : ℕ} (ij kl : Fin n × Fin n)
    (h : PairDisjoint ij kl) (s : Fin n → α) (v : Fin 2 → α) :
    readRows kl (writeRows ij s v) = readRows kl s := by
  funext i
  fin_cases i <;>
    simp [readRows, writeRows, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]

theorem applyRows_fold_untouched {α : Type*} {n : ℕ}
    (F : (Fin n × Fin n) → (Fin 2 → α) → (Fin 2 → α))
    (L : List (Fin n × Fin n)) (s : Fin n → α) (i : Fin n)
    (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) :
    (L.foldl (fun v ij => applyRows (F ij) ij v) s) i = s i := by
  induction L generalizing s with
  | nil => rfl
  | cons ij L ih =>
    rw [List.foldl_cons, ih _ (fun kl hkl => hi kl (List.mem_cons_of_mem _ hkl))]
    have h := hi ij List.mem_cons_self
    simp only [applyRows, writeRows, ite_eq_right h.1, ite_eq_right h.2]

theorem applyRows_fold_pair {α : Type*} {n : ℕ}
    (F : (Fin n × Fin n) → (Fin 2 → α) → (Fin 2 → α))
    (L : List (Fin n × Fin n)) (hL : L.Pairwise PairDisjoint)
    (s : Fin n → α) (ij : Fin n × Fin n) (hij : ij ∈ L) (hne : ij.1 ≠ ij.2) :
    readRows ij (L.foldl (fun v kl => applyRows (F kl) kl v) s) = F ij (readRows ij s) := by
  induction L generalizing s with
  | nil => simp only [List.not_mem_nil] at hij
  | cons kl L ih =>
    have hh := (List.pairwise_cons.mp hL).1
    have ht := (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp hij with he | hm
    · subst kl
      have h1 := applyRows_fold_untouched F L (applyRows (F ij) ij s) ij.1
        (fun kl hkl => ⟨(hh kl hkl).1, (hh kl hkl).2.1⟩)
      have h2 := applyRows_fold_untouched F L (applyRows (F ij) ij s) ij.2
        (fun kl hkl => ⟨(hh kl hkl).2.2.1, (hh kl hkl).2.2.2⟩)
      rw [List.foldl_cons]
      change ![_, _] = _
      rw [h1, h2]
      exact read_writeRows ij hne s _
    · rw [List.foldl_cons, ih ht _ hm]
      exact congrArg (F ij) (read_writeRows_disjoint kl ij (hh ij hm) s _)

structure HaarRow (n : ℕ) where
  high : Vec n
  rhs : WordPair
  weight : ℝ

def haarRows {n : ℕ} (s : SolverState n) : Fin n → HaarRow n :=
  fun i => ⟨s.high i, s.rhs i, s.weight i⟩

def haarRowKernel {n : ℕ} (p : ℕ) (x : Fin 2 → HaarRow n) : Fin 2 → HaarRow n :=
  ![⟨fun j => wordAdd p ((x 0).high j) ((x 1).high j),
      correct p 1 (x 1).rhs (x 0).rhs, wordMul p 2 (x 0).weight⟩,
    ⟨fun j => wordSub p ((x 0).high j) ((x 1).high j),
      correct p (-1) (x 1).rhs (x 0).rhs, wordMul p 2 (x 0).weight⟩]

def haarJointGate {n : ℕ} (p : ℕ) (s : SolverState n) (ij : Fin n × Fin n) : SolverState n :=
  haarRhsGate p (haarMatrixGate p 0 n s ij) ij

theorem haarJointGate_rows {n : ℕ} (p : ℕ) (s : SolverState n) (ij : Fin n × Fin n) :
    haarRows (haarJointGate p s ij) = applyRows (haarRowKernel p) ij (haarRows s) := by
  funext i
  by_cases h1 : i = ij.1
  · subst i
    simp [haarJointGate, haarRhsGate, haarMatrixGate, haarRows, applyRows, writeRows, readRows,
      haarRowKernel]
  by_cases h2 : i = ij.2
  · subst i
    simp [haarJointGate, haarRhsGate, haarMatrixGate, haarRows, applyRows, writeRows, readRows,
      haarRowKernel, h1]
  simp [haarJointGate, haarRhsGate, haarMatrixGate, haarRows, applyRows, writeRows, h1, h2]

theorem haarJointFold_rows {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n)) (s : SolverState n) :
    haarRows (L.foldl (haarJointGate p) s) =
      L.foldl (fun v ij => applyRows (haarRowKernel p) ij v) (haarRows s) := by
  induction L generalizing s with
  | nil => rfl
  | cons ij L ih => rw [List.foldl_cons, List.foldl_cons, ih, haarJointGate_rows]

def physicalColumn {n : ℕ} (s : SolverState n) (j : Fin n) : Vec n :=
  fun i => s.high i j / Real.sqrt (s.weight i)

def physicalRhs {n : ℕ} (s : SolverState n) : Vec n :=
  fun i => (s.rhs i).value / Real.sqrt (s.weight i)

theorem haarJointFold_pair {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (hL : L.Pairwise PairDisjoint) (s : SolverState n) (ij : Fin n × Fin n)
    (hij : ij ∈ L) (hne : ij.1 ≠ ij.2) :
    readRows ij (haarRows (L.foldl (haarJointGate p) s)) = haarRowKernel p (readRows ij (haarRows s)) := by
  rw [haarJointFold_rows]
  exact applyRows_fold_pair (fun _ => haarRowKernel p) L hL _ ij hij hne

theorem haarJointFold_untouched {n : ℕ} (p : ℕ) (L : List (Fin n × Fin n))
    (s : SolverState n) (i : Fin n) (hi : ∀ ij ∈ L, i ≠ ij.1 ∧ i ≠ ij.2) :
    haarRows (L.foldl (haarJointGate p) s) i = haarRows s i := by
  rw [haarJointFold_rows]
  exact applyRows_fold_untouched (fun _ => haarRowKernel p) L _ i hi

end
end StableQRReconstruction
