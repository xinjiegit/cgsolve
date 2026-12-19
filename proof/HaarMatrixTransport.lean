import CommonTransport

/-! Matrix representation of the exact Haar observation and composition with
the same reached elimination inverse for both matrix and RHS. -/
namespace StableQRReconstruction
noncomputable section

def haarBlockMatrix : Mat 2 :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -1 / Real.sqrt 2]

theorem haarBlockMatrix_mulVec (x : Vec 2) : haarBlockMatrix.mulVec x = haarExact x := by
  funext i
  fin_cases i <;> simp [haarBlockMatrix, haarExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

def haarMatrixOfTrace {n : ℕ} (L : List (Fin n × Fin n)) : Mat n :=
  L.foldl (fun M ij => embeddedMatrix ij haarBlockMatrix * M) 1

theorem haarMatrixOfTrace_mulVec {n : ℕ} (L : List (Fin n × Fin n)) (x : Vec n) :
    (haarMatrixOfTrace L).mulVec x = haarExactForest L x := by
  have hgen (L : List (Fin n × Fin n)) (M : Mat n) :
      (L.foldl (fun A ij => embeddedMatrix ij haarBlockMatrix * A) M).mulVec x =
        haarExactForest L (M.mulVec x) := by
    induction L generalizing M with
    | nil => rfl
    | cons ij L ih =>
      rw [List.foldl_cons, ih, ← Matrix.mulVec_mulVec, embeddedMatrix_mulVec]
      simp only [haarExactForest, List.foldl_cons, pairAction, haarBlockMatrix_mulVec]
  simpa only [haarMatrixOfTrace, Matrix.one_mulVec] using hgen L 1

theorem haarMatrixOfTrace_inverse {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) :
    haarMatrixOfTrace L.reverse * haarMatrixOfTrace L = 1 ∧
    haarMatrixOfTrace L * haarMatrixOfTrace L.reverse = 1 := by
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, haarMatrixOfTrace_mulVec, haarMatrixOfTrace_mulVec, Matrix.one_mulVec]
    exact haarExactForest_inverse L hL _
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, haarMatrixOfTrace_mulVec, haarMatrixOfTrace_mulVec, Matrix.one_mulVec]
    have h := haarExactForest_inverse L.reverse (fun ij hij => hL ij (List.mem_reverse.mp hij)) (Pi.single i 1)
    simpa only [List.reverse_reverse] using h

theorem haarMatrixOfTrace_isometry {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm ((haarMatrixOfTrace L).mulVec x) = euclideanNorm x := by
  rw [haarMatrixOfTrace_mulVec]
  exact haarExactForest_norm L hL x

theorem haarMatrixOfTrace_operatorNorm_le {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) : operatorNorm (haarMatrixOfTrace L) ≤ 1 := by
  apply operatorNorm_le_of_bound _ _ (by norm_num)
  intro x
  rw [haarMatrixOfTrace_isometry L hL, one_mul]

theorem inverseHaarMatrix_eq_mul {n : ℕ} (L : List (Fin n × Fin n)) (A : Mat n) :
    inverseHaarMatrix L A = haarMatrixOfTrace L.reverse * A := by
  funext i j
  have h := congrFun (haarMatrixOfTrace_mulVec L.reverse (fun k => A k j)) i
  exact h.symm

def completeForward (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  (terminalTransport D k π).forward * haarMatrixOfTrace (enabledHaarTrace D)

def completeInverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  haarMatrixOfTrace (enabledHaarTrace D).reverse * (terminalTransport D k π).inverse

theorem enabledHaarTrace_order (D : Input) : ∀ ij ∈ enabledHaarTrace D, ij.1 ≠ ij.2 := by
  intro ij hij
  unfold enabledHaarTrace at hij
  split at hij
  · exact ne_of_lt (haarTrace_order hij)
  · simp only [List.not_mem_nil] at hij

theorem complete_transport_inverse (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    completeInverse D k π * completeForward D k π = 1 ∧
    completeForward D k π * completeInverse D k π = 1 := by
  have ht := terminal_common_transport D k π hu
  have hq := haarMatrixOfTrace_inverse (enabledHaarTrace D) (enabledHaarTrace_order D)
  constructor
  · change (_ * _) * (_ * _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (terminalTransport D k π).inverse,
      ht.1, Matrix.one_mul, hq.1]
  · change (_ * _) * (_ * _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (haarMatrixOfTrace (enabledHaarTrace D)),
      hq.2, Matrix.one_mul, ht.2.1]

def matrixPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Mat D.n :=
  completeInverse D k π * physicalRetainedMatrix (terminalState D k π) - physicalHighMatrix (prepare D k π)

def rhsPerturbation (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : Vec D.n :=
  (completeInverse D k π).mulVec (physicalRhs (terminalState D k π)) - physicalRhs (prepare D k π)

/-- The exact actual nearby system, with no asserted bound on its perturbations.
Both equations use literally the same complete forward matrix. -/
theorem actual_common_factorization (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    physicalRetainedMatrix (terminalState D k π) =
      completeForward D k π * (physicalHighMatrix (prepare D k π) + matrixPerturbation D k π) ∧
    physicalRhs (terminalState D k π) =
      (completeForward D k π).mulVec (physicalRhs (prepare D k π) + rhsPerturbation D k π) := by
  have hi := (complete_transport_inverse D k π hu).2
  constructor
  · rw [matrixPerturbation, add_sub_cancel, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  · rw [rhsPerturbation, add_sub_cancel, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

theorem preparedPrefix_diagonalLow (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (preparedPrefix D k π).diagonalLow = 0 := by
  unfold preparedPrefix
  split
  · rw [haarPrefix_diagonalLow]
    rfl
  · rfl

theorem preparedPrefix_retained_eq_high (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    physicalRetainedMatrix (preparedPrefix D k π) = physicalHighMatrix (preparedPrefix D k π) := by
  funext i j
  simp only [physicalRetainedMatrix, physicalHighMatrix, physicalColumn,
    preparedPrefix_diagonalLow, Pi.zero_apply, ite_self, add_zero]

/-- Prefix and suffix defects are joined by the common inverse telescope;
this is the algebraic starting point for the remaining sharp estimates. -/
theorem actual_perturbation_decomposition (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    let Qinv := haarMatrixOfTrace (enabledHaarTrace D).reverse
    matrixPerturbation D k π = Qinv * (terminalTransport D k π).matrixSum +
      (inverseHaarMatrix (enabledHaarTrace D) (physicalHighMatrix (preparedPrefix D k π)) -
        physicalHighMatrix (prepare D k π)) ∧
    rhsPerturbation D k π = Qinv.mulVec (terminalTransport D k π).rhsSum +
      (Qinv.mulVec (physicalRhs (preparedPrefix D k π)) - physicalRhs (prepare D k π)) := by
  have ht := terminal_common_transport D k π hu
  constructor
  · rw [matrixPerturbation, completeInverse, Matrix.mul_assoc, ← ht.2.2.1,
      Matrix.mul_sub, inverseHaarMatrix_eq_mul, preparedPrefix_retained_eq_high]
    abel
  · rw [rhsPerturbation, completeInverse, ← Matrix.mulVec_mulVec, ← ht.2.2.2.1,
      Matrix.mulVec_sub]
    abel

end
end StableQRReconstruction
