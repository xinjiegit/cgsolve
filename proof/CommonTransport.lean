import HaarPrefixBounds

/-! Exact embedding and one common inverse transport for actual execution.
The matrices and defects are observations of the rounded states, not solver
operations and not imported stability contracts. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

def embeddedMatrix {n : ℕ} (ij : Fin n × Fin n) (M : Mat 2) : Mat n :=
  fun i => if i = ij.1 then Pi.single ij.1 (M 0 0) + Pi.single ij.2 (M 0 1)
    else if i = ij.2 then Pi.single ij.1 (M 1 0) + Pi.single ij.2 (M 1 1)
    else Pi.single i 1

theorem embeddedMatrix_mulVec {n : ℕ} (ij : Fin n × Fin n) (M : Mat 2) (x : Vec n) :
    (embeddedMatrix ij M).mulVec x = pairAction M.mulVec ij x := by
  funext i
  by_cases h1 : i = ij.1
  · subst i
    simp [Matrix.mulVec, embeddedMatrix, pairAction, replacePair, restrictPair,
      dotProduct, Fin.sum_univ_two, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  by_cases h2 : i = ij.2
  · subst i
    simp [Matrix.mulVec, embeddedMatrix, h1, pairAction, replacePair, restrictPair,
      dotProduct, Fin.sum_univ_two, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  simp [Matrix.mulVec, embeddedMatrix, h1, h2, pairAction, replacePair, single_dotProduct]

theorem embeddedMatrix_inverse {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (M N : Mat 2) (hNM : N * M = 1) (hMN : M * N = 1) :
    embeddedMatrix ij N * embeddedMatrix ij M = 1 ∧
    embeddedMatrix ij M * embeddedMatrix ij N = 1 := by
  have hleft (x : Vec 2) : N.mulVec (M.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have hright (x : Vec 2) : M.mulVec (N.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, embeddedMatrix_mulVec, embeddedMatrix_mulVec, Matrix.one_mulVec]
    exact pairAction_inverse M.mulVec N.mulVec hleft ij hne _
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, embeddedMatrix_mulVec, embeddedMatrix_mulVec, Matrix.one_mulVec]
    exact pairAction_inverse N.mulVec M.mulVec hright ij hne _

theorem restrictPair_sq_le {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2) (x : Vec n) :
    euclideanNorm (restrictPair ij x) ^ 2 ≤ euclideanNorm x ^ 2 := by
  have he := replacePair_sq ij hne x 0
  rw [euclideanNorm_zero] at he
  nlinarith only [he, sq_nonneg (euclideanNorm (replacePair ij x 0))]

theorem embeddedMatrix_operatorNorm_le {n : ℕ} (ij : Fin n × Fin n) (hne : ij.1 ≠ ij.2)
    (M : Mat 2) (c : ℝ) (hc : 1 ≤ c) (hM : operatorNorm M ≤ c) :
    operatorNorm (embeddedMatrix ij M) ≤ c := by
  have hc0 : 0 ≤ c := by linarith
  apply operatorNorm_le_of_bound _ _ hc0
  intro x
  have hloc := (mulVec_norm_le M (restrictPair ij x)).trans
    (mul_le_mul_of_nonneg_right hM (euclideanNorm_nonneg _))
  have hsq := (sq_le_sq₀ (euclideanNorm_nonneg _)
    (mul_nonneg hc0 (euclideanNorm_nonneg _))).mpr hloc
  rw [mul_pow] at hsq
  rw [embeddedMatrix_mulVec]
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg hc0 (euclideanNorm_nonneg _))).mp
  rw [pairAction, replacePair_sq ij hne, mul_pow]
  have hdiff := restrictPair_sq_le ij hne x
  have hprod := mul_nonneg (show 0 ≤ c ^ 2 - 1 by nlinarith)
    (show 0 ≤ euclideanNorm x ^ 2 - euclideanNorm (restrictPair ij x) ^ 2 by linarith)
  nlinarith only [hsq, hprod]

def executionRecord {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : GateRecord :=
  generate p ct cb (s.high ij.1 ij.1) (s.diagonalLow ij.1) (s.high ij.2 ij.1)
    (s.weight ij.1) (s.weight ij.2)

def executionMatrix {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : Mat n :=
  embeddedMatrix ij (physicalMatrix (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2))

def executionInverse {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : Mat n :=
  embeddedMatrix ij (physicalInverseMatrix (executionRecord p ct cb s ij) (s.weight ij.1) (s.weight ij.2))

theorem execution_matrix_inverse {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (ij : Fin n × Fin n) (hij : ij.1 < ij.2) :
    executionInverse p ct cb s ij * executionMatrix p ct cb s ij = 1 ∧
    executionMatrix p ct cb s ij * executionInverse p ct cb s ij = 1 := by
  have h := generated_matrix_inverse p hu ct cb (s.high ij.1 ij.1) (s.diagonalLow ij.1)
    (s.high ij.2 ij.1) (s.weight ij.1) (s.weight ij.2) (hs _) (hs _)
  exact embeddedMatrix_inverse ij (ne_of_lt hij) _ _ h.1 h.2

theorem execution_operatorNorm_bounds {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (hs : PositiveWeights s)
    (ij : Fin n × Fin n) (hij : ij.1 < ij.2) :
    operatorNorm (executionMatrix p ct cb s ij) ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 ∧
    operatorNorm (executionInverse p ct cb s ij) ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 := by
  have hu0 := (binaryUnitRoundoff_pos p).le
  have hau : 1 ≤ 1 / (1 - binaryUnitRoundoff p) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith
  exact ⟨embeddedMatrix_operatorNorm_le ij (ne_of_lt hij) _ _ hau
    (generated_operatorNorm_bound p hu ct cb _ _ _ _ _ (hs _) (hs _)),
    embeddedMatrix_operatorNorm_le ij (ne_of_lt hij) _ _ hau
    (generated_inverse_operatorNorm_bound p hu ct cb _ _ _ _ _ (hs _) (hs _))⟩

/-- The retained diagonal is included before physical normalization. -/
def physicalRetainedMatrix {n : ℕ} (s : SolverState n) : Mat n :=
  fun i j => (s.high i j + if i = j then s.diagonalLow i else 0) / Real.sqrt (s.weight i)

def actualMatrixDefect {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : Mat n :=
  physicalRetainedMatrix (eliminateGate p ct cb s ij) - executionMatrix p ct cb s ij * physicalRetainedMatrix s

def actualRhsDefect {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ij : Fin n × Fin n) : Vec n :=
  physicalRhs (eliminateGate p ct cb s ij) - (executionMatrix p ct cb s ij).mulVec (physicalRhs s)

structure TransportObservation (n : ℕ) where
  state : SolverState n
  forward : Mat n
  inverse : Mat n
  matrixSum : Mat n
  rhsSum : Vec n

def observeTransportStep {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (v : TransportObservation n) (ij : Fin n × Fin n) : TransportObservation n :=
  let M := executionMatrix p ct cb v.state ij
  let N := executionInverse p ct cb v.state ij
  let U := v.inverse * N
  ⟨eliminateGate p ct cb v.state ij, M * v.forward, U,
    v.matrixSum + U * actualMatrixDefect p ct cb v.state ij,
    v.rhsSum + U.mulVec (actualRhsDefect p ct cb v.state ij)⟩

def initialTransport {n : ℕ} (s : SolverState n) : TransportObservation n := ⟨s, 1, 1, 0, 0⟩

def observeTransport {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (s : SolverState n) : TransportObservation n :=
  L.foldl (observeTransportStep p ct cb) (initialTransport s)

/-- Data only: exact identities proved from each reached matrix and RHS
transition. No norm bound, completion or backward-error estimate is a field. -/
def TransportInvariant {n : ℕ} (s : SolverState n) (v : TransportObservation n) : Prop :=
  PositiveWeights v.state ∧ v.inverse * v.forward = 1 ∧ v.forward * v.inverse = 1 ∧
  v.inverse * physicalRetainedMatrix v.state - physicalRetainedMatrix s = v.matrixSum ∧
  v.inverse.mulVec (physicalRhs v.state) - physicalRhs s = v.rhsSum

theorem initialTransport_invariant {n : ℕ} (s : SolverState n) (hs : PositiveWeights s) :
    TransportInvariant s (initialTransport s) := by
  simp only [TransportInvariant, initialTransport, Matrix.one_mul, Matrix.one_mulVec, sub_self]
  exact ⟨hs, True.intro, True.intro, True.intro, True.intro⟩

theorem observeTransportStep_invariant {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (s : SolverState n) (v : TransportObservation n)
    (hv : TransportInvariant s v) (ij : Fin n × Fin n) (hij : ij.1 < ij.2) :
    TransportInvariant s (observeTransportStep p ct cb v ij) := by
  have hMN := execution_matrix_inverse p hu ct cb v.state hv.1 ij hij
  have hforward : v.inverse * executionInverse p ct cb v.state ij *
      (executionMatrix p ct cb v.state ij * v.forward) = 1 := by
    calc
      _ = v.inverse * (executionInverse p ct cb v.state ij * executionMatrix p ct cb v.state ij) * v.forward := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMN.1, Matrix.mul_one, hv.2.1]
  have hback : executionMatrix p ct cb v.state ij * v.forward *
      (v.inverse * executionInverse p ct cb v.state ij) = 1 := by
    calc
      _ = executionMatrix p ct cb v.state ij * (v.forward * v.inverse) * executionInverse p ct cb v.state ij := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hv.2.2.1, Matrix.mul_one, hMN.2]
  have hcancel : (v.inverse * executionInverse p ct cb v.state ij) * executionMatrix p ct cb v.state ij = v.inverse := by
    rw [Matrix.mul_assoc, hMN.1, Matrix.mul_one]
  refine ⟨eliminateGate_positive p hu ct cb v.state hv.1 ij, hforward, hback, ?_, ?_⟩
  · change _ = v.matrixSum + (v.inverse * executionInverse p ct cb v.state ij) * _
    rw [actualMatrixDefect, Matrix.mul_sub, ← Matrix.mul_assoc, hcancel, ← hv.2.2.2.1]
    dsimp only [observeTransportStep]
    abel
  · change _ = v.rhsSum + (v.inverse * executionInverse p ct cb v.state ij).mulVec _
    rw [actualRhsDefect, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hcancel, ← hv.2.2.2.2]
    dsimp only [observeTransportStep]
    abel

theorem observeTransport_state {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ)
    (L : List (Fin n × Fin n)) (s : SolverState n) :
    (observeTransport p ct cb L s).state = L.foldl (eliminateGate p ct cb) s := by
  have hgen (L : List (Fin n × Fin n)) (v : TransportObservation n) :
      (L.foldl (observeTransportStep p ct cb) v).state = L.foldl (eliminateGate p ct cb) v.state := by
    induction L generalizing v with
    | nil => rfl
    | cons ij L ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl
  exact hgen L (initialTransport s)

theorem observeTransport_invariant {n : ℕ} (p : ℕ) (hu : binaryUnitRoundoff p < 1)
    (ct cb : ℝ → ℤ) (L : List (Fin n × Fin n)) (hL : ∀ ij ∈ L, ij.1 < ij.2)
    (s : SolverState n) (hs : PositiveWeights s) :
    TransportInvariant s (observeTransport p ct cb L s) := by
  apply fold_preserves_of_mem (TransportInvariant s) (observeTransportStep p ct cb) L _
    (initialTransport s) (initialTransport_invariant s hs)
  intro v ij hij hv
  exact observeTransportStep_invariant p hu ct cb s v hv ij (hL ij hij)

theorem preparedPrefix_positive (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) : PositiveWeights (preparedPrefix D k π) := by
  have hs : PositiveWeights (prepare D k π) := fun _ => by norm_num [prepare]
  unfold preparedPrefix
  split
  · exact haarPrefix_positive (D.q + 2) hu _ hs
  · exact hs

def terminalTransport (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : TransportObservation D.n :=
  observeTransport (D.q + 2) D.ct D.cb (eliminationTrace D.n) (preparedPrefix D k π)

theorem terminalTransport_state (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) :
    (terminalTransport D k π).state = terminalState D k π := by
  rw [terminalTransport, observeTransport_state]
  rfl

theorem terminalTransport_invariant (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) : TransportInvariant (preparedPrefix D k π) (terminalTransport D k π) :=
  observeTransport_invariant (D.q + 2) hu D.ct D.cb _
    (fun _ h => eliminationTrace_order h) _ (preparedPrefix_positive D k π hu)

/-- Exact common transport of the actual retained factor and represented RHS.
The defect sums are defined by the actual consecutive-state differences above.
Their sharp global norm estimates remain separate proof obligations. -/
theorem terminal_common_transport (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n))
    (hu : D.u < 1) :
    let v := terminalTransport D k π
    v.inverse * v.forward = 1 ∧ v.forward * v.inverse = 1 ∧
    v.inverse * physicalRetainedMatrix (terminalState D k π) -
      physicalRetainedMatrix (preparedPrefix D k π) = v.matrixSum ∧
    v.inverse.mulVec (physicalRhs (terminalState D k π)) -
      physicalRhs (preparedPrefix D k π) = v.rhsSum ∧
    physicalRetainedMatrix (terminalState D k π) =
      v.forward * (physicalRetainedMatrix (preparedPrefix D k π) + v.matrixSum) ∧
    physicalRhs (terminalState D k π) =
      v.forward.mulVec (physicalRhs (preparedPrefix D k π) + v.rhsSum) := by
  have hv := terminalTransport_invariant D k π hu
  rw [TransportInvariant, terminalTransport_state] at hv
  refine ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, ?_, ?_⟩
  · rw [← hv.2.2.2.1, add_sub_cancel, ← Matrix.mul_assoc, hv.2.2.1, Matrix.one_mul]
  · rw [← hv.2.2.2.2, add_sub_cancel, Matrix.mulVec_mulVec, hv.2.2.1, Matrix.one_mulVec]

end
end StableQRReconstruction
