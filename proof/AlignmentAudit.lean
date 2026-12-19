import Audit
import OriginalBackward
import ManuscriptSign
import ManuscriptScalar
import AlignmentNonvacuity
import OrderedBlocked
import FirstOrder
import Lean.Util.CollectAxioms

/-! Additive declaration audit for the alignment modules.

The original Audit/check.py files remain unchanged. The inventory/check logic
below is copied from Audit, with only the defining-module list and log labels
changed. Original Audit covers the previous mathematical modules; this audit
covers all declarations (including private/generated ones) of the new
mathematical modules, including the blocked-evaluation module OrderedBlocked and the first-order corollary module FirstOrder, without a name-prefix exemption.

Every old/new endpoint and the underlying input/program/witness definitions
are also printed below so the complete premises can be inspected. The
standard-axiom allowlist does not allow a backward or successful-run axiom.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let customModules : Array Name :=
    #[`OriginalBackward, `ManuscriptSign, `ManuscriptScalar, `AlignmentNonvacuity, `OrderedBlocked, `FirstOrder]
  for moduleName in customModules do
    unless env.header.moduleNames.contains moduleName do
      throwError "Missing custom module from audit environment: {moduleName}"
  let allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if customModules.contains env.header.moduleNames[idx.toNat]! then
        names := names.push name
  names := names.qsort Name.lt
  let mut union : Array Name := #[]
  for name in names do
    let some info := env.find? name | throwError "Missing audited declaration {name}"
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial custom declaration: {name}"
    if info matches .axiomInfo _ then
      throwError "Custom axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unapproved axiom {ax}, dependency of {name}"
      unless union.contains ax do union := union.push ax
    logInfo m!"ALIGNMENT AUDIT {name}: {axioms.toList}"
  logInfo m!"ALIGNMENT AUDIT PASSED: {names.size} custom declarations; axioms {union.toList}"
  logInfo "ALL NEW MATHEMATICAL MODULES CHECKED; unchanged original Audit checks the old modules. Native IEEE/C++/SIMD correspondence is excluded."


set_option pp.fullNames true
set_option pp.proofs false

-- Expand the old interface and actual rounded program, not only theorem aliases.
#print StableQRReconstruction.Input
#print StableQRReconstruction.Input.u
#print StableQRReconstruction.BinaryGridWord
#print StableQRReconstruction.conditionQuantity
#print StableQRReconstruction.concreteProgram
#print StableQRReconstruction.concreteGeneralProgram
#print StableQRReconstruction.GeneralProgram
#print StableQRReconstruction.generalCompletionAndBound
#print StableQRReconstruction.generalLargeOrderStatement
#print StableQRReconstruction.generalAllOrderStatement
#print StableQRReconstruction.completionAndBound
#print StableQRReconstruction.largeOrderStatement
#print StableQRReconstruction.allOrderStatement
#print StableQRReconstruction.general_coefficient_four_statement
#print StableQRReconstruction.general_all_order_coefficient_four_statement
#print StableQRReconstruction.one_order_clean_statement
#print StableQRReconstruction.binaryRN
#print StableQRReconstruction.wordFMA
#print StableQRReconstruction.fastSum
#print StableQRReconstruction.product
#print StableQRReconstruction.correct
#print StableQRReconstruction.deferredCorrect
#print StableQRReconstruction.addProduct
#print StableQRReconstruction.correctedQuotient
#print StableQRReconstruction.prepare
#print StableQRReconstruction.generate
#print StableQRReconstruction.maintainWeight
#print StableQRReconstruction.eliminateGate
#print StableQRReconstruction.haarTrace
#print StableQRReconstruction.haarPrefix
#print StableQRReconstruction.terminalState
#print StableQRReconstruction.virtualR
#print StableQRReconstruction.terminalCompleted
#print StableQRReconstruction.substitutionStep
#print StableQRReconstruction.triangularSolve
#print StableQRReconstruction.generalSolution
#print StableQRReconstruction.scalarSolve
#print StableQRReconstruction.transportedSubstitutionCorrection
#print StableQRReconstruction.totalMatrixPerturbation
#print StableQRReconstruction.originalRhsPerturbation
#print StableQRReconstruction.totalMatrixAllowance
#print StableQRReconstruction.rhsAllowance
#print StableQRReconstruction.substitutionAllowance
#print StableQRReconstruction.envelopeA
#print StableQRReconstruction.envelopeB
#print StableQRReconstruction.enabledHaarDepth
#print StableQRReconstruction.general_coefficient_four
#print StableQRReconstruction.general_all_order_coefficient_four
#print StableQRReconstruction.one_order_clean
#print StableQRReconstruction.scalar_relative_error
#print StableQRReconstruction.actual_prepared_perturbation_allOrder
#print StableQRReconstruction.terminal_substitution_perturbation
#print StableQRReconstruction.substitution_row_residual

-- Every explicitly named new definition/theorem is exposed and axiom-inspected.
#print StableQRReconstruction.restorePreparedMatrixPerturbation
#print StableQRReconstruction.originalTotalMatrixPerturbation
#print StableQRReconstruction.originalTotalMatrixPerturbation_apply
#print StableQRReconstruction.originalRhsPerturbation_apply
#print StableQRReconstruction.restore_prepared_perturbed_equation
#print StableQRReconstruction.originalTotalMatrixPerturbation_norm
#print StableQRReconstruction.actual_original_perturbation_allOrder
#print StableQRReconstruction.actual_original_perturbation_largeOrder
#print StableQRReconstruction.actual_original_backward_error_allOrder
#print StableQRReconstruction.actual_original_backward_error_largeOrder
#print StableQRReconstruction.general_original_forward_allOrder
#print StableQRReconstruction.general_original_forward_largeOrder
#print StableQRReconstruction.manuscriptSign
#print StableQRReconstruction.manuscriptSign_zero
#print StableQRReconstruction.manuscriptSign_of_pos
#print StableQRReconstruction.manuscriptSign_of_neg
#print StableQRReconstruction.manuscriptSign_abs_le_one
#print StableQRReconstruction.manuscriptSign_mul
#print StableQRReconstruction.manuscriptResidualCorrection
#print StableQRReconstruction.manuscriptResidualCorrection_eq_masked
#print StableQRReconstruction.manuscriptResidualCorrection_mulVec_eq
#print StableQRReconstruction.manuscriptResidualCorrection_properties
#print StableQRReconstruction.manuscriptResidualCorrection_zero_rowMass
#print StableQRReconstruction.manuscriptResidualCorrection_zero
#print StableQRReconstruction.terminalManuscriptSubstitutionCorrection
#print StableQRReconstruction.terminal_manuscript_substitution_perturbation
#print StableQRReconstruction.terminal_manuscript_substitution_perturbation_allOrder
#print StableQRReconstruction.terminal_manuscript_substitution_perturbation_largeOrder
#print StableQRReconstruction.ManuscriptCase
#print StableQRReconstruction.ManuscriptCase.order
#print StableQRReconstruction.manuscriptSolve
#print StableQRReconstruction.manuscriptSolve_matrix
#print StableQRReconstruction.manuscriptSolve_scalar
#print StableQRReconstruction.manuscriptSolve_scalar_eq_rounded_division
#print StableQRReconstruction.manuscript_scalar_preparation
#print StableQRReconstruction.manuscript_scalar_restoration
#print StableQRReconstruction.manuscriptSolve_scalar_skip_independent
#print StableQRReconstruction.manuscript_scalar_euclideanNorm
#print StableQRReconstruction.manuscript_scalar_relative_error
#print StableQRReconstruction.manuscript_scalar_relative_error_norm
#print StableQRReconstruction.manuscript_one_order_clean
#print StableQRReconstruction.manuscript_one_order_clean_norm
#print StableQRReconstruction.manuscript_one_order_clean_prepared
#print StableQRReconstruction.manuscript_order_positive
#print StableQRReconstruction.manuscript_matrix_all_order_coefficient_four
#print StableQRReconstruction.manuscript_matrix_coefficient_four

-- Old endpoint axiom regressions, in addition to original Audit.
#print axioms StableQRReconstruction.general_coefficient_four
#print axioms StableQRReconstruction.general_all_order_coefficient_four
#print axioms StableQRReconstruction.one_order_clean
#print axioms StableQRReconstruction.scalar_relative_error
#print axioms StableQRReconstruction.actual_prepared_perturbation_allOrder
#print axioms StableQRReconstruction.terminal_substitution_perturbation
#print axioms StableQRReconstruction.substitution_row_residual
#print axioms StableQRReconstruction.restorePreparedMatrixPerturbation
#print axioms StableQRReconstruction.originalTotalMatrixPerturbation
#print axioms StableQRReconstruction.originalTotalMatrixPerturbation_apply
#print axioms StableQRReconstruction.originalRhsPerturbation_apply
#print axioms StableQRReconstruction.restore_prepared_perturbed_equation
#print axioms StableQRReconstruction.originalTotalMatrixPerturbation_norm
#print axioms StableQRReconstruction.actual_original_perturbation_allOrder
#print axioms StableQRReconstruction.actual_original_perturbation_largeOrder
#print axioms StableQRReconstruction.actual_original_backward_error_allOrder
#print axioms StableQRReconstruction.actual_original_backward_error_largeOrder
#print axioms StableQRReconstruction.general_original_forward_allOrder
#print axioms StableQRReconstruction.general_original_forward_largeOrder
#print axioms StableQRReconstruction.manuscriptSign
#print axioms StableQRReconstruction.manuscriptSign_zero
#print axioms StableQRReconstruction.manuscriptSign_of_pos
#print axioms StableQRReconstruction.manuscriptSign_of_neg
#print axioms StableQRReconstruction.manuscriptSign_abs_le_one
#print axioms StableQRReconstruction.manuscriptSign_mul
#print axioms StableQRReconstruction.manuscriptResidualCorrection
#print axioms StableQRReconstruction.manuscriptResidualCorrection_eq_masked
#print axioms StableQRReconstruction.manuscriptResidualCorrection_mulVec_eq
#print axioms StableQRReconstruction.manuscriptResidualCorrection_properties
#print axioms StableQRReconstruction.manuscriptResidualCorrection_zero_rowMass
#print axioms StableQRReconstruction.manuscriptResidualCorrection_zero
#print axioms StableQRReconstruction.terminalManuscriptSubstitutionCorrection
#print axioms StableQRReconstruction.terminal_manuscript_substitution_perturbation
#print axioms StableQRReconstruction.terminal_manuscript_substitution_perturbation_allOrder
#print axioms StableQRReconstruction.terminal_manuscript_substitution_perturbation_largeOrder
#print axioms StableQRReconstruction.ManuscriptCase
#print axioms StableQRReconstruction.ManuscriptCase.order
#print axioms StableQRReconstruction.manuscriptSolve
#print axioms StableQRReconstruction.manuscriptSolve_matrix
#print axioms StableQRReconstruction.manuscriptSolve_scalar
#print axioms StableQRReconstruction.manuscriptSolve_scalar_eq_rounded_division
#print axioms StableQRReconstruction.manuscript_scalar_preparation
#print axioms StableQRReconstruction.manuscript_scalar_restoration
#print axioms StableQRReconstruction.manuscriptSolve_scalar_skip_independent
#print axioms StableQRReconstruction.manuscript_scalar_euclideanNorm
#print axioms StableQRReconstruction.manuscript_scalar_relative_error
#print axioms StableQRReconstruction.manuscript_scalar_relative_error_norm
#print axioms StableQRReconstruction.manuscript_one_order_clean
#print axioms StableQRReconstruction.manuscript_one_order_clean_norm
#print axioms StableQRReconstruction.manuscript_one_order_clean_prepared
#print axioms StableQRReconstruction.manuscript_order_positive
#print axioms StableQRReconstruction.manuscript_matrix_all_order_coefficient_four
#print axioms StableQRReconstruction.manuscript_matrix_coefficient_four

-- Elaboration checks of the fully expanded old matrix interfaces. No opaque
-- completion/valid-run predicate remains in these printed conclusions.
open StableQRReconstruction in
#check (show ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (B : Mat D.n),
    D.A * B = 1 → B * D.A = 1 → D.b ≠ 0 → 32 ≤ D.n →
    4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A) < 1 →
    ∃ _hu12 : D.u ≤ 1 / 12,
      (∀ i, virtualR (terminalState D k π) i i ≠ 0 ∧
        (terminalState D k π).high i i ≠ 0) ∧
      euclideanNorm (generalSolution D k π σ - B.mulVec D.b) /
        euclideanNorm (B.mulVec D.b) ≤
        (4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A)) /
          (1 - 4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A))
  from general_coefficient_four)

open StableQRReconstruction in
#check (show ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (B : Mat D.n),
    D.A * B = 1 → B * D.A = 1 → D.b ≠ 0 → D.u ≤ 1 / 1024 →
    4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A) < 1 →
    ∃ _hu12 : D.u ≤ 1 / 12,
      (∀ i, virtualR (terminalState D k π) i i ≠ 0 ∧
        (terminalState D k π).high i i ≠ 0) ∧
      euclideanNorm (generalSolution D k π σ - B.mulVec D.b) /
        euclideanNorm (B.mulVec D.b) ≤
        (4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A)) /
          (1 - 4 * (D.n : ℝ) * D.u * (operatorNorm B * frobeniusNorm D.A))
  from general_all_order_coefficient_four)

open StableQRReconstruction in
#check (show ∀ (p : ℕ) (a b : ℝ) (σ : SkipZero),
    a ≠ 0 → b ≠ 0 → BinaryGridWord p b → 4 * binaryUnitRoundoff p < 1 →
    |scalarSolve p a b σ - b / a| / |b / a| ≤
      (4 * binaryUnitRoundoff p) / (1 - 4 * binaryUnitRoundoff p)
  from one_order_clean)

-- Concrete actual-endpoint nonvacuity instances, not assumed run certificates.
#print StableQRReconstruction.ManuscriptExamples.identity_frobenius_square
#print axioms StableQRReconstruction.ManuscriptExamples.identity_frobenius_square
#print StableQRReconstruction.ManuscriptExamples.identity_condition_bound
#print axioms StableQRReconstruction.ManuscriptExamples.identity_condition_bound
#print StableQRReconstruction.ManuscriptExamples.identity_unit_roundoff
#print axioms StableQRReconstruction.ManuscriptExamples.identity_unit_roundoff
#print StableQRReconstruction.ManuscriptExamples.identity_precision_cap
#print axioms StableQRReconstruction.ManuscriptExamples.identity_precision_cap
#print StableQRReconstruction.ManuscriptExamples.identity_smallness
#print axioms StableQRReconstruction.ManuscriptExamples.identity_smallness
#print StableQRReconstruction.ManuscriptExamples.identity_nonzero_rhs
#print axioms StableQRReconstruction.ManuscriptExamples.identity_nonzero_rhs
#print StableQRReconstruction.ManuscriptExamples.identity_inverse_left
#print axioms StableQRReconstruction.ManuscriptExamples.identity_inverse_left
#print StableQRReconstruction.ManuscriptExamples.identity_inverse_right
#print axioms StableQRReconstruction.ManuscriptExamples.identity_inverse_right
#print StableQRReconstruction.ManuscriptExamples.identity_original_backward_allOrder
#print axioms StableQRReconstruction.ManuscriptExamples.identity_original_backward_allOrder
#print StableQRReconstruction.ManuscriptExamples.identity_original_backward_largeOrder
#print axioms StableQRReconstruction.ManuscriptExamples.identity_original_backward_largeOrder
#print StableQRReconstruction.ManuscriptExamples.identity_original_forward_allOrder
#print axioms StableQRReconstruction.ManuscriptExamples.identity_original_forward_allOrder
#print StableQRReconstruction.ManuscriptExamples.identity_original_forward_largeOrder
#print axioms StableQRReconstruction.ManuscriptExamples.identity_original_forward_largeOrder
#print StableQRReconstruction.ManuscriptExamples.identity_piecewise_matrix
#print axioms StableQRReconstruction.ManuscriptExamples.identity_piecewise_matrix
#print StableQRReconstruction.ManuscriptExamples.scalar_identity_sharp
#print axioms StableQRReconstruction.ManuscriptExamples.scalar_identity_sharp
#print StableQRReconstruction.ManuscriptExamples.scalar_identity_coefficient_four
#print axioms StableQRReconstruction.ManuscriptExamples.scalar_identity_coefficient_four

-- Exact one-dimensional inverse/operator/Frobenius identification.
#print StableQRReconstruction.manuscriptScalarMatrix
#print axioms StableQRReconstruction.manuscriptScalarMatrix
#print StableQRReconstruction.manuscript_scalar_matrix_frobenius
#print axioms StableQRReconstruction.manuscript_scalar_matrix_frobenius
#print StableQRReconstruction.manuscript_scalar_matrix_operator
#print axioms StableQRReconstruction.manuscript_scalar_matrix_operator
#print StableQRReconstruction.manuscript_scalar_matrix_inverse
#print axioms StableQRReconstruction.manuscript_scalar_matrix_inverse
#print StableQRReconstruction.manuscript_scalar_inverse_solution
#print axioms StableQRReconstruction.manuscript_scalar_inverse_solution
#print StableQRReconstruction.manuscript_scalar_condition_eq_one
#print axioms StableQRReconstruction.manuscript_scalar_condition_eq_one
#print StableQRReconstruction.manuscript_scalar_paper_coefficient_four
#print axioms StableQRReconstruction.manuscript_scalar_paper_coefficient_four

-- Blocked evaluation (Remark rem:blocked): equality with the concrete program and its bounds.
#print StableQRReconstruction.Blocked.orderedBlockedProgram
#print axioms StableQRReconstruction.Blocked.orderedBlockedProgram
#print StableQRReconstruction.Blocked.blockedTerminal_eq
#print axioms StableQRReconstruction.Blocked.blockedTerminal_eq
#print StableQRReconstruction.Blocked.blockedSolution_eq
#print axioms StableQRReconstruction.Blocked.blockedSolution_eq
#print StableQRReconstruction.Blocked.orderedBlockedProgram_eq
#print axioms StableQRReconstruction.Blocked.orderedBlockedProgram_eq
#print StableQRReconstruction.Blocked.ordered_blocked_all_order_coefficient_four
#print axioms StableQRReconstruction.Blocked.ordered_blocked_all_order_coefficient_four
#print StableQRReconstruction.Blocked.ordered_blocked_coefficient_four
#print axioms StableQRReconstruction.Blocked.ordered_blocked_coefficient_four
#print StableQRReconstruction.Blocked.ordered_blocked_actual_perturbation
#print axioms StableQRReconstruction.Blocked.ordered_blocked_actual_perturbation
#print StableQRReconstruction.Blocked.binary32_blocked_bound
#print axioms StableQRReconstruction.Blocked.binary32_blocked_bound
#print StableQRReconstruction.Blocked.binary64_blocked_bound
#print axioms StableQRReconstruction.Blocked.binary64_blocked_bound
#print StableQRReconstruction.firstOrder_scalar
#print StableQRReconstruction.general_original_forward_firstOrder
#print axioms StableQRReconstruction.general_original_forward_firstOrder
#print StableQRReconstruction.general_original_forward_firstOrder_three
#print axioms StableQRReconstruction.general_original_forward_firstOrder_three
