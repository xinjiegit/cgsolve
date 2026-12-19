import OpenObligations
import Lean.Util.CollectAxioms

/-! An environment-based inventory, using defining modules rather than name
prefixes. This includes private and generated declarations of every imported
custom module. The audit is a build-time check, not a mathematical axiom.
Passing it says nothing about an endpoint for which no proof exists. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let customModules : Array Name :=
    #[`TheoremTarget, `GeneralTarget, `BinaryRounding, `GridArithmetic, `RoundingSpecification, `ConcreteSolver, `ExecutionFacts, `ScalarProof, `ErrorFreeTransforms, `KernelBounds, `QuotientBound, `StateInvariants, `Triangularity, `HaarStructure, `NormFacts, `CommonMap, `GateFacts, `PhysicalMap, `LocalDefects, `VectorBounds, `DeferredRHS, `HaarWeights, `HaarLocal, `PairEmbedding, `DisjointPairs, `RowPairs, `HaarLevel, `HaarSeed, `HaarSchedule, `HaarPrefixBounds, `CommonTransport, `HaarMatrixTransport, `RhsTransport, `EliminationLocality, `EliminationSchedule, `LayerGrouping, `PairNorms, `EliminationLayer, `LayerRhsGrowth, `LayerMatrices, `LayerRhsTransport, `RhsAllowance, `PreparationGeometry, `PhysicalCharges, `ColumnTransitions, `RankedZeros, `LayerColumns, `ColumnLifetimes, `MatrixTransport, `MatrixAllowance, `MatrixCompletion, `ScalarBudgets, `ScalarDomains, `RhsEnvelope, `ScalarClosure, `SubstitutionTrace, `SubstitutionAccumulation, `SubstitutionResidual, `SubstitutionPerturbation, `FullPerturbation, `GeneralForward, `OpenObligations]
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
    logInfo m!"AUDIT {name}: {axioms.toList}"
  logInfo m!"AUDIT PASSED: {names.size} custom declarations; axioms {union.toList}"
  logInfo "GENERAL-ONLY MATRIX ENDPOINTS AND SCALAR ENDPOINT CHECKED; combined/IEEE/C++ correspondence excluded."

#print axioms StableQRReconstruction.one_order_clean
#print axioms StableQRReconstruction.binaryRN_error
#print axioms StableQRReconstruction.binaryRN_exact
#print axioms StableQRReconstruction.binaryGridWord_scale
#print axioms StableQRReconstruction.binaryRN_word
#print axioms StableQRReconstruction.terminal_weights_positive
#print axioms StableQRReconstruction.concrete_general_all_order_iff
#print axioms StableQRReconstruction.concrete_general_large_order_iff

#print axioms StableQRReconstruction.binaryRN_nearest
#print axioms StableQRReconstruction.binaryRN_monotone
#print axioms StableQRReconstruction.binary_sterbenz
#print axioms StableQRReconstruction.fastSum_exact
#print axioms StableQRReconstruction.product_exact
#print axioms StableQRReconstruction.correct_error
#print axioms StableQRReconstruction.addProduct_error
#print axioms StableQRReconstruction.correctedQuotient_residual
#print axioms StableQRReconstruction.correctedQuotient_two_factors
#print axioms StableQRReconstruction.terminal_diagonal_smallLow
#print axioms StableQRReconstruction.terminal_words
#print axioms StableQRReconstruction.terminal_upper
#print axioms StableQRReconstruction.generalSolution_words
#print axioms StableQRReconstruction.conditionQuantity_lower
#print axioms StableQRReconstruction.largeOrder_internal_domain
#print axioms StableQRReconstruction.largeOrder_binary_edge
#print axioms StableQRReconstruction.generated_energy_bounds
#print axioms StableQRReconstruction.generated_matrix_inverse
#print axioms StableQRReconstruction.generated_operatorNorm_bound
#print axioms StableQRReconstruction.generated_inverse_operatorNorm_bound
#print axioms StableQRReconstruction.generated_product_operatorNorm_bound
#print axioms StableQRReconstruction.generated_fma_column_defect

#print axioms StableQRReconstruction.haarPairs_disjoint
#print axioms StableQRReconstruction.terminal_upper_bypass

#print axioms StableQRReconstruction.binaryGridWord_iff_significand
#print axioms StableQRReconstruction.binaryRN_midpoint

#print axioms StableQRReconstruction.deferred_residual_cancellation
#print axioms StableQRReconstruction.eliminateGate_rhs_cone
#print axioms StableQRReconstruction.eliminateGate_global_rhs_cone
#print axioms StableQRReconstruction.haar_active_root_weight
#print axioms StableQRReconstruction.haarPrefix_eq_joint
#print axioms StableQRReconstruction.preparedPrefix_column_bounds
#print axioms StableQRReconstruction.preparedPrefix_rhs_bounds
#print axioms StableQRReconstruction.preparedPrefix_frobenius_bounds
#print axioms StableQRReconstruction.terminal_common_transport
#print axioms StableQRReconstruction.complete_transport_inverse
#print axioms StableQRReconstruction.eliminateGate_disjoint_commute
#print axioms StableQRReconstruction.terminalState_layers
#print axioms StableQRReconstruction.elimination_layer_rhs_cone
#print axioms StableQRReconstruction.actual_rhs_high_low_growth
#print axioms StableQRReconstruction.layer_matrices_norm
#print axioms StableQRReconstruction.layer_rhs_transport_bound
#print axioms StableQRReconstruction.layered_rhs_allowance
#print axioms StableQRReconstruction.layered_common_factorization
#print axioms StableQRReconstruction.terminal_normalized_rhs_exact

#print axioms StableQRReconstruction.prepared_inverse_left
#print axioms StableQRReconstruction.prepared_inverse_right
#print axioms StableQRReconstruction.prepared_conditionQuantity
#print axioms StableQRReconstruction.generalSolution_prepared_relative_error
#print axioms StableQRReconstruction.original_rhs_allowance_allOrder
#print axioms StableQRReconstruction.original_rhs_allowance_largeOrder

#print axioms StableQRReconstruction.exact_solution_norm_pos

#print axioms StableQRReconstruction.pivot_charge_quadrature
#print axioms StableQRReconstruction.victim_charge_quadrature

#print axioms StableQRReconstruction.generated_pivot_defect
#print axioms StableQRReconstruction.generated_diagonal_defect
#print axioms StableQRReconstruction.eliminateGate_column_pair_bound
#print axioms StableQRReconstruction.layerState_reached_zero
#print axioms StableQRReconstruction.elimination_layer_column_bound
#print axioms StableQRReconstruction.matrixCharge_sum
#print axioms StableQRReconstruction.matrix_charge_budget
#print axioms StableQRReconstruction.layer_column_transport_bound
#print axioms StableQRReconstruction.layered_matrix_allowance
#print axioms StableQRReconstruction.layered_matrix_coupled_growth
#print axioms StableQRReconstruction.matrix_rational_envelope
#print axioms StableQRReconstruction.rhs_rational_envelope
#print axioms StableQRReconstruction.endpoint_joint_allowance
#print axioms StableQRReconstruction.terminal_completed_allOrder
#print axioms StableQRReconstruction.terminal_completed_largeOrder
#print axioms StableQRReconstruction.substitutionFinal_replay
#print axioms StableQRReconstruction.substitution_row_accumulator
#print axioms StableQRReconstruction.terminal_substitution_perturbation
#print axioms StableQRReconstruction.actual_prepared_perturbation_allOrder
#print axioms StableQRReconstruction.general_all_order_coefficient_four
#print axioms StableQRReconstruction.general_coefficient_four
#print axioms StableQRReconstruction.OpenObligations.generalAllOrder_proved
#print axioms StableQRReconstruction.OpenObligations.generalLargeOrder_proved
