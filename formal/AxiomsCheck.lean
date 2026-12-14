import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanSphincs.qrom_standardUsers_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_standardUsers_lt_half

/-- info: 'leanSphincs.qrom_standardUsers_refined_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_standardUsers_refined_lt_half

/-- info: 'leanSphincs.qrom_standardUsers_refined_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_standardUsers_refined_bound

/-- info: 'leanSphincs.qrom_standardUsers_profile_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_standardUsers_profile_lt_half

/-- info: 'leanSphincs.qrom_automatedUsers_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_automatedUsers_lt_half

/-- info: 'leanSphincs.qrom_automatedUsers_refined_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_automatedUsers_refined_lt_half

/-- info: 'leanSphincs.qrom_automatedUsers_refined_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_automatedUsers_refined_bound

/-- info: 'leanSphincs.qrom_automatedUsers_profile_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrom_automatedUsers_profile_lt_half

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.ByteQrom.standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_le

/-- info: 'leanSphincs.ByteQrom.standard_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_refined

/-- info: 'leanSphincs.ByteQrom.standard_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_lt_half

/-- info: 'leanSphincs.ByteQrom.standard_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_64

/-- info: 'leanSphincs.ByteQrom.automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_le

/-- info: 'leanSphincs.ByteQrom.automated_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_refined

/-- info: 'leanSphincs.ByteQrom.automated_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_lt_half

/-- info: 'leanSphincs.ByteQrom.automated_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_64

/-- info: 'AllowedTable.Parallel.lanes_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AllowedTable.Parallel.lanes_trace_le

/-- info: 'leanSphincs.QuantumProof.Batch.event_le_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.Batch.event_le_of_fixed

/-- info: 'leanSphincs.QuantumProof.Batch.structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.Batch.structural

/-- info: 'leanSphincs.ByteQrom.RoundReplay.planted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.RoundReplay.planted

/-- info: 'leanSphincs.ByteQrom.Parallel.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.Parallel.compare

/-- info: 'leanSphincs.ByteQrom.Parallel.standard_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.Parallel.standard_of_fixed

/-- info: 'leanSphincs.ByteQrom.Parallel.automated_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.Parallel.automated_of_fixed

/-- info: 'leanSphincs.ByteQrom.Parallel.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.Parallel.fixed

/-- info: 'leanSphincs.ByteQrom.standard_parallel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_parallel_le

/-- info: 'leanSphincs.ByteQrom.standard_combined_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_combined_le

/-- info: 'leanSphincs.ByteQrom.standard_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_work80_depth40

/-- info: 'leanSphincs.ByteQrom.standard_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_work80_depth59

/-- info: 'leanSphincs.ByteQrom.automated_parallel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_parallel_le

/-- info: 'leanSphincs.ByteQrom.automated_combined_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_combined_le

/-- info: 'leanSphincs.ByteQrom.automated_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_work80_depth40

/-- info: 'leanSphincs.ByteQrom.automated_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_work80_depth59

/-- info: 'leanSphincs.QuantumProof.density_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.density_all

/-- info: 'leanSphincs.QuantumProof.Certificate.sum_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.Certificate.sum_cover

/-- info: 'leanSphincs.ByteQrom.standard_all_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_all_serial

/-- info: 'leanSphincs.ByteQrom.standard_all_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_all_parallel

/-- info: 'leanSphincs.ByteQrom.standard_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_best

/-- info: 'leanSphincs.ByteQrom.standard_all_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_all_64

/-- info: 'leanSphincs.ByteQrom.standard_all_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_all_work80_depth40

/-- info: 'leanSphincs.ByteQrom.standard_all_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_all_work80_depth59

/-- info: 'leanSphincs.ByteQrom.automated_all_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_all_serial

/-- info: 'leanSphincs.ByteQrom.automated_all_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_all_parallel

/-- info: 'leanSphincs.ByteQrom.automated_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_best

/-- info: 'leanSphincs.ByteQrom.automated_all_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_all_64

/-- info: 'leanSphincs.ByteQrom.automated_all_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_all_work80_depth40

/-- info: 'leanSphincs.ByteQrom.automated_all_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_all_work80_depth59

/-- info: 'leanSphincs.QuantumProof.Change.root_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.Change.root_event

/-- info: 'leanSphincs.QuantumProof.Swaps.root_stop_le_exch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.Swaps.root_stop_le_exch

/-- info: 'leanSphincs.ByteQrom.RequestExchange.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.RequestExchange.exchange

/-- info: 'leanSphincs.ByteQrom.no_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.no_exchange

/-- info: 'leanSphincs.ByteQrom.standard_root_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_root_serial

/-- info: 'leanSphincs.ByteQrom.standard_root_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_root_parallel

/-- info: 'leanSphincs.ByteQrom.standard_root_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_root_64

/-- info: 'leanSphincs.ByteQrom.standard_root_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_root_work80_depth40

/-- info: 'leanSphincs.ByteQrom.automated_root_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_serial

/-- info: 'leanSphincs.ByteQrom.automated_root_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_parallel

/-- info: 'leanSphincs.ByteQrom.automated_root_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_64

/-- info: 'leanSphincs.ByteQrom.automated_root_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_work80_depth40

/-- info: 'leanSphincs.ByteQrom.standard_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_minimum

/-- info: 'leanSphincs.ByteQrom.automated_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_minimum

/-- info: 'leanSphincs.ByteQrom.standard_chord_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_chord_parallel

/-- info: 'leanSphincs.ByteQrom.standard_chord_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_chord_work80_depth59

/-- info: 'leanSphincs.ByteQrom.standard_chord_work80_depth60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_chord_work80_depth60

/-- info: 'leanSphincs.ByteQrom.automated_chord_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_chord_parallel

/-- info: 'leanSphincs.ByteQrom.automated_chord_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_chord_work80_depth59

/-- info: 'leanSphincs.ByteQrom.automated_chord_work80_depth60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_chord_work80_depth60

/-- info: 'leanSphincs.QuantumBytes.hashMass_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.hashMass_singleton

/-- info: 'leanSphincs.QuantumBytes.signer_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.signer_window

/-- info: 'leanSphincs.QuantumBytes.parallel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.parallel_eq

/-- info: 'leanSphincs.QuantumBytes.signer_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.signer_scheme

/-- info: 'leanSphincs.QuantumBytes.gate_answer' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.gate_answer

/-- info: 'leanSphincs.QuantumBytes.revisit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.revisit

/-- info: 'leanSphincs.QuantumBytes.permutation_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.permutation_partition

/-- info: 'leanSphincs.QuantumBytes.permutationAdvantage_eq_inPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.permutationAdvantage_eq_inPlace

/-- info: 'leanSphincs.ByteQrom.standard_scan_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_serial

/-- info: 'leanSphincs.ByteQrom.standard_scan_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_parallel

/-- info: 'leanSphincs.ByteQrom.standard_scan_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_zero

/-- info: 'leanSphincs.ByteQrom.standard_scan_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_32

/-- info: 'leanSphincs.ByteQrom.standard_scan_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_64

/-- info: 'leanSphincs.ByteQrom.standard_scan_work80_depth40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_work80_depth40

/-- info: 'leanSphincs.ByteQrom.standard_scan_work80_depth59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_work80_depth59

/-- info: 'leanSphincs.ByteQrom.standard_scan_work80_depth60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.standard_scan_work80_depth60

/-- info: 'leanSphincs.ByteQrom.automated_root_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_zero

/-- info: 'leanSphincs.ByteQrom.automated_root_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.ByteQrom.automated_root_32

/-- info: 'leanSphincs.QuantumBytes.Many.reduce_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.reduce_within

/-- info: 'leanSphincs.QuantumBytes.Many.reduce_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.reduce_le

/-- info: 'leanSphincs.QuantumBytes.Many.hashMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.hashMass_le

/-- info: 'leanSphincs.QuantumBytes.Aux.automated_reply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Aux.automated_reply_le

/-- info: 'leanSphincs.QuantumBytes.Many.automated_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.automated_resources

/-- info: 'leanSphincs.QuantumBytes.automated_many_64_one_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_many_64_one_attempt

/-- info: 'leanSphincs.QuantumBytes.automated_parallel_64_full_one_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_parallel_64_full_one_attempt

/-- info: 'leanSphincs.QuantumBytes.automated_parallel_64_short_one_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_parallel_64_short_one_attempt

/-- info: 'leanSphincs.QuantumBytes.automated_parallel_64_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_parallel_64_short

/-- info: 'leanSphincs.QuantumBytes.automated_parallel_64_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_parallel_64_full

/-- info: 'leanSphincs.QuantumBytes.automated_many_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_many_parallel

/-- info: 'leanSphincs.QuantumBytes.standard_parallel_64_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_parallel_64_short

/-- info: 'leanSphincs.QuantumBytes.standard_parallel_64_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_parallel_64_full

/-- info: 'leanSphincs.QuantumBytes.standard_many_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_many_parallel

/-- info: 'leanSphincs.QuantumBytes.standard_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_many

/-- info: 'leanSphincs.QuantumBytes.automated_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_many

/-- info: 'leanSphincs.QuantumBytes.Aux.work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Aux.work_le

/-- info: 'leanSphincs.QuantumBytes.standard_many_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_many_of_le

/-- info: 'leanSphincs.QuantumBytes.automated_many_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_many_of_le

/-- info: 'leanSphincs.QuantumBytes.standard_many_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_many_64

/-- info: 'leanSphincs.QuantumBytes.automated_many_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_many_64

/-- info: 'leanSphincs.QuantumBytes.Meter.counted_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.counted_scheme

/-- info: 'leanSphincs.QuantumBytes.Meter.sign_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.sign_le

/-- info: 'leanSphincs.QuantumBytes.Meter.total_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.total_le

/-- info: 'leanSphincs.QuantumBytes.Meter.metered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.metered_eq

/-- info: 'leanSphincs.QuantumProof.CounterTail.bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.CounterTail.bad_le

/-- info: 'leanSphincs.QuantumProof.CounterTail.exists_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.CounterTail.exists_counter

/-- info: 'leanSphincs.QuantumProof.CounterTail.otsSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.CounterTail.otsSign_eq

/-- info: 'leanSphincs.QuantumBytes.Program.eval_le_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Program.eval_le_trace

/-- info: 'leanSphincs.QuantumBytes.Meter.automated_sign_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.automated_sign_le

/-- info: 'leanSphincs.QuantumBytes.Meter.automated_metered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.automated_metered_eq

/-- info: 'leanSphincs.QuantumBytes.Meter.permutation_le_metered_add_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.permutation_le_metered_add_tail

/-- info: 'leanSphincs.QuantumBytes.Meter.signingTail_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Meter.signingTail_eq_zero

/-- info: 'leanSphincs.QuantumProof.CounterTail.fastReply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.CounterTail.fastReply_eq

/-- info: 'leanSphincs.QuantumProof.CounterTail.fastReply_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.CounterTail.fastReply_bound

/-- info: 'leanSphincs.QuantumBytes.Many.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.discard

/-- info: 'leanSphincs.QuantumBytes.Many.limited_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.limited_target

/-- info: 'leanSphincs.QuantumBytes.automated_limited_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_serial

/-- info: 'leanSphincs.QuantumBytes.automated_limited_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_parallel

/-- info: 'leanSphincs.QuantumBytes.automated_limited_64_work64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_64_work64

/-- info: 'leanSphincs.QuantumBytes.automated_limited_64_work66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_64_work66

/-- info: 'leanSphincs.QuantumBytes.automated_limited_64_work72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_64_work72

/-- info: 'leanSphincs.QuantumBytes.automated_limited_64_work80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_limited_64_work80

/-- info: 'leanSphincs.QuantumBytes.Aux.prepare_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Aux.prepare_eq

/-- info: 'leanSphincs.QuantumBytes.Aux.prepare_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Aux.prepare_bound

/-- info: 'leanSphincs.QuantumBytes.Many.fast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.fast_correct

/-- info: 'leanSphincs.QuantumBytes.Many.cached_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.cached_resources

/-- info: 'leanSphincs.QuantumBytes.automated_cached_64_work64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_cached_64_work64

/-- info: 'leanSphincs.QuantumBytes.automated_cached_64_work66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_cached_64_work66

/-- info: 'leanSphincs.QuantumBytes.automated_cached_64_work72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_cached_64_work72

/-- info: 'leanSphincs.QuantumBytes.automated_cached_64_work80_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_cached_64_work80_full

/-- info: 'leanSphincs.QuantumBytes.automated_cached_64_work80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.automated_cached_64_work80

/-- info: 'leanSphincs.QuantumProof.ScanTail.bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.ScanTail.bad_le

/-- info: 'leanSphincs.QuantumProof.ScanTail.digest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.ScanTail.digest_eq

/-- info: 'leanSphincs.QuantumProof.ScanTail.standard_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.ScanTail.standard_bound

/-- info: 'leanSphincs.QuantumProof.ScanTail.exceptional_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumProof.ScanTail.exceptional_le

/-- info: 'leanSphincs.QuantumBytes.Many.pruned_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.pruned_correct

/-- info: 'leanSphincs.QuantumBytes.Many.standard_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.Many.standard_resources

/-- info: 'leanSphincs.QuantumBytes.standard_limited_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_limited_serial

/-- info: 'leanSphincs.QuantumBytes.standard_limited_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_limited_parallel

/-- info: 'leanSphincs.QuantumBytes.standard_cached_64_work64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_cached_64_work64

/-- info: 'leanSphincs.QuantumBytes.standard_cached_64_work72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_cached_64_work72

/-- info: 'leanSphincs.QuantumBytes.standard_cached_64_work80_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_cached_64_work80_full

/-- info: 'leanSphincs.QuantumBytes.standard_cached_64_work80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumBytes.standard_cached_64_work80

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
