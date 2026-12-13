# Parallel queries and dependency review

The [byte game](Proof/Quantum/Bytes/Game.lean) bounds total points `Q`, sequential
oracle rounds `d`, maximum width `P`, and classical requests. A single quantum
workspace can entangle all lanes. Oracle depth counts adaptive batches and excludes
local gates. It need not equal the number of physical computers or circuit depth.

## What is proved

* [ByteQuantumSecurity](Statements/ByteQuantumSecurity.lean) uses the serial theorem
  at the effective point cap. For full batches its leading quadratic term scales as
  `(Pd)²`. The numerical cutoffs apply to points.
* [BatchOverlap](Proof/Quantum/Generic/BatchOverlap.lean) bounds the Gram matrix of
  the difference between the allowed-table embedding and one that leaves the queried
  cells projected. The latter commutes with reading those cells.
* [BatchQuery](Proof/Quantum/Generic/BatchQuery.lean) proves `batch_trace_le` for a
  coherent superposition of address tuples. On each tuple the squared error is at most
  eight times the sum of `1 − √(allowed fraction)` over **distinct** cells, weighted
  by the tuple's input mass. For `k` lanes and forbidden fraction at most `p`,
  `routed_sq_le` gives the factor `8k(1 − √(1 − p))`. Constant answers cost zero.
* [BatchOverride](Proof/Quantum/Generic/BatchOverride.lean) proves
  `AllowedTable.Parallel.lanes_trace_le` for a positive semidefinite input and an
  independent uniform hidden register. A lane may deviate arbitrarily on its hidden
  hit event. If each lane's charge, four times its hit probability plus eight times
  its overlap deficit, is at most `a`, the trace cost is at most `k a tr(ρ)`.
  The hit events can be correlated. This single-batch lemma is independent of the
  serial simulation. Its small-`p` transition coefficient is about four, compared
  with two in the sharper single-cell lemma.

## Remaining obligations

1. Connect the batch operators to the actual tagged XOR layouts and the history
   simulation. Establish the uniform hidden-register factorization at each charged
   comparison on the reference run, including adaptive signing, and transport the
   signing exchange and FORS ledger through batched access. Keep point costs for
   occupancy and account separately for the 812 final verification calls.
2. Accumulate costs across adaptive rounds. For widths `kᵢ`, Cauchy–Schwarz suggests
   `(∑ √kᵢ)² ≤ d ∑ kᵢ ≤ d min(Q, Pd)`. This motivates a leading term proportional
   to `d min(Q, Pd) / 2^144`. A proof must handle branches, variable widths, the
   secret comparison, overflow and the disclosure tail. In particular, a fixed
   tail allowance can dominate the estimate at small budgets. Retain the independent
   serial bound when it is tighter.
3. A quantum random permutation theorem needs one shared permutation and its
   inverse. Specify whether the interface is XOR or in-place and whether direction
   is coherently selected per lane. Account for sponge absorption, squeezing and
   all permutation calls. Either prove the scheme directly in that model or prove
   an appropriate quantum simulation theorem with explicit losses. Counting one
   whole hash as one permutation call cannot establish this transfer.

## VCVio results reviewed

The build pins [b07c3a0d](https://github.com/Verified-zkEVM/VCVio/commit/b07c3a0d63880a48baf6227fed3ac353b5877feb).
PR numbers below identify the reviewed work. Only results present at the pin are
imported. The other branches are candidates for follow-up.

* The stack [#1489](https://github.com/Verified-zkEVM/VCVio/pull/1489) through [#1499](https://github.com/Verified-zkEVM/VCVio/pull/1499) supplies history potentials,
  hybrid and simulation lemmas, and compressed-oracle projectors and readouts.
  The scheme uses this generic infrastructure. The SLH-DSA-SHAKE-128s constants
  and verifier counts are scheme-specific.
* The new batch compiler calls `SubInstrument.sequenceEquiv_piSlot_finRange` from
  `Quantum.Foundations.Parallel`. The point and width predicates in `Comp.RoundBound`
  and the batch sequentialization results for homogeneous oracles help specify the
  resources. Our game also has adaptive classical signing and a byte transcript.
  `Oracle.ParallelSearch`, `ParallelPreimage`, `ParallelHybrid` and
  `ParallelReprogramming` treat useful search or function comparisons. Applying
  their conclusions directly would skip the signing and verifier obligations.
* [#1191](https://github.com/Verified-zkEVM/VCVio/pull/1191) and [#1192](https://github.com/Verified-zkEVM/VCVio/pull/1192) provide scheduled hybrids and parallel-security
  calibration. [#1193](https://github.com/Verified-zkEVM/VCVio/pull/1193)–[#1196](https://github.com/Verified-zkEVM/VCVio/pull/1196), [#1530](https://github.com/Verified-zkEVM/VCVio/pull/1530) and [#1531](https://github.com/Verified-zkEVM/VCVio/pull/1531)
  specialize to delay games or pointer chains. A singleton classical embedding
  cannot yield a general multi-lane signature bound.
* [#1447](https://github.com/Verified-zkEVM/VCVio/pull/1447), [#1469](https://github.com/Verified-zkEVM/VCVio/pull/1469), [#1516](https://github.com/Verified-zkEVM/VCVio/pull/1516) and [#1527](https://github.com/Verified-zkEVM/VCVio/pull/1527) are relevant
  to classical embedding, FORS coverage, batch occupancy and uniform disclosure.
  The occupancy design probes need a compiled interface for the actual signing
  run. [#1528](https://github.com/Verified-zkEVM/VCVio/pull/1528) and [#1529](https://github.com/Verified-zkEVM/VCVio/pull/1529) concern the SHAKE-128s verifier.
* [#1509](https://github.com/Verified-zkEVM/VCVio/pull/1509) is the starting point for the bidirectional permutation model.
  [#1511](https://github.com/Verified-zkEVM/VCVio/pull/1511) and [#1512](https://github.com/Verified-zkEVM/VCVio/pull/1512) give compressed-oracle collision and
  multi-target preimage results. The reviewed branches do not supply an end-to-end
  shared-sponge comparison for this adaptive signing game.
