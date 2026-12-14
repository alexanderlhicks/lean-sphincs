# Parallel queries and dependency review

The [byte game](Proof/Quantum/Bytes/Game.lean) bounds total points `Q`, sequential
oracle rounds `d`, maximum width `P`, and classical requests. A single quantum
workspace can entangle all lanes. Oracle depth counts adaptive batches and excludes
local gates. It need not equal the number of physical computers or circuit depth.

## All-history bounds

[RootSecurity](Statements/RootSecurity.lean) exports `standard_minimum` and
`automated_minimum`. Each takes the minimum of six bounds on one experiment.
For each of serial and parallel accounting, these include the original
certificate below, an [all-history certificate](Statements/AllHistorySecurity.lean)
and an all-history certificate with the exchange charged in square-root success.

Let `w = min(Q,P d)`, `S = min(requests, signatureLimit)` and let `L` be
the signing scan width. The new root comparison gives

```text
(√(x + overflow) + √(2 S w L / 2^144) + 2 w / 2^128)²
x_parallel = c_p (d + 812) (w + 812) / 2^144
x_serial   = curved k (w + 812) c_s
```

| Profile | c_s | c_p | L | Overflow |
|---|---:|---:|---:|---:|
| Standard | 6.135785405 | 8.340127982 | 8192 | 340000 (3/8)^32 |
| Automated | 6.039929382 | 8.165926907 | 1 | 0 |

[FullMoment](Proof/Quantum/Certificate/FullMoment.lean) bounds the opened
fraction by the full signing lifetime divided by 2^38 and averages the
sixteenth moment over every ledger. No exceptional probability is added.
The [request counter](Proof/Quantum/Bytes/RequestExchange.lean) limits
exchange to S requests. With no signing requests the exchange term vanishes.
The FORS and overflow prices still use the full lifetime.

[Root](Proof/Quantum/Hops/Root.lean) uses `MatrixMap.IsCP.finish_triangle`
and `rpow_inv_two_tsum_le_of_le_add` to aggregate outcome branches.
[Telescope](Proof/Quantum/Hops/Telescope.lean) tracks the remaining exchange
budget through adaptive signing and later coherent queries. The probability
comparison remains useful near half success. See [the examples](QROM.md).

## Scan length in the standard profile

`standard_scan_serial` and `standard_scan_parallel` allow any integer block
count n from 0 through 2^24. Set L = 256 n in the comparison. Since
(255/256)^256 ≤ 0.36716, the overflow term is at most 340000 × 0.36716^n.
The parallel version uses the endpoint curvature below. Each choice bounds
the same experiment, so one can take the best certificate at a given budget.
The signer's counter limit remains 2^32.

At zero, 2^32 and 2^64 points the certificates use 128, 71 and 37 blocks.
At 2^80 points and 2^40, 2^59 and 2^60 rounds they use 34, 28 and 27.
The [rational check](scripts/qrom_frontier.py) compares all choices from
1 through 128 for these budgets. This search makes no global optimality claim.
Automated users already keep every index and have zero overflow.

## Curvature for adaptive parallel queries

[BatchCurve](Proof/Quantum/Bytes/BatchCurve.lean) and the two
`chord_parallel` theorems in [RootSecurity](Statements/RootSecurity.lean)
give a seventh estimate for the same game. In the root comparison replace
`x_parallel` by `1 − (1 − min(1, x_parallel / 2))²`. For a squared chord
bound x between zero and two this is `x − x²/4`. Use the cap of one
above two. The coefficient and all other terms are unchanged.

The round compiler sends missing initial or local probability to an
explicit losing leaf. The [agreement proof](Proof/Quantum/Bytes/Alignment.lean)
preserves every other branch. This permits a single chord between normalized
win/loss distributions. The reference never wins. The sum of square roots
of the rank costs controls that chord. The point and round inequality handles
irregular widths, and Jensen's inequality averages the clamped curve over
all tapes. No uniform split of work across blocks is needed.

## Original certificates

[ParallelQuantumSecurity](Statements/ParallelQuantumSecurity.lean) proves a
single-key work and depth bound for both profiles, with no compiler or
reduction premise. The two combined_le theorems take the minimum of the
serial and parallel bounds for the same byte experiment. At full width P,
the direct search contribution scales as P d². The formula below includes
verification and the remaining costs.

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

## Structural theorem for adaptive batches

[Batch.structural](Proof/Quantum/Hops/BatchLedger.lean) bounds the mean mass of
an event in the planted experiment, averaging over the actual tape and visible
seed laws. Write D and W for the internal round and point caps. The result is

```
mean planted event mass ≤ τ + 2 c D W / 2^144.
```

The two existing ledger certificates give (τ, 2c) = (0.0023953, 12.02928)
for standard and (0.0002836, 12.03938) for automated. The price comparison
uses an upper bound of twice the serial coefficient to reuse the existing
conditional mean certificate. The exceptional tape term is charged once.
The theorem requires pathwise budgets and rejection for each fixed allowed
table on good tapes. The byte compiler discharges both
requirements below.

* [ParallelRoutes](Proof/Quantum/Hops/ParallelRoutes.lean) groups the XOR lanes
  and handles Keccak truncation and SHAKE responses. The row estimate works
  with a single hidden table shared across the batch.
* [BatchReference](Proof/Quantum/Hops/BatchReference.lean) extends the embedded
  operation to a unitary and relates its difference to the trace estimate.
* [BatchRuntime](Proof/Quantum/Hops/BatchRuntime.lean) uses one port per width
  alongside the original serial, signing and verification ports. The simulation
  preserves the embedding across the whole adaptive program. The fixed-table
  reduction uses dephasing only for calculating the source event probability.
* [HistoryPointBound](Proof/Quantum/Generic/HistoryPointBound.lean) sums point
  costs on the source execution. VCVio's rank enumeration and cutoff plus
  Cauchy–Schwarz bound the sum of root costs by the square root of D times
  the total squared cost. This permits entangled inputs and adaptive widths.

## Application to byte strategies

[RoundCompiler](Proof/Quantum/Bytes/RoundCompiler.lean) keeps each coherent
batch intact and compiles the terminal verifier as serial calls. With
`w = min(Q, Pd)`, the internal caps are `D = d + 812` and `W = w + 812`.
A zero-width batch uses one round and zero points. The public budgets exclude
verification. [RoundReplay.planted](Proof/Quantum/Bytes/RoundReplay.lean)
proves fixed-table rejection and the averaged bound above for this compiler.
This result has no remaining rejection or query-cost hypotheses.

[ParallelTransfer](Proof/Quantum/Bytes/ParallelTransfer.lean) uses the serial
secret comparison, signing exchange and overflow theorem, charging total
points for these steps. For `q = max(1,w)`, signing lifetime S and interval
length L, the upper bound on public byte success is

```
(√(τ + 2 c D W / 2^144 + overflow + √(2 S q L / 2^144)) + 2 q / 2^128)².
```

[Endpoint](Proof/Quantum/Bytes/Endpoint.lean) proves that clipping requests to
the profile lifetime preserves success. It uses VCVio's eventMass_eq_sum_basis
on both compilers. The private table acts as a classical control even during
a coherent batch. This step leaves the adversary's state untouched. The
theorems standard_of_fixed and automated_of_fixed require only the Fixed
comparison for requests within the lifetime.

### Numerical certificates at fixed total work

[ParallelExamples](Proof/Quantum/Bytes/ParallelExamples.lean) bounds the full
parallel formula above using rational upper bounds for both square roots. Each
row allows 2^80 direct query points and the full signing lifetime.

| Maximum rounds | Maximum width | Standard upper bound | Automated upper bound |
|---:|---:|---:|---:|
| 2^40 | 2^40 | < 0.002414 | < 0.000287 |
| 2^59 | 2^21 | < 0.379 | < 0.377 |

The table includes the verifier, exceptional signing tapes, scan overflow,
signing exchange and secret disconnection. At 2^40 rounds the exceptional
tape terms account for most of the bound in both profiles.

## Compiler agreement

[Alignment](Proof/Quantum/Bytes/Alignment.lean) proves Fixed for every byte
strategy and decoding function. On each basis table the current log determines
the oracle answers. It stays constant between lanes. Conjugating each wide
call by the high-bit swaps restores the auxiliary register, then VCVio's slot
permutation identity equates the resulting narrow calls with a single batch.
The proof tracks the entire workspace and the post-measurement substate.
Extra outcomes from completing local instruments lose. Both compilers reject
overruns and preserve every signing reply, including failed searches.
A simultaneous induction over verifier calls shows that both return the
same win mass. No simulation of the signing oracle by a public hash query is
required.

## Further work

See the [research roadmap](QROM-ROADMAP.md) for the next theorem targets,
numerical regressions and integration tests.

1. Tighten the batch estimate for uneven widths and the coverage and overflow
   terms for short signing budgets. Retain the certified minimum as a baseline.
2. Prove an explicit success bound in the shared permutation game, either
   directly or by a joint comparison theorem. See the [work accounting](#joint-work-in-the-shared-permutation-game)
   and the remaining obligations below.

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


## VCVio follow-up

The generic comparison uses HistoryPotential’s tsum_rankPrefix_branchWeight_eq
(the declaration is in Quantum.QuantumRuntime), StopBeforeQuery's selected
rank cutoff, HistorySimulation, HistoryEventHybrid and Foundations.Hybrid.
The local HistoryPointBound theorem is a candidate for upstreaming. The pin
does not expose a single combined theorem for history simulation with both
point and round budgets. The occupancy and signing probes in #1516 include
occupancy_batch_queryStep and batch_then_sign_mean. For a native parallel
exchange proof these need a library interface compatible with the retiring
message mask and the scheme's stop and replay rules.

[VCVio #1532](https://github.com/Verified-zkEVM/VCVio/pull/1532) gives an exact miss probability for distinct fresh keys in a classical lazy table. It can certify signing scan overflow once freshness and distinctness have been established. The comparison for a quantum adversary that queries a cell before and after disclosure still uses the signing-exchange theorem.

## Converting XOR access to in-place access

[InPlace](Proof/Quantum/Bytes/InPlace.lean) compiles the complete XOR game
to in-place calls. The directed in-place oracle maps `(d, x)` to
`(d, σᵈ(x))`, where d selects forward or inverse. In each lane, first
compute the directed image, then XOR it into the original accumulator with
a local reversible operation. Call the opposite direction to restore the input.
The compiler is independent of σ. Its adversary uses the same workspace and
receives exactly the original signing replies.

For an XOR adversary with budget (Q,D,P,s), the compiled adversary has the
same success probability at (2Q,2D,P,s). This holds on each permutation and
seed family and for every target predicate. If only the first of two batches
fits, the compiled program loses on the second. Zero-width calls still spend
rounds. The equality allows an upper bound for every in-place adversary to
bound XOR adversaries after the stated rescaling. It gives no converse
simulation or numerical permutation security estimate by itself.

## Joint work in the shared-permutation game

[PermutationCost](Proof/Quantum/Bytes/PermutationCost.lean) places one
counter around the entire experiment. It charges the actual sponge calls
of each key, the direct XOR lanes, every signing request and the verifier.
`Meter.counted_scheme` identifies both the values and the counts with
`Spec.scheme` on each permutation, including malformed signature bytes
and a failed signing reply. `Meter.metered_eq` proves that an initial
allowance of

```text
users × keygenCalls + min(points, rounds × width) + requests × 17179940477 + 829
```

preserves the original winning probability. Each standard key costs 565,258
permutation calls and each automated key 144,703,488. The per-request ceiling
includes the full four searches of 2^32 attempts and 71,293 further calls.
In the automated profile, the top tree keeps all 2^18 leaves. The byte
signer therefore accepts the first digest regardless of the permutation.
`Meter.automated_metered_eq` reduces the per-request ceiling to
12,884,973,182 = 71,293 + 1 + 3 × 2^32. This counts actual sponge
calls in the byte scheme. The QROM simulation separately uses a
conservative upper bound for the typed signer.

The verifier ceiling is 829 permutations. The 812 used in the hash game
counts a different resource. These are worst-case work bounds. The depth
counter covers the direct batches alone.

### Shorter signing allowances

For a ceiling c, `Meter.signingTail` is the probability over the shared
permutation and the independent seeds that some user has some message whose
signature computation costs more than c, including a failed computation.
For f at least the joint allowance above with c in place of 17179940477,
`Meter.permutation_le_metered_add_tail` proves

```text
permutationAdvantage ≤ metered success with fuel f + signingTail
```

On each sample outside this event, all adaptive replies fit the allowance.
On the event, the sum of accepted branch masses is at most the initial trace.
This charges the exceptional probability once across all targets. The counter
still pools fuel and runs the original algorithm. There is no independence
assumption on messages or signing replies. The event ranges over *all*
messages and can overestimate the loss. A useful estimate below the proven
worst-case ceilings and a joint quantum sponge comparison remain open.

### Outstanding library and proof obligations

The inspected [VCVio permutation model](https://github.com/Verified-zkEVM/VCVio/blob/cc9eba74db5b6f118e3a4fafa86b0b9663b64f29/VCVio/Quantum/Oracle/Permutation/Model.lean)
has separate forward and inverse ports. Here the direction is a coherent bit
within each lane. VCVio maps its forward port to true. Our true bit selects
the inverse. A conversion must handle the control register and charge any
additional calls. An equality on each classical input alone cannot justify
measuring a direction register.

At the reviewed revision of #1509,
[`perm_commutator_bound_target`](https://github.com/Verified-zkEVM/VCVio/blob/cc9eba74db5b6f118e3a4fafa86b0b9663b64f29/VCVio/Quantum/Oracle/Permutation/Commutator.lean#L80-L100)
and the [two duplex state-restoration targets](https://github.com/Verified-zkEVM/VCVio/blob/cc9eba74db5b6f118e3a4fafa86b0b9663b64f29/VCVio/Quantum/Oracle/Permutation/DuplexStateRestoration.lean#L481-L516)
end in `sorry`. None is imported here. A usable quantitative comparison needs
explicit constants and an analysis of the joint distribution seen through
the byte sponges and the direct bidirectional gate. In particular, it must
allow a coherent query before disclosure, a classical signing reply and
later access to the same addresses. The work bound alone gives no probability
loss for this comparison.
