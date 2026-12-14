# From parallel QROM to shared-permutation security

**Recommendation.** Keep the certified serial and parallel QROM bounds as permanent
baselines. Next, prove a second estimate that charges every FORS history according
to its cost. Start the shared-permutation interface work at the same time. The first
deliverable on that track is a common experiment with two checked specializations.

## What counts as finished

For each supported profile, export a theorem about the probability of a fresh,
verifying **byte pair** under chosen-message signing. A different valid signature
on an old message wins. Signing failures consume requests. Charge direct oracle
points `Q`, sequential oracle rounds `d`, maximum batch width `P` and classical
requests `s` separately. The eventual multi-user theorem also takes a key count
and explicit per-key or aggregate signing caps. State which is used.

Keep the two interfaces independently useful.

| Interface | What a lane computes | Honest algorithms | Status at local commit `317daa0` |
|---|---|---|---|
| Tagged QROM | XOR the response of Keccak-256 or SHAKE256, with coherent tag choice | `Spec.Gen` on independent ideal functions | Single-key byte proof complete for work and depth |
| Shared QRPM | XOR the forward or inverse image under one uniform permutation on the 1600-bit state, with a direction bit in each lane | `Spec.scheme` using that permutation throughout | Separate [#102](https://github.com/ethereum/lean-sphincs/pull/102) supplies a total-query baseline and a coherent-choice compiler. Depth-sensitive transfer remains open |

Let `w = min(Q, Pd)`. Aim for a search contribution proportional to `d w / 2^144`
for the current 18-byte parameters, with explicit verifier and simulation costs.
Report every extra term, including terms that depend only on work or requests.
The theorem should accept arbitrary finite entangled workspaces, adaptive local
operations and signing between batches. No adaptivity occurs inside a batch.
No renormalization follows loss. Oracle rounds exclude local gates. A physical
depth or hardware security claim needs its own resource conversion. The QRPM
idealizes Keccak-f itself and gives no unconditional theorem for the fixed permutation.

## 0. Preserve and audit the baseline

The published [#103](https://github.com/ethereum/lean-sphincs/pull/103) head
`b88d769` is the typed serial proof. Local `45fe70e` adds the byte game and
`317daa0` completes the adaptive work and depth proof. Review the latter as
two changes. Start at [the game](Proof/Quantum/Bytes/Game.lean),
[the public statements](Statements/ParallelQuantumSecurity.lean) and
[the compiler agreement](Proof/Quantum/Bytes/Alignment.lean).
The [parallel guide](QROM-PARALLEL.md) gives the complete formula. The 812
verification calls appear in both internal budgets. The public theorem takes
the minimum with the serial estimate on this same game.

* Check zero work, zero rounds, empty batches, repeated addresses, mixed tags,
  entangled memory before and after signing, missing mass, failed replies,
  a changed signature on a signed message, overrun and bad byte lengths.
* Make the input bound easy to audit. The typed proof already has
  [`sign_fits`, `keygen_allowed` and `le_of_mem_verifyInputLengths`](Proof/Quantum/Hops/Wide.lean),
  [`verify_input_lengths`](Proof/Quantum/SchemeFacts.lean), and the inverse
  identity `input_site` for fitting queries. The [byte agreement](Proof/Quantum/Bytes/Honest.lean)
  relates outputs to those algorithms. Add a public corollary that any two total
  extensions of the finite table agreeing on fitting inputs give identical
  success, including the malformed-signature branch. A claim about the literal
  trace of every byte algorithm would require a trace theorem.
* Retain the exact half-success cutoffs and their adjacent checks. Publish
  the byte and depth results with their own review and CI before quoting them
  as results on the remote branch.

## 1. Remove the fixed FORS allowance

**The obstacle is the load cutoff.** [`Good`](Proof/Quantum/Certificate/Loads.lean)
requires all loads to be at most seven. [Prices](Proof/Quantum/Hops/Prices.lean)
uses this to prove availability and a uniform denominator.
[Batch.pointwise](Proof/Quantum/Hops/BatchLedger.lean) pays one on every
other tape even though its estimate is linear in the per-tape rate.
[`curved_jensen`](Proof/Quantum/Curved.lean) already applies to arbitrary
nonnegative costs. The ceiling on high loads is the missing input. Jensen on
coverage alone would incorrectly commute the convex maximum with expectation.

### 1a. Get an everywhere-valid density bound

Use the **actual** coverage `G` in [the contract](Proof/Quantum/Interface/Contract.lean)
and its load upper bound `X = cover` separately. At the current parameters each
instance has 16 trees with 1024 leaves per tree. For load `L_i`, one factor in the
product of opened-leaf counts is at most `L_i` and the other fifteen are at most
1024. Sum over instances and use `∑ L_i = n`, with `n` signing slots.

```text
G / 2^144 ≤ ∑ᵢ Lᵢ · 1024^15 / 2^188 = n / 2^38.
```

Set `p₀ = max(2^-144, n/2^38)` to include the non-digest rows and prove
`p₀ < 1` for each profile. Use [card_openedLeaves_le](Proof/Quantum/Tape.lean)
and cardinality of the leaf type. Generalize availability and the row prices to
any certified ceiling. Keep the old seven-load ceiling for the existing proof.
[RoundReplay.fixed](Proof/Quantum/Bytes/RoundReplay.lean) already takes
well-formedness and an allowed table without any load bound.

### 1b. Average the right cost

With `f = (1-p₀)²`, target the following upper envelopes in squared-distance units
before dividing by `2^144`.

```text
serial    max(6, 2X) / f
parallel  max(8, 4X) / f
```

For the parallel estimate apply [`overlap_scaled`](Proof/Quantum/Hops/BatchLedger.lean)
with the new ceiling to [`batchPrice`](Proof/Quantum/Hops/ParallelRoutes.lean).
The hidden override costs four and the transition costs at most four after scaling
by `f`. Digest rows have zero hidden incidence. Include the serial verification
ports through the maximum in [`Batch.rate`](Proof/Quantum/Hops/BatchRuntime.lean).
This avoids doubling the entire serial coefficient. Do this first for the existing
batch proof. Reuse the same moment certificate for the clamped serial curve.

For `m` bins, compute the full first moment by expanding the sixteenth power in
the binomial basis. With `S(16,j)` the Stirling numbers of the second kind,

```text
E[X] = m / 2^44 · ∑_{j=1}^{16} j! S(16,j) · binom(n,j) / m^j.
```

Use [`sum_choose_loads` and `two_mul_sum_posPart_clipLoad_sub_le`](Proof/Quantum/Certificate/Moments.lean).
Let `Y = clipLoad 7`. For thresholds `t = 3` and `t = 2`, respectively, use

```text
E[(X−t)₊] ≤ E[(Y−t)₊] + E[X] − E[Y].
```

Use the existing upper mean and variance for the first term and the lower
mean for the subtraction. This keeps all heavy bins and requires no independence
between loads. The existing uniform-ledger law remains essential. Apply Jensen
to the **resulting serial price**, or average the batch price directly.
Retain the pointwise minimum with both original estimates, since the uniform
ceiling and new moment bounds may weaken the near-half certificate.

### 1c. Numerical acceptance tests

These are **planning calculations**, conditional on 1a and 1b. Only the current
columns are Lean theorems. All rows use full signing lifetimes and the original
exchange, overflow, secret and verifier allowances.

| Budget | Current standard | Proposed standard | Current automated | Proposed automated |
|---|---:|---:|---:|---:|
| Serial, 2^64 points | < 0.002487 | 0.000093698 | < 0.000376 | 0.000092167 |
| 2^80 points, 2^40 rounds, 2^40 lanes | < 0.002414 | 0.000017883 | < 0.000287 | 0.000002368 |
| 2^80 points, 2^59 rounds, 2^21 lanes | < 0.379 | 0.260646385 | < 0.377 | 0.255187097 |

Run `python3 -B scripts/qrom_frontier.py` from `formal/`. It checks small ledgers
by enumeration and rounds the estimates upward. It reuses the existing bound
evaluator with prospective coefficients. Require new kernel-checked witnesses
and public theorems before promoting these numbers to security claims.

## 2. Reduce the dominant remaining costs

Prioritize by regime and compare at equal caps. Preserve `min` with previous
theorems whenever their game is identical.

* **Shallow depth.** At 2^80 points the forecast exchange cost is about
  0.00001738 standard and 0.00000188 automated. The standard scan overflow
  contributes another 0.00000000795. First charge at most
  `min(s, signatureLimit)` signing calls and prove a zero-signing specialization.
  Then try bounding the change in **square-root success** using the exchange
  vector distance and [retired occupancy](Proof/Quantum/Hops/Amortize.lean).
  Today's [comparison](Proof/Quantum/Hops/Compare.lean) adds a probability
  loss. Moving it outside the square root requires a new proof across
  measurements, disclosure and future queries. Test that step on a single
  prequeried and revisited digest before amortizing it. Optimize scan length
  jointly with overflow under the actual attempt limit.
* **Near half success.** Improve the batch transition estimate toward the
  single-cell constant on entangled, repeated inputs. Explore block angles
  using a cost bound per block. An aggregate point cap alone does not give equal
  work in every block. Keep a work-sensitive fallback on uneven branches.
  Test serial width one, balanced batches and lopsided schedules.
* **Parameter changes.** Keep a profile-specific baseline and regenerate
  certificates for each accepted change. [#99](https://github.com/ethereum/lean-sphincs/pull/99)
  proposes different lifetimes. [#90](https://github.com/ethereum/lean-sphincs/pull/90)
  changes label size and FORS shape. Re-derive density, moment degree, input
  lengths, scan law, verifier counts and numerical cutoffs before comparing.
  Benchmark against the strongest known generic search estimates under the same
  query units. Distinguish a certified lower bound on cost from evidence of optimality.

## 3. Bring the two drafts together

Begin this work alongside 1a. The baseline for #102 is `780ee0af5`.
Its [SUF-CMA model](https://github.com/ethereum/lean-sphincs/blob/780ee0af5/formal/Model/Quantum/SufCma.lean)
uses a VCVio program with pathwise budgets. Its [public theorems](https://github.com/ethereum/lean-sphincs/blob/780ee0af5/formal/Statements/QuantumSecurity.lean)
charge coherent choice at twice the direct count. Our byte game enforces caps in
the experiment, includes the tag in each lane and uses a fixed finite workspace.

1. Resolve the shared `QuantumGame.Port`, `QuantumGame.Adversary` and
   `Statements/QuantumSecurity.lean` names in an integration branch. Preserve
   both sets of checked statements. The audit, generated statement template,
   import list and build fingerprint also overlap. #102 can be reviewed on
   its current pin independently.
2. Choose a common byte win predicate and budget semantics. Prove a
   probability-preserving or success-dominating compiler in each direction
   needed for a claimed bound. Cover memory dimensions, classical branching,
   missing mass, byte order, input windows, SHAKE prefixes, failed replies and
   overrun behavior. Check width one first. Only combine bounds after a proved
   conversion with explicit resource costs.
3. Give the QRPM game a coherent per-lane direction bit, with one permutation
   shared by the honest algorithms and every forward and inverse query.
   Prove a conservative serial fallback using the existing QRPM theorem and
   record any direction-compilation overhead. A two-call simulation may also
   change depth. State its exact effect.
4. Inspect the fixed-permutation and sponge comparisons in #102 first. Try
   a reduction to the tagged game that reports transformed points, rounds,
   width, request count and simulation error. Track absorption, padding,
   squeezing, inverse calls and honest primitive work. If the only available
   simulation serializes the lanes or its error dominates the target, carry
   the batched history comparison through the permutation proof directly.
   The first test is a mixed-direction batch around a classical signing
   request on the same permutation. Require adaptive composition and terminal
   rejection before claiming a depth-sensitive QRPM result.

## 4. Extend the security claim

* Add a multi-user game with independent key seeds, shared oracles, adaptive
  key selection and explicit per-key and aggregate signing limits. Start with
  a checked conservative reduction that accounts for simulating other users.
  Then attempt a shared-history analysis to avoid paying a full user factor
  on every term. Recover the one-key theorem and the measured classical
  special case where applicable.
* Export a success surface and its certified inversions at fixed width, work
  or depth for several success thresholds. Keep the existing classical
  bits-of-security definition usable. Avoid hiding slack behind a minimum
  query count. Give separate assumptions for circuit depth or hardware cost.
* Require exact finite-budget regressions at zero, small budgets, 2^64, the
  existing half-success cutoffs and adjacent points, and the two 2^80 examples.
  For every interface, pin the toolchain and public dependencies, run
  `lake --wfail build`, the statement and axiom checks, repository consistency
  checks and numerical regressions. Review the game and compiler semantics
  independently of the kernel audit. Publish the exact commit and proof guide.

## VCVio dependencies and work to upstream

At [main d724b86e](https://github.com/Verified-zkEVM/VCVio/tree/d724b86e/VCVio/Quantum),
`Comp.RoundBound`, `Oracle.ParallelSearch`, `ParallelHybrid`, `ParallelPreimage`
and `ParallelReprogramming` are present. They provide useful resource definitions
and reference bounds. The [#103 pin](https://github.com/Verified-zkEVM/VCVio/commit/b07c3a0d63880a48baf6227fed3ac353b5877feb)
also contains history potentials, simulation, row weights and compressed
projectors from the [#1489](https://github.com/Verified-zkEVM/VCVio/pull/1489)
through [#1491](https://github.com/Verified-zkEVM/VCVio/pull/1491) stack.
Test the earliest compatible public revision and then a released main pin.
#102 currently pins `f1e63c780`. A repin must build both developments together.

| Candidate | Intended use or missing piece |
|---|---|
| [HistoryPointBound](Proof/Quantum/Generic/HistoryPointBound.lean) | Upstream the generic history comparison with simultaneous point and round budgets and explicit loss. Keep scheme charges downstream. |
| [#1509](https://github.com/Verified-zkEVM/VCVio/pull/1509) | Compare permutation ports with #102 before adopting common definitions. A coherent mixed-direction batch, simulation loss and shared sponge proof still need verification. |
| [#1516](https://github.com/Verified-zkEVM/VCVio/pull/1516), [#1527](https://github.com/Verified-zkEVM/VCVio/pull/1527) | Check occupancy and disclosure lemmas against the actual retirement mask. Convert useful design probes into importable, audited results. |
| [#1192](https://github.com/Verified-zkEVM/VCVio/pull/1192) | Reuse work and depth calibration where it accommodates finite additive terms. Extend it when those terms affect the inversion. |
| [#1530](https://github.com/Verified-zkEVM/VCVio/pull/1530) | The head `8326a431` already contains singleton unbatch and online-budget proofs. Any extra simplification lemmas and lint work belong to that PR. They do not block the signature proof. |

The [dependency review](QROM-PARALLEL.md) records additional collision,
preimage and signature results. Track revisions separately from which results
are imported, and re-run the audit when the pins converge.
