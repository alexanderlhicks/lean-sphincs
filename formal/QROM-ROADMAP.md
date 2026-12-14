# Quantum security roadmap

## Verified baseline

The [byte game](Proof/Quantum/Bytes/Game.lean) treats Keccak-256 and SHAKE256 as
independent ideal functions under one coherent tag. It enforces point, round,
width and classical signing caps on the realized branch. Signing failures consume
requests. A valid altered signature on an old message wins. The proof concerns
one key at the current 18-byte parameters and FORS 16 × 10.

* **P0.** [ParallelQuantumSecurity](Statements/ParallelQuantumSecurity.lean)
  separates work and oracle depth. The [serial bound](Statements/ByteQuantumSecurity.lean)
  preserves the profile cutoffs and the common ⌊1.278 × 2^70⌋ guarantee.
* **P1.** [FullMoment](Proof/Quantum/Certificate/FullMoment.lean) bounds coverage on
  every tape by using the load in one tree and at most 1024 choices in each
  remaining tree. Exact factorial moments and the clipped positive-part bound
  control the expected price, eliminating the additive exceptional-tape term.
* **P2.** [RequestExchange](Proof/Quantum/Bytes/RequestExchange.lean) charges
  at most the requested number of signatures in square-root success. Exchange
  vanishes at zero requests. Coverage and overflow use the full lifetime.
  [RootSecurity](Statements/RootSecurity.lean) combines six bounds on the same
  experiment. The [proof guide](QROM.md) gives the numerical results and
  [parallel guide](QROM-PARALLEL.md) gives the formulas.

## Remaining milestones

### P3. Improve the estimates

[BatchCurve](Proof/Quantum/Bytes/BatchCurve.lean) proves the normalized
endpoint bound, including irregular widths. At 2^80 points and 2^60
rounds the resulting bounds are below half for both profiles.

Preserve previous estimates by taking the minimum on the same game. Separate
the price of forbidden cells from hidden overrides. Try sharper averages of
the positive part of coverage before changing the operator argument. For curvature, investigate several adaptive blocks. Test uneven schedules, repeated cells, width one and zero-width calls.
The total point budget alone does not imply equal work in each block.
Also bound scan overflow and coverage using the number of requests actually
permitted. Compare at full lifetimes and at zero and one request.

### P4. Define the common resource interface

Preserve the byte transcript, failure, replay and overrun rules. Parameterize
the direct call by an oracle and an explicit register layout. Show a specialization
equals the certified hash game, including entangled spectator memory. Prove
resource conversions for any change of register or query convention. Include an
extension-independence theorem for the finite hash window. See the input-length
lemmas in [the game guide](QROM.md).

### P5. Shared random permutation

Use one uniform permutation of the 1600-bit Keccak state throughout
`Spec.scheme`. A lane XORs the forward or inverse image into a response
register, with coherent direction choice. Start with the permutation model
in [VCVio #1509](https://github.com/Verified-zkEVM/VCVio/pull/1509). Establish
a batch unitary and a mixed-direction test across a signing request, then
prove adaptive composition, fixed-table rejection and the full probability
bound. Charge absorption, padding, squeezing, inverse access, honest work and
any simulation losses explicitly. A hash call and a permutation call can have
different costs. A theorem for the ideal permutation still requires a separate
assumption to apply to a concrete permutation.

### P6. Multiple users

Sample independent seeds and share the oracle. Specify key selection, whether
requests are capped per key or in aggregate, and which logs determine freshness.
Prove the single-key specialization. Account for the oracle work of simulating
other users before taking a union bound. Seek a shared-history argument to
avoid multiplying terms independent of the targeted key.

### P7. Audit and release

Retain a success surface in points, oracle rounds, width, requests and users.
Certify inversions for specified thresholds, including small success probabilities.
Oracle rounds exclude local gates. Hardware claims require a separate conversion.
For every milestone run the warnings-as-errors build, statement and axiom
audits, both numerical checks, repository consistency checks and regression tests.
Recheck the public statements from a clean snapshot. Keep the [VCVio dependency
inventory](QROM-PARALLEL.md) current. The generic history comparison with
simultaneous point and round budgets is a candidate for upstreaming.

After P7, generalize the parameter-dependent arguments and generate exact
profile certificates. Preserve the current results during that refactor.
