# Quantum security roadmap

## Verified baseline

The [byte game](Proof/Quantum/Bytes/Game.lean) treats Keccak-256 and SHAKE256 as
independent ideal functions under one coherent tag. It enforces point, round,
width and classical signing caps on the realized branch. Signing failures consume
requests. A valid altered signature on an old message wins. The single-key proof and its
[multi-user extension](QROM.md#multiple-users-on-one-hash-table) use
the current 18-byte parameters and FORS 16 × 10.

* **P0.** [ParallelQuantumSecurity](Statements/ParallelQuantumSecurity.lean)
  separates work and oracle depth. The [serial bound](Statements/ByteQuantumSecurity.lean)
  preserves the profile cutoffs and the common ⌊1.278 × 2^70⌋ guarantee.
* **P1.** [FullMoment](Proof/Quantum/Certificate/FullMoment.lean) bounds coverage on
  every tape by using the load in one tree and at most 1024 choices in each
  remaining tree. Exact factorial moments and the clipped positive-part bound
  control the expected price. These estimates remove the additive exceptional-tape
  term and use a slightly larger coefficient. The near-half serial guarantees
  retain the original exceptional-tape allowance.
* **P2.** [RequestExchange](Proof/Quantum/Bytes/RequestExchange.lean) charges
  at most the requested number of signatures in square-root success. Exchange
  vanishes at zero requests. Coverage and overflow use the full lifetime.
  [RootSecurity](Statements/RootSecurity.lean) combines six bounds on the same
  experiment. The [proof guide](QROM.md) gives the numerical results and
  [parallel guide](QROM-PARALLEL.md) gives the formulas.

## Progress and remaining milestones

### P3. Improve the estimates

[BatchCurve](Proof/Quantum/Bytes/BatchCurve.lean) proves the normalized
endpoint bound, including irregular widths. At 2^80 points and 2^60
rounds the resulting bounds are below half for both profiles.
[RootSecurity](Statements/RootSecurity.lean) permits standard scan lengths
in 256-cell blocks through 2^32 cells. The updated certificates cover zero
and 2^32 direct points at full lifetime, as well as 2^64 and parallel 2^80.

Preserve previous estimates by taking the minimum on the same game. Separate
the price of forbidden cells from hidden overrides. Try sharper averages of
the positive part of coverage before changing the operator argument. For curvature, investigate several adaptive blocks. Test uneven schedules, repeated cells, width one and zero-width calls.
The total point budget alone does not imply equal work in each block.
Also bound scan overflow and coverage using the number of requests actually
permitted. Compare at full lifetimes and at zero and one request.

### P4. Common resource interface

[Experiment](Proof/Quantum/Bytes/Experiment.lean) and
[HashExperiment](Proof/Quantum/Bytes/HashExperiment.lean) establish the
one-key specialization and the lane decomposition. [Window](Proof/Quantum/Bytes/Window.lean)
settles independence of honest byte outputs from the remainder of the table.
Require an explicit resource conversion for any new register convention.

### P5. Shared random permutation

[PermutationExperiment](Proof/Quantum/Bytes/PermutationExperiment.lean) defines
the shared bidirectional XOR game, relates it to the byte scheme and proves a
repeated-batch identity around a signing request. [InPlace](Proof/Quantum/Bytes/InPlace.lean) compiles that game
to directed in-place access with twice the points and rounds, preserving
width and signing limits. [PermutationCost](Proof/Quantum/Bytes/PermutationCost.lean)
proves the metered experiment agrees exactly at a sufficient joint allowance
for key generation, signing, verification and direct calls. The automated
profile needs at most 12,884,973,182 permutation calls per signature. A
[shorter allowance](QROM-PARALLEL.md#shorter-signing-allowances) costs one
exceptional probability over all users. Bounding that probability at a
useful cutoff remains open. The [dependency
review](QROM-PARALLEL.md#outstanding-library-and-proof-obligations) records the
three unfinished target theorems at the reviewed VCVio revision.

The next obligation is to
bound distinguishing loss for the *joint* process, including inverse calls,
sponge absorption, padding, squeezing, signing and final verification.
A fixed permutation identity alone does not supply this probability estimate.
Check compatibility with [VCVio #1509](https://github.com/Verified-zkEVM/VCVio/pull/1509)
before using its permutation lemmas. Preserve coherent direction choice,
adaptive rounds and the actual cost of simulating each batch. Concrete Keccak
would still require an assumption outside the ideal-permutation theorem.

### P6. Multiple users

The game samples independent seeds with a shared oracle, a global request
cap and a per-key lifetime. Freshness is per target. The exact sum over
final targets follows from `experiment_partition`. [MultiUserQuantumSecurity](Statements/MultiUserQuantumSecurity.lean)
bounds each summand by a single-key simulation with explicit auxiliary costs.
For 64 users at 2^64 direct points, including each key's full signing lifetime,
success is below 0.005991921 for standard and 0.005901462 for automated.
These are serial bounds in the two-hash QROM. The register window must
accommodate honest inputs through 688 bytes.

[ParallelMultiUserSecurity](Statements/ParallelMultiUserSecurity.lean) preserves
the original direct batch depth. The [64-key certificates](QROM.md#parallel-security-for-64-users)
cover full lifetimes and a separate short signing budget. The simulation adds
the auxiliary work to both budgets. [AutomatedMultiUserSecurity](Statements/AutomatedMultiUserSecurity.lean)
charges just one randomizer attempt on every automated signing path. [CounterTail](Proof/Quantum/Bytes/CounterTail.lean)
bounds the probability of any WOTS+C search needing more than 768,000
trials by 2^-176 in the two-hash model. [LimitedMultiUserSecurity](Statements/LimitedMultiUserSecurity.lean)
uses this in both automated bounds. [Prepared](Proof/Quantum/Bytes/Prepared.lean)
retains all non-target secret keys in the reduction. [StandardMultiUserSecurity](Statements/StandardMultiUserSecurity.lean)
also bounds the standard randomizer search simultaneously over every
public key, message and starting point. After setup each simulated request
costs at most 2,625,348 calls for standard and 2,446,149 for automated.
At 2^80 points and 2^40 rounds, full lifetimes on all 64 keys give strict
bounds of 0.001696531 and 0.144679858 respectively. The simulation still
charges each auxiliary call as one sequential round. Parallel evaluation
of independent tree nodes and counter trials could reduce that cost.
For the shared permutation, price auxiliary sponge
calls and the resource conversion of P5 in the same experiment.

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
