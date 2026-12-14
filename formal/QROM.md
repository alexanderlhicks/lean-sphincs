# Quantum strong unforgeability

For the single-key byte game, [RootSecurity](Statements/RootSecurity.lean)
and [AllHistorySecurity](Statements/AllHistorySecurity.lean) also cover
adaptive parallel queries. The following strict bounds hold at full signing
lifetimes for independent ideal Keccak-256 and SHAKE256.

| Total points | Rounds | Width | Standard | Automated |
|---|---|---|---:|---:|
| 0 | unrestricted | unrestricted | < 1.815 × 10^-37 | < 1.786 × 10^-37 |
| 2^32 | unrestricted | unrestricted | < 1.4481 × 10^-23 | < 5.510 × 10^-24 |
| 2^64 | unrestricted | unrestricted | < 0.000093623173 | < 0.000092159319 |
| 2^80 | 2^40 | 2^40 | < 0.000000523249 | < 0.000000489355 |
| 2^80 | 2^59 | 2^21 | < 0.243663401 | < 0.238907181 |
| 2^80 | 2^60 | 2^20 | < 0.453352625 | < 0.445253447 |

In `leanSphincs.ByteQrom`, use `standard_scan_` with suffix `zero`, `32`, `64`,
`work80_depth40`, `work80_depth59` or `work80_depth60`. For automated users
the prefix is `automated_root_` for the first five rows and `automated_chord_`
for the last two. Zero direct points still permit signing requests and a
final verification. See the
[parallel guide](QROM-PARALLEL.md) for the resource formulas.
Run `python3 -B scripts/qrom_frontier.py` here for independent arithmetic checks.

## Oracle and user interface

[Experiment](Proof/Quantum/Bytes/Experiment.lean) takes a reversible query gate,
a family of signers and a finite workspace. The strategy sees every public key.
A request names one user. The aggregate request cap applies on the realized
branch and every log must respect the profile lifetime at success. A failed
request still appends an entry. The forgery names its target at the end.
Only a matching successful reply under that target prevents freshness.

[HashExperiment](Proof/Quantum/Bytes/HashExperiment.lean) samples independent
seeds and one tagged hash table. For a single user, `hashMass_singleton` proves
equality with the original byte game. The two 2^60-round certificates are
checked through this equality in [StatementsCheck](StatementsCheck.lean).
[Window](Proof/Quantum/Bytes/Window.lean) proves that two tables agreeing on
inputs of length at most 688 bytes give identical honest public keys, signing
replies and verification decisions even if their windows differ. This says
nothing about changing longer inputs that an adversary can query directly.

[PermutationExperiment](Proof/Quantum/Bytes/PermutationExperiment.lean)
samples one uniform permutation of the 1600-bit state, shared by all users.
A lane keeps a coherent direction bit and a 1600-bit address and XORs the
forward or inverse image into a separate accumulator. `gate_answer` and
`signer_scheme` relate both sides to the same fixed permutation handler.
`revisit` checks an arbitrary batch repeated around a classical request, with
unchanged layout, no intervening quantum operation and explicit budget charges.
`permutation_partition` splits the winning probability exactly by target user.

[PermutationCost](Proof/Quantum/Bytes/PermutationCost.lean) proves that
charging all honest calls and direct lanes under a single sufficient allowance
leaves the winning probability unchanged. See the [joint work calculation](QROM-PARALLEL.md#joint-work-in-the-shared-permutation-game).
Numerical security for the shared permutation remains open.

## Multiple users on one hash table

[MultiUserQuantumSecurity](Statements/MultiUserQuantumSecurity.lean) proves a
bound for n users with independent seeds, sharing one pair of ideal hashes.
The result allows adaptive target selection, classical signing and arbitrary
quantum batches. It serializes the batches, so it gives a total-work bound.
The address window B must be at least 688 bytes. A larger window is allowed.

At 64 users and at most 2^64 direct points, including the full lifetime of
each user, the following are strict bounds on success against **any** key.

| Profile | Per-key lifetime | Aggregate requests | Charged work per target | Forgery bound |
|---|---:|---:|---:|---:|
| Standard | 340,000 | 21,760,000 | 18,446,801,201,317,642,870 | < 0.005991921 |
| Automated | 32,610,000 | 2,087,040,000 | 18,451,849,293,634,831,360 | < 0.005901462 |

For arbitrary n, put w = min(points, rounds × width) and let s be the
aggregate request cap. With K for deriving a key and S for a bounded
signature, the charged work is at most

```text
H = (n − 1) K + s S
q = w + H
```

Here n − 1 is truncated at zero. The exceptional probability is added once
to the sum of the single-target bounds.

| Simulation | K | S | Exceptional probability |
|---|---:|---:|---:|
| [Standard](Statements/StandardMultiUserSecurity.lean) | 565,258 | 2,625,348 | ≤ 2^-175 |
| [Automated](Statements/LimitedMultiUserSecurity.lean) | 144,703,488 | 2,446,149 | ≤ 2^-176 |

[Prepared](Proof/Quantum/Bytes/Prepared.lean) retains the non-target secret
keys in the simulator's classical continuation. The target entry contains
only the challenge public key. The original strategy sees only public keys.
The simulator conservatively charges S for all s requests. On every table
where all simulated replies agree, each win on the challenge target survives
the reduction. Resampling its seed and summing over the final target gives
n times the single-key root estimate at q, plus the exceptional probability.
The serial estimates use twelve angle doublings.

[AuxiliaryCost](Proof/Quantum/Bytes/AuxiliaryCost.lean) uses pathwise sponge
costs to bound hash calls, each of which costs at least one permutation
call. This counting argument makes no permutation security claim.
[MultiUserQuantumSecurity](Statements/MultiUserQuantumSecurity.lean) and
[ParallelMultiUserSecurity](Statements/ParallelMultiUserSecurity.lean)
also give bounds using unlimited auxiliary searches up to the scheme limits.

### Randomizer searches on the shared table

In the automated profile the full top tree is kept, so the first attempt
always lands. For standard, [ScanTail](Proof/Quantum/Bytes/ScanTail.lean)
considers every possible choice of parameter, root, message and starting
randomizer. These take 720 bits together. The first 179,200 attempts use
distinct cells even across wraparound. Each block of 200 attempts misses
with probability (255/256)^200 ≤ 1/2. A union bound over all starts costs
at most 2^(720 − 896) = 2^-176. [Pruned](Proof/Quantum/Bytes/Pruned.lean)
adds this to the WOTS+C loss without assuming independence.

### WOTS+C searches on the shared table

[CounterTail](Proof/Quantum/Bytes/CounterTail.lean) proves a simultaneous
bound for the first 768,000 counters of each WOTS+C search. A fixed
58-byte prefix and distinct 4-byte counters give independent uniform
Keccak answers. The existing codeword count gives success at least 1/1720
per counter. Each block of 1,200 fails with probability at most 1/2.
There are 640 blocks and 2^464 prefixes. Thus outside a set of tables
of probability at most 2^-176, *every* well-sized WOTS+C input has a hit.
This covers adaptive choices without any assumption on correlations between
prefixes. On those tables the limited signer returns exactly the same
counter and chain values as the full one. [Limited](Proof/Quantum/Bytes/Limited.lean)
lifts this equality through every layer to the complete optional signing
reply. [ManyLimited](Proof/Quantum/Bytes/ManyLimited.lean) charges the
exceptional table probability once before partitioning by target. It then
reintroduces those tables in the single-key bound by nonnegativity.
Only simulated non-target replies use short searches. The actual byte
game and target signer are unchanged. The calculation uses the two-hash model.

### Parallel security for 64 users

[ParallelMultiUserSecurity](Statements/ParallelMultiUserSecurity.lean) preserves each
direct query batch. All rows bound forgery against any of the 64 keys, with at
most 2^40 direct rounds and a window of at least 688 bytes.

| Profile | Direct points | Aggregate requests | Success |
|---|---:|---:|---:|
| Standard | 2^72 | 21,760,000 | < 0.000006631 |
| Standard | 2^80 | 21,760,000 | < 0.001696531 |
| Automated | 2^66 | 2,087,040,000 | < 0.000008832 |
| Automated | 2^72 | 2,087,040,000 | < 0.000565157 |
| Automated | 2^80 | 2,087,040,000 | < 0.144679858 |
| Standard | 2^80 | 4,096 | < 0.000033809 |
| Automated | 2^80 | 4,096 | < 0.000031863 |

The first five rows allow the full lifetime on every key. The last two share a
smaller request cap across all keys. A width cap can only reduce effective work.
The previous serial bounds still apply to the same experiment.

For arbitrary n, use the profile-specific H above.
Take q = w + H and d = rounds + H. In `standard_limited_parallel` and
`automated_limited_parallel`, the bound is n times the root estimate with
structural term c_p (d + 812) (q + 812) / 2^144. The exchange term uses q
and the full target lifetime. Add the profile's exceptional probability
once. The standard target uses 37 scan blocks for the serial row, then
38, 32 and 34 for its three parallel rows in table order. These blocks
belong to the target comparison. The auxiliary cap stays fixed.
[ManyRounds](Proof/Quantum/Bytes/ManyRounds.lean) charges auxiliary computations
to both resources. [ManyAlignment](Proof/Quantum/Bytes/ManyAlignment.lean)
matches the serial reduction on each planted table, including lost outcomes
at the target lifetime. Reproduce the numerical checks with
`python3 -B scripts/qrom_frontier.py`.

## Serial half-success certificates

[Statements/QuantumSecurity.lean](Statements/QuantumSecurity.lean) proves the following bounds
for the [typed QROM game](Proof/Quantum/Game.lean). At the common direct query budget
`qromRefinedQueryCap = ⌊1.278 · 2^70⌋ = 1508796091276851645775`, both profiles are below
half success. The last column gives the larger budget certified separately for each profile.

| Profile | Signing limit | Success at the common budget | Direct queries with success < 1/2 |
|---|---:|---:|---:|
| Standard | 340,000 | < 0.499371 | 1510010794081934257364 |
| Automated | 32,610,000 | < 0.498640 | 1511416048067782716628 |

The public theorems are in namespace `leanSphincs`. Each row of this table applies to both profiles.

| Standard theorem | Automated theorem | Conclusion |
|---|---|---|
| `qrom_standardUsers_lt_half` | `qrom_automatedUsers_lt_half` | < 1/2 at ⌊1.26 · 2^70⌋ |
| `qrom_standardUsers_refined_lt_half` | `qrom_automatedUsers_refined_lt_half` | < 1/2 at the common budget |
| `qrom_standardUsers_refined_bound` | `qrom_automatedUsers_refined_bound` | Explicit fractions at the common budget |
| `qrom_standardUsers_profile_lt_half` | `qrom_automatedUsers_profile_lt_half` | < 1/2 at the individual budgets |

## What the typed game measures

Key generation samples a uniform master seed. The signer, verifier and adversary share two independent
ideal random functions for Keccak-256 and SHAKE256. A direct call can be classical or a coherent XOR
query in superposition over both tags. The theorem quantifies over every finite byte window and
finite private memory. Local instruments may have missing probability mass. Signing requests are
classical and adaptive, and the adversary retains quantum memory between requests.

The hypothesis `∀ pk, (a.main pk).Within q s` bounds direct calls and signing requests on every
program path. Here `s` can be any finite bound. A win requires a transcript within the profile's
signing limit, successful verification and a pair absent from prior replies. This includes a different
valid signature on a previously signed message. The direct query budget excludes honest parties'
work. The result concerns one key and the typed signer and verifier. Concrete hash implementations,
a shared ideal permutation, coherent signing access and multi-user security lie outside this theorem.

## Byte signatures and budgets

The finite table covers both the adversary window and honest inputs through 688 bytes.
[Wide](Proof/Quantum/Hops/Wide.lean) proves `keygen_allowed`, `sign_fits` and
`le_of_mem_verifyInputLengths`, using [the scheme bounds](Proof/Quantum/SchemeFacts.lean).
For a fitting input, `input_site` recovers its tag and bytes. This rules out aliasing
through the [fallback cell](Proof/Quantum/Interface/Analysis.lean) on the typed calls
used by the byte agreement proof.

[Statements/ByteQuantumSecurity.lean](Statements/ByteQuantumSecurity.lean) proves the same
numerical guarantees for [the byte game](Proof/Quantum/Bytes/Game.lean) in namespace
`leanSphincs.ByteQrom`. The attacker receives an encoded public key and asks for signatures
on 36-byte messages. It may return **any** candidate signature bytes. The game uses the
hash-parametric byte algorithms `Spec.Gen.keygen`, `Spec.Gen.sign` and `Spec.Gen.verify`.
[Honest](Proof/Quantum/Bytes/Honest.lean) applies the specification bridges on the same
table, including signing failure, bad lengths and re-encoding of accepted signatures.
[Transfer](Proof/Quantum/Bytes/Transfer.lean) bounds the resulting success mass by that
of the compiled typed adversary.

One tagged oracle exposes two functions because the scheme uses both. For example,
[Spec](Scheme/Spec.lean) uses Keccak-256 for tree nodes and the message digest, and
SHAKE256 for key material and batches of secrets. SHAKE reads use prefixes of one
answer per input. Tags can be in superposition and share **one** query budget.
In `Spec.scheme`, [Keccak-256](Scheme/Keccak.lean) and [SHAKE256](Scheme/Shake.lean)
use different padding bytes (`0x01` and `0x1f`) with the same permutation. The QROM
independence assumption concerns the two interfaces. Padding alone does not prove it.

The game enforces four caps on each branch. A batch of width `k` consumes one round and
`k` points, including repetitions, and must fit the width cap. Signing consumes one request
even on failure. An overrun loses. Local computation is free. One simultaneous query can
use entangled lanes and either tag in each lane. Later batches can depend on earlier
replies. The [serial simulation](Proof/Quantum/Bytes/Batch.lean) charges one direct call
per lane. Set `Q = min(points, rounds × width)`.

| Standard | Automated | Bound on success |
|---|---|---|
| `standard_le` | `automated_le` | Formula below at `q = max(1, Q)` for any block schedule |
| `standard_64` | `automated_64` | Below 0.002487 and 0.000376 respectively through `Q = 2^64` |
| `standard_refined` | `automated_refined` | Common-budget fractions in the first table |
| `standard_lt_half` | `automated_lt_half` | Below one half through each profile's cutoff |

[ParallelQuantumSecurity](Statements/ParallelQuantumSecurity.lean) gives an independent
depth-sensitive guarantee. The combined bounds take the minimum of both estimates.
At 2^80 total calls with 2^40 rounds of width 2^40, forgery probability is below
0.002414 for standard and 0.000287 for automated. The [parallel proof notes](QROM-PARALLEL.md)
give the complete formula, the compiler comparison and the separate permutation question.

## Proof map

Start with [Hops/Certified](Proof/Quantum/Hops/Certified.lean) for the general bounds
`QuantumProof.standard_advantage_le` and `QuantumProof.automated_advantage_le` for every positive
query budget and every block schedule parameter `k`. [Hops/Assembly](Proof/Quantum/Hops/Assembly.lean)
constructs the reduction in `security_chain`. The public theorems discharge its internal hypotheses.

1. The compiler equates the lazy shared-cache game with a finite quantum execution.
   The secret-service comparison disconnects the hidden seed and costs at most
   `2q/2^128` in square-root success probability.
2. [The exchange proof](Proof/Quantum/Hops/Compare.lean) uses a fresh randomizer start for
   each new message. It permits coherent access to a cell before and after signing.
   [Amortization](Proof/Quantum/Hops/Amortize.lean) retires a message's cells at its first
   request. Total charged occupancy is at most `q`. Cauchy–Schwarz gives a probability cost
   `√(2NqL/D)` over `N` signing slots of width `L`.
3. [Graph recovery](Proof/Quantum/Plant/Recover.lean) and the coordinate factorization derive
   the distribution of the planted tables. The [digest walk](Proof/Quantum/Plant/Landing.lean)
   handles wraparound. Matching gives the same optional signing replies, including exhausted
   WOTS+C searches after a FORS landing.
4. [Terminal rejection](Proof/Quantum/Terminal/Reject.lean) derives the opening from the
   actual verifier on each allowed table. Every accepting candidate is a replay. The
   [structural comparison](Proof/Quantum/Hops/Structural.lean) uses this same reference to
   bound each query and rule out fresh wins. The [ledger](Proof/Quantum/Hops/Ledger.lean)
   averages over disclosure histories using the certified FORS load bounds.

## Reproducing the numbers

[Bound.lean](Proof/Quantum/Bound.lean) defines the formula. Write `D = 2^144`, and let `τ` bound
the probability that some kept instance has load at least eight. For a good history with coverage
`G` and subtree height `r`, the squared chord per rank is bounded by
`max(6, 2G) / (D (1 − 2^r · 7^16 / 2^188)^2)`. The profile coefficient `c` bounds the good-history
average after removing the factor `1/D`. Thus the distance convention is `√(c/D)`. The factor
of four from the hidden override is already included in the structural six.

| Profile | N | L | τ | c | overflow |
|---|---:|---:|---:|---:|---:|
| Standard | 340000 | 8192 | 23953/10000000 | 75183/12500 | 340000 · (3/8)^32 |
| Automated | 32610000 | 1 | 709/2500000 | 601969/100000 | 0 |

The comparison adds 812 final verification calls internally. For `2^k` blocks, set
`h = ⌈(q + 812)/2^k⌉`, `a₀ = h²c/(2D)`, and `aᵢ₊₁ = 2aᵢ(2 − aᵢ)`. Use
`C = aₖ(2 − aₖ)` if every term through `aₖ` lies in [0,1], otherwise use 1. Then

```text
advantage ≤ (√(τ + (1 − τ) C + √(2NqL/D) + overflow) + 2q/2^128)².
```

The refined half-success proofs use 32 blocks. The explicit fractions and individual budgets
use 4096 blocks. The amortized exchange cost and the chosen block schedule matter when comparing
these numbers with calculations that pay separately for every request. The individual budgets
describe this certificate. They give no upper limit on achievable security.

## Reproducing the proof

The project uses Lean 4.36.0 and pins [VCVio at the head of PR #1499](https://github.com/Verified-zkEVM/VCVio/commit/b07c3a0d63880a48baf6227fed3ac353b5877feb).
From the repository root run

```sh
cd formal
lake exe cache get
lake build
python3 -B scripts/qrom_bounds.py
```

The default build includes
[StatementsCheck](StatementsCheck.lean), [AxiomsCheck](AxiomsCheck.lean) and the tests. The
public serial and parallel QROM security theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the
rational certificates in the kernel. The independent Python check encloses the 4096-block
formula by directed rounding at the common budget, each individual budget and one query beyond.
It also checks both profiles at 2^80 total queries and depths 2^40 and 2^59.
