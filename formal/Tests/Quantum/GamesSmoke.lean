import Proof.Quantum.Interface.Hops
/-!
# The classical contract and the hop chain, instantiated

The classical contract of `Proof/Quantum/Interface/Contract.lean` (forbidden answers, allowed
tables, routed answers, the law of the visible data) and `HopChain` with the games of
`Proof/Quantum/Interface/Games.lean`, at the standard and the automated users' keys with their
profiles. The profiles' slots are the keys' signature limits, so the field `HopChain.slots` holds at
both. The examples prove nothing new.
-/

open leanSphincs leanSphincs.QuantumProof leanSphincs.QuantumGame OracleComp OracleSpec
open scoped ENNReal

namespace Tests.GamesSmoke

section standard

attribute [local instance] standardUsersKey

/-- The standard profile's slots are the standard key's signature limit. -/
example : QuantumBound.standard.slots = signatureLimit := rfl

/-- The forbidden answers at an input of the analysis domain, for visible data at the
standard width. -/
noncomputable example {B : ℕ} (v : Visible signatureLimit QuantumBound.standard.width)
    (y : AnalysisDom B) : Finset ShakeOutput :=
  forbidden v y

/-- The allowed tables of visible data at the standard width. -/
example {B : ℕ} (v : Visible signatureLimit QuantumBound.standard.width) : Type :=
  AllowedTable v B

/-- The Keccak-256 function the verifier sees on an allowed table. -/
noncomputable example {B : ℕ} (v : Visible signatureLimit QuantumBound.standard.width)
    (h : SlotHistory) (f : AllowedTable v B) : QueryImpl HashSpec Id :=
  routedAnswers v h f

/-- The law of the visible data given a tape at the standard width. -/
noncomputable example (t : Tape signatureLimit QuantumBound.standard.width) :
    PMF (Visible signatureLimit QuantumBound.standard.width) :=
  visibleGiven t

/-- The visible data of the law given a tape is well formed. -/
example {t : Tape signatureLimit QuantumBound.standard.width}
    {v : Visible signatureLimit QuantumBound.standard.width} (h : v ∈ (visibleGiven t).support) :
    v.WellFormed :=
  (wellFormed_of_mem_support_visibleGiven h).1

/-- The hop chain at the standard key and profile. -/
example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) (q k : ℕ) : Prop :=
  HopChain a q QuantumBound.standard k

/-- The planted game at the standard width. -/
noncomputable example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E)
    (t : Tape signatureLimit QuantumBound.standard.width) : ℝ≥0∞ :=
  P_plant a QuantumBound.standard.width t

/-- A hop chain at the standard profile bounds the disconnected game. -/
example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) (q k : ℕ)
    (hc : HopChain a q QuantumBound.standard k) :
    P_disc a ≤ ENNReal.ofReal (QuantumBound.standard.tau + (1 - QuantumBound.standard.tau) *
        QuantumBound.curved k (q + 812) QuantumBound.standard.coeff) +
      ENNReal.ofReal (Real.sqrt (2 * QuantumBound.standard.slots * q *
        QuantumBound.standard.width / 2 ^ 144)) +
      ENNReal.ofReal QuantumBound.standard.overflow :=
  hc.disc_le

end standard

section automated

attribute [local instance] automatedUsersKey

/-- The automated profile's slots are the automated key's signature limit. -/
example : QuantumBound.automated.slots = signatureLimit := rfl

/-- The forbidden answers at an input of the analysis domain, for visible data at the
automated width. -/
noncomputable example {B : ℕ} (v : Visible signatureLimit QuantumBound.automated.width)
    (y : AnalysisDom B) : Finset ShakeOutput :=
  forbidden v y

/-- The allowed tables of visible data at the automated width. -/
example {B : ℕ} (v : Visible signatureLimit QuantumBound.automated.width) : Type :=
  AllowedTable v B

/-- The Keccak-256 function the verifier sees on an allowed table. -/
noncomputable example {B : ℕ} (v : Visible signatureLimit QuantumBound.automated.width)
    (h : SlotHistory) (f : AllowedTable v B) : QueryImpl HashSpec Id :=
  routedAnswers v h f

/-- The law of the visible data given a tape at the automated width. -/
noncomputable example (t : Tape signatureLimit QuantumBound.automated.width) :
    PMF (Visible signatureLimit QuantumBound.automated.width) :=
  visibleGiven t

/-- The visible data of the law given a tape is well formed. -/
example {t : Tape signatureLimit QuantumBound.automated.width}
    {v : Visible signatureLimit QuantumBound.automated.width} (h : v ∈ (visibleGiven t).support) :
    v.WellFormed :=
  (wellFormed_of_mem_support_visibleGiven h).1

/-- The hop chain at the automated key and profile. -/
example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) (q k : ℕ) : Prop :=
  HopChain a q QuantumBound.automated k

/-- The planted game at the automated width. -/
noncomputable example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E)
    (t : Tape signatureLimit QuantumBound.automated.width) : ℝ≥0∞ :=
  P_plant a QuantumBound.automated.width t

end automated

end Tests.GamesSmoke
