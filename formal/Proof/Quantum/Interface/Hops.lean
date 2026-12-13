/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Games
public import Proof.Quantum.Bound

/-!
# The hop chain

`HopChain a q P k` collects the hops of the quantum proof for the adversary `a`, the query budget
`q`, the key profile `P` and the number `2^k` of rank blocks, each as a relation between the games
of `Proof/Quantum/Interface/Games.lean`:

```
advantage a = P_real a                                                      (H0, H1)
√P_real ≤ √P_disc + 2q/2^128                                                (H2, H3)
P_disc ≤ P_stop L ≤ P_exch L + √(2sqL/2^144) ≤ P_cut L + √(2sqL/2^144) + Ovf  (H4–H6)
P_cut L = ∑ Θ, tapeLaw Θ · P_plant L Θ ≤ τ + (1 − τ) · curved_k(q + 812, c)   (H7–H10)
```

with `L = P.width`, `s = P.slots = signatureLimit`, `Ovf = P.overflow`, `τ = P.tau` and
`c = P.coeff`. Each field is proved by its own package; `HopChain.disc_le` chains the fields
from `P_disc` to the structural bound, so that the headline bound is the square of
`√(disc bound) + 2q/2^128`.
-/

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

/-- The hops of the quantum proof for the adversary `a`, the query budget `q`, the key profile `P`
and `2^k` rank blocks. -/
structure HopChain {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) (q : ℕ)
    (P : QuantumBound.Profile) (k : ℕ) : Prop where
  /-- The profile's slots are the signature limit. -/
  slots : P.slots = signatureLimit
  /-- H0, H1: widening, compilation, truncation and completion are exact. -/
  compile : advantage a = P_real a
  /-- H2, H3: disconnecting the adversary's calls from the secrets, in root form. -/
  secret : P_real a ^ (2⁻¹ : ℝ) ≤ P_disc a ^ (2⁻¹ : ℝ) + ENNReal.ofReal (2 * q / 2 ^ 128)
  /-- H4: stopping the scan after `P.width` cells, an overflow counted as a win. -/
  stop : P_disc a ≤ P_stop a P.width
  /-- H5: the amortized exchange of the scan intervals with the slot bank. -/
  exchange : P_stop a P.width ≤
    P_exch a P.width + ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144))
  /-- H6: an overflow counted as a loss. -/
  overflow : P_exch a P.width ≤ P_cut a P.width + ENNReal.ofReal P.overflow
  /-- H7: the presampled tape, the planted labels and the visible signer are exact. -/
  plant : P_cut a P.width = ∑' t, tapeLaw signatureLimit P.width t * P_plant a P.width t
  /-- H8–H10: good tapes, the curvature bound and the terminal lemma. -/
  structural : ∑' t, tapeLaw signatureLimit P.width t * P_plant a P.width t ≤
    ENNReal.ofReal (P.tau + (1 - P.tau) * QuantumBound.curved k (q + 812) P.coeff)

namespace HopChain

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a : Adversary B E} {q : ℕ}
  {P : QuantumBound.Profile} {k : ℕ}

/-- The disconnected game is bounded by the structural bound, the exchange loss and the overflow
bound. -/
theorem disc_le (hc : HopChain a q P k) :
    P_disc a ≤ ENNReal.ofReal (P.tau + (1 - P.tau) * QuantumBound.curved k (q + 812) P.coeff) +
      ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144)) +
      ENNReal.ofReal P.overflow :=
  calc P_disc a
      ≤ P_exch a P.width + ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144)) :=
        hc.stop.trans hc.exchange
    _ ≤ P_cut a P.width + ENNReal.ofReal P.overflow +
          ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144)) :=
        add_le_add_left hc.overflow _
    _ ≤ ENNReal.ofReal (P.tau + (1 - P.tau) * QuantumBound.curved k (q + 812) P.coeff) +
          ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144)) +
          ENNReal.ofReal P.overflow := by
      rw [hc.plant, add_right_comm]
      exact add_le_add_left (add_le_add_left hc.structural _) _

end HopChain

end leanSphincs.QuantumProof
