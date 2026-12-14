/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Experiment

/-!
# Independence of honest byte algorithms from the rest of the table

Two windows may have different sizes. Agreement through 688 bytes suffices
for honest keys, optional signatures and acceptance of arbitrary byte strings.
Direct calls still have the full window chosen by the adversary.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumGame QuantumProof

variable {B C : ℕ}

theorem simulate_congr {ι α : Type} {S : OracleSpec ι} {p : OracleComp S α}
    {Q : ι → Prop} (hp : AllQueriesSatisfy p Q) (f g : QueryImpl S Id)
    (h : ∀ i, Q i → f i = g i) : simulateQ f p = simulateQ g p := by
  induction p using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure, simulateQ_pure]
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, h i hp.1]
    exact congrArg (fun v => g i >>= v) (funext fun r => ih r (hp.2 r))

section
variable [Params] {T : AnalysisDom B → ShakeOutput} {U : AnalysisDom C → ShakeOutput}

/-- Agreement on honest inputs, independently of any longer direct calls. -/
def SameWindow (T : AnalysisDom B → ShakeOutput) (U : AnalysisDom C → ShakeOutput) : Prop :=
  ∀ t (x : HashInput), x.length ≤ 688 → T (domCell B t x) = U (domCell C t x)

theorem SameWindow.at_input (h : SameWindow T U) (i : HashesSpec.Domain)
    (hi : Eager.fits 0 i) : tableImpl T i = tableImpl U i := by
  cases i with
  | inl x => exact congrArg lowAnswer (h .keccak x hi)
  | inr x => exact h .shake x hi

theorem SameWindow.key (h : SameWindow T U) (shape : KeyShape) (s : MasterSeed) :
    keygenAt T s = keygenAt U s := by
  apply congrArg Id.run
  refine simulate_congr (Q := Eager.fits 0) ?_ _ _ h.at_input
  apply (keygenFromSeed_queries s).mono
  rintro (x | x) hx
  · exact Eager.le_of_mem_verifyInputLengths shape x (tweakLengths_subset_verifyInputLengths hx)
  exact hx.1.trans_le (by decide : 72 ≤ max 0 688)

theorem SameWindow.reply (h : SameWindow T U) (shape : KeyShape) (sk : Seeded.SecretKey)
    (m : Message) : signAt T sk m = signAt U sk m := by
  apply congrArg Id.run
  exact simulate_congr (Eager.sign_fits shape sk m) _ _ h.at_input

theorem SameWindow.accept (h : SameWindow T U) (shape : KeyShape) (pk : PublicKey)
    (g : SignedMessage) : verifyAt T pk g = verifyAt U pk g := by
  apply congrArg Id.run
  refine simulate_congr (verify_input_lengths pk g.message g.signature) _ _ fun x hx => ?_
  exact congrArg lowAnswer (h .keccak x (Eager.le_of_mem_verifyInputLengths (B := 0) shape x hx))

end

attribute [local irreducible] Spec.Gen.sign Seeded.sign Seeded.keygenFromSeed Spec.Gen.verify

theorem signer_accept (p : Spec.Profile) (T : AnalysisDom B → @ShakeOutput p.params)
    (s : MasterSeed) (g : Candidate) :
    let _ := p.params
    (signer p (hashes T) (Spec.encSeed s)).verify g = true ↔
      g.2.length = Spec.SIG ∧ verifyAt T (keygenAt T s).1 (decode p g) = true := by
  let _ := p.params
  change Id.run (Spec.Gen.verify (hashes T) (keys T p s).1 g.1.toList g.2) = true ↔ _
  rw [(agreement p T s).pk, verify_eq]
  have eq (len : g.2.length = Spec.SIG) :
      @Concrete.verify p.params Id _ (Rpm.idHash (keccak T)) (keygenAt T s).1
        (Spec.decMessage g.1) (Spec.decSignature p g.2) =
      Id.run (Spec.Gen.verify (hashes T) (Spec.encPublicKey (keygenAt T s).1) g.1.toList g.2) := by
    rw [← Spec.verify_bridge p _ _ _ (agree T), Spec.encMessage_decMessage,
      Spec.encSignature_decSignature p g.2 len]
    rfl
  constructor
  · intro hv
    have len := (Spec.verify_lengths _ _ _ _ hv).2
    exact ⟨len, (eq len).trans hv⟩
  · rintro ⟨len, hv⟩
    exact (eq len).symm.trans hv

theorem signer_window (p : Spec.Profile) {T : AnalysisDom B → @ShakeOutput p.params}
    {U : AnalysisDom C → @ShakeOutput p.params} (h : @SameWindow B C p.params T U)
    (s : MasterSeed) :
    let _ := p.params
    signer p (hashes T) (Spec.encSeed s) = signer p (hashes U) (Spec.encSeed s) := by
  let _ := p.params
  have shape : KeyShape := by cases p <;> [exact KeyShape.standard; exact KeyShape.automated]
  have key := h.key shape s
  have hp : (keys T p s).1 = (keys U p s).1 := by
    rw [(agreement p T s).pk, (agreement p U s).pk, key]
  have hs : (signer p (hashes T) (Spec.encSeed s)).sign =
      (signer p (hashes U) (Spec.encSeed s)).sign := by
    funext m
    exact ((agreement p T s).reply m).trans (by
      rw [key, h.reply shape]
      exact ((agreement p U s).reply m).symm)
  have hv : (signer p (hashes T) (Spec.encSeed s)).verify =
      (signer p (hashes U) (Spec.encSeed s)).verify := by
    funext g
    apply Bool.eq_iff_iff.mpr
    refine (signer_accept p T s g).trans (Iff.trans ?_ (signer_accept p U s g).symm)
    rw [key, h.accept shape]
  exact congrArg₂ (fun pk sign => Signer.mk pk sign _) hp hs |>.trans
    (congrArg (Signer.mk _ _) hv)

end leanSphincs.QuantumBytes
