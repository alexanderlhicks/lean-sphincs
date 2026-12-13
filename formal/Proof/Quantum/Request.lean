/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import Proof.Spec.Twin
public import Proof.Quantum.Generic.IntervalSwap

/-! # One signing release and byte-level replay with distinct hash tables -/

@[expose] public section

namespace leanSphincs.Spec.Release

variable (H A' : Hashes Id) (sk : SecretKey) (pk signed : Bytes)

/-- The byte signer's keyed starting position. -/
def start : ℕ := toNat ((H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ signed)).take N)

/-- The two lower roots and the FORS key for a given digest index. -/
structure Path where
  fors : ℕ → Bytes
  lower : ℕ → Bytes
  middle : ℕ → Bytes

/-- A local reverse implication at a visible root. Only verifier reads use the
allowed table. The honest signing computation uses its own table. -/
def BindsLayer (i j : ℕ) (child root : Bytes) : Prop :=
  ∀ x piece, x.length = N →
    piece.length = 4 + V * N + (if j = 2 then 18 else 5) * N →
    Gen.verifyLayer A' sk.P i j x piece = some root →
    x = child ∧ Gen.signLayer H sk i j child = some (piece, root)

/-- A digest reachable from an input of the required lengths. -/
def Reachable (i : ℕ) (js : List ℕ) : Prop :=
  ∃ r m : Bytes, r.length = N ∧ m.length = MSG_LEN ∧
    Gen.digest A' r sk.P sk.root m = (i, js)

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- An installed landing follows a possibly empty sequence of unkept indices.
The counter wraps at the actual byte width of the randomizer. -/
inductive Landing (H : Hashes Id) (sk : SecretKey) (m : Bytes)
    (r : Bytes) (i : ℕ) (js : List ℕ) : ℕ → ℕ → Prop
  | now (n x : ℕ) (hr : r = be N x)
      (hd : Gen.digest H (be N x) sk.P sk.root m = (i, js))
      (hk : (position i 2).2 < 2^sk.b) : Landing H sk m r i js (n+1) x
  | later (n x j : ℕ) (ks : List ℕ)
      (hd : Gen.digest H (be N x) sk.P sk.root m = (j, ks))
      (hk : ¬ (position j 2).2 < 2^sk.b)
      (tail : Landing H sk m r i js n ((x+1) % 2^(8*N))) :
      Landing H sk m r i js (n+1) x

theorem landing_iff (m r : Bytes) (i : ℕ) (js : List ℕ) (n x : ℕ) :
    Landing H sk m r i js n x ↔ Gen.randomizer H sk m n x = some (r, i, js) := by
  constructor
  · intro h
    induction h with
    | now n x hr hd hk => simp only [Gen.randomizer, id_bind, hd, hk, ↓reduceIte, hr, id_pure]
    | later n x j ks hd hk _ ih => simp only [Gen.randomizer, id_bind, hd, hk, ↓reduceIte, ih]
  · induction n generalizing x with
    | zero => intro h; cases h
    | succ n ih =>
      obtain ⟨⟨j, ks⟩, hd⟩ := Classical.indefiniteDescription
        (fun z : ℕ × List ℕ => Gen.digest H (be N x) sk.P sk.root m = z) ⟨_, rfl⟩
      simp only [Gen.randomizer, id_bind, hd, id_pure]
      split
      · rename_i hk
        intro h
        cases h
        exact .now _ _ rfl hd hk
      · rename_i hk
        exact fun h => .later _ _ _ _ hd hk (ih _ h)

/-- Local obligations for a one-request graph. The ledger may include a padded
selection even if signing fails. -/
structure Rules (path : Path) (openAt : ℕ → List ℕ → Prop) : Prop where
  parameter : pk.take N = sk.P
  root : pk.drop N = sk.root
  forsSize : ∀ t l js f, (Gen.forsPkFromSig A' sk.P t l js f).length = N
  layerSize : ∀ i j x piece y, Gen.verifyLayer A' sk.P i j x piece = some y → y.length = N
  kept : ∀ i js (x p : Bytes), Reachable A' sk i js → x.length = N →
    p.length = 4 + V * N + 18 * N →
    Gen.verifyLayer A' sk.P i 2 x p = some sk.root → (position i 2).2 < 2^sk.b
  top : ∀ i js, Reachable A' sk i js → (position i 2).2 < 2^sk.b →
    BindsLayer H A' sk i 2 (path.middle i) sk.root
  middle : ∀ i js, Reachable A' sk i js → (position i 2).2 < 2^sk.b →
    BindsLayer H A' sk i 1 (path.lower i) (path.middle i)
  bottom : ∀ i js, Reachable A' sk i js → (position i 2).2 < 2^sk.b →
    BindsLayer H A' sk i 0 (path.fors i) (path.lower i)
  fors : ∀ i js piece, Reachable A' sk i js → (position i 2).2 < 2^sk.b →
    piece.length = K * (A + 1) * N →
    Gen.forsPkFromSig A' sk.P (position i 0).1 (position i 0).2 js piece = path.fors i →
    openAt i js ∧ Gen.forsSign H sk.P sk.S (position i 0).1 (position i 0).2 js =
      (path.fors i, piece)
  digest : ∀ m r i js, m.length = MSG_LEN → r.length = N →
    Gen.digest A' r sk.P sk.root m = (i, js) → openAt i js →
    m = signed ∧ Landing H sk signed r i js ATTEMPTS (start H sk signed)

/-- Data used to answer one request. The layer outputs include their next roots.
An exhausted scan is represented separately from an exhausted counter search. -/
structure Packet where
  r : Bytes
  index : ℕ
  indices : List ℕ
  fors : Bytes × Bytes
  zero : Option (Bytes × Bytes)
  one : Option (Bytes × Bytes)
  two : Option (Bytes × Bytes)

/-- Assemble the response without any direct table or secret-key access. -/
def visible : Option Packet → Option Bytes
  | none => none
  | some p => do
    let a ← p.zero
    let b ← p.one
    let c ← p.two
    pure (p.r ++ p.fors.2 ++ a.1 ++ b.1 ++ c.1)

/-- On a failed layer, later layers need no agreement. -/
def Realizes : Option Packet → Prop
  | none => Gen.randomizer H sk signed ATTEMPTS (start H sk signed) = none
  | some p =>
    Landing H sk signed p.r p.index p.indices ATTEMPTS (start H sk signed) ∧
    Gen.forsSign H sk.P sk.S (position p.index 0).1 (position p.index 0).2 p.indices = p.fors ∧
    Gen.signLayer H sk p.index 0 p.fors.1 = p.zero ∧
    (∀ a, p.zero = some a → Gen.signLayer H sk p.index 1 a.2 = p.one) ∧
    (∀ a b, p.zero = some a → p.one = some b → Gen.signLayer H sk p.index 2 b.2 = p.two)

theorem sign_visible (hm : signed.length = MSG_LEN) (packet : Option Packet)
    (h : Realizes H sk signed packet) : Gen.sign H sk signed = visible packet := by
  cases packet with
  | none =>
    unfold Realizes start at h
    simp only [Gen.sign, hm, ne_eq, not_true_eq_false, ↓reduceIte, id_bind, h, id_pure, visible]
  | some p =>
    obtain ⟨hr, hf, h0, h1, h2⟩ := h
    have hunt := (landing_iff H sk _ _ _ _ _ _).mp hr
    unfold start at hunt
    simp only [Gen.sign, hm, ne_eq, not_true_eq_false, ↓reduceIte, id_bind, hunt, hf, h0,
      visible]
    cases ez : p.zero with
    | none => rfl
    | some a =>
      simp only [h1 a ez]
      cases eo : p.one with
      | none => rfl
      | some b =>
        simp only [h2 a b ez eo]
        cases p.two with
        | none => rfl
        | some c => cases c; rfl

/-- Replay the exact optional bytes once the three canonical counters exist. -/
theorem reply (r f a b c u v w : Bytes) (i : ℕ) (js : List ℕ)
    (hm : signed.length = MSG_LEN)
    (hr : Gen.randomizer H sk signed ATTEMPTS (start H sk signed) = some (r, i, js))
    (hf : Gen.forsSign H sk.P sk.S (position i 0).1 (position i 0).2 js = (u, f))
    (ha : Gen.signLayer H sk i 0 u = some (a, v))
    (hb : Gen.signLayer H sk i 1 v = some (b, w))
    (hc : Gen.signLayer H sk i 2 w = some (c, sk.root)) :
    Gen.sign H sk signed = some (r ++ f ++ a ++ b ++ c) := by
  unfold start at hr
  simp only [Gen.sign, hm, ne_eq, not_true_eq_false, ↓reduceIte, id_bind,
    hr, hf, ha, hb, hc, id_pure]

/-- An accepted candidate must be the actual logged reply, even when the
attacker can submit arbitrary bytes after seeing the signing result. -/
theorem replay {path : Path} {openAt : ℕ → List ℕ → Prop}
    (rules : Rules H A' sk pk signed path openAt) (m sig : Bytes)
    (accept : Gen.verify A' pk m sig = true) :
    m = signed ∧ Gen.sign H sk signed = some sig := by
  unfold Gen.verify at accept
  split at accept
  · cases accept
  rename_i h
  have hm : m.length = MSG_LEN := by by_contra hn; exact h (.inr (.inl hn))
  have hs : sig.length = SIG := by by_contra hn; exact h (.inr (.inr hn))
  have hr : (sig.take N).length = N := by rw [List.length_take, hs]; decide
  obtain ⟨⟨i, js⟩, hd⟩ := Classical.indefiniteDescription
    (fun z : ℕ × List ℕ => Gen.digest A' (sig.take N) sk.P sk.root m = z) ⟨_, rfl⟩
  have reach : Reachable A' sk i js := ⟨_, _, hr, hm, hd⟩
  simp only [id_bind, id_pure, rules.parameter, rules.root, hd] at accept
  split at accept
  · rename_i x e0
    split at accept
    · rename_i y e1
      split at accept
      · rename_i z e2
        have hz : z = sk.root := eq_of_beq accept
        subst z
        have kept := rules.kept i js _ _ reach (rules.layerSize _ _ _ _ _ e1)
          (by simp only [List.length_drop, hs]; decide) e2
        obtain ⟨rfl, hc⟩ := rules.top i js reach kept _ _
          (rules.layerSize _ _ _ _ _ e1) (by simp only [List.length_drop, hs]; decide) e2
        obtain ⟨rfl, hb⟩ := rules.middle i js reach kept _ _
          (rules.layerSize _ _ _ _ _ e0) (by simp only [List.length_take, List.length_drop, hs]; decide) e1
        obtain ⟨hx, ha⟩ := rules.bottom i js reach kept _ _
          (rules.forsSize _ _ _ _) (by simp only [List.length_take, List.length_drop, hs]; decide) e0
        obtain ⟨ho, hf⟩ := rules.fors i js _ reach kept
          (by simp only [List.length_take, List.length_drop, hs]; decide) hx
        obtain ⟨rfl, hunt⟩ := rules.digest m _ i js hm hr hd ho
        refine ⟨rfl, (reply H sk m _ _ _ _ _ _ _ _ _ _ hm ((landing_iff H sk _ _ _ _ _ _).mp hunt) hf ha hb hc).trans ?_⟩
        simp only [List.append_assoc]
        rw [List.take_append_drop, List.take_append_drop, ← List.drop_drop,
          List.take_append_drop, List.take_append_drop]
      · cases accept
    · cases accept
  · cases accept

/-- A failed request cannot produce an allowed accepting forgery. -/
theorem failed {path : Path} {openAt : ℕ → List ℕ → Prop}
    (rules : Rules H A' sk pk signed path openAt)
    (h : Gen.sign H sk signed = none) (m sig : Bytes) :
    Gen.verify A' pk m sig ≠ true := by
  intro accept
  have he := (replay H A' sk pk signed rules m sig accept).2
  rw [h] at he
  cases he

/-- Byte-level fresh-pair test using a common visible response. -/
def Win (packet : Option Packet) (m sig : Bytes) : Prop :=
  Gen.verify A' pk m sig = true ∧ ¬ (m = signed ∧ visible packet = some sig)

theorem no_win {path : Path} {openAt : ℕ → List ℕ → Prop}
    (rules : Rules H A' sk pk signed path openAt)
    (hm : signed.length = MSG_LEN) (packet : Option Packet)
    (h : Realizes H sk signed packet) (m sig : Bytes) :
    ¬ Win A' pk signed packet m sig := by
  rintro ⟨accept, fresh⟩
  apply fresh
  rw [← sign_visible H sk signed hm packet h]
  exact replay H A' sk pk signed rules m sig accept

end leanSphincs.Spec.Release
