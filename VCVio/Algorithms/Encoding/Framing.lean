/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.Algorithms.Encoding
public import VCVio.Algorithms.Sha2
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Prefix-free byte framing for random-oracle routing

Length-prefixed and fixed-width tuple encodings supply injective maps into byte strings. Those
maps feed `RandomOracleRouting.route`: an injective encoder preserves the output measure of an
initially empty random oracle. Unframed concatenation of variable-length strings is not
injective; an explicit collision is recorded below.

BIP340-style tagged hashing builds the oracle input
`SHA256(tag) ‖ SHA256(tag) ‖ x`. Fixed-width repetition of the tag digest makes the framing map
injective in the digest and payload jointly, so distinct digests keep distinct tags' domains
disjoint before the outer SHA-256 is applied.
-/

public section

open VCVio.Algorithms

namespace VCVio.Algorithms.Encoding.Framing

/-! ## Length-prefixed framing -/

/-- Four-byte big-endian length prefix followed by the payload. -/
@[expose] def lengthPrefixed (xs : List UInt8) : List UInt8 :=
  Encoding.natToBytesBE xs.length 4 ++ xs

theorem lengthPrefixed_length (xs : List UInt8) :
    (lengthPrefixed xs).length = xs.length + 4 := by
  rw [lengthPrefixed, List.length_append, Encoding.natToBytesBE_length, Nat.add_comm]

/-- One-byte length prefix: injective on strings shorter than 256 bytes. -/
@[expose] def lengthPrefixed1 (xs : List UInt8) : List UInt8 :=
  UInt8.ofNat xs.length :: xs

theorem lengthPrefixed1_injective {a b : List UInt8}
    (ha : a.length < 256) (hb : b.length < 256)
    (h : lengthPrefixed1 a = lengthPrefixed1 b) : a = b := by
  have hlen : UInt8.ofNat a.length = UInt8.ofNat b.length := (List.cons.inj h).1
  have : a.length = b.length := by
    have := congrArg UInt8.toNat hlen
    simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  exact (List.cons.inj (by simpa [lengthPrefixed1] using h)).2

/-- The subtype of byte strings of length below 256, framed with a one-byte length injectively. -/
@[expose] def lengthPrefixed1Emb :
    {xs : List UInt8 // xs.length < 256} ↪ List UInt8 where
  toFun := fun xs => lengthPrefixed1 xs.1
  inj' := fun a b h => Subtype.ext (lengthPrefixed1_injective a.2 b.2 h)

/-- Four-byte length-prefixed framing (payload may exceed `2^32` only by truncation of the
length field; injectivity is stated for the one-byte prefix above and for fixed-width pairs). -/
theorem lengthPrefixed_take_prefix (xs : List UInt8) :
    (lengthPrefixed xs).take 4 = Encoding.natToBytesBE xs.length 4 := by
  simp [lengthPrefixed]

/-! ## Fixed-width concatenation -/

/-- Concatenate two byte strings of prescribed widths. -/
@[expose] def encodePair (_n _m : ℕ) (a b : List UInt8) : List UInt8 := a ++ b

theorem encodePair_injective {n : ℕ} {a₁ b₁ a₂ b₂ : List UInt8}
    (ha₁ : a₁.length = n) (ha₂ : a₂.length = n)
    (h : encodePair n b₁.length a₁ b₁ = encodePair n b₂.length a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    have := congrArg (List.take n) h
    simp only [encodePair] at this
    have h1 : List.take n (a₁ ++ b₁) = a₁ := by simp [← ha₁, List.take_left']
    have h2 : List.take n (a₂ ++ b₂) = a₂ := by simp [← ha₂, List.take_left']
    simpa [h1, h2] using this
  refine ⟨ha, ?_⟩
  have := congrArg (List.drop n) h
  simp only [encodePair, ha] at this
  have h1 : List.drop n (a₂ ++ b₁) = b₁ := by simp [← ha₂, List.drop_left']
  have h2 : List.drop n (a₂ ++ b₂) = b₂ := by simp [← ha₂, List.drop_left']
  simpa [h1, h2] using this

/-- Frame a left/right summand with a one-byte tag, then a one-byte length-prefixed payload. -/
@[expose] def encodeSum (x : List UInt8 ⊕ List UInt8) : List UInt8 :=
  match x with
  | .inl a => (0 : UInt8) :: lengthPrefixed1 a
  | .inr b => (1 : UInt8) :: lengthPrefixed1 b

theorem encodeSum_injective {a b : List UInt8 ⊕ List UInt8}
    (ha : match a with | .inl xs => xs.length < 256 | .inr xs => xs.length < 256)
    (hb : match b with | .inl xs => xs.length < 256 | .inr xs => xs.length < 256)
    (h : encodeSum a = encodeSum b) : a = b := by
  match a, b with
  | .inl xa, .inl xb =>
    simp only [encodeSum] at h
    exact congrArg Sum.inl (lengthPrefixed1_injective ha hb (List.cons.inj h).2)
  | .inr xa, .inr xb =>
    simp only [encodeSum] at h
    exact congrArg Sum.inr (lengthPrefixed1_injective ha hb (List.cons.inj h).2)
  | .inl _, .inr _ =>
    simp [encodeSum] at h
  | .inr _, .inl _ =>
    simp [encodeSum] at h

/-! ## Unframed concatenation is not injective -/

/-- Raw concatenation of variable-length strings collides: `[1] ‖ [2,3] = [1,2] ‖ [3]`. -/
theorem unframed_concat_not_injective :
    ∃ a b c d : List UInt8, a ++ b = c ++ d ∧ ¬ (a = c ∧ b = d) :=
  ⟨[1], [2, 3], [1, 2], [3], rfl, by decide⟩

/-! ## BIP340-style tagged framing -/

/-- Frame a payload under a fixed-width tag digest: `d ‖ d ‖ x`. -/
@[expose] def taggedFrame (tagDigest payload : List UInt8) : List UInt8 :=
  tagDigest ++ tagDigest ++ payload

theorem taggedFrame_injective {w : ℕ} {d₁ d₂ x₁ x₂ : List UInt8}
    (hd₁ : d₁.length = w) (hd₂ : d₂.length = w)
    (h : taggedFrame d₁ x₁ = taggedFrame d₂ x₂) :
    d₁ = d₂ ∧ x₁ = x₂ := by
  have hd : d₁ = d₂ := by
    have := congrArg (List.take w) h
    simp only [taggedFrame] at this
    have h1 : List.take w (d₁ ++ (d₁ ++ x₁)) = d₁ := by simp [← hd₁, List.take_left']
    have h2 : List.take w (d₂ ++ (d₂ ++ x₂)) = d₂ := by simp [← hd₂, List.take_left']
    simpa [h1, h2] using this
  refine ⟨hd, ?_⟩
  subst hd
  have := congrArg (List.drop (w + w)) h
  simp only [taggedFrame] at this
  have hdrop (x : List UInt8) :
      List.drop (w + w) (d₁ ++ (d₁ ++ x)) = x := by
    rw [← List.drop_drop]
    have h1 : List.drop w (d₁ ++ (d₁ ++ x)) = d₁ ++ x := by simp [← hd₁, List.drop_left']
    rw [h1]
    simp [← hd₁, List.drop_left']
  simpa [hdrop] using this

/-- Distinct tag digests keep framed inputs disjoint for every pair of payloads. -/
theorem taggedFrame_disjoint {w : ℕ} {d₁ d₂ x₁ x₂ : List UInt8}
    (hd₁ : d₁.length = w) (hd₂ : d₂.length = w) (hne : d₁ ≠ d₂) :
    taggedFrame d₁ x₁ ≠ taggedFrame d₂ x₂ := by
  intro h
  exact hne (taggedFrame_injective hd₁ hd₂ h).1

/-- BIP340 tagged hash: `SHA256(SHA256(tag) ‖ SHA256(tag) ‖ x)`. -/
@[expose] def taggedHash (tag payload : ByteArray) : ByteArray :=
  let d := Sha2.sha256 tag
  Sha2.sha256 (d ++ d ++ payload)

@[simp] theorem taggedHash_size (tag payload : ByteArray) :
    (taggedHash tag payload).size = 32 := by
  simp [taggedHash]

/-- Tag digests produced by SHA-256 always have width 32. -/
theorem sha256_tagDigest_size (tag : ByteArray) : (Sha2.sha256 tag).size = 32 :=
  Sha2.sha256_size tag

/-- Framed tagged list inputs with distinct width-`w` digests never collide. -/
theorem taggedFrame_of_ne {w : ℕ} {d₁ d₂ x₁ x₂ : List UInt8}
    (hd₁ : d₁.length = w) (hd₂ : d₂.length = w) (hne : d₁ ≠ d₂) :
    taggedFrame d₁ x₁ ≠ taggedFrame d₂ x₂ :=
  taggedFrame_disjoint hd₁ hd₂ hne

end VCVio.Algorithms.Encoding.Framing
