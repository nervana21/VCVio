/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import Mathlib.Algebra.Module.Basic
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Additive key tweaks and Pay-to-Contract binding

An additive tweak sends a public key `P` to `P + t • g`. Pay-to-Contract (BIP341 Taproot,
BIP327 `ApplyTweak`) derives the tweak from a commitment hash: `Q = P + H(P, c) • g`. Binding
says that a fixed output key `Q` determines at most one commitment once `H` is injective in that
commitment and the map `t ↦ t • g` is injective. Completeness of secret-key tweaking is the
identity `(sk + t) • g = sk • g + t • g`. The named reduction `untweakAdv` turns a discrete-log
solver against a tweaked key into one against the untweaked key.

The tweaked discrete-log game is `hardRelationExperiment` for
`tweakedDlogGenerable`, the additive shift of `DiffieHellman.dlogGenerable`.
-/

public section

open OracleComp
open scoped ENNReal

namespace Schnorr.KeyTweak

variable {F : Type} [Field F]
variable {G : Type} [AddCommGroup G] [Module F G]

/-! ## Additive tweaks -/

/-- Apply an additive tweak: `P ↦ P + t • g`. -/
@[expose] def applyTweak (g P : G) (t : F) : G := P + t • g

@[simp] theorem applyTweak_zero (g P : G) : applyTweak g P (0 : F) = P := by
  simp [applyTweak]

theorem applyTweak_add (g P : G) (t₁ t₂ : F) :
    applyTweak g (applyTweak g P t₁) t₂ = applyTweak g P (t₁ + t₂) := by
  simp [applyTweak, add_smul, add_assoc]

/-- Secret-key form of an additive tweak. -/
@[expose] def applyTweakSk (sk t : F) : F := sk + t

theorem applyTweak_smul (g : G) (sk t : F) :
    applyTweak g (sk • g) t = applyTweakSk sk t • g := by
  simp [applyTweak, applyTweakSk, add_smul]

/-- Invert a tweak when the tweak scalar is known. -/
@[expose] def untweak (g Q : G) (t : F) : G := Q - t • g

@[simp] theorem untweak_applyTweak (g P : G) (t : F) :
    untweak g (applyTweak g P t) t = P := by
  simp [untweak, applyTweak]

@[simp] theorem applyTweak_untweak (g Q : G) (t : F) :
    applyTweak g (untweak g Q t) t = Q := by
  simp [untweak, applyTweak]

/-! ## Pay-to-Contract -/

/-- Pay-to-Contract tweak: `Q = P + H(P, c) • g`. -/
@[expose] def payToContract {α : Type} (H : G → α → F) (g P : G) (c : α) : G :=
  applyTweak g P (H P c)

/-- Binding hypotheses for Pay-to-Contract. -/
structure P2CBinding {α : Type} (H : G → α → F) (g : G) : Prop where
  /-- The hash is injective in the commitment for each fixed base key. -/
  hash_inj : ∀ P, Function.Injective (H P)
  /-- Scalar multiplication by the generator is injective. -/
  smul_inj : Function.Injective fun t : F => t • g

/-- If two Pay-to-Contract outputs agree and share the base key, the commitments agree. -/
theorem p2c_commit_eq_of_eq {α : Type} {H : G → α → F} {g P : G} {c₁ c₂ : α}
    (hbind : P2CBinding H g)
    (h : payToContract H g P c₁ = payToContract H g P c₂) : c₁ = c₂ := by
  have : H P c₁ • g = H P c₂ • g := by
    have := congrArg (fun Q => Q - P) h
    simpa [payToContract, applyTweak] using this
  exact hbind.hash_inj P (hbind.smul_inj this)

/-- Equal Pay-to-Contract outputs with equal hash values share a base key. -/
theorem p2c_base_eq_of_eq_of_hash {α : Type} {H : G → α → F} {g : G} {P₁ P₂ : G} {c : α}
    (hH : H P₁ c = H P₂ c)
    (h : payToContract H g P₁ c = payToContract H g P₂ c) : P₁ = P₂ := by
  have : P₁ + H P₁ c • g = P₂ + H P₂ c • g := h
  rw [hH] at this
  exact add_right_cancel this

/-! ## Tweaked discrete-log experiment -/

/-- Completeness of tweaking: the tweaked secret opens the tweaked public key. -/
theorem tweaked_opens (g : G) (sk t : F) :
    applyTweakSk sk t • g = applyTweak g (sk • g) t :=
  (applyTweak_smul g sk t).symm

/-- Discrete-log relation on keys shifted by a known additive tweak `t`. -/
@[expose] def tweakedDlogGenerable [SampleableType F] [DecidableEq G] (g : G) (t : F) :
    GenerableRelation G F (fun pk sk => decide (sk • g = pk)) where
  gen := do
    let sk ← $ᵗ F
    return (applyTweak g (sk • g) t, applyTweakSk sk t)
  gen_sound := fun pk wsk h => by
    obtain ⟨sk, _, hpure⟩ := (mem_support_bind_iff _ _ _).mp h
    simp only [mem_support_pure_iff] at hpure
    cases hpure
    exact decide_eq_true (tweaked_opens g sk t)

/-- Hard-relation experiment on a tweaked key. -/
@[expose] def tweakedHardRelationExperiment [SampleableType F] [DecidableEq G]
    (g : G) (t : F) (adversary : G → ProbComp F) : ProbComp Bool :=
  hardRelationExperiment (tweakedDlogGenerable g t) adversary

/-- Named reduction: subtract the known tweak from a solver against the tweaked key. -/
@[expose] def untweakAdv (g : G) (t : F) (adversary : G → ProbComp F) : G → ProbComp F :=
  fun pk => do
    let sk' ← adversary (pk + t • g)
    return sk' - t

theorem smul_eq_iff_of_injective {g : G} (hsmul : Function.Injective fun x : F => x • g)
    {sk' sk t : F} : sk' • g = (sk + t) • g ↔ sk' = sk + t :=
  ⟨fun h => hsmul (by simpa [add_smul] using h), fun h => by simp [h, add_smul]⟩

theorem untweak_sk_eq_of_smul {g : G} (hsmul : Function.Injective fun x : F => x • g)
    {sk' sk t : F} (h : sk' • g = (sk + t) • g) : sk' - t = sk := by
  have := (smul_eq_iff_of_injective hsmul).1 h
  exact sub_eq_of_eq_add this

/-- Running the tweaked experiment and comparing to the untweaked reduction use the same
adversary call on `sk • g + t • g`. -/
theorem untweakAdv_call (g : G) (t : F) (adversary : G → ProbComp F) (sk : F) :
    untweakAdv g t adversary (sk • g) =
      (do
        let sk' ← adversary (sk • g + t • g)
        return sk' - t) := rfl

end Schnorr.KeyTweak
