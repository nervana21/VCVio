/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import Mathlib.Algebra.Module.Basic

/-!
# Sign-involution quotient for x-only Schnorr

BIP340 identifies a curve point with its negation by publishing only the x-coordinate and a
canonical y-parity. This module packages that identification abstractly: a sign involution
`σ : G → G` with `σ (σ P) = P` that is an `F`-linear additive map, together with a canonical
section that picks one representative of each `{P, σ P}` orbit. The subtype `XOnly` of canonical
points is the carrier for x-only commitments and keys.
-/

public section

namespace Schnorr.Quotient

variable {F : Type*} [CommRing F]
variable {G : Type*} [AddCommGroup G] [Module F G]

/-- Data of a sign involution on an `F`-module together with a canonical representative map. -/
structure SignInvolution (G : Type*) [AddCommGroup G] [Module F G] where
  /-- The involution, typically `P ↦ -P`. -/
  sigma : G → G
  /-- Applying the involution twice is the identity. -/
  isInvolution : ∀ P, sigma (sigma P) = P
  /-- The involution is `F`-linear. -/
  map_smul : ∀ (a : F) (P : G), sigma (a • P) = a • sigma P
  /-- The involution is an additive group homomorphism. -/
  map_add : ∀ P Q, sigma (P + Q) = sigma P + sigma Q
  /-- Canonical representative of the orbit `{P, sigma P}`. -/
  canonical : G → G
  /-- The canonical map lands on a fixed point of itself. -/
  canonical_idempotent : ∀ P, canonical (canonical P) = canonical P
  /-- Canonicalisation sends `P` to either `P` or `sigma P`. -/
  canonical_orbit : ∀ P, canonical P = P ∨ canonical P = sigma P
  /-- Canonicalisation identifies `P` with `sigma P`. -/
  canonical_sigma : ∀ P, canonical (sigma P) = canonical P

namespace SignInvolution

variable (ι : SignInvolution (F := F) G)

@[simp] theorem sigma_sigma (P : G) : ι.sigma (ι.sigma P) = P := ι.isInvolution P

@[simp] theorem canonical_canonical (P : G) :
    ι.canonical (ι.canonical P) = ι.canonical P := ι.canonical_idempotent P

theorem map_zero : ι.sigma 0 = 0 := by
  simpa using ι.map_smul (0 : F) 0

/-- Negation as the involution, with a supplied even-y (or similar) canonical section. -/
def ofNeg (canonical : G → G)
    (hidem : ∀ P, canonical (canonical P) = canonical P)
    (horbit : ∀ P, canonical P = P ∨ canonical P = -P)
    (hsigma : ∀ P, canonical (-P) = canonical P) :
    SignInvolution (F := F) G where
  sigma := Neg.neg
  isInvolution := neg_neg
  map_smul a P := by rw [smul_neg]
  map_add P Q := by rw [neg_add]
  canonical := canonical
  canonical_idempotent := hidem
  canonical_orbit := horbit
  canonical_sigma := hsigma

end SignInvolution

/-- An x-only point is a canonical representative for a sign involution. -/
@[expose] def XOnly (ι : SignInvolution (F := F) G) : Type _ :=
  {P : G // ι.canonical P = P}

namespace XOnly

variable (ι : SignInvolution (F := F) G)

/-- Lift an ordinary point to its x-only representative. -/
@[expose] def lift (P : G) : XOnly ι :=
  ⟨ι.canonical P, ι.canonical_idempotent P⟩

theorem lift_sigma (P : G) : lift ι (ι.sigma P) = lift ι P :=
  Subtype.ext (ι.canonical_sigma P)

/-- Forget the canonicity proof. -/
@[expose] def toPoint (P : XOnly ι) : G := P.1

@[simp] theorem toPoint_lift (P : G) : toPoint ι (lift ι P) = ι.canonical P := rfl

/-- Schnorr verification equation on ordinary points: `s • g = R + e • P`. -/
@[expose] def verifies (g R P : G) (s e : F) : Prop :=
  s • g = R + e • P

/-- The verification equation is preserved by the sign involution. -/
theorem verifies_sigma {g R P : G} {s e : F}
    (h : verifies g R P s e) :
    verifies (ι.sigma g) (ι.sigma R) (ι.sigma P) s e := by
  dsimp [verifies] at h ⊢
  have := congrArg ι.sigma h
  simpa [ι.map_smul, ι.map_add] using this

/-- Check the Schnorr equation on x-only points. -/
@[expose] def verify (g R P : XOnly ι) (s e : F) : Prop :=
  verifies g.1 R.1 P.1 s e

/-- On already-canonical points, ordinary verification is x-only verification. -/
theorem verify_mk {g R P : G} {s e : F}
    (hg : ι.canonical g = g) (hR : ι.canonical R = R) (hP : ι.canonical P = P)
    (h : verifies g R P s e) :
    verify ι ⟨g, hg⟩ ⟨R, hR⟩ ⟨P, hP⟩ s e := h

/-- Lifting then verifying agrees with verifying the canonical representatives. -/
theorem verify_lift {g R P : G} {s e : F}
    (hg : ι.canonical g = g)
    (h : verifies g (ι.canonical R) (ι.canonical P) s e) :
    verify ι ⟨g, hg⟩ (lift ι R) (lift ι P) s e := h

end XOnly

end Schnorr.Quotient
