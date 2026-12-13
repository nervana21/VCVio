/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.Schemes.Schnorr.KeyTweak
public import Mathlib.Algebra.Field.ZMod

/-!
# Additive tweak completeness on `ZMod 7`
-/

public section

open Schnorr.KeyTweak

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example : applyTweak (g := (1 : ZMod 7)) (3 : ZMod 7) (4 : ZMod 7) = 0 := by decide

example : applyTweakSk (3 : ZMod 7) (4 : ZMod 7) = 0 := by decide

example : untweak (1 : ZMod 7) (applyTweak (1 : ZMod 7) (5 : ZMod 7) (2 : ZMod 7))
    (2 : ZMod 7) = 5 := by
  decide

end
