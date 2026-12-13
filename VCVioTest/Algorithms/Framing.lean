/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.Algorithms.Encoding.Framing

/-!
# Framing injectivity and concatenation collisions

Executable checks for length-prefixed and tagged framing, plus the unframed concatenation
counterexample.
-/

public section

open VCVio.Algorithms.Encoding.Framing

/-- One-byte length prefix distinguishes short payloads. -/
example : lengthPrefixed1 [1, 2] ≠ lengthPrefixed1 [1, 2, 3] := by decide

/-- Unframed concatenation collides. -/
example : ∃ a b c d : List UInt8, a ++ b = c ++ d ∧ ¬ (a = c ∧ b = d) :=
  unframed_concat_not_injective

/-- Tagged frames with width-1 digests `[0]` and `[1]` are distinct. -/
example : taggedFrame [0] ([] : List UInt8) ≠ taggedFrame [1] [] := by decide

/-- Length-prefixed strings of unequal payloads differ. -/
example : lengthPrefixed1 ([] : List UInt8) ≠ lengthPrefixed1 [0] := by decide

end
