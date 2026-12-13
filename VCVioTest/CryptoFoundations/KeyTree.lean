/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.MultiSignatureAlg

/-!
# Bottom-up versus top-down key-tree tables

Executable checks that bottom-up canonicalisation records children before parents, while
top-down records the root first.
-/

public section

open KeyTree

/-- Pair-sum aggregator on natural numbers. -/
def sumAgg (a b : ℕ) : ℕ := a + b

private abbrev tree2 : KeyTree ℕ :=
  node (node (leaf 1) (leaf 2)) (node (leaf 3) (leaf 4))

/-- Two-leaf tables agree on aggregate keys. -/
example :
    (canonTable sumAgg (node (leaf 1) (leaf 2))).map (·.aggKey) =
      (canonTableTopDown sumAgg (node (leaf 1) (leaf 2))).map (·.aggKey) := by
  simp [canonTable, canonTableTopDown, aggregate, sumAgg]

/-- Depth-2 bottom-up head aggregate is the left child `1+2 = 3`. -/
example :
    ((canonTable sumAgg tree2).head?.map (·.aggKey)) = some 3 := by
  simp [tree2, canonTable, aggregate, sumAgg]

/-- Depth-2 top-down head aggregate is the root `3+7 = 10`. -/
example :
    ((canonTableTopDown sumAgg tree2).head?.map (·.aggKey)) = some 10 := by
  simp [tree2, canonTableTopDown, aggregate, sumAgg]

/-- The two builders disagree on the first aggregate for this depth-2 tree. -/
example :
    (canonTable sumAgg tree2).head?.map (·.aggKey) ≠
      (canonTableTopDown sumAgg tree2).head?.map (·.aggKey) := by
  simp [tree2, canonTable, canonTableTopDown, aggregate, sumAgg]

end
