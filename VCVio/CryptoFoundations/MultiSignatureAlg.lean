/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.CryptoFoundations.SignatureAlg.RomQueryCount
public import VCVio.OracleComp.QueryTracking.QueryBound
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Find

/-!
# Multi-signature algorithms and bottom-up key-tree canonicalisation

A concurrent two-round preprocessing multi-signature scheme exposes nonce commitment (`sign`),
partial signing (`sign'`), and combination (`sign''`) beside ordinary key generation and
verification. Before any monadic reduction touches an aggregate key tree, the pure
`KeyTree.canonTable` builder fills an association list of aggregate keys bottom-up (leaves first,
then parents). Looking up with `List.find?` therefore returns the first recorded canonical
representation, matching append-at-end insertion order. Top-down traversal is recorded as a
negative executable example: it reads child aggregates before they exist.

Chosen-key unforgeability follows the `AggregateSignatureAlg` shape: the adversary has a logged
honest singleton signing oracle (both rounds under a one-key list) and must forge a verifying
multi-signature that names the honest key on a message never requested from that oracle.
-/

public section

universe u v

open OracleComp OracleSpec
open scoped ENNReal

/-- Concurrent two-round preprocessing multi-signature scheme. -/
structure MultiSignatureAlg (m : Type → Type v) [Monad m]
    (M PK SK NonceCommit PartialSig S : Type) where
  /-- Sample a key pair. -/
  keygen : m (PK × SK)
  /-- First round: commit to signing nonces. -/
  sign : PK → SK → M → m NonceCommit
  /-- Second round: produce a partial signature given all nonce commitments. -/
  sign' : PK → SK → M → List NonceCommit → m PartialSig
  /-- Combine partial signatures into a final signature. -/
  sign'' : List PK → M → List PartialSig → m S
  /-- Verify a multi-signature under an ordered list of public keys. -/
  verify : List PK → M → S → m Bool

namespace MultiSignatureAlg

variable {m : Type → Type v} [Monad m]
variable {M PK SK NonceCommit PartialSig S : Type}

/-- Completeness up to error `δ` for a fixed key list: both signing rounds, combination and
verification succeed except with probability `δ`. -/
@[expose] def Complete
    (alg : MultiSignatureAlg m M PK SK NonceCommit PartialSig S)
    (runtime : ProbCompRuntime m) (δ : ℝ≥0∞) : Prop :=
  ∀ (pks : List PK) (sks : List SK) (msg : M),
    pks.length = sks.length →
      runtime.evalDist (do
        let pairs := List.zip pks sks
        let commits ← pairs.mapM fun pksk => alg.sign pksk.1 pksk.2 msg
        let partials ← pairs.mapM fun pksk => alg.sign' pksk.1 pksk.2 msg commits
        let σ ← alg.sign'' pks msg partials
        alg.verify pks msg σ) {true} ≥ 1 - δ

/-- Honest singleton signing: both rounds and combination under a one-key list. -/
@[expose] def honestSign {ι : Type u} {spec : OracleSpec ι}
    (alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S)
    (pk : PK) (sk : SK) (msg : M) : OracleComp spec S := do
  let c ← alg.sign pk sk msg
  let p ← alg.sign' pk sk msg [c]
  alg.sign'' [pk] msg [p]

/-- Logged signing oracle answering with `honestSign`. -/
@[expose] def signingOracle {ι : Type u} {spec : OracleSpec ι}
    (alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S)
    (pk : PK) (sk : SK) :
    QueryImpl (M →ₒ S) (WriterT (QueryLog (M →ₒ S)) (OracleComp spec)) :=
  QueryImpl.withLogging ⟨alg.honestSign pk sk⟩

/-- Run against ambient `spec` and the honest singleton signing oracle. -/
@[expose] def runWithSigningOracle {ι : Type u} {spec : OracleSpec ι}
    (alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S)
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp (spec + (M →ₒ S)) α) :
    OracleComp spec (α × QueryLog (M →ₒ S)) :=
  (simulateQ (spec.passthrough + alg.signingOracle pk sk) oa).run

/-- Chosen-key multi-signature adversary with a signing oracle for the honest key. -/
structure UnforgeableAdversary
    {ι : Type u} {spec : OracleSpec ι}
    (_alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S) where
  /-- Produce a forgery under a list of keys that may include adversarial keys. -/
  main (pk : PK) : OracleComp (spec + (M →ₒ S)) (List PK × M × S)

/-- In the random-oracle model, the adversary makes at most `qH` hash queries and `qS` signing
queries on every path (`SignatureAlg.IsHashQuery` / `IsSignQuery`). -/
@[expose] def UnforgeableAdversary.RomQueryBound {ι : Type} {hs : OracleSpec ι}
    {alg : MultiSignatureAlg (OracleComp (unifSpec + hs)) M PK SK NonceCommit PartialSig S}
    (adv : UnforgeableAdversary alg) (qH qS : ℕ) : Prop :=
  ∀ pk, IsQueryBoundP (adv.main pk) (SignatureAlg.IsHashQuery (hs := hs) (M := M) (S := S)) qH ∧
    IsQueryBoundP (adv.main pk) (SignatureAlg.IsSignQuery (hs := hs) (M := M) (S := S)) qS

/-- Chosen-key experiment: the forgery verifies, names the honest key, and uses a message never
submitted to the honest signing oracle. -/
@[expose] noncomputable def unforgeableExperiment {ι : Type u} {spec : OracleSpec ι}
    [DecidableEq PK] [DecidableEq M]
    (alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S)
    (adv : UnforgeableAdversary alg) : OracleComp spec Bool := do
  let (pk, sk) ← alg.keygen
  let ((pks, msg, σ), log) ← alg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← alg.verify pks msg σ
  return decide (pk ∈ pks) && !log.wasQueried msg && verified

@[expose] noncomputable def unforgeableAdvantage {ι : Type u} {spec : OracleSpec ι}
    [DecidableEq PK] [DecidableEq M]
    (alg : MultiSignatureAlg (OracleComp spec) M PK SK NonceCommit PartialSig S)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : UnforgeableAdversary alg) : ℝ≥0∞ :=
  runtime.evalDist (unforgeableExperiment alg adv) {true}

end MultiSignatureAlg

/-! ## Pure key-tree canonicalisation -/

/-- Binary key tree with public keys at the leaves. -/
inductive KeyTree (PK : Type) where
  /-- A leaf holding one public key. -/
  | leaf : PK → KeyTree PK
  /-- An internal node with left and right children. -/
  | node : KeyTree PK → KeyTree PK → KeyTree PK
  deriving DecidableEq, Repr

namespace KeyTree

variable {PK : Type}

/-- Aggregate a tree with a binary combiner, evaluating children before the parent. -/
@[expose] def aggregate (agg : PK → PK → PK) : KeyTree PK → PK
  | leaf pk => pk
  | node l r => agg (aggregate agg l) (aggregate agg r)

/-- One recorded association of an aggregate key to the child keys that produced it. -/
structure CanonEntry (PK : Type) where
  /-- Aggregate public key. -/
  aggKey : PK
  /-- Left child key (leaf or prior aggregate). -/
  left : PK
  /-- Right child key (leaf or prior aggregate). -/
  right : PK
  deriving Repr

/-- Bottom-up association list: children are inserted before parents, and new entries are
appended at the end so `List.find?` returns the first recorded explanation of a colliding
aggregate. -/
@[expose] def canonTable (agg : PK → PK → PK) : KeyTree PK → List (CanonEntry PK)
  | leaf _ => []
  | node l r =>
      let leftTbl := canonTable agg l
      let rightTbl := canonTable agg r
      let lk := aggregate agg l
      let rk := aggregate agg r
      leftTbl ++ rightTbl ++ [⟨agg lk rk, lk, rk⟩]

/-- Look up the first recorded canonical children of an aggregate key. -/
@[expose] def findCanon [DecidableEq PK] (table : List (CanonEntry PK)) (key : PK) :
    Option (PK × PK) :=
  (table.find? fun e => e.aggKey = key).map fun e => (e.left, e.right)

/-- Every internal node's aggregate appears in its bottom-up table. -/
theorem mem_canonTable_aggregate (agg : PK → PK → PK) (l r : KeyTree PK) :
    ⟨aggregate agg (node l r), aggregate agg l, aggregate agg r⟩ ∈
      canonTable agg (node l r) := by
  simp [canonTable, aggregate]

/-- `findCanon` on a bottom-up table returns the first matching entry. -/
theorem findCanon_eq_find? [DecidableEq PK]
    (table : List (CanonEntry PK)) (key : PK) :
    findCanon table key =
      (table.find? fun e => e.aggKey = key).map fun e => (e.left, e.right) := rfl

/-- Top-down table builder: parents are inserted before children. On a fresh tree this records
parent aggregates whose children are not yet in the table — the ordering bug behind NestedMuSig2's
`canonKeyRep` fallback. -/
@[expose] def canonTableTopDown (agg : PK → PK → PK) : KeyTree PK → List (CanonEntry PK)
  | leaf _ => []
  | node l r =>
      let lk := aggregate agg l
      let rk := aggregate agg r
      ⟨agg lk rk, lk, rk⟩ :: canonTableTopDown agg l ++ canonTableTopDown agg r

/-- On the two-leaf tree, bottom-up and top-down produce the same single entry. -/
theorem canonTable_eq_topDown_node_leaves (agg : PK → PK → PK) (a b : PK) :
    canonTable agg (node (leaf a) (leaf b)) =
      canonTableTopDown agg (node (leaf a) (leaf b)) := by
  simp [canonTable, canonTableTopDown, aggregate]

/-- Bottom-up depth-2 table ends with the root aggregate; top-down starts with it. -/
theorem canonTable_bottomUp_last_is_root (agg : PK → PK → PK) (a b c d : PK) :
    (canonTable agg (node (node (leaf a) (leaf b)) (node (leaf c) (leaf d)))).getLast? =
      some ⟨agg (agg a b) (agg c d), agg a b, agg c d⟩ := by
  simp [canonTable, aggregate, List.getLast?]

/-- Top-down depth-2 table starts with the root aggregate. -/
theorem canonTableTopDown_head_is_root (agg : PK → PK → PK) (a b c d : PK) :
    (canonTableTopDown agg
      (node (node (leaf a) (leaf b)) (node (leaf c) (leaf d)))).head? =
      some ⟨agg (agg a b) (agg c d), agg a b, agg c d⟩ := by
  simp [canonTableTopDown, aggregate]

/-- On a depth-2 tree, top-down's head is the root while bottom-up's head is the left child
aggregate (when that child exists as a node). -/
theorem canonTable_head_eq_left_child (agg : PK → PK → PK) (a b c d : PK) :
    (canonTable agg (node (node (leaf a) (leaf b)) (node (leaf c) (leaf d)))).head? =
      some ⟨agg a b, a, b⟩ := by
  simp [canonTable, aggregate]

/-- When the root aggregate differs from the left-child aggregate, the two builders disagree on
the first table entry. -/
theorem canonTable_ne_topDown_depth2 (agg : PK → PK → PK)
    (a b c d : PK)
    (hdisj : agg (agg a b) (agg c d) ≠ agg a b) :
    (canonTable agg (node (node (leaf a) (leaf b)) (node (leaf c) (leaf d)))).head? ≠
      (canonTableTopDown agg
        (node (node (leaf a) (leaf b)) (node (leaf c) (leaf d)))).head? := by
  rw [canonTable_head_eq_left_child, canonTableTopDown_head_is_root]
  intro h
  exact hdisj (by
    have := congrArg (fun o : Option (CanonEntry PK) => o.map (·.aggKey)) h
    simp at this
    exact this.symm)

end KeyTree
