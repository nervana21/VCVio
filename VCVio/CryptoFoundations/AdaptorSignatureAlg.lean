/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.CryptoFoundations.SignatureAlg

/-!
# Adaptor signatures over a hard relation

An adaptor signature scheme relative to a hard relation `r : X → W → Bool` produces a
pre-signature on a statement `x` that becomes an ordinary signature once a witness `w` with
`r x w` is supplied. The interface exposes pre-signing, adaptation, extraction of a witness from
a pre-signature/signature pair, and ordinary verification. Security notions below are
pre-signature unforgeability, adaptability, and witness extractability.

`Adaptable` / `Extractable` take the relation as a `Bool`-valued predicate so they apply to any
`GenerableRelation` (including `DiffieHellman.dlogGenerable`) by passing `r` from the generator.
-/

public section

universe u v

open OracleComp OracleSpec
open scoped ENNReal

/-- Adaptor signature scheme for messages `M`, keys `PK`/`SK`, statements `X`, witnesses `W`,
pre-signatures `Pre`, and signatures `S`. -/
structure AdaptorSignatureAlg (m : Type → Type v) [Monad m]
    (M PK SK X W Pre S : Type) where
  /-- Sample a key pair. -/
  keygen : m (PK × SK)
  /-- Produce a pre-signature on `(msg, x)`. -/
  preSign : PK → SK → M → X → m Pre
  /-- Adapt a pre-signature into a signature using a witness. -/
  adapt : PK → M → X → Pre → W → m S
  /-- Extract a witness from a pre-signature and a completed signature. -/
  extract : PK → M → X → Pre → S → m (Option W)
  /-- Verify a completed signature. -/
  verify : PK → M → X → S → m Bool
  /-- Verify a pre-signature. -/
  preVerify : PK → M → X → Pre → m Bool

namespace AdaptorSignatureAlg

variable {m : Type → Type v} [Monad m]
variable {M PK SK X W Pre S : Type}

/-- Adaptability: adapting an honestly produced pre-signature with a valid witness verifies. -/
@[expose] def Adaptable
    (alg : AdaptorSignatureAlg m M PK SK X W Pre S)
    (runtime : ProbCompRuntime m)
    (r : X → W → Bool) (δ : ℝ≥0∞) : Prop :=
  ∀ (pk : PK) (sk : SK) (msg : M) (x : X) (w : W),
    r x w = true →
      runtime.evalDist (do
        let pre ← alg.preSign pk sk msg x
        let σ ← alg.adapt pk msg x pre w
        alg.verify pk msg x σ) {true} ≥ 1 - δ

/-- Adaptability relative to a `GenerableRelation`'s relation predicate. -/
@[expose] def Adaptable.ofGenerable
    (alg : AdaptorSignatureAlg m M PK SK X W Pre S)
    (runtime : ProbCompRuntime m)
    {r : X → W → Bool} (_hr : GenerableRelation X W r) (δ : ℝ≥0∞) : Prop :=
  Adaptable alg runtime r δ

/-- Witness extractability: from a verifying pre-signature and signature one recovers a witness. -/
@[expose] def Extractable
    (alg : AdaptorSignatureAlg m M PK SK X W Pre S)
    (runtime : ProbCompRuntime m)
    (r : X → W → Bool) (δ : ℝ≥0∞) : Prop :=
  ∀ (pk : PK) (msg : M) (x : X) (pre : Pre) (σ : S),
    runtime.evalDist (do
      let preOk ← alg.preVerify pk msg x pre
      let ok ← alg.verify pk msg x σ
      if preOk && ok then
        let w? ← alg.extract pk msg x pre σ
        return match w? with
          | some w => r x w
          | none => false
      else
        return true) {true} ≥ 1 - δ

/-- Extractability relative to a `GenerableRelation`'s relation predicate. -/
@[expose] def Extractable.ofGenerable
    (alg : AdaptorSignatureAlg m M PK SK X W Pre S)
    (runtime : ProbCompRuntime m)
    {r : X → W → Bool} (_hr : GenerableRelation X W r) (δ : ℝ≥0∞) : Prop :=
  Extractable alg runtime r δ

/-- Pre-signature unforgeability adversary. -/
structure PreUnforgeableAdversary
    {ι : Type u} {spec : OracleSpec ι}
    (_alg : AdaptorSignatureAlg (OracleComp spec) M PK SK X W Pre S) where
  /-- Return a message, statement, and forged pre-signature. -/
  main (pk : PK) : OracleComp spec (M × X × Pre)

/-- Pre-signature unforgeability experiment: the forged pre-signature verifies. -/
@[expose] noncomputable def preUnforgeableExperiment {ι : Type u} {spec : OracleSpec ι}
    (alg : AdaptorSignatureAlg (OracleComp spec) M PK SK X W Pre S)
    (adv : PreUnforgeableAdversary alg) : OracleComp spec Bool := do
  let (pk, _sk) ← alg.keygen
  let (msg, x, pre) ← adv.main pk
  alg.preVerify pk msg x pre

@[expose] noncomputable def preUnforgeableAdvantage {ι : Type u} {spec : OracleSpec ι}
    (alg : AdaptorSignatureAlg (OracleComp spec) M PK SK X W Pre S)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : PreUnforgeableAdversary alg) : ℝ≥0∞ :=
  runtime.evalDist (preUnforgeableExperiment alg adv) {true}

end AdaptorSignatureAlg
