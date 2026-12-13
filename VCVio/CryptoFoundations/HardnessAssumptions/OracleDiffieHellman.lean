/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Oracle Diffie–Hellman (ODH)

The oracle Diffie–Hellman problem gives the adversary `(g, a • g)` together with an oracle that,
on input `Y`, returns `a • Y`. The adversary wins by computing `a • (b • g)` for a challenge
`b • g` that it must not have queried to the oracle. This is the assumption used by active
ECDH-in-ROM protocols such as BIP352 Silent Payments.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleDiffieHellman

variable {F : Type} [Field F]
variable {G : Type} [AddCommGroup G] [Module F G]

/-- ODH oracle: on input `Y`, return `a • Y`. -/
@[expose] def odhOracle (a : F) : QueryImpl (G →ₒ G) ProbComp :=
  ⟨fun Y => pure (a • Y)⟩

/-- An ODH adversary receives `(g, A = a • g)` and may query the ODH oracle, returning a claimed
`a • B` for the challenge `B = b • g`. -/
structure Adversary (G : Type) where
  /-- Interact with the ODH oracle and produce a CDH guess. -/
  main : G → G → OracleComp (G →ₒ G) G

/-- The ODH experiment. It samples uniform `a, b`, gives the adversary `(g, a • g)`, answers
ODH queries by multiplying by `a`, and wins when the adversary outputs `a • (b • g)` without
having queried `b • g`. -/
@[expose] def experiment [DecidableEq G] [SampleableType F]
    (g : G) (adv : Adversary G) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  let A := a • g
  let B := b • g
  let (guess, log) ← (simulateQ (QueryImpl.withLogging (odhOracle a)) (adv.main g A)).run
  return decide (guess = a • B) && !log.wasQueried B

/-- ODH success probability of a named adversary under the identity `ProbComp` runtime. -/
@[expose] noncomputable def advantage [DecidableEq G] [SampleableType F]
    (g : G) (adv : Adversary G) : ℝ≥0∞ :=
  let exp : ProbComp Bool := @experiment F _ G _ _ _ _ g adv
  Pr{let ok ← exp}[ok = true]

/-- Query-bounded ODH adversary: at most `q` ODH oracle queries on every path. -/
@[expose] def Adversary.QueryBound (adv : Adversary G) (q : ℕ) : Prop :=
  ∀ g A, IsQueryBoundP (adv.main g A) (fun _ => true) q

/-- Oracle-free wrapper: run the ODH adversary against a logging oracle that answers `0`. -/
@[expose] def cdhWrapper (adv : Adversary G) : DiffieHellman.CDHAdversary F G :=
  fun g A _B => do
    let (guess, _) ←
      (simulateQ (QueryImpl.withLogging (⟨fun _ => pure (0 : G)⟩ : QueryImpl (G →ₒ G) ProbComp))
        (adv.main g A)).run
    pure guess

end OracleDiffieHellman
