/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.EvalDist.EvalDistEq

/-!
# Budgeted slot presampling

A computation that draws uniform samples through a single-index sampling oracle has the same
output law whether each query draws a fresh sample, or `q` samples are drawn up front into a
list and popped in order. When the pool is empty, `popHandler` falls back to a fresh draw, so the
equality holds for every query budget `q` and every computation, with no query-bound hypothesis:
unused pool entries are discarded by `run'`, and extra queries past the pool length resample.
-/

@[expose] public section

open OracleComp OracleSpec

namespace OracleComp.SlotPresampling

/-- A single-index oracle whose answer is a uniform sample of type `β`. -/
abbrev poolSpec (β : Type) : OracleSpec Unit := Unit →ₒ β

/-- Draw `q` independent uniform samples, head first. -/
def samplePool {β : Type} [SampleableType β] : ℕ → ProbComp (List β)
  | 0 => pure []
  | n + 1 => do
      let x ← ($ᵗ β : ProbComp β)
      let xs ← samplePool n
      pure (x :: xs)

@[simp] theorem samplePool_zero {β : Type} [SampleableType β] :
    samplePool (β := β) 0 = pure [] := rfl

theorem samplePool_succ {β : Type} [SampleableType β] (n : ℕ) :
    samplePool (β := β) (n + 1) =
      (do
        let x ← ($ᵗ β : ProbComp β)
        let xs ← samplePool n
        pure (x :: xs)) := rfl

/-- Pop the next sample from a preallocated pool. An empty pool falls back to a fresh uniform
draw, so a run never gets stuck. -/
def popHandler {β : Type} [SampleableType β] :
    QueryImpl (poolSpec β) (StateT (List β) ProbComp) where
  toFun _ := do
    let xs ← get
    match xs with
    | [] => monadLift ($ᵗ β : ProbComp β)
    | x :: rest => do
        set rest
        pure x

/-- Answer every query by a fresh uniform sample. -/
def sampleHandler {β : Type} [SampleableType β] :
    QueryImpl (poolSpec β) ProbComp where
  toFun _ := ($ᵗ β : ProbComp β)

/-- One step of `popHandler` from an arbitrary pool. -/
theorem popHandler_run {β : Type} [SampleableType β] (t : Unit) (s : List β) :
    (popHandler (β := β) t).run s =
      match s with
      | [] => (fun x => (x, ([] : List β))) <$> ($ᵗ β : ProbComp β)
      | x :: rest => pure (x, rest) := by
  cases s with
  | nil =>
    simp [popHandler, StateT.run_get, map_eq_bind_pure_comp]
  | cons x rest =>
    simp [popHandler, StateT.run_get, StateT.run_set]

/-- Presampling `q` slots and popping them has the same output law as sampling on demand. -/
theorem evalDistEq_presample_pop {β α : Type} [SampleableType β]
    (oa : OracleComp (poolSpec β) α) (q : ℕ) :
    (do
      let pool ← samplePool (β := β) q
      (simulateQ (popHandler (β := β)) oa).run' pool) =ᵈ
    simulateQ (sampleHandler (β := β)) oa := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure x =>
    simpa [simulateQ_pure, StateT.run'_eq, StateT.run_pure] using
      (EvalDistEq.bind_const (samplePool (β := β) q) (pure x : ProbComp α))
  | query_bind t oa ih =>
    cases q with
    | zero =>
      simp only [samplePool_zero, pure_bind, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run'_eq,
        StateT.run_bind, sampleHandler, popHandler_run, bind_map_left, map_bind]
      exact EvalDistEq.bind_right _ fun x => ih x 0
    | succ n =>
      simp only [samplePool_succ, bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run'_eq,
        StateT.run_bind, sampleHandler, popHandler_run, map_bind]
      exact EvalDistEq.bind_right _ fun x => ih x n

end OracleComp.SlotPresampling
