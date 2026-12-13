/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Two-layer state projection for nested simulations

A reduction often runs an adversary through an inner stateful handler and then through an outer
one, while the real game uses a single handler. This file lifts the single-layer projection of
`StateProjection` to that nested shape. If every inner step, after the outer simulation, projects
onto the corresponding game step under a joint invariant that both layers preserve, then whole
runs project: the nested simulation equals the game simulation after forgetting the bookkeeping
states.

The companion invariant-only statement is `OracleComp.simulateQ_run_simulateQ_run_preservesInv` in
`PreservesInv`. The companion distributional collapse of two handlers into one product-state
handler is `OracleComp.simulateQ_run_simulateQ_run_evalDistEq` in `StateT.Measure`.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {α : Type}

/-- **Two-layer state projection under an invariant.** Suppose every query of `inner`, after
running through `outer`, projects onto the corresponding query of `game` on states satisfying
`Inv`, and that every such step preserves `Inv`. Then the nested run of any computation from a
triple of states satisfying `Inv` projects onto its run under `game`. -/
theorem map_run_simulateQ_run_simulateQ_eq_of_query_map_eq_inv
    {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ τ ρ : Type}
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec₂)))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (game : QueryImpl spec₀ (StateT ρ (OracleComp spec₂)))
    (Inv : σ → τ → ρ → Prop) (proj : σ → τ → ρ)
    (hinv : ∀ t s q, Inv s q (proj s q) →
      ∀ z ∈ support ((simulateQ outer ((inner t).run s)).run q),
        Inv z.1.2 z.2 (proj z.1.2 z.2))
    (hproj : ∀ t s q, Inv s q (proj s q) →
      (fun z : (spec₀.Range t × σ) × τ => (z.1.1, proj z.1.2 z.2)) <$>
          (simulateQ outer ((inner t).run s)).run q =
        (game t).run (proj s q))
    (oa : OracleComp spec₀ α) (s : σ) (q : τ)
    (h : Inv s q (proj s q)) :
    (fun z : (α × σ) × τ => (z.1.1, proj z.1.2 z.2)) <$>
        (simulateQ outer ((simulateQ inner oa).run s)).run q =
      (simulateQ game oa).run (proj s q) := by
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure x =>
    simp [StateT.run_pure]
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    rw [← hproj t s q h, bind_map_left]
    exact bind_congr_of_forall_mem_support _ fun z hz =>
      ih z.1.1 z.1.2 z.2 (hinv t s q h z hz)

/-- Output-only corollary of `map_run_simulateQ_run_simulateQ_eq_of_query_map_eq_inv`. -/
theorem run'_simulateQ_run_simulateQ_eq_of_query_map_eq_inv
    {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ τ ρ : Type}
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec₂)))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (game : QueryImpl spec₀ (StateT ρ (OracleComp spec₂)))
    (Inv : σ → τ → ρ → Prop) (proj : σ → τ → ρ)
    (hinv : ∀ t s q, Inv s q (proj s q) →
      ∀ z ∈ support ((simulateQ outer ((inner t).run s)).run q),
        Inv z.1.2 z.2 (proj z.1.2 z.2))
    (hproj : ∀ t s q, Inv s q (proj s q) →
      (fun z : (spec₀.Range t × σ) × τ => (z.1.1, proj z.1.2 z.2)) <$>
          (simulateQ outer ((inner t).run s)).run q =
        (game t).run (proj s q))
    (oa : OracleComp spec₀ α) (s : σ) (q : τ)
    (h : Inv s q (proj s q)) :
    (fun z : (α × σ) × τ => z.1.1) <$>
        (simulateQ outer ((simulateQ inner oa).run s)).run q =
      (simulateQ game oa).run' (proj s q) := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_run_simulateQ_eq_of_query_map_eq_inv
      outer inner game Inv proj hinv hproj oa s q h)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end OracleComp

namespace QueryImpl

/-- A two-layer state ornament packages the step hypotheses of
`OracleComp.map_run_simulateQ_run_simulateQ_eq_of_query_map_eq_inv`: an invariant on the triple of
inner, outer and game states, a projection of the bookkeeping pair onto the game state, and the
per-query preservation and projection laws. -/
structure NestedStateOrnament
    {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ τ ρ : Type}
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec₂)))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (game : QueryImpl spec₀ (StateT ρ (OracleComp spec₂))) where
  /-- Joint invariant of the inner, outer and game states. -/
  Inv : σ → τ → ρ → Prop
  /-- Forgets the bookkeeping of the nested reduction states, leaving the game state. -/
  proj : σ → τ → ρ
  /-- Every nested query step from a pair satisfying `Inv` at the projected game state ends
  only in pairs that still satisfy `Inv` at their projected game state. -/
  preserves_inv :
    ∀ t s q, Inv s q (proj s q) →
      ∀ z ∈ support ((simulateQ outer ((inner t).run s)).run q),
        Inv z.1.2 z.2 (proj z.1.2 z.2)
  /-- On pairs satisfying `Inv` at the projected game state, a nested query step projects onto
  the game query from that projected state. -/
  project_step :
    ∀ t s q, Inv s q (proj s q) →
      (fun z : (spec₀.Range t × σ) × τ => (z.1.1, proj z.1.2 z.2)) <$>
          (simulateQ outer ((inner t).run s)).run q =
        (game t).run (proj s q)

namespace NestedStateOrnament

variable {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
variable {σ τ ρ : Type}
variable {outer : QueryImpl spec₁ (StateT τ (OracleComp spec₂))}
variable {inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁))}
variable {game : QueryImpl spec₀ (StateT ρ (OracleComp spec₂))}

/-- A two-layer state ornament projects whole nested runs onto runs of the game handler. -/
theorem run_eq {α : Type}
    (orn : NestedStateOrnament outer inner game)
    (oa : OracleComp spec₀ α) (s : σ) (q : τ)
    (h : orn.Inv s q (orn.proj s q)) :
    (fun z : (α × σ) × τ => (z.1.1, orn.proj z.1.2 z.2)) <$>
        (simulateQ outer ((simulateQ inner oa).run s)).run q =
      (simulateQ game oa).run (orn.proj s q) :=
  OracleComp.map_run_simulateQ_run_simulateQ_eq_of_query_map_eq_inv
    outer inner game orn.Inv orn.proj orn.preserves_inv orn.project_step oa s q h

/-- Output-only corollary of `QueryImpl.NestedStateOrnament.run_eq`. -/
theorem run'_eq {α : Type}
    (orn : NestedStateOrnament outer inner game)
    (oa : OracleComp spec₀ α) (s : σ) (q : τ)
    (h : orn.Inv s q (orn.proj s q)) :
    (fun z : (α × σ) × τ => z.1.1) <$>
        (simulateQ outer ((simulateQ inner oa).run s)).run q =
      (simulateQ game oa).run' (orn.proj s q) :=
  OracleComp.run'_simulateQ_run_simulateQ_eq_of_query_map_eq_inv
    outer inner game orn.Inv orn.proj orn.preserves_inv orn.project_step oa s q h

end NestedStateOrnament

end QueryImpl
