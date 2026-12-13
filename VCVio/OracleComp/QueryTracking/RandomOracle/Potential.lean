/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Lazy random-oracle bad events with a potential

A computation run against `cachingOracle` draws a fresh answer only on a cache miss. A bad event
of the final cache often fires on those fresh answers alone. When each miss makes the cache bad
with probability at most `k / |Y|` and raises the potential by at most `Ψ`, with
`k + Ψ ≤ 1 + Φ(c)`, a run of at most `q` queries from a good cache `c₀` ends bad with probability
at most `(q + Φ(c₀)) / |Y|`.

With `Φ = 0` and `k = 1` this is the usual fresh-answer bound of one bad value per miss. A
positive potential lets one miss be charged for several bad values when earlier queries prepaid
for them: each incomplete account that a later answer may complete contributes one unit of
potential until it is resolved.

The query-budget form below packages the same fee schedule as `IsPotentialStep` /
`expected_credit_of_increments` (see `FreshAnswer`, `ExpectedPotential`), folding the remaining
query quota into the inductive potential. `isPotentialStep_cachingOracle` records the cache
handler itself as an `IsPotentialStep` when each miss pays its fire weight into `Φ`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleComp

variable {ι Y : Type} [DecidableEq ι]

/-- The ProbComp lazy RO `uniformSampleImpl.withCaching` is an `IsPotentialStep` when hits stay
outside `Bad` and every miss fires `Bad` with mass at most `w` while increasing `Φ` by at least
`w`. This is the fee schedule underlying `expected_credit_of_increments`; the query-budget form
`prEvent_cachingOracle_bad_le` packages the same accounting for the free-monad `cachingOracle`. -/
theorem isPotentialStep_uniformSample_withCaching [SampleableType Y]
    (Bad : (ι →ₒ Y).QueryCache → Prop) (Φ : (ι →ₒ Y).QueryCache → ℝ≥0∞) (w : ℝ≥0∞)
    (hmono : ∀ (t : (ι →ₒ Y).Domain) (c : (ι →ₒ Y).QueryCache),
      ∀ z ∈ support (((uniformSampleImpl (spec := ι →ₒ Y)).withCaching t).run c), Φ c ≤ Φ z.2)
    (hhit : ∀ c t u, c t = some u → ¬ Bad c → ¬ Bad c)
    (hmiss : ∀ c t, ¬ Bad c → c t = none →
      Pr{let u ← ($ᵗ Y : ProbComp Y)}[Bad (c.cacheQuery t u)] ≤ w ∧
        ∀ u, w + Φ c ≤ Φ (c.cacheQuery t u)) :
    IsPotentialStep (uniformSampleImpl (spec := ι →ₒ Y)).withCaching Bad Φ where
  mono := hmono
  step t c hc := by
    cases ht : c t with
    | some u =>
      refine Or.inl ⟨u, c, ?_, hhit c t u ht hc⟩
      exact QueryImpl.withCaching_run_some _ ht
    | none =>
      obtain ⟨hw, hΦ⟩ := hmiss c t hc ht
      refine Or.inr ⟨($ᵗ Y : ProbComp Y), fun u => c.cacheQuery t u, w, ?_, hw, hΦ⟩
      rw [QueryImpl.withCaching_run_none _ ht, uniformSampleImpl_apply]

/-- From an `IsPotentialStep` packaging of the ProbComp lazy RO, a clean start ends bad with
probability at most the expected terminal potential. -/
theorem prEvent_uniformSample_withCaching_bad_le_of_isPotentialStep [SampleableType Y]
    {α : Type}
    (Bad : (ι →ₒ Y).QueryCache → Prop) (Φ : (ι →ₒ Y).QueryCache → ℝ≥0∞)
    (h : IsPotentialStep (uniformSampleImpl (spec := ι →ₒ Y)).withCaching Bad Φ)
    (oa : OracleComp (ι →ₒ Y) α) (c₀ : (ι →ₒ Y).QueryCache) (h₀ : ¬ Bad c₀) :
    Pr{let z ←
        (simulateQ (uniformSampleImpl (spec := ι →ₒ Y)).withCaching oa).run c₀}[Bad z.2] ≤
      ∑' z, Pr{let u ←
        (simulateQ (uniformSampleImpl (spec := ι →ₒ Y)).withCaching oa).run c₀}[u = z] *
          Φ z.2 :=
  h.prEvent_le_expected oa c₀ h₀

variable [Fintype Y] [UniformAnswerMeasure (ι →ₒ Y)]

/-- **Bad-event bound with a potential.** Run `oa` against a lazily sampled random oracle. Suppose
that whenever the cache `c` is good and `t` is fresh, the fresh answer makes the cache bad with
probability at most `k / |Y|`, and the potential `Φ` afterwards is at most `Ψ`, where
`k + Ψ ≤ 1 + Φ c`. Then a computation making at most `q` queries ends with a bad cache with
probability at most `(q + Φ c₀) / |Y|`. -/
theorem prEvent_cachingOracle_bad_le {α : Type}
    (Bad : (ι →ₒ Y).QueryCache → Prop) (Φ : (ι →ₒ Y).QueryCache → ℝ≥0∞)
    (hstep : ∀ c t, ¬ Bad c → c t = none → ∃ k Ψ : ℝ≥0∞,
      Pr{let u ← (liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) Y)}[Bad (c.cacheQuery t u)] ≤
        k * (Fintype.card Y : ℝ≥0∞)⁻¹ ∧
      (∀ u, Φ (c.cacheQuery t u) ≤ Ψ) ∧ k + Ψ ≤ 1 + Φ c)
    (oa : OracleComp (ι →ₒ Y) α) (q : ℕ) (hq : IsTotalQueryBound oa q)
    (c₀ : (ι →ₒ Y).QueryCache) (h₀ : ¬ Bad c₀) :
    Pr{let z ← (simulateQ (ι →ₒ Y).cachingOracle oa).run c₀}[Bad z.2] ≤
      (q + Φ c₀) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  induction oa using OracleComp.inductionOn generalizing q c₀ with
  | pure x =>
    rw [simulateQ_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    change z ∈ support (pure (x, c₀) : OracleComp _ _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h₀ h
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hq
    obtain ⟨hpos, hrest⟩ := hq
    rw [simulateQ_bind, cachingOracle.simulateQ_query, StateT.run_bind]
    cases hc : c₀ t with
    | some v =>
      rw [cachingOracle.run_some hc, pure_bind]
      refine (ih v (q - 1) (hrest v) c₀ h₀).trans ?_
      gcongr
      exact_mod_cast Nat.sub_le q 1
    | none =>
      obtain ⟨k, Ψ, hbad, hΨ, hkΨ⟩ := hstep c₀ t h₀ hc
      rw [cachingOracle.run_none hc, bind_map_left]
      refine (prEvent_bind_le_prEvent_add_of_support _ _
        (fun u => Bad (c₀.cacheQuery t u)) _
        (ε := ((q - 1 : ℕ) + Ψ) * (Fintype.card Y : ℝ≥0∞)⁻¹) fun u _ hu => ?_).trans ?_
      · refine (ih u (q - 1) (hrest u) _ hu).trans ?_
        gcongr
        exact hΨ u
      · refine (add_le_add hbad le_rfl).trans ?_
        rw [← add_mul]
        gcongr ?_ * _
        calc k + ((q - 1 : ℕ) + Ψ) = (q - 1 : ℕ) + (k + Ψ) := by ring
          _ ≤ (q - 1 : ℕ) + (1 + Φ c₀) := by gcongr
          _ = q + Φ c₀ := by
            rw [← add_assoc]
            congr 1
            exact_mod_cast Nat.sub_add_cancel hpos

/-- Special case of `prEvent_cachingOracle_bad_le` with zero potential: each fresh answer makes the
cache bad with probability at most `1 / |Y|`. -/
theorem prEvent_cachingOracle_bad_le_of_fresh_unit {α : Type}
    (Bad : (ι →ₒ Y).QueryCache → Prop)
    (hstep : ∀ c t, ¬ Bad c → c t = none →
      Pr{let u ← (liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) Y)}[Bad (c.cacheQuery t u)] ≤
        (Fintype.card Y : ℝ≥0∞)⁻¹)
    (oa : OracleComp (ι →ₒ Y) α) (q : ℕ) (hq : IsTotalQueryBound oa q)
    (c₀ : (ι →ₒ Y).QueryCache) (h₀ : ¬ Bad c₀) :
    Pr{let z ← (simulateQ (ι →ₒ Y).cachingOracle oa).run c₀}[Bad z.2] ≤
      (q : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have h := prEvent_cachingOracle_bad_le (Bad := Bad) (Φ := fun _ => 0)
    (fun c t hc ht => ⟨1, 0, by simpa using hstep c t hc ht, fun _ => le_rfl, by simp⟩)
    oa q hq c₀ h₀
  simpa using h

end OracleComp
