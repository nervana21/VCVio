/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Formal affine guards for lazy random-oracle tables

A `FormalLinForm D F` is an affine expression `const + ∑_d w_d · H(d)` in the answers of a
table `H : D → Option F`. Sparse weights are a `Finsupp`, so support is the set of keys with
nonzero coefficient. The form is resolved once every support key is present in the table. A fresh
answer at `dNew` just-resolves the form to zero when the form was unresolved, becomes resolved by
that answer, and evaluates to `0`. On a field this forces a unique forbidden answer, so a uniform
draw hits the guard with probability at most `1 / |F|`.

A finite family of forms has the union bound: some form just-resolves to zero with probability at
most `#forms / |F|`. A product guard is a list of forms whose product of evaluations is watched
the same way; under a non-degeneracy hypothesis on factors independent of the fresh key, its
hazard is at most the number of dependent factors over `|F|`.
-/

public section

open OracleComp SampleableType
open scoped ENNReal

namespace OracleComp.LinearHazard

/-- Formal affine combination `const + ∑_d weights d · H(d)` over a lazy table on `D`. -/
@[ext] structure FormalLinForm (D : Type*) (F : Type*) [Zero F] where
  /-- The part independent of the table. -/
  const : F
  /-- Sparse coefficients of table answers. -/
  weights : D →₀ F

namespace FormalLinForm

variable {D : Type*} {F : Type*} [DecidableEq D]

/-- Coefficient of key `d` (`0` off the support). -/
@[expose] def coeff [Zero F] (f : FormalLinForm D F) (d : D) : F := f.weights d

/-- Keys with nonzero coefficient. -/
@[expose] def keys [Zero F] (f : FormalLinForm D F) : Finset D := f.weights.support

/-- Every support key is present in the table. -/
def isResolved [Zero F] (f : FormalLinForm D F) (tbl : D → Option F) : Prop :=
  ∀ d ∈ f.keys, (tbl d).isSome

/-- Evaluate against a partial table; missing keys read as `0`. -/
@[expose] def eval [AddCommMonoid F] [Mul F] (f : FormalLinForm D F) (tbl : D → Option F) : F :=
  f.const + ∑ d ∈ f.keys, f.coeff d * (tbl d).getD 0

/-- Write `dNew ↦ eNew` into a partial table. -/
def update (tbl : D → Option F) (dNew : D) (eNew : F) : D → Option F :=
  fun d => if d = dNew then some eNew else tbl d

@[simp] theorem update_self (tbl : D → Option F) (dNew : D) (eNew : F) :
    update tbl dNew eNew dNew = some eNew := by simp [update]

@[simp] theorem update_of_ne (tbl : D → Option F) {dNew d : D} (eNew : F) (hne : d ≠ dNew) :
    update tbl dNew eNew d = tbl d := by simp [update, hne]

/-- Bad-event predicate for a fresh `(dNew, eNew)`: the form was unresolved, becomes resolved,
and evaluates to zero. -/
def justResolvedZero [AddCommMonoid F] [Mul F] [DecidableEq F]
    (f : FormalLinForm D F) (tbl : D → Option F) (dNew : D) (eNew : F) : Prop :=
  ¬ f.isResolved tbl ∧ f.isResolved (update tbl dNew eNew) ∧
    f.eval (update tbl dNew eNew) = 0

/-- On a just-resolved form, the fresh key is the unique previously missing support key. -/
theorem justResolvedZero_unique_missing [AddCommMonoid F] [Mul F] [DecidableEq F]
    {f : FormalLinForm D F} {tbl : D → Option F} {dNew : D} {eNew : F}
    (h : f.justResolvedZero tbl dNew eNew) :
    dNew ∈ f.keys ∧ tbl dNew = none ∧ ∀ d ∈ f.keys, d ≠ dNew → (tbl d).isSome := by
  obtain ⟨hunres, hres, _⟩ := h
  have hex : ∃ d ∈ f.keys, tbl d = none := by
    contrapose! hunres
    intro d hd
    exact Option.isSome_iff_ne_none.mpr (hunres d hd)
  obtain ⟨d0, hd0, hnone⟩ := hex
  have hd0' : (update tbl dNew eNew d0).isSome := hres d0 hd0
  have heq : d0 = dNew := by
    simp only [update] at hd0'
    split_ifs at hd0' with h
    · exact h
    · simp [hnone] at hd0'
  subst heq
  refine ⟨hd0, hnone, fun d hd hne => ?_⟩
  simpa [update, hne] using hres d hd

private theorem sum_erase_update [Semiring F] (f : FormalLinForm D F)
    (tbl : D → Option F) (dNew : D) (e : F) {d : D}
    (hd : d ∈ f.keys.erase dNew) :
    f.coeff d * (update tbl dNew e d).getD 0 = f.coeff d * (tbl d).getD 0 := by
  have hne : d ≠ dNew := (Finset.mem_erase.mp hd).1
  simp [update, hne]

private theorem sum_lookup_update_of_mem [Semiring F] (f : FormalLinForm D F)
    (tbl : D → Option F) (dNew : D) (e : F) (hmem : dNew ∈ f.keys) :
    (∑ d ∈ f.keys, f.coeff d * (update tbl dNew e d).getD 0) =
      f.coeff dNew * e +
        ∑ d ∈ f.keys.erase dNew, f.coeff d * (tbl d).getD 0 := by
  classical
  rw [← Finset.add_sum_erase (s := f.keys) (M := F)
    (f := fun d => f.coeff d * (update tbl dNew e d).getD 0) hmem]
  simp only [update_self, Option.getD_some]
  refine congrArg _ (Finset.sum_congr rfl fun d hd => sum_erase_update f tbl dNew e hd)

/-- Evaluation after writing `eNew` at `dNew` expands as an affine form in `eNew`. -/
theorem eval_update [Semiring F] (f : FormalLinForm D F) (tbl : D → Option F)
    (dNew : D) (eNew : F) :
    f.eval (update tbl dNew eNew) =
      f.coeff dNew * eNew + f.eval (update tbl dNew 0) := by
  classical
  simp only [eval]
  by_cases hmem : dNew ∈ f.keys
  · rw [sum_lookup_update_of_mem f tbl dNew eNew hmem,
      sum_lookup_update_of_mem f tbl dNew (0 : F) hmem, mul_zero, zero_add]
    ac_rfl
  · have hz : f.coeff dNew = 0 := by
      simpa [coeff, keys, Finsupp.mem_support_iff] using hmem
    have hsum (e : F) :
        (∑ d ∈ f.keys, f.coeff d * (update tbl dNew e d).getD 0) =
          ∑ d ∈ f.keys, f.coeff d * (tbl d).getD 0 :=
      Finset.sum_congr rfl fun d hd => by
        have hne : d ≠ dNew := fun he => hmem (he ▸ hd)
        simp [update, hne]
    rw [hsum eNew, hsum (0 : F), hz, zero_mul, zero_add]

/-- Single-step hazard structure: a just-resolved zero forces a nonzero coefficient at the fresh
key and an affine equation in that answer. -/
theorem justResolvedZero_affine [Semiring F] [DecidableEq F]
    {f : FormalLinForm D F} {tbl : D → Option F} {dNew : D} {eNew : F}
    (h : f.justResolvedZero tbl dNew eNew) :
    f.coeff dNew ≠ 0 ∧
      f.coeff dNew * eNew + f.eval (update tbl dNew 0) = 0 := by
  obtain ⟨hkey, _, _⟩ := justResolvedZero_unique_missing h
  have hc : f.coeff dNew ≠ 0 := by
    simpa [coeff, keys, Finsupp.mem_support_iff] using hkey
  refine ⟨hc, ?_⟩
  rw [← eval_update]
  exact h.2.2

/-- On a field, a just-resolved zero determines the fresh answer uniquely. -/
theorem justResolvedZero_unique [Field F] [DecidableEq F]
    {f : FormalLinForm D F} {tbl : D → Option F} {dNew : D} {e₁ e₂ : F}
    (h₁ : f.justResolvedZero tbl dNew e₁) (h₂ : f.justResolvedZero tbl dNew e₂) :
    e₁ = e₂ := by
  obtain ⟨hc, he₁⟩ := justResolvedZero_affine h₁
  obtain ⟨_, he₂⟩ := justResolvedZero_affine h₂
  have hab : f.coeff dNew * e₁ + f.eval (update tbl dNew 0) =
      f.coeff dNew * e₂ + f.eval (update tbl dNew 0) := he₁.trans he₂.symm
  exact (mul_right_inj' hc).mp
    ((add_left_inj (f.eval (update tbl dNew 0))).mp hab)

/-- Affine root bound via injective evaluation (same engine as
`GroupModel.LinearFunctional.prEvent_affine_uniform_le`; that lemma lives above
`QueryTracking` in the import DAG, so this file calls `SampleableType` directly). -/
theorem prEvent_affine_root_le {F : Type}
    [Field F] [SampleableType F] [Fintype F] (a b : F) (ha : a ≠ 0) :
    Pr{let e ← ($ᵗ F : ProbComp F)}[a * e + b = 0] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hi : Function.Injective fun e : F => a * e + b := fun x y h =>
    mul_left_cancel₀ ha (add_right_cancel h)
  simpa [Nat.card_eq_fintype_card, one_div] using
    SampleableType.prEvent_uniformSample_apply_eq_le hi (0 : F)

/-- A uniform fresh answer just-resolves a form to zero with probability at most `1 / |F|`. -/
theorem prEvent_justResolvedZero_le {D : Type} {F : Type}
    [DecidableEq D] [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
    (f : FormalLinForm D F) (tbl : D → Option F) (dNew : D) :
    Pr{let e ← ($ᵗ F : ProbComp F)}[f.justResolvedZero tbl dNew e] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hpos : ∃ e, f.justResolvedZero tbl dNew e
  · obtain ⟨e₀, he₀⟩ := hpos
    obtain ⟨hc, _⟩ := justResolvedZero_affine he₀
    have himpl : ∀ e, f.justResolvedZero tbl dNew e →
        f.coeff dNew * e + f.eval (update tbl dNew 0) = 0 :=
      fun e he => (justResolvedZero_affine he).2
    exact (prEvent_mono _ _ _ himpl).trans
      (prEvent_affine_root_le (f.coeff dNew) (f.eval (update tbl dNew 0)) hc)
  · have : Pr{let e ← ($ᵗ F : ProbComp F)}[f.justResolvedZero tbl dNew e] = 0 :=
      (prEvent_uniformSample_eq_zero_iff _).2 fun e he => hpos ⟨e, he⟩
    exact this.trans_le zero_le

end FormalLinForm

/-! ## Finite families of linear forms -/

section Family

variable {D F : Type} [DecidableEq D] [Field F] [SampleableType F] [Fintype F] [DecidableEq F]

/-- Some form in a finite family just-resolves to zero. -/
def someJustResolvedZero (forms : Finset (FormalLinForm D F)) (tbl : D → Option F)
    (dNew : D) (eNew : F) : Prop :=
  ∃ f ∈ forms, f.justResolvedZero tbl dNew eNew

/-- Union bound over a finite family of formal linear guards. -/
theorem prEvent_someJustResolvedZero_le (forms : Finset (FormalLinForm D F))
    (tbl : D → Option F) (dNew : D) :
    Pr{let e ← ($ᵗ F : ProbComp F)}[someJustResolvedZero forms tbl dNew e] ≤
      (forms.card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  exact prEvent_exists_finset_le_card_mul forms ($ᵗ F)
    (fun f e => f.justResolvedZero tbl dNew e)
    (fun f _ => FormalLinForm.prEvent_justResolvedZero_le f tbl dNew)

end Family

/-! ## Product guards -/

/-- A product of formal linear forms. The guard watches the product of their evaluations. -/
structure FormalProductForm (D : Type*) (F : Type*) [Zero F] where
  /-- The factors of the product. -/
  factors : List (FormalLinForm D F)

namespace FormalProductForm

variable {D : Type*} {F : Type*} [DecidableEq D]

/-- Every factor is resolved. -/
def isResolved [Zero F] (p : FormalProductForm D F) (tbl : D → Option F) : Prop :=
  ∀ f ∈ p.factors, f.isResolved tbl

/-- Product of the factor evaluations. -/
@[expose] def eval [CommSemiring F] (p : FormalProductForm D F) (tbl : D → Option F) : F :=
  (p.factors.map (fun f => f.eval tbl)).prod

/-- The product was unresolved, becomes resolved by a fresh answer, and evaluates to zero. -/
def justResolvedZero [CommSemiring F] [DecidableEq F]
    (p : FormalProductForm D F) (tbl : D → Option F) (dNew : D) (eNew : F) : Prop :=
  ¬ p.isResolved tbl ∧ p.isResolved (FormalLinForm.update tbl dNew eNew) ∧
    p.eval (FormalLinForm.update tbl dNew eNew) = 0

/-- Factors whose coefficient at the fresh key is nonzero. -/
def dependentFactors [Zero F] [DecidableEq F]
    (p : FormalProductForm D F) (dNew : D) : List (FormalLinForm D F) :=
  p.factors.filter (fun f => decide (f.coeff dNew ≠ 0))

/-- Union bound for a product guard: the product is zero only if some factor is zero. Factors
independent of the fresh key are assumed nonzero after the update, so only dependent factors can
fire, each with probability at most `1 / |F|`. -/
theorem prEvent_justResolvedZero_le {D F : Type}
    [DecidableEq D] [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
    (p : FormalProductForm D F) (tbl : D → Option F) (dNew : D)
    (hindep : ∀ f ∈ p.factors, f.coeff dNew = 0 →
      f.eval (FormalLinForm.update tbl dNew 0) ≠ 0) :
    Pr{let e ← ($ᵗ F : ProbComp F)}[p.justResolvedZero tbl dNew e] ≤
      ((p.dependentFactors dNew).length : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  set deps := p.dependentFactors dNew
  have himpl : ∀ e, p.justResolvedZero tbl dNew e →
      ∃ i : Fin deps.length,
        deps[i.1].coeff dNew * e +
          deps[i.1].eval (FormalLinForm.update tbl dNew 0) = 0 := by
    intro e ⟨_, _, he0⟩
    have hmem0 : (0 : F) ∈ p.factors.map (fun f => f.eval (FormalLinForm.update tbl dNew e)) :=
      List.prod_eq_zero_iff.mp he0
    obtain ⟨f, hf, hz⟩ := List.mem_map.mp hmem0
    have hc : f.coeff dNew ≠ 0 := by
      intro hc
      have hnz := hindep f hf hc
      have heq : f.eval (FormalLinForm.update tbl dNew e) =
          f.eval (FormalLinForm.update tbl dNew 0) := by
        rw [FormalLinForm.eval_update, FormalLinForm.eval_update, hc, zero_mul, zero_mul]
        abel
      exact hnz (heq ▸ hz)
    have hfdeps : f ∈ deps := by
      simp only [deps, dependentFactors, List.mem_filter, decide_eq_true_eq]
      exact ⟨hf, hc⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hfdeps
    refine ⟨⟨n, hn⟩, ?_⟩
    rw [← FormalLinForm.eval_update]
    exact hz
  refine (prEvent_mono ($ᵗ F) _ _ fun e he => himpl e he).trans ?_
  refine (prEvent_exists_le_card_mul (ι := Fin deps.length) ($ᵗ F)
      (fun i e =>
        deps[i.1].coeff dNew * e +
          deps[i.1].eval (FormalLinForm.update tbl dNew 0) = 0)
      (ε := (Fintype.card F : ℝ≥0∞)⁻¹) fun i => ?_).trans ?_
  · set f := deps[i.1]
    have hc : f.coeff dNew ≠ 0 := by
      have hmem : f ∈ deps := List.getElem_mem (l := deps) (n := i.1) i.isLt
      simp only [deps, dependentFactors, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    exact FormalLinForm.prEvent_affine_root_le (f.coeff dNew)
      (f.eval (FormalLinForm.update tbl dNew 0)) hc
  · simp [Fintype.card_fin, mul_comm]

end FormalProductForm

end OracleComp.LinearHazard
