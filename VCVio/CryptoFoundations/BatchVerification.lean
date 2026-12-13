/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Fintype.Card
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Collision
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Small-exponent linear batch verification

A batch check `∑ᵢ aᵢ • Dᵢ = 0` with a single free randomizer drawn uniformly from a
size-`N` subset of a field `F` (via an injective `Fin N → F`) accepts a nonzero discrepancy at
that coordinate with probability at most `1/N`. The unique-bad-randomizer argument observes that
the linear equation in the free scalar has at most one root in `F`, hence at most one preimage
under the embedding. The same bound lifts to the full small-exponent table by a fiber argument.

When the randomizers are drawn from the whole field, the single-coordinate and full-table bounds
are the affine / linear collision lemmas in
`GroupModel.LinearFunctional.Probability` and `GroupModel.LinearFunctional.Collision`.
-/

public section

open OracleComp Finset GroupModel.LinearFunctional
open scoped ENNReal

namespace BatchVerification

/-- Embed `Fin N` into a field by the natural-numbers cast. -/
@[expose] def embedFin (F : Type*) [Field F] (N : ℕ) (i : Fin N) : F := i.val

/-- Weighted sum `∑ᵢ aᵢ • Dᵢ`. -/
@[expose] def batchSum {F : Type*} [Semiring F] {G : Type*} [AddCommMonoid G] [Module F G]
    {n : ℕ} (a : Fin n → F) (D : Fin n → G) : G :=
  ∑ i, a i • D i

/-- Isolate the free coefficient in a batch sum. -/
theorem batchSum_eq_free_add_rest {F : Type*} [Semiring F] {G : Type*}
    [AddCommMonoid G] [Module F G] {n : ℕ} [DecidableEq (Fin n)]
    (a : Fin n → F) (D : Fin n → G) (j : Fin n) :
    batchSum a D = a j • D j + ∑ i ∈ univ.erase j, a i • D i := by
  classical
  simp only [batchSum]
  rw [← sum_erase_add (f := fun i => a i • D i) (h := mem_univ j), add_comm]

/-- Updating the free coefficient is injective when that coordinate of the discrepancy is nonzero. -/
theorem batchSum_update_injective {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n : ℕ} [DecidableEq (Fin n)]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0) (a : Fin n → F) :
    Function.Injective fun aj : F => batchSum (Function.update a j aj) D := by
  intro aj₁ aj₂ h
  change batchSum (Function.update a j aj₁) D = batchSum (Function.update a j aj₂) D at h
  have e1 := batchSum_eq_free_add_rest (Function.update a j aj₁) D j
  have e2 := batchSum_eq_free_add_rest (Function.update a j aj₂) D j
  simp only [Function.update_self] at e1 e2
  have r1 : ∑ i ∈ univ.erase j, Function.update a j aj₁ i • D i =
      ∑ i ∈ univ.erase j, a i • D i := by
    refine sum_congr rfl fun i hi => ?_
    simp [Function.update_of_ne (ne_of_mem_erase hi)]
  have r2 : ∑ i ∈ univ.erase j, Function.update a j aj₂ i • D i =
      ∑ i ∈ univ.erase j, a i • D i := by
    refine sum_congr rfl fun i hi => ?_
    simp [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e1, r1, e2, r2] at h
  exact (smul_left_injective F hj) (add_right_cancel h)

/-- At most one field coefficient at a nonzero coordinate makes the batch sum vanish. -/
theorem card_bad_update_le_one {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n : ℕ} [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0)
    (a : Fin n → F) (S : Finset F) :
    (S.filter fun aj => batchSum (Function.update a j aj) D = 0).card ≤ 1 := by
  classical
  refine card_le_one.mpr ?_
  intro aj₁ haj₁ aj₂ haj₂
  exact (batchSum_update_injective D hj a)
    ((mem_filter.mp haj₁).2.trans (mem_filter.mp haj₂).2.symm)

/-- At most one small exponent at a nonzero coordinate makes the batch sum vanish. -/
theorem card_bad_smallExponent_fin_le_one {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n N : ℕ} [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n}
    (hj : D j ≠ 0) (a0 : Fin n → Fin N)
    (hinj : Function.Injective (embedFin F N)) :
    ((univ : Finset (Fin N)).filter fun aj =>
        batchSum (Function.update (fun i => embedFin F N (a0 i)) j (embedFin F N aj)) D =
          0).card ≤ 1 := by
  classical
  refine card_le_one.mpr ?_
  intro aj₁ haj₁ aj₂ haj₂
  have h₁ := (mem_filter.mp haj₁).2
  have h₂ := (mem_filter.mp haj₂).2
  have mem1 : embedFin F N aj₁ ∈
      ({embedFin F N aj₁, embedFin F N aj₂} : Finset F).filter fun aj =>
        batchSum (Function.update (fun i => embedFin F N (a0 i)) j aj) D = 0 :=
    mem_filter.mpr ⟨by simp, h₁⟩
  have mem2 : embedFin F N aj₂ ∈
      ({embedFin F N aj₁, embedFin F N aj₂} : Finset F).filter fun aj =>
        batchSum (Function.update (fun i => embedFin F N (a0 i)) j aj) D = 0 :=
    mem_filter.mpr ⟨by simp, h₂⟩
  exact hinj (card_le_one.mp (card_bad_update_le_one D hj (fun i => embedFin F N (a0 i))
    ({embedFin F N aj₁, embedFin F N aj₂})) _ mem1 _ mem2)

/-- Single-coordinate small-exponent experiment. -/
@[expose] def singleCoordExperiment {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n N : ℕ} [NeZero N] [SampleableType (Fin N)]
    [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) (j : Fin n) (a0 : Fin n → Fin N) : ProbComp Bool := do
  let aj ← $ᵗ (Fin N)
  pure (decide
    (batchSum (Function.update (fun i => embedFin F N (a0 i)) j (embedFin F N aj)) D = 0))

/-- Full small-exponent batch experiment with bitwidth `b`. -/
@[expose] def smallExponentExperiment {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [NeZero (2 ^ b)]
    [SampleableType (Fin n → Fin (2 ^ b))] [DecidableEq G]
    (D : Fin n → G) : ProbComp Bool := do
  let a ← $ᵗ (Fin n → Fin (2 ^ b))
  pure (decide (batchSum (fun i => embedFin F (2 ^ b) (a i)) D = 0))

/-- Seed-derived batch check: same computation as `smallExponentExperiment`. -/
@[expose] def seedDerivedExperiment {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [NeZero (2 ^ b)]
    [SampleableType (Fin n → Fin (2 ^ b))] [DecidableEq G]
    (D : Fin n → G) : ProbComp Bool :=
  smallExponentExperiment (F := F) (n := n) (b := b) D

theorem batchSum_eq_zero_of_forall_eq_zero {F : Type*} [Semiring F] {G : Type*}
    [AddCommMonoid G] [Module F G] {n : ℕ} (a : Fin n → F) (D : Fin n → G)
    (h : ∀ i, D i = 0) : batchSum a D = 0 := by
  simp [batchSum, h]

/-- Bitwidth packaging of the single-coordinate card bound: at most one of `2ᵇ` small exponents
is bad. -/
theorem smallExponent_soundness_card_bits {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0) (a0 : Fin n → Fin (2 ^ b))
    (hinj : Function.Injective fun i : Fin (2 ^ b) => embedFin F (2 ^ b) i) :
    ((univ : Finset (Fin (2 ^ b))).filter fun aj =>
        batchSum (Function.update (fun i => embedFin F (2 ^ b) (a0 i)) j
          (embedFin F (2 ^ b) aj)) D = 0).card ≤ 1 :=
  card_bad_smallExponent_fin_le_one D hj a0 hinj

/-- Single free randomizer: a nonzero discrepancy is accepted with probability at most `1/N`. -/
theorem prEvent_singleCoordExperiment_le {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n N : ℕ} [NeZero N] [SampleableType (Fin N)]
    [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0) (a0 : Fin n → Fin N)
    (hinj : Function.Injective (embedFin F N)) :
    Pr{let b ← singleCoordExperiment (F := F) D j a0}[b = true] ≤ 1 / (N : ℝ≥0∞) := by
  classical
  simp only [singleCoordExperiment, bind_pure_comp, prEvent_map, decide_eq_true_eq]
  have hcard := card_bad_smallExponent_fin_le_one (F := F) D hj a0 hinj
  simpa [Fintype.card_fin] using
    (SampleableType.prEvent_uniformSample_le_div_iff (c := 1) _).2 hcard

/-- Bitwidth form of single-coordinate soundness: acceptance probability `≤ 2⁻ᵇ`. -/
theorem prEvent_singleCoordExperiment_le_bits {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [NeZero (2 ^ b)]
    [SampleableType (Fin (2 ^ b))] [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0) (a0 : Fin n → Fin (2 ^ b))
    (hinj : Function.Injective fun i : Fin (2 ^ b) => embedFin F (2 ^ b) i) :
    Pr{let b ← singleCoordExperiment (F := F) (N := 2 ^ b) D j a0}[b = true] ≤
      1 / ((2 ^ b : ℕ) : ℝ≥0∞) :=
  prEvent_singleCoordExperiment_le (F := F) D hj a0 hinj

/-- At most `N^(n-1)` full small-exponent tables make a nonzero discrepancy vanish. -/
theorem card_bad_smallExponent_table_le {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n N : ℕ} [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0)
    (hinj : Function.Injective (embedFin F N)) :
    ((univ : Finset (Fin n → Fin N)).filter fun a =>
        batchSum (fun i => embedFin F N (a i)) D = 0).card ≤
      Fintype.card ({i : Fin n // i ≠ j} → Fin N) := by
  classical
  let π : (Fin n → Fin N) → ({i : Fin n // i ≠ j} → Fin N) := fun a i => a i.1
  refine card_le_card_of_injOn (t := univ) π (fun _ _ => mem_univ _) ?_
  intro a ha a' ha' hπ
  have ha0 := (mem_filter.mp ha).2
  have ha0' := (mem_filter.mp ha').2
  have hrest : ∀ i ≠ j, a i = a' i := fun i hi =>
    congrArg (fun f : {i : Fin n // i ≠ j} → Fin N => f ⟨i, hi⟩) hπ
  have mem1 :
      a j ∈
        (univ : Finset (Fin N)).filter fun aj =>
          batchSum (Function.update (fun i => embedFin F N (a i)) j (embedFin F N aj)) D =
            0 := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    convert ha0 using 2
    funext i
    by_cases hi : i = j
    · subst hi; simp [embedFin]
    · simp [Function.update_of_ne hi]
  have mem2 :
      a' j ∈
        (univ : Finset (Fin N)).filter fun aj =>
          batchSum (Function.update (fun i => embedFin F N (a i)) j (embedFin F N aj)) D =
            0 := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    convert ha0' using 2
    funext i
    by_cases hi : i = j
    · subst hi; simp [embedFin]
    · simp [Function.update_of_ne hi, hrest i hi, embedFin]
  have haj : a j = a' j :=
    card_le_one.mp (card_bad_smallExponent_fin_le_one (F := F) D hj a hinj) _ mem1 _ mem2
  funext i
  by_cases hi : i = j
  · subst hi; exact haj
  · exact hrest i hi

private theorem ennratio_pow_succ_eq_inv (N k : ℕ) [NeZero N] :
    (↑(N ^ k) : ℝ≥0∞) / ↑(N ^ (k + 1)) = (1 : ℝ≥0∞) / ↑N := by
  have hNne : N ≠ 0 := NeZero.ne N
  refine (ENNReal.div_eq_div_iff (Nat.cast_ne_zero.2 hNne) (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 (pow_ne_zero _ hNne)) (ENNReal.natCast_ne_top _)).2 ?_
  rw [pow_succ, Nat.cast_mul, mul_one, mul_comm]

/-- Full small-exponent batch check: a nonzero discrepancy is accepted with probability
`≤ 1/N`. -/
theorem prEvent_smallExponentExperiment_le {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n N : ℕ} [NeZero N]
    [SampleableType (Fin n → Fin N)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0)
    (hinj : Function.Injective (embedFin F N)) :
    Pr{let b ←
        (do
          let a ← ($ᵗ (Fin n → Fin N) : ProbComp (Fin n → Fin N))
          pure (decide (batchSum (fun i => embedFin F N (a i)) D = 0)))}[b = true] ≤
      1 / (N : ℝ≥0∞) := by
  classical
  simp only [bind_pure_comp, prEvent_map, decide_eq_true_eq]
  have hcard := card_bad_smallExponent_table_le (F := F) (N := N) D hj hinj
  have hle :=
    (SampleableType.prEvent_uniformSample_le_div_iff
      (p := fun a : Fin n → Fin N => batchSum (fun i => embedFin F N (a i)) D = 0)
      (c := Fintype.card ({i : Fin n // i ≠ j} → Fin N))).2 hcard
  refine hle.trans (le_of_eq ?_)
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => nomatch (h ▸ j)
  have hcard_compl : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Fintype.card_fun, Fintype.card_fin, hcard_compl]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
  rw [← hn1]
  exact ennratio_pow_succ_eq_inv N (n - 1)

/-- Bitwidth packaging: full small-exponent experiment accepts a nonzero discrepancy with
probability `≤ 2⁻ᵇ`. -/
theorem prEvent_smallExponentExperiment_le_bits {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [NeZero (2 ^ b)]
    [SampleableType (Fin n → Fin (2 ^ b))] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0)
    (hinj : Function.Injective fun i : Fin (2 ^ b) => embedFin F (2 ^ b) i) :
    Pr{let b ← smallExponentExperiment (F := F) (n := n) (b := b) D}[b = true] ≤
      1 / ((2 ^ b : ℕ) : ℝ≥0∞) := by
  simpa [smallExponentExperiment] using
    prEvent_smallExponentExperiment_le (F := F) (N := 2 ^ b) D hj hinj

/-- Seed-derived experiment has the same soundness bound as `smallExponentExperiment`. -/
theorem prEvent_seedDerivedExperiment_le_bits {F : Type*} [Field F] {G : Type*}
    [AddCommGroup G] [Module F G] {n b : ℕ} [NeZero (2 ^ b)]
    [SampleableType (Fin n → Fin (2 ^ b))] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0)
    (hinj : Function.Injective fun i : Fin (2 ^ b) => embedFin F (2 ^ b) i) :
    Pr{let b ← seedDerivedExperiment (F := F) (n := n) (b := b) D}[b = true] ≤
      1 / ((2 ^ b : ℕ) : ℝ≥0∞) := by
  simpa [seedDerivedExperiment] using
    prEvent_smallExponentExperiment_le_bits (F := F) D hj hinj

/-! ## Full-field randomizers via linear-functional collision bounds -/

/-- Single free field randomizer: a nonzero discrepancy is accepted with probability at most
`1 / |F|`, as an affine collision (`prEvent_affine_uniform_le`). -/
theorem prEvent_batchSum_update_eq_zero_le {F G : Type} [Field F] [Fintype F] [SampleableType F]
    [AddCommGroup G] [Module F G] {n : ℕ} [DecidableEq (Fin n)] [DecidableEq G]
    (D : Fin n → G) {j : Fin n} (hj : D j ≠ 0) (a : Fin n → F) :
    Pr{let aj ← ($ᵗ F : ProbComp F)}[batchSum (Function.update a j aj) D = 0] ≤
      1 / Fintype.card F := by
  classical
  have hi := batchSum_update_injective (F := F) D hj a
  simpa [Nat.card_eq_fintype_card, one_div] using
    SampleableType.prEvent_uniformSample_apply_eq_le hi (0 : G)

/-- Full-field scalar batch check: a nonzero coefficient vector vanishes against a uniform table
with probability at most `1 / |F|` (`prEvent_sum_mul_uniform_le`). -/
theorem prEvent_batchSum_scalar_uniform_le {F : Type} [Field F] [Fintype F] [SampleableType F]
    {n : ℕ} (D : Fin n → F) {j : Fin n} (hj : D j ≠ 0) :
    Pr{let a ← @uniformSample (Fin n → F) instSampleableTypePiFintype}[∑ i, D i * a i = 0] ≤
      1 / Fintype.card F :=
  prEvent_sum_mul_uniform_le (F := F) (ι := Fin n) D j hj (0 : F)

/-- `batchSum` on a scalar module is the linear form to which
`prEvent_batchSum_scalar_uniform_le` applies. -/
theorem batchSum_eq_sum_mul {F : Type*} [Field F] {n : ℕ} (a D : Fin n → F) :
    batchSum a D = ∑ i, a i * D i := by
  simp [batchSum, smul_eq_mul]

end BatchVerification
