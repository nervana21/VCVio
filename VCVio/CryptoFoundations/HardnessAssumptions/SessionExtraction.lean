/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Affine
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.MultiAffine
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Schur-complement session extraction

Given `qS` signing-session equations of the form
`u_{j,1} = yⱼ - dⱼ · x₀ - bⱼ · u_{j,2}` together with a forgery representation
`repF` of width `2 · qS + 1` satisfying `dlog repF xs = s*`, substituting the
active session equations eliminates every `u_{j,1}` and yields the reduced
scalar identity

`delta0 · x₀ + ∑ⱼ deltaSlot j · u_{j,2} = rhsY`.

Whenever the non-degeneracy predicate `NonDeg` holds, at least one coefficient of
this reduced equation (or of an inactive slot in `repF`) is nonzero, so the
challenge vector is uniquely recoverable from the answered `DLog` queries and
the forgery. This module states the elimination identity and the uniqueness of
`x₀` when `delta0 ≠ 0` and every `u_{j,2}` is known.
-/

public section

open GroupModel.LinearFunctional Finset

namespace SessionExtraction

variable {F : Type} [Field F]

/-- Challenge width for `qS` sessions: one key scalar and a nonce pair per session. -/
@[expose] def width (qS : ℕ) : ℕ := 2 * qS + 1

/-- Index set of the Schur layout. -/
abbrev Idx (qS : ℕ) := Fin (2 * qS + 1)

/-- Forgery / session representation of width `2 * qS + 1`. -/
abbrev Rep (F : Type) (qS : ℕ) := MultiAffineForm F (Idx qS)

theorem keyIdx_lt (qS : ℕ) : (0 : ℕ) < 2 * qS + 1 := Nat.succ_pos _

theorem sessionU1_lt {qS : ℕ} (j : Fin qS) : 1 + 2 * j.val < 2 * qS + 1 := by
  have := j.isLt
  omega

theorem sessionU2_lt {qS : ℕ} (j : Fin qS) : 2 + 2 * j.val < 2 * qS + 1 := by
  have := j.isLt
  omega

theorem sessionU1_lt' {qS j : ℕ} (hj : j < qS) : 1 + 2 * j < 2 * qS + 1 := by omega

theorem sessionU2_lt' {qS j : ℕ} (hj : j < qS) : 2 + 2 * j < 2 * qS + 1 := by omega

/-- Coefficient of challenge index `i`. -/
@[expose] def coeff {qS : ℕ} (r : Rep F qS) (i : ℕ) : F :=
  if h : i < 2 * qS + 1 then r.lin ⟨i, h⟩ else 0

/-- Discrete log of a width-`qS` representation. -/
@[expose] def dlog {qS : ℕ} (r : Rep F qS) (xs : Idx qS → F) : F :=
  r.eval xs

/-- Public coefficients of one completed session equation
`u_{j,1} = y - d · x₀ - b · u_{j,2}`. -/
structure SessionEq (F : Type) where
  /-- Coefficient of the second nonce. -/
  b : F
  /-- Coefficient of the key scalar after clearing sign / aggregation factors. -/
  d : F
  /-- Right-hand contribution from the answered discrete log. -/
  y : F

/-- Isolate `u_{j,1}` from a session equation that holds on `xs`. -/
theorem SessionEq.u1_eq {qS j : ℕ} (eq : SessionEq F) (xs : Idx qS → F)
    (hj : j < qS)
    (hdlog :
      xs ⟨1 + 2 * j, sessionU1_lt' hj⟩ =
        eq.y - eq.d * xs ⟨0, keyIdx_lt qS⟩ - eq.b * xs ⟨2 + 2 * j, sessionU2_lt' hj⟩) :
    xs ⟨1 + 2 * j, sessionU1_lt' hj⟩ =
      eq.y - eq.d * xs ⟨0, keyIdx_lt qS⟩ -
        eq.b * xs ⟨2 + 2 * j, sessionU2_lt' hj⟩ :=
  hdlog

/-- Reduced key coefficient after eliminating every active `u_{j,1}`. -/
@[expose] def delta0 (qS : ℕ) (repF : Rep F qS)
    (slots : Fin qS → Option (SessionEq F)) : F :=
  coeff repF 0 -
    ∑ j : Fin qS, match slots j with
      | none => 0
      | some eq => coeff repF (1 + 2 * j.val) * eq.d

/-- Reduced second-nonce coefficient at slot `j` (`0` if inactive). -/
@[expose] def deltaSlot (qS : ℕ) (repF : Rep F qS)
    (slots : Fin qS → Option (SessionEq F)) (j : Fin qS) : F :=
  match slots j with
  | none => 0
  | some eq => coeff repF (2 + 2 * j.val) - eq.b * coeff repF (1 + 2 * j.val)

/-- Right-hand side after substituting active `yⱼ` and queried inactive pairs. -/
@[expose] def rhsY (qS : ℕ) (sStar : F) (repF : Rep F qS)
    (slots : Fin qS → Option (SessionEq F))
    (inactive : Fin qS → F × F) : F :=
  sStar - repF.const -
    ∑ j : Fin qS, match slots j with
      | some eq => coeff repF (1 + 2 * j.val) * eq.y
      | none =>
          let uv := inactive j
          coeff repF (1 + 2 * j.val) * uv.1 + coeff repF (2 + 2 * j.val) * uv.2

/-- Non-degeneracy: the reduced Schur form or an inactive forgery coordinate is nonzero. -/
def NonDeg (qS : ℕ) (repF : Rep F qS) (slots : Fin qS → Option (SessionEq F)) : Prop :=
  delta0 qS repF slots ≠ 0 ∨
    (∃ j, deltaSlot qS repF slots j ≠ 0) ∨
    (∃ j, slots j = none ∧
      (coeff repF (1 + 2 * j.val) ≠ 0 ∨ coeff repF (2 + 2 * j.val) ≠ 0))

private theorem sum_range_odd_pairs (qS : ℕ) (f : ℕ → F) :
    ∑ i ∈ range (2 * qS + 1), f i =
      f 0 + ∑ j ∈ range qS, (f (1 + 2 * j) + f (2 + 2 * j)) := by
  induction qS with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 from rfl]
    rw [sum_range_add f (2 * n + 1) 2, ih, sum_range_succ (n := n),
      sum_range_succ (n := 1), sum_range_one]
    ring_nf

/-- Pair decomposition of a width-`qS` discrete log. -/
theorem dlog_pair_decomp (qS : ℕ) (repF : Rep F qS) (xs : Idx qS → F) :
    dlog repF xs =
      repF.const + coeff repF 0 * xs ⟨0, keyIdx_lt qS⟩ +
        ∑ j : Fin qS,
          (coeff repF (1 + 2 * j.val) * xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ +
            coeff repF (2 + 2 * j.val) * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩) := by
  let f : ℕ → F := fun i =>
    if h : i < 2 * qS + 1 then repF.lin ⟨i, h⟩ * xs ⟨i, h⟩ else 0
  have hsum : ∑ i, repF.lin i * xs i = ∑ i ∈ range (2 * qS + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Fintype.sum_congr _ _ fun i => ?_
    simp only [f, i.isLt, ↓reduceDIte]
  simp only [dlog, MultiAffineForm.eval]
  rw [hsum, sum_range_odd_pairs qS f]
  have hf0 : f 0 = coeff repF 0 * xs ⟨0, keyIdx_lt qS⟩ := by
    simp [f, coeff]
  have hpairs :
      (∑ j ∈ range qS, (f (1 + 2 * j) + f (2 + 2 * j))) =
        ∑ j : Fin qS,
          (coeff repF (1 + 2 * j.val) *
              xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ +
            coeff repF (2 + 2 * j.val) *
              xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun j => ?_
    have h1 := sessionU1_lt (qS := qS) j
    have h2 := sessionU2_lt (qS := qS) j
    simp [f, coeff, h1, h2]
  rw [hf0, hpairs, add_assoc]

/-- **Schur elimination identity.** Substituting active session equations and inactive queried
pairs reduces `dlog repF xs = sStar` to
`delta0 · x₀ + ∑ⱼ deltaSlot j · u_{j,2} = rhsY`. -/
theorem schur_identity (qS : ℕ) (sStar : F) (repF : Rep F qS)
    (slots : Fin qS → Option (SessionEq F))
    (inactive : Fin qS → F × F) (xs : Idx qS → F)
    (hforge : dlog repF xs = sStar)
    (hactive : ∀ j eq, slots j = some eq →
      xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ =
        eq.y - eq.d * xs ⟨0, keyIdx_lt qS⟩ -
          eq.b * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩)
    (hinactive : ∀ j, slots j = none →
      inactive j =
        (xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩,
          xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩)) :
    delta0 qS repF slots * xs ⟨0, keyIdx_lt qS⟩ +
      ∑ j, deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ =
      rhsY qS sStar repF slots inactive := by
  have hterm :
      (∑ j : Fin qS,
          (coeff repF (1 + 2 * j.val) * xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ +
            coeff repF (2 + 2 * j.val) * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩)) =
        (∑ j : Fin qS, match slots j with
          | some eq => coeff repF (1 + 2 * j.val) * eq.y
          | none =>
              let uv := inactive j
              coeff repF (1 + 2 * j.val) * uv.1 +
                coeff repF (2 + 2 * j.val) * uv.2) -
        (∑ j : Fin qS, match slots j with
            | none => (0 : F)
            | some eq => coeff repF (1 + 2 * j.val) * eq.d) *
          xs ⟨0, keyIdx_lt qS⟩ +
        ∑ j, deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ := by
    have hpoint :
        ∀ j : Fin qS,
          coeff repF (1 + 2 * j.val) * xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ +
              coeff repF (2 + 2 * j.val) * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ =
            (match slots j with
              | some eq => coeff repF (1 + 2 * j.val) * eq.y
              | none =>
                  let uv := inactive j
                  coeff repF (1 + 2 * j.val) * uv.1 +
                    coeff repF (2 + 2 * j.val) * uv.2) -
            (match slots j with
              | none => (0 : F)
              | some eq => coeff repF (1 + 2 * j.val) * eq.d) *
              xs ⟨0, keyIdx_lt qS⟩ +
            deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ := by
      intro j
      cases hs : slots j with
      | none =>
        have hi := hinactive j hs
        simp [deltaSlot, hs, hi]
      | some eq =>
        have hu1 := hactive j eq hs
        simp only [deltaSlot, hs, hu1]
        ring
    calc
      ∑ j : Fin qS,
          (coeff repF (1 + 2 * j.val) * xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ +
            coeff repF (2 + 2 * j.val) * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩)
          = ∑ j,
              ((match slots j with
                | some eq => coeff repF (1 + 2 * j.val) * eq.y
                | none =>
                    let uv := inactive j
                    coeff repF (1 + 2 * j.val) * uv.1 +
                      coeff repF (2 + 2 * j.val) * uv.2) -
              (match slots j with
                | none => (0 : F)
                | some eq => coeff repF (1 + 2 * j.val) * eq.d) *
                xs ⟨0, keyIdx_lt qS⟩ +
              deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩) :=
            sum_congr rfl fun j _ => hpoint j
      _ = (∑ j : Fin qS, match slots j with
            | some eq => coeff repF (1 + 2 * j.val) * eq.y
            | none =>
                let uv := inactive j
                coeff repF (1 + 2 * j.val) * uv.1 +
                  coeff repF (2 + 2 * j.val) * uv.2) -
          (∑ j : Fin qS,
            (match slots j with
              | none => (0 : F)
              | some eq => coeff repF (1 + 2 * j.val) * eq.d) *
              xs ⟨0, keyIdx_lt qS⟩) +
          ∑ j, deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ := by
            simp only [sum_add_distrib, sum_sub_distrib]
      _ = (∑ j : Fin qS, match slots j with
            | some eq => coeff repF (1 + 2 * j.val) * eq.y
            | none =>
                let uv := inactive j
                coeff repF (1 + 2 * j.val) * uv.1 +
                  coeff repF (2 + 2 * j.val) * uv.2) -
          (∑ j : Fin qS, match slots j with
              | none => (0 : F)
              | some eq => coeff repF (1 + 2 * j.val) * eq.d) *
            xs ⟨0, keyIdx_lt qS⟩ +
          ∑ j, deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩ := by
            rw [← sum_mul]
  have hd := dlog_pair_decomp qS repF xs
  rw [hforge] at hd
  -- Expand definitions and rearrange.
  unfold delta0 rhsY
  -- Goal: (coeff0 - ∑ dterms) * x0 + ∑ delta*u2 = sStar - const - ∑ yterms
  -- From hd: sStar = const + coeff0 * x0 + ∑ pairs
  -- From hterm: ∑ pairs = ∑ y - (∑ d) * x0 + ∑ delta*u2
  linear_combination (hd.symm - hterm)

/-- When `delta0 ≠ 0` and every second nonce is known, the key scalar is uniquely determined. -/
theorem extract_x0_of_delta0_ne (qS : ℕ) (sStar : F) (repF : Rep F qS)
    (slots : Fin qS → Option (SessionEq F))
    (inactive : Fin qS → F × F) (xs : Idx qS → F)
    (hforge : dlog repF xs = sStar)
    (hactive : ∀ j eq, slots j = some eq →
      xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩ =
        eq.y - eq.d * xs ⟨0, keyIdx_lt qS⟩ -
          eq.b * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩)
    (hinactive : ∀ j, slots j = none →
      inactive j =
        (xs ⟨1 + 2 * j.val, sessionU1_lt (qS := qS) j⟩,
          xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩))
    (hd0 : delta0 qS repF slots ≠ 0) :
    xs ⟨0, keyIdx_lt qS⟩ =
      (rhsY qS sStar repF slots inactive -
        ∑ j, deltaSlot qS repF slots j *
          (if (slots j).isSome then
            xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩
          else (inactive j).2)) /
        delta0 qS repF slots := by
  have hschur := schur_identity qS sStar repF slots inactive xs hforge hactive hinactive
  have hsum :
      (∑ j, deltaSlot qS repF slots j * xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩) =
        ∑ j, deltaSlot qS repF slots j *
          (if (slots j).isSome then
            xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩
          else (inactive j).2) := by
    refine sum_congr rfl fun j _ => ?_
    cases hs : slots j with
    | none =>
      have hi := hinactive j hs
      simp [deltaSlot, hs, hi]
    | some _ =>
      simp
  rw [hsum] at hschur
  set S := ∑ j, deltaSlot qS repF slots j *
    (if (slots j).isSome then
      xs ⟨2 + 2 * j.val, sessionU2_lt (qS := qS) j⟩
    else (inactive j).2)
  set R := rhsY qS sStar repF slots inactive
  set out : AffineForm F := ⟨S - R, delta0 qS repF slots⟩
  have hverify : out.eval (xs ⟨0, keyIdx_lt qS⟩) = (0 : F) * xs ⟨0, keyIdx_lt qS⟩ := by
    simp only [AffineForm.eval, out, zero_mul]
    linear_combination hschur
  have hnondeg : out.lin ≠ (0 : F) := by simpa [out] using hd0
  have hex := AffineForm.extract_secret hverify hnondeg
  -- `extract_secret` yields `(S - R) / (0 - delta0) = (R - S) / delta0`.
  convert hex using 1
  simp [out, S, R, div_eq_mul_inv, sub_eq_add_neg]
  ring

end SessionExtraction
