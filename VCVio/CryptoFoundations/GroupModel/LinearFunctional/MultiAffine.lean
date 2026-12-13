/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Basic
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Affine
import Mathlib.Tactic.Ring

/-!
# Affine forms in several hidden scalars

A `MultiAffineForm F ι` is an expression that is affine in the hidden scalars indexed by `ι`:
a constant together with one coefficient per scalar. It generalizes `AffineForm`, which has a
single hidden scalar. Forms add and scale coordinatewise, so they form an `F`-module, and
evaluation at an assignment of the scalars is `F`-linear. `ofAffine` embeds a single-scalar form
as a form over `Unit`, and it evaluates to the same value. Coefficient lists become forms over
`Fin n` by `ofCoeffs`, with no length hypothesis: missing entries read as `0`. Point evaluation
against a generator and a basis is `evalPoints`.
-/

public section

namespace GroupModel.LinearFunctional

/-- An affine expression in the hidden scalars `ι`: a constant and one coefficient per scalar. -/
@[ext] structure MultiAffineForm (F ι : Type*) where
  /-- The part independent of the hidden scalars. -/
  const : F
  /-- The coefficient of each hidden scalar. -/
  lin : ι → F

namespace MultiAffineForm

variable {F ι : Type*}

/-- Evaluate at an assignment `α` of the hidden scalars: `const + ∑ᵢ lin i * α i`. -/
@[expose] def eval [Semiring F] [Fintype ι] (out : MultiAffineForm F ι) (α : ι → F) : F :=
  out.const + ∑ i, out.lin i * α i

section AddGroup

variable [AddCommGroup F]

instance : Zero (MultiAffineForm F ι) := ⟨⟨0, fun _ => 0⟩⟩

instance : Add (MultiAffineForm F ι) :=
  ⟨fun a b => ⟨a.const + b.const, fun i => a.lin i + b.lin i⟩⟩

instance : Neg (MultiAffineForm F ι) := ⟨fun a => ⟨-a.const, fun i => -a.lin i⟩⟩

instance : Sub (MultiAffineForm F ι) :=
  ⟨fun a b => ⟨a.const - b.const, fun i => a.lin i - b.lin i⟩⟩

@[simp] theorem zero_const : (0 : MultiAffineForm F ι).const = 0 := rfl
@[simp] theorem zero_lin (i : ι) : (0 : MultiAffineForm F ι).lin i = 0 := rfl
@[simp] theorem add_const (a b : MultiAffineForm F ι) : (a + b).const = a.const + b.const := rfl
@[simp] theorem add_lin (a b : MultiAffineForm F ι) (i : ι) :
    (a + b).lin i = a.lin i + b.lin i := rfl
@[simp] theorem neg_const (a : MultiAffineForm F ι) : (-a).const = -a.const := rfl
@[simp] theorem neg_lin (a : MultiAffineForm F ι) (i : ι) : (-a).lin i = -a.lin i := rfl
@[simp] theorem sub_const (a b : MultiAffineForm F ι) : (a - b).const = a.const - b.const := rfl
@[simp] theorem sub_lin (a b : MultiAffineForm F ι) (i : ι) :
    (a - b).lin i = a.lin i - b.lin i := rfl

instance : AddCommGroup (MultiAffineForm F ι) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]

end AddGroup

section Module

variable [CommRing F]

instance : SMul F (MultiAffineForm F ι) := ⟨fun c a => ⟨c * a.const, fun i => c * a.lin i⟩⟩

@[simp] theorem smul_const (c : F) (a : MultiAffineForm F ι) : (c • a).const = c * a.const := rfl
@[simp] theorem smul_lin (c : F) (a : MultiAffineForm F ι) (i : ι) :
    (c • a).lin i = c * a.lin i := rfl

instance : Module F (MultiAffineForm F ι) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

section Eval

variable [Fintype ι]

@[simp] theorem eval_zero (α : ι → F) : (0 : MultiAffineForm F ι).eval α = 0 := by
  simp [eval]

theorem eval_add (a b : MultiAffineForm F ι) (α : ι → F) :
    (a + b).eval α = a.eval α + b.eval α := by
  simp only [eval, add_const, add_lin, add_mul, Finset.sum_add_distrib]
  ring

theorem eval_neg (a : MultiAffineForm F ι) (α : ι → F) :
    (-a).eval α = -a.eval α := by
  simp only [eval, neg_const, neg_lin, neg_mul, Finset.sum_neg_distrib]
  ring

theorem eval_sub (a b : MultiAffineForm F ι) (α : ι → F) :
    (a - b).eval α = a.eval α - b.eval α := by
  simp only [eval, sub_const, sub_lin, sub_mul, Finset.sum_sub_distrib]
  ring

theorem eval_smul (c : F) (a : MultiAffineForm F ι) (α : ι → F) :
    (c • a).eval α = c * a.eval α := by
  simp [eval, Finset.mul_sum, mul_add, mul_assoc]

end Eval

end Module

/-- Embed a single-scalar affine form as a form over the one-element index `Unit`. -/
@[expose] def ofAffine [CommRing F] (out : AffineForm F) : MultiAffineForm F Unit :=
  ⟨out.const, fun _ => out.lin⟩

/-- The one-scalar embedding evaluates to the same value as the original affine form. -/
theorem eval_ofAffine [CommRing F] (out : AffineForm F) (α : F) :
    (ofAffine out).eval (fun _ => α) = out.eval α := by
  simp [eval, ofAffine, AffineForm.eval]

/-! ## Coefficient lists and point evaluation -/

/-- Read a coefficient list as a form over `Fin n`. Missing entries are `0` and entries past
`n` are ignored, so no length hypothesis is required. -/
@[expose] def ofCoeffs [Zero F] (n : ℕ) (coeffs : List F) : MultiAffineForm F (Fin n) :=
  ⟨0, fun i => (coeffs[i.val]?).getD 0⟩

@[simp] theorem ofCoeffs_const [Zero F] (n : ℕ) (coeffs : List F) :
    (ofCoeffs n coeffs).const = 0 := rfl

@[simp] theorem ofCoeffs_lin [Zero F] (n : ℕ) (coeffs : List F) (i : Fin n) :
    (ofCoeffs n coeffs).lin i = (coeffs[i.val]?).getD 0 := rfl

/-- Evaluate an affine form at a generator and a family of group elements. -/
@[expose] def evalPoints {G : Type*} [AddCommMonoid G] [SMul F G] [Fintype ι]
    (out : MultiAffineForm F ι) (g : G) (X : ι → G) : G :=
  out.const • g + ∑ i, out.lin i • X i

theorem evalPoints_ofCoeffs {G : Type*} [Semiring F] [AddCommMonoid G] [Module F G]
    (n : ℕ) (coeffs : List F) (g : G) (X : Fin n → G) :
    (ofCoeffs n coeffs).evalPoints g X = ∑ i : Fin n, (coeffs[i.val]?).getD 0 • X i := by
  simp [evalPoints, ofCoeffs]

end MultiAffineForm

end GroupModel.LinearFunctional
