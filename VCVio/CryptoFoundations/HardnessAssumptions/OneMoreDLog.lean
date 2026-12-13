/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.MultiAffine
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.Coercions.SubSpec
public import VCVio.OracleComp.Coercions.Add.Basic
import Mathlib.Tactic.Ring

/-!
# One-more and algebraic one-more discrete log

The classical one-more discrete log (OMDL) and its algebraic (AOMDL) form ask an adversary to
recover `c` challenge scalars after making strictly fewer than `c` discrete-log queries. This
module states both the batch and interactive games over an arbitrary `[Field F]` and
`[AddCommGroup G] [Module F G]`, with generator `g : G`.

Batch AOMDL samples all challenges up front and gives the points `xᵢ • g` to the adversary, which
returns algebraic representations together with a guess for every scalar. Interactive AOMDL seals
the challenge list behind `Ch` / `DLog` oracles: `Ch` appends a fresh uniform scalar and returns
its multiple of `g`, while `DLog` answers a well-typed affine representation relative to the
challenges issued so far. The interactive win requires that the run never aborted on an
ill-typed representation and that the batch win predicate holds of the final state.

Representations for a fixed challenge count `c` are `MultiAffineForm F (Fin c)`. The interactive
game grows the challenge list, so it uses a list-coefficient `AlgRep F` whose width is checked
against the current list length at each `DLog` query.
-/

public section

open OracleComp OracleSpec GroupModel.LinearFunctional
open scoped ENNReal

namespace OneMoreDLog

variable {F : Type} [Field F]
variable {G : Type} [AddCommGroup G] [Module F G]

/-! ## Fixed-width algebraic representations -/

/-- Algebraic representation of width `c`: `const · g + ∑ᵢ lin i · Xᵢ`. -/
abbrev Rep (F : Type) (c : ℕ) := MultiAffineForm F (Fin c)

/-- Discrete log implied by a fixed-width representation. -/
@[expose] def Rep.dlog {c : ℕ} (r : Rep F c) (xs : Fin c → F) : F := r.eval xs

/-- Evaluate a fixed-width representation at a generator and challenge points. -/
@[expose] def Rep.evalPoints {c : ℕ} (r : Rep F c) (g : G) (Xs : Fin c → G) : G :=
  MultiAffineForm.evalPoints r g Xs

theorem Rep.evalPoints_eq_smul_dlog {c : ℕ} (r : Rep F c) (g : G) (xs : Fin c → F) :
    r.evalPoints g (fun i => xs i • g) = (r.dlog xs) • g := by
  simp only [Rep.evalPoints, Rep.dlog, MultiAffineForm.evalPoints, MultiAffineForm.eval,
    smul_smul, ← Finset.sum_smul, ← add_smul]

/-! ## Growing-width algebraic representations -/

/-- Algebraic representation with a coefficient list of dynamic length. -/
@[ext] structure AlgRep (F : Type*) where
  /-- Coefficient of the generator. -/
  const : F
  /-- Coefficients of the challenge points, in issuance order. -/
  betas : List F

namespace AlgRep

/-- Discrete log implied by a list representation against challenge scalars `xs`. -/
@[expose] def dlog (r : AlgRep F) (xs : List F) : F :=
  r.const + (List.zipWith (· * ·) r.betas xs).sum

/-- Evaluate against a generator and challenge points. -/
@[expose] def eval (r : AlgRep F) (g : G) (Xs : List G) : G :=
  r.const • g + (List.zipWith (fun b X => b • X) r.betas Xs).sum

private theorem zipWith_smul_map (g : G) (bs xs : List F) :
    List.zipWith (fun b X => b • X) bs (xs.map (· • g)) =
      (List.zipWith (· * ·) bs xs).map (· • g) := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp [ih, mul_smul]

theorem eval_eq_smul_dlog (r : AlgRep F) (g : G) (xs : List F) :
    r.eval g (xs.map (· • g)) = (r.dlog xs) • g := by
  simp only [eval, dlog, zipWith_smul_map]
  have hsum :
      ((List.zipWith (· * ·) r.betas xs).map (· • g)).sum =
        (List.zipWith (· * ·) r.betas xs).sum • g := by
    induction List.zipWith (· * ·) r.betas xs with
    | nil => simp
    | cons a as ih => simp [ih, add_smul]
  rw [hsum, ← add_smul]

/-- Convert a fixed-width form to a list representation. -/
@[expose] def ofRep {c : ℕ} (r : Rep F c) : AlgRep F :=
  ⟨r.const, List.ofFn r.lin⟩

omit [Field F] in
@[simp] theorem ofRep_betas_length {c : ℕ} (r : Rep F c) :
    (ofRep r).betas.length = c := by
  simp [ofRep]

theorem dlog_ofRep {c : ℕ} (r : Rep F c) (xs : Fin c → F) :
    (ofRep r).dlog (List.ofFn xs) = r.dlog xs := by
  simp only [ofRep, dlog, Rep.dlog, MultiAffineForm.eval]
  congr 1
  have hz :
      List.zipWith (· * ·) (List.ofFn r.lin) (List.ofFn xs) =
        List.ofFn fun i => r.lin i * xs i := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_zipWith]
  rw [hz, List.sum_ofFn]

end AlgRep

/-! ## Win predicate -/

/-- Batch win: fewer algebraic queries than challenges, and exact recovery of every scalar. -/
def Wins {c : ℕ} (xs : Fin c → F) (reps : List (Rep F c)) (ys : Fin c → F) : Prop :=
  reps.length < c ∧ ys = xs

/-- Executable batch win check. -/
def winsBool {c : ℕ} [DecidableEq F] (xs : Fin c → F) (reps : List (Rep F c))
    (ys : Fin c → F) : Bool :=
  decide (reps.length < c) && decide (ys = xs)

omit [Field F] in
theorem winsBool_iff {c : ℕ} [DecidableEq F] (xs : Fin c → F) (reps : List (Rep F c))
    (ys : Fin c → F) : winsBool xs reps ys = true ↔ Wins xs reps ys := by
  simp [winsBool, Wins]

/-- List-form win predicate used by the interactive game. -/
def WinsList (xs : List F) (reps : List (AlgRep F)) (ys : List F) : Prop :=
  reps.length < xs.length ∧
    (∀ r ∈ reps, r.betas.length = xs.length) ∧
    ys = xs

def winsListBool [DecidableEq F] (xs : List F) (reps : List (AlgRep F)) (ys : List F) : Bool :=
  decide (reps.length < xs.length) &&
    reps.all (fun r => decide (r.betas.length = xs.length)) &&
    decide (ys = xs)

omit [Field F] in
theorem winsListBool_iff [DecidableEq F] (xs : List F) (reps : List (AlgRep F)) (ys : List F) :
    winsListBool xs reps ys = true ↔ WinsList xs reps ys := by
  simp only [winsListBool, WinsList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun r hr => h2 r hr, h3⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun r hr => h2 r hr⟩, h3⟩

/-! ## Batch AOMDL -/

section Batch

variable [SampleableType F] [DecidableEq F]

/-- Batch AOMDL adversary: receives `c` challenge points and returns algebraic queries together
with a guess for every challenge scalar. -/
@[expose] def BatchAdversary (F G : Type) (c : ℕ) :=
  (Fin c → G) → ProbComp (List (Rep F c) × (Fin c → F))

/-- Batch AOMDL experiment with `c` challenges. -/
@[expose] def batchExperiment (g : G) (c : ℕ) (adv : BatchAdversary F G c) : ProbComp Bool := do
  let xs ← ($ᵗ (Fin c → F) : ProbComp (Fin c → F))
  let out ← adv (fun i => xs i • g)
  return winsBool xs out.1 out.2

/-- Success probability of a named batch adversary. -/
noncomputable def batchAdvantage (g : G) (c : ℕ) (adv : BatchAdversary F G c) : ℝ≥0∞ :=
  Pr{let b ← batchExperiment g c adv}[b = true]

end Batch

/-! ## Interactive AOMDL -/

section Interactive

variable [SampleableType F] [DecidableEq F]

/-- Oracle queries of the interactive AOMDL challenger. -/
inductive Request (F : Type) where
  | ch : Request F
  | dlog (r : AlgRep F) : Request F

/-- Challenger oracle signature. -/
@[expose, reducible] def aomdlSpec (F G : Type) : OracleSpec (Request F) :=
  OracleSpec.ofFn fun
    | .ch => G
    | .dlog _ => Option F

/-- Full signature: private coins plus `Ch` / `DLog`. -/
@[expose, reducible] def fullSpec (F G : Type) := unifSpec + aomdlSpec F G

/-- Request a fresh challenge point. -/
noncomputable def queryCh : OracleComp (fullSpec F G) G :=
  (fullSpec F G).query (.inr .ch)

/-- Query the algebraic discrete-log oracle. -/
noncomputable def queryDLog (r : AlgRep F) : OracleComp (fullSpec F G) (Option F) :=
  (fullSpec F G).query (.inr (.dlog r))

/-- Private interactive challenger state. -/
structure InteractiveState (F : Type) where
  /-- Challenge scalars issued so far. -/
  xs : List F
  /-- Well-typed algebraic queries answered so far. -/
  reps : List (AlgRep F)
  /-- Set when a `DLog` query has the wrong width. -/
  aborted : Bool

@[expose] def InteractiveState.empty : InteractiveState F := ⟨[], [], false⟩

/-- `Ch` step: sample a fresh scalar and publish its multiple of `g`. -/
noncomputable def oracleCh (g : G) : StateT (InteractiveState F) ProbComp G := do
  let st ← get
  let x ← monadLift ($ᵗ F : ProbComp F)
  set { st with xs := st.xs ++ [x] }
  pure (x • g)

/-- `DLog` step: answer a well-typed representation, else abort. -/
def oracleDLog (r : AlgRep F) : StateT (InteractiveState F) ProbComp (Option F) := do
  let st ← get
  if r.betas.length = st.xs.length then
    set { st with reps := st.reps ++ [r] }
    pure (some (r.dlog st.xs))
  else do
    set { st with aborted := true }
    pure none

/-- Handler for `fullSpec` against private interactive state. -/
noncomputable def handler (g : G) :
    QueryImpl (fullSpec F G) (StateT (InteractiveState F) ProbComp) where
  toFun
  | .inl k =>
      (monadLift (unifSpec.query k) :
        StateT (InteractiveState F) ProbComp (Fin (k + 1)))
  | .inr .ch => (oracleCh g : StateT (InteractiveState F) ProbComp G)
  | .inr (.dlog r) => (oracleDLog r : StateT (InteractiveState F) ProbComp (Option F))

/-- Interactive AOMDL adversary: no direct access to the challenge list. -/
structure InteractiveAdversary (F G : Type) where
  /-- Main computation against `Ch` / `DLog` and private coins. -/
  main : OracleComp (fullSpec F G) (List F)

/-- Interactive win bit. -/
def interactiveWinsBool (st : InteractiveState F) (ys : List F) : Bool :=
  !st.aborted && winsListBool st.xs st.reps ys

/-- Interactive AOMDL experiment. -/
noncomputable def interactiveExperiment (g : G) (adv : InteractiveAdversary F G) :
    ProbComp Bool := do
  let (ys, st) ← (simulateQ (handler g) adv.main).run InteractiveState.empty
  return interactiveWinsBool st ys

/-- Success probability of a named interactive adversary. -/
noncomputable def interactiveAdvantage (g : G) (adv : InteractiveAdversary F G) : ℝ≥0∞ :=
  Pr{let b ← interactiveExperiment g adv}[b = true]

omit [Field F] [SampleableType F] in
theorem interactiveWinsBool_iff (st : InteractiveState F) (ys : List F)
    (habort : st.aborted = false) :
    interactiveWinsBool st ys = true ↔ WinsList st.xs st.reps ys := by
  simp [interactiveWinsBool, habort, winsListBool_iff]

omit [SampleableType F] [DecidableEq F] in
/-- A `DLog` answer on a well-typed representation recovers the group evaluation. -/
theorem dlog_oracle_consistent (r : AlgRep F) (g : G) (xs : List F)
    (_hle : r.betas.length = xs.length) :
    r.eval g (xs.map (· • g)) = (r.dlog xs) • g :=
  AlgRep.eval_eq_smul_dlog r g xs

/-- Lift a fixed-width batch adversary to an interactive one that issues `c` challenges. -/
noncomputable def batchAsInteractive (c : ℕ) (adv : BatchAdversary F G c) :
    InteractiveAdversary F G where
  main := do
    let Xs ← (List.finRange c).mapM fun _ => queryCh (F := F) (G := G)
    let out ← liftComp (adv (fun i => Xs.getD i.val (0 : G))) (fullSpec F G)
    let _ ← out.1.mapM fun r => queryDLog (AlgRep.ofRep r)
    pure (List.ofFn out.2)

end Interactive

end OneMoreDLog
