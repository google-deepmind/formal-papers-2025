module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Naik, Lorenz Biegler, Russell Bent,
   Robert Parker, "Variable aggregation for nonlinear optimization problems",
   arXiv:2502.13869 (v3), https://arxiv.org/abs/2502.13869. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# Algebraic Expression Trees and Structural Variable Subroutines

This module formalizes under standard Lean axioms the algebraic expression tree model, linear-time
structural variable detection subroutines, symbolic variable substitution, and explicit linear
defining expressions from Section 2.2 of `arXiv:2502.13869v3` ("Variable aggregation for nonlinear
optimization problems"):

1. **Algebraic expression trees (`AlgExpr R X`)**: scalar expression ASTs built from constants,
   variables, negation, addition, subtraction, multiplication, and natural-number powers, together
   with evaluation `AlgExpr.eval`, tree size `AlgExpr.nodeCount`, functorial maps
   `AlgExpr.mapCoeff` and `AlgExpr.renameVars`, the expression tree example `fig1Expr` for
   $3x^2 - 1$, and smoothness `AlgExpr.contDiff_eval` and differentiability
   `AlgExpr.differentiable_eval` over `ℝ`.
2. **Linear-time structural subroutines (`AlgExpr.analyze`, `AlgExpr.allVars`,
   `AlgExpr.linearVars`)**: single bottom-up traversal computing `ExprSummary` in exactly
   `e.nodeCount` node visits (`AlgExpr.analyzeVisits_eq_nodeCount`), variable independence and
   vanishing partial derivatives outside `allVars`, exact affine expansion under `AlgExpr.IsAffine`,
   exact linear-variable decomposition `AlgExpr.eval_eq_linCoeff_mul_add_eval_update_zero`, and
   explicit defining expressions `AlgExpr.definingExpr` over a field.
3. **Symbolic variable substitution (`AlgExpr.substVar`)**: evaluation semantics, variable-set
   bounds, degree-2 incidence non-increase, affine preservation, and Fréchet / partial derivative
   chain-rule identities over `ℝ`.

## Main declarations

* `Papers.«arxiv-2502.13869».AlgExpr`, `Papers.«arxiv-2502.13869».AlgExpr.eval`,
  `Papers.«arxiv-2502.13869».AlgExpr.nodeCount`, `Papers.«arxiv-2502.13869».AlgExpr.mapCoeff`,
  `Papers.«arxiv-2502.13869».AlgExpr.renameVars`: algebraic expression AST and core operations.
* `Papers.«arxiv-2502.13869».fig1Expr`, `Papers.«arxiv-2502.13869».fig1Expr_eval`: algebraic
  expression tree for $3x^2 - 1$.
* `Papers.«arxiv-2502.13869».AlgExpr.contDiff_eval`,
  `Papers.«arxiv-2502.13869».AlgExpr.differentiable_eval`: smoothness and differentiability of
  algebraic expression evaluation on `X → ℝ`.
* `Papers.«arxiv-2502.13869».ExprSummary`, `Papers.«arxiv-2502.13869».AlgExpr.analyze`,
  `Papers.«arxiv-2502.13869».AlgExpr.allVars`, `Papers.«arxiv-2502.13869».AlgExpr.nonlinVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.linCoeff`, `Papers.«arxiv-2502.13869».AlgExpr.constVal`,
  `Papers.«arxiv-2502.13869».AlgExpr.linearVars`, `Papers.«arxiv-2502.13869».AlgExpr.IsAffine`:
  single-pass structural variable analysis.
* `Papers.«arxiv-2502.13869».AlgExpr.analyzeVisits_eq_nodeCount`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_update_of_notMem_allVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_single_of_notMem_allVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_single_of_notMem_nonlinVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_eq_constVal_add_sum_of_isAffine`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_eq_linCoeff_mul_add_eval_update_zero`: semantic soundness
  of structural analysis.
* `Papers.«arxiv-2502.13869».AlgExpr.substVar`, `Papers.«arxiv-2502.13869».AlgExpr.eval_substVar`,
  `Papers.«arxiv-2502.13869».AlgExpr.allVars_substVar_of_notMem`,
  `Papers.«arxiv-2502.13869».AlgExpr.allVars_substVar_subset`,
  `Papers.«arxiv-2502.13869».AlgExpr.card_allVars_substVar_le`,
  `Papers.«arxiv-2502.13869».AlgExpr.card_allVars_substVar_add_one_le`,
  `Papers.«arxiv-2502.13869».AlgExpr.isAffine_substVar`,
  `Papers.«arxiv-2502.13869».AlgExpr.definingExpr`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_eq_linCoeff_mul_sub_definingExpr`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_eq_zero_iff_eq_definingExpr`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_substVar_single_of_ne`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_substVar_single_of_notMem_allVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_substVar_single_of_notMem_rep`,
  `Papers.«arxiv-2502.13869».AlgExpr.fderiv_eval_substVar_self_of_notMem`: symbolic substitution,
  defining expressions, and partial-derivative chain rules.

## Source correspondence

* Section 2.2, Figure 1 (`\label{fig:expression-tree}`): `Papers.«arxiv-2502.13869».AlgExpr`,
  `Papers.«arxiv-2502.13869».fig1Expr`, `Papers.«arxiv-2502.13869».fig1Expr_eval`.
* Section 2.2, Table 1 (`\label{tab:subroutines}`): `Papers.«arxiv-2502.13869».AlgExpr.allVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.linearVars`,
  `Papers.«arxiv-2502.13869».AlgExpr.analyzeVisits_eq_nodeCount`.
* Section 2.2 & Section 2.4 (symbolic substitution and linear defining expressions):
  `Papers.«arxiv-2502.13869».AlgExpr.substVar`, `Papers.«arxiv-2502.13869».AlgExpr.definingExpr`,
  `Papers.«arxiv-2502.13869».AlgExpr.eval_eq_zero_iff_eq_definingExpr`.

-/

public section

namespace Papers.arxiv_2502_13869

/-! ### Section 1: Algebraic Expression Trees -/

/-- An algebraic expression tree with scalar constants in `R` and scalar variables indexed by `X`,
built from constants, variables, negation, addition, subtraction, multiplication, and
natural-number exponentiation. -/
inductive AlgExpr (R : Type*) (X : Type*) where
  /-- Scalar constant leaf node. -/
  | const : R → AlgExpr R X
  /-- Scalar variable leaf node. -/
  | var : X → AlgExpr R X
  /-- Unary negation operator node. -/
  | neg : AlgExpr R X → AlgExpr R X
  /-- Binary addition operator node. -/
  | add : AlgExpr R X → AlgExpr R X → AlgExpr R X
  /-- Binary subtraction operator node. -/
  | sub : AlgExpr R X → AlgExpr R X → AlgExpr R X
  /-- Binary multiplication operator node. -/
  | mul : AlgExpr R X → AlgExpr R X → AlgExpr R X
  /-- Natural-number power operator node. -/
  | pow : AlgExpr R X → ℕ → AlgExpr R X
  deriving DecidableEq

namespace AlgExpr

section Basic

variable {R S T X Y Z : Type*}

/-- Number of AST nodes in an algebraic expression tree. -/
def nodeCount : AlgExpr R X → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg e₁ => e₁.nodeCount + 1
  | .add e₁ e₂ => e₁.nodeCount + e₂.nodeCount + 1
  | .sub e₁ e₂ => e₁.nodeCount + e₂.nodeCount + 1
  | .mul e₁ e₂ => e₁.nodeCount + e₂.nodeCount + 1
  | .pow e₁ _ => e₁.nodeCount + 1

@[simp, grind =] theorem nodeCount_const (c : R) : (const c : AlgExpr R X).nodeCount = 1 := by rfl
@[simp, grind =] theorem nodeCount_var (x : X) : (var x : AlgExpr R X).nodeCount = 1 := by rfl
@[simp, grind =] theorem nodeCount_neg (e : AlgExpr R X) :
    e.neg.nodeCount = e.nodeCount + 1 := by rfl
@[simp, grind =] theorem nodeCount_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).nodeCount = e₁.nodeCount + e₂.nodeCount + 1 := by rfl
@[simp, grind =] theorem nodeCount_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).nodeCount = e₁.nodeCount + e₂.nodeCount + 1 := by rfl
@[simp, grind =] theorem nodeCount_mul (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).nodeCount = e₁.nodeCount + e₂.nodeCount + 1 := by rfl
@[simp, grind =] theorem nodeCount_pow (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).nodeCount = e.nodeCount + 1 := by rfl

/-- Every algebraic expression tree has at least one node. -/
theorem one_le_nodeCount (e : AlgExpr R X) : 1 ≤ e.nodeCount := by cases e <;> simp

/-- Every algebraic expression tree has positive node count. -/
theorem nodeCount_pos (e : AlgExpr R X) : 0 < e.nodeCount := e.one_le_nodeCount

/-- Map a function across all scalar constant leaves of an algebraic expression tree. -/
def mapCoeff (f : R → S) : AlgExpr R X → AlgExpr S X
  | .const c => .const (f c)
  | .var x => .var x
  | .neg e₁ => .neg (e₁.mapCoeff f)
  | .add e₁ e₂ => .add (e₁.mapCoeff f) (e₂.mapCoeff f)
  | .sub e₁ e₂ => .sub (e₁.mapCoeff f) (e₂.mapCoeff f)
  | .mul e₁ e₂ => .mul (e₁.mapCoeff f) (e₂.mapCoeff f)
  | .pow e₁ d => .pow (e₁.mapCoeff f) d

@[simp, grind =] theorem mapCoeff_const (f : R → S) (c : R) :
    (const c : AlgExpr R X).mapCoeff f = .const (f c) := by rfl
@[simp, grind =] theorem mapCoeff_var (f : R → S) (x : X) :
    (var x : AlgExpr R X).mapCoeff f = .var x := by rfl
@[simp, grind =] theorem mapCoeff_neg (f : R → S) (e : AlgExpr R X) :
    e.neg.mapCoeff f = (e.mapCoeff f).neg := by rfl
@[simp, grind =] theorem mapCoeff_add (f : R → S) (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).mapCoeff f = (e₁.mapCoeff f).add (e₂.mapCoeff f) := by rfl
@[simp, grind =] theorem mapCoeff_sub (f : R → S) (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).mapCoeff f = (e₁.mapCoeff f).sub (e₂.mapCoeff f) := by rfl
@[simp, grind =] theorem mapCoeff_mul (f : R → S) (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).mapCoeff f = (e₁.mapCoeff f).mul (e₂.mapCoeff f) := by rfl
@[simp, grind =] theorem mapCoeff_pow (f : R → S) (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).mapCoeff f = (e.mapCoeff f).pow d := by rfl
@[simp, grind =] theorem nodeCount_mapCoeff (f : R → S) (e : AlgExpr R X) :
    (e.mapCoeff f).nodeCount = e.nodeCount := by induction e <;> simp [*]
@[simp] theorem mapCoeff_id (e : AlgExpr R X) : e.mapCoeff id = e := by induction e <;> simp [*]

/-- Composing constant-leaf maps coincides with mapping their composition. -/
theorem mapCoeff_mapCoeff (f : R → S) (g : S → T) (e : AlgExpr R X) :
    (e.mapCoeff f).mapCoeff g = e.mapCoeff (g ∘ f) := by induction e <;> simp [*]

/-- Reindex the variable leaves of an algebraic expression tree along `f : X → Y`. -/
def renameVars (f : X → Y) : AlgExpr R X → AlgExpr R Y
  | .const c => .const c
  | .var x => .var (f x)
  | .neg e₁ => .neg (e₁.renameVars f)
  | .add e₁ e₂ => .add (e₁.renameVars f) (e₂.renameVars f)
  | .sub e₁ e₂ => .sub (e₁.renameVars f) (e₂.renameVars f)
  | .mul e₁ e₂ => .mul (e₁.renameVars f) (e₂.renameVars f)
  | .pow e₁ d => .pow (e₁.renameVars f) d

@[simp, grind =] theorem renameVars_const (f : X → Y) (c : R) :
    (const c : AlgExpr R X).renameVars f = .const c := by rfl
@[simp, grind =] theorem renameVars_var (f : X → Y) (x : X) :
    (var x : AlgExpr R X).renameVars f = .var (f x) := by rfl
@[simp, grind =] theorem renameVars_neg (f : X → Y) (e : AlgExpr R X) :
    e.neg.renameVars f = (e.renameVars f).neg := by rfl
@[simp, grind =] theorem renameVars_add (f : X → Y) (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).renameVars f = (e₁.renameVars f).add (e₂.renameVars f) := by rfl
@[simp, grind =] theorem renameVars_sub (f : X → Y) (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).renameVars f = (e₁.renameVars f).sub (e₂.renameVars f) := by rfl
@[simp, grind =] theorem renameVars_mul (f : X → Y) (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).renameVars f = (e₁.renameVars f).mul (e₂.renameVars f) := by rfl
@[simp, grind =] theorem renameVars_pow (f : X → Y) (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).renameVars f = (e.renameVars f).pow d := by rfl
@[simp, grind =] theorem nodeCount_renameVars (f : X → Y) (e : AlgExpr R X) :
    (e.renameVars f).nodeCount = e.nodeCount := by induction e <;> simp [*]
@[simp] theorem renameVars_id (e : AlgExpr R X) : e.renameVars id = e := by induction e <;> simp [*]

/-- Composing variable-leaf renamings coincides with renaming along their composition. -/
theorem renameVars_renameVars (f : X → Y) (g : Y → Z) (e : AlgExpr R X) :
    (e.renameVars f).renameVars g = e.renameVars (g ∘ f) := by induction e <;> simp [*]

end Basic

section Eval

variable {R S X Y : Type*} [CommRing R]

/-- Evaluate an algebraic expression tree in a commutative ring `R` at variable assignment
`z : X → R`. -/
def eval (e : AlgExpr R X) (z : X → R) : R :=
  match e with
  | .const c => c
  | .var x => z x
  | .neg e₁ => -(e₁.eval z)
  | .add e₁ e₂ => e₁.eval z + e₂.eval z
  | .sub e₁ e₂ => e₁.eval z - e₂.eval z
  | .mul e₁ e₂ => e₁.eval z * e₂.eval z
  | .pow e₁ d => (e₁.eval z) ^ d

@[simp, grind =] theorem eval_const (c : R) (z : X → R) : (const c).eval z = c := by rfl
@[simp, grind =] theorem eval_var (x : X) (z : X → R) : (var x : AlgExpr R X).eval z = z x := by rfl
@[simp, grind =] theorem eval_neg (e : AlgExpr R X) (z : X → R) :
    e.neg.eval z = -e.eval z := by rfl
@[simp, grind =] theorem eval_add (e₁ e₂ : AlgExpr R X) (z : X → R) :
    (e₁.add e₂).eval z = e₁.eval z + e₂.eval z := by rfl
@[simp, grind =] theorem eval_sub (e₁ e₂ : AlgExpr R X) (z : X → R) :
    (e₁.sub e₂).eval z = e₁.eval z - e₂.eval z := by rfl
@[simp, grind =] theorem eval_mul (e₁ e₂ : AlgExpr R X) (z : X → R) :
    (e₁.mul e₂).eval z = e₁.eval z * e₂.eval z := by rfl
@[simp, grind =] theorem eval_pow (e : AlgExpr R X) (d : ℕ) (z : X → R) :
    (e.pow d).eval z = (e.eval z) ^ d := by rfl

/-- Evaluating a coefficient-mapped expression along a ring homomorphism commutes with the
homomorphism. -/
@[simp, grind =] theorem eval_mapCoeff [CommRing S] (f : R →+* S) (e : AlgExpr R X) (z : X → R) :
    (e.mapCoeff f).eval (f ∘ z) = f (e.eval z) := by induction e <;> simp [*]

/-- Evaluating a variable-renamed expression pulls back the assignment along the renaming. -/
@[simp, grind =] theorem eval_renameVars (f : X → Y) (e : AlgExpr R X) (z : Y → R) :
    (e.renameVars f).eval z = e.eval (z ∘ f) := by induction e <;> simp [*]

end Eval

section Smoothness

/-- Evaluation of any algebraic expression over `ℝ` is smooth of order `⊤` in the variable vector
`z : X → ℝ`. -/
@[fun_prop]
theorem contDiff_eval {X : Type*} [Fintype X] (e : AlgExpr ℝ X) :
    ContDiff ℝ ⊤ (fun z : X → ℝ ↦ e.eval z) := by
  induction e with
  | const _ => exact contDiff_const
  | var x => exact contDiff_apply ℝ (fun _ : X ↦ ℝ) x
  | neg _ ih => exact ih.neg
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | pow _ d ih => exact ih.pow d

/-- Evaluation of any algebraic expression over `ℝ` is Fréchet differentiable everywhere on
`X → ℝ`. -/
@[fun_prop]
theorem differentiable_eval {X : Type*} [Finite X] (e : AlgExpr ℝ X) :
    Differentiable ℝ (fun z : X → ℝ ↦ e.eval z) := by
  cases nonempty_fintype X
  exact e.contDiff_eval.differentiable (by simp)

end Smoothness

end AlgExpr

/-- Algebraic expression tree representing the univariate quadratic expression $3x^2 - 1$. -/
def fig1Expr {X : Type*} (x : X) : AlgExpr ℝ X :=
  .sub (.mul (.const 3) (.pow (.var x) 2)) (.const 1)

theorem fig1Expr_def {X : Type*} (x : X) :
    fig1Expr x = .sub (.mul (.const 3) (.pow (.var x) 2)) (.const 1) := by rfl

/-- Evaluating `fig1Expr x` at `z : X → ℝ` yields $3 (z_x)^2 - 1$. -/
@[simp, grind =] theorem fig1Expr_eval {X : Type*} (x : X) (z : X → ℝ) :
    (fig1Expr x).eval z = 3 * (z x) ^ 2 - 1 := by rfl

/-! ### Section 2: Linear-Time Structural Variable Subroutines -/

/-- Pure data summary computed in a single bottom-up pass over an `AlgExpr R X`, recording all
participating variables, syntactically nonlinear variables, linear coefficients, and the constant
value at zero. -/
@[ext]
structure ExprSummary (R : Type*) (X : Type*) where
  /-- Finite set of variables syntactically participating in the expression. -/
  allVars : Finset X
  /-- Finite set of variables participating nonlinearly in the expression. -/
  nonlinVars : Finset X
  /-- Linear coefficient function extracted for variables outside `nonlinVars`. -/
  linCoeff : X → R
  /-- Constant value of the expression when all variables are set to zero. -/
  constVal : R

namespace ExprSummary

section Mul

variable {R X : Type*} [CommRing R] [DecidableEq X]

/-- Summary combiner for binary multiplication. -/
def ofMul (s₁ s₂ : ExprSummary R X) : ExprSummary R X :=
  if s₁.allVars = ∅ then
    ⟨s₁.allVars ∪ s₂.allVars, s₂.nonlinVars,
      fun y ↦ s₁.constVal * s₂.linCoeff y, s₁.constVal * s₂.constVal⟩
  else if s₂.allVars = ∅ then
    ⟨s₁.allVars ∪ s₂.allVars, s₁.nonlinVars,
      fun y ↦ s₂.constVal * s₁.linCoeff y, s₁.constVal * s₂.constVal⟩
  else
    ⟨s₁.allVars ∪ s₂.allVars, s₁.allVars ∪ s₂.allVars, fun _ ↦ 0, s₁.constVal * s₂.constVal⟩

theorem ofMul_def (s₁ s₂ : ExprSummary R X) :
    ofMul s₁ s₂ =
      if s₁.allVars = ∅ then
        ⟨s₁.allVars ∪ s₂.allVars, s₂.nonlinVars,
          fun y ↦ s₁.constVal * s₂.linCoeff y, s₁.constVal * s₂.constVal⟩
      else if s₂.allVars = ∅ then
        ⟨s₁.allVars ∪ s₂.allVars, s₁.nonlinVars,
          fun y ↦ s₂.constVal * s₁.linCoeff y, s₁.constVal * s₂.constVal⟩
      else
        ⟨s₁.allVars ∪ s₂.allVars, s₁.allVars ∪ s₂.allVars, fun _ ↦ 0,
          s₁.constVal * s₂.constVal⟩ := by rfl

end Mul

section Pow

variable {R X : Type*} [CommRing R]

/-- Summary combiner for natural-number exponentiation. -/
def ofPow (s : ExprSummary R X) : ℕ → ExprSummary R X
  | 0 => ⟨∅, ∅, fun _ ↦ 0, 1⟩
  | 1 => s
  | d + 2 => ⟨s.allVars, s.allVars, fun _ ↦ 0, s.constVal ^ (d + 2)⟩

@[simp, grind =] theorem ofPow_zero (s : ExprSummary R X) :
    ofPow s 0 = ⟨∅, ∅, fun _ ↦ 0, 1⟩ := by rfl
@[simp, grind =] theorem ofPow_one (s : ExprSummary R X) : ofPow s 1 = s := by rfl
@[simp, grind =] theorem ofPow_add_two (s : ExprSummary R X) (d : ℕ) :
    ofPow s (d + 2) = ⟨s.allVars, s.allVars, fun _ ↦ 0, s.constVal ^ (d + 2)⟩ := by rfl

end Pow

end ExprSummary

namespace AlgExpr

section Analyze

variable {R X : Type*} [CommRing R] [DecidableEq X]

/-- Single bottom-up structural pass computing `allVars`, `nonlinVars`, `linCoeff`, and `constVal`
for an algebraic expression tree. -/
def analyze : AlgExpr R X → ExprSummary R X
  | .const c => ⟨∅, ∅, fun _ ↦ 0, c⟩
  | .var x => ⟨{x}, ∅, fun y ↦ if y = x then 1 else 0, 0⟩
  | .neg e₁ => let s := e₁.analyze; ⟨s.allVars, s.nonlinVars, fun y ↦ -s.linCoeff y, -s.constVal⟩
  | .add e₁ e₂ =>
    let s₁ := e₁.analyze; let s₂ := e₂.analyze
    ⟨s₁.allVars ∪ s₂.allVars, s₁.nonlinVars ∪ s₂.nonlinVars,
      fun y ↦ s₁.linCoeff y + s₂.linCoeff y, s₁.constVal + s₂.constVal⟩
  | .sub e₁ e₂ =>
    let s₁ := e₁.analyze; let s₂ := e₂.analyze
    ⟨s₁.allVars ∪ s₂.allVars, s₁.nonlinVars ∪ s₂.nonlinVars,
      fun y ↦ s₁.linCoeff y - s₂.linCoeff y, s₁.constVal - s₂.constVal⟩
  | .mul e₁ e₂ => .ofMul e₁.analyze e₂.analyze
  | .pow e₁ d => .ofPow e₁.analyze d

@[simp, grind =] theorem analyze_const (c : R) :
    (const c : AlgExpr R X).analyze = ⟨∅, ∅, fun _ ↦ 0, c⟩ := by rfl
@[simp, grind =] theorem analyze_var (x : X) :
    (var x : AlgExpr R X).analyze = ⟨{x}, ∅, fun y ↦ if y = x then 1 else 0, 0⟩ := by rfl
@[simp, grind =] theorem analyze_neg (e : AlgExpr R X) :
    e.neg.analyze =
      ⟨e.analyze.allVars, e.analyze.nonlinVars, fun y ↦ -e.analyze.linCoeff y,
        -e.analyze.constVal⟩ := by rfl
@[simp, grind =] theorem analyze_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).analyze =
      ⟨e₁.analyze.allVars ∪ e₂.analyze.allVars, e₁.analyze.nonlinVars ∪ e₂.analyze.nonlinVars,
        fun y ↦ e₁.analyze.linCoeff y + e₂.analyze.linCoeff y,
        e₁.analyze.constVal + e₂.analyze.constVal⟩ := by rfl
@[simp, grind =] theorem analyze_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).analyze =
      ⟨e₁.analyze.allVars ∪ e₂.analyze.allVars, e₁.analyze.nonlinVars ∪ e₂.analyze.nonlinVars,
        fun y ↦ e₁.analyze.linCoeff y - e₂.analyze.linCoeff y,
        e₁.analyze.constVal - e₂.analyze.constVal⟩ := by rfl
@[simp, grind =] theorem analyze_mul (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).analyze = .ofMul e₁.analyze e₂.analyze := by rfl
@[simp, grind =] theorem analyze_pow (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).analyze = .ofPow e.analyze d := by rfl

/-- Instrumented single-pass traversal returning both `e.analyze` and the exact count of AST node
visits performed during the recursion. -/
def analyzeWithVisits : AlgExpr R X → ExprSummary R X × ℕ
  | .const c => (⟨∅, ∅, fun _ ↦ 0, c⟩, 1)
  | .var x => (⟨{x}, ∅, fun y ↦ if y = x then 1 else 0, 0⟩, 1)
  | .neg e₁ =>
    let r := e₁.analyzeWithVisits
    (⟨r.1.allVars, r.1.nonlinVars, fun y ↦ -r.1.linCoeff y, -r.1.constVal⟩, r.2 + 1)
  | .add e₁ e₂ =>
    let r₁ := e₁.analyzeWithVisits; let r₂ := e₂.analyzeWithVisits
    (⟨r₁.1.allVars ∪ r₂.1.allVars, r₁.1.nonlinVars ∪ r₂.1.nonlinVars,
      fun y ↦ r₁.1.linCoeff y + r₂.1.linCoeff y, r₁.1.constVal + r₂.1.constVal⟩, r₁.2 + r₂.2 + 1)
  | .sub e₁ e₂ =>
    let r₁ := e₁.analyzeWithVisits; let r₂ := e₂.analyzeWithVisits
    (⟨r₁.1.allVars ∪ r₂.1.allVars, r₁.1.nonlinVars ∪ r₂.1.nonlinVars,
      fun y ↦ r₁.1.linCoeff y - r₂.1.linCoeff y, r₁.1.constVal - r₂.1.constVal⟩, r₁.2 + r₂.2 + 1)
  | .mul e₁ e₂ =>
    let r₁ := e₁.analyzeWithVisits; let r₂ := e₂.analyzeWithVisits
    (.ofMul r₁.1 r₂.1, r₁.2 + r₂.2 + 1)
  | .pow e₁ d => let r := e₁.analyzeWithVisits; (.ofPow r.1 d, r.2 + 1)

/-- Total number of AST node visits performed by the bottom-up structural pass `analyze`. -/
def analyzeVisits (e : AlgExpr R X) : ℕ := e.analyzeWithVisits.2

theorem analyzeVisits_def (e : AlgExpr R X) : e.analyzeVisits = e.analyzeWithVisits.2 := by rfl

@[simp, grind =] theorem analyzeWithVisits_fst (e : AlgExpr R X) :
    e.analyzeWithVisits.1 = e.analyze := by
  induction e <;> simp [analyzeWithVisits, *]

/-- The single bottom-up pass `analyze` visits each of the `e.nodeCount` AST nodes exactly once,
establishing $\mathcal{O}(l)$ traversal complexity in $l = \mathrm{nodeCount}(e)$. -/
@[simp, grind =] theorem analyzeVisits_eq_nodeCount (e : AlgExpr R X) :
    e.analyzeVisits = e.nodeCount := by
  rw [analyzeVisits_def]
  induction e <;> simp [analyzeWithVisits, *]

/-- Finite set of variables syntactically participating in `e`. -/
def allVars (e : AlgExpr R X) : Finset X := e.analyze.allVars

/-- Finite set of variables participating nonlinearly in `e`. -/
def nonlinVars (e : AlgExpr R X) : Finset X := e.analyze.nonlinVars

/-- Extracted linear coefficient function of `e`. -/
def linCoeff (e : AlgExpr R X) : X → R := e.analyze.linCoeff

/-- Extracted constant term of `e` (its value at `0`). -/
def constVal (e : AlgExpr R X) : R := e.analyze.constVal

/-- An algebraic expression is syntactically affine if no variable appears nonlinearly. -/
def IsAffine (e : AlgExpr R X) : Prop := e.nonlinVars = ∅

theorem allVars_def (e : AlgExpr R X) : e.allVars = e.analyze.allVars := by rfl
theorem nonlinVars_def (e : AlgExpr R X) : e.nonlinVars = e.analyze.nonlinVars := by rfl
theorem linCoeff_def (e : AlgExpr R X) : e.linCoeff = e.analyze.linCoeff := by rfl
theorem constVal_def (e : AlgExpr R X) : e.constVal = e.analyze.constVal := by rfl
theorem isAffine_def (e : AlgExpr R X) : e.IsAffine ↔ e.nonlinVars = ∅ := by rfl

@[simp, grind =] theorem isAffine_iff {e : AlgExpr R X} : e.IsAffine ↔ e.nonlinVars = ∅ := by rfl

@[simp, grind =] theorem allVars_const (c : R) : (const c : AlgExpr R X).allVars = ∅ := by rfl
@[simp, grind =] theorem allVars_var (x : X) : (var x : AlgExpr R X).allVars = {x} := by rfl
@[simp, grind =] theorem allVars_neg (e : AlgExpr R X) : e.neg.allVars = e.allVars := by rfl
@[simp, grind =] theorem allVars_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).allVars = e₁.allVars ∪ e₂.allVars := by rfl
@[simp, grind =] theorem allVars_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).allVars = e₁.allVars ∪ e₂.allVars := by rfl
@[simp, grind =] theorem allVars_mul (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).allVars = e₁.allVars ∪ e₂.allVars := by
  rw [allVars_def, analyze_mul, ExprSummary.ofMul_def]; split_ifs <;> rfl
@[simp, grind =] theorem allVars_pow (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).allVars = if d = 0 then ∅ else e.allVars := by rcases d with _ | _ | d <;> rfl

@[simp, grind =] theorem nonlinVars_const (c : R) :
    (const c : AlgExpr R X).nonlinVars = ∅ := by rfl
@[simp, grind =] theorem nonlinVars_var (x : X) : (var x : AlgExpr R X).nonlinVars = ∅ := by rfl
@[simp, grind =] theorem nonlinVars_neg (e : AlgExpr R X) :
    e.neg.nonlinVars = e.nonlinVars := by rfl
@[simp, grind =] theorem nonlinVars_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).nonlinVars = e₁.nonlinVars ∪ e₂.nonlinVars := by rfl
@[simp, grind =] theorem nonlinVars_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).nonlinVars = e₁.nonlinVars ∪ e₂.nonlinVars := by rfl

/-- Nonlinear variable set of a binary product `e₁.mul e₂`. -/
theorem nonlinVars_mul (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).nonlinVars =
      if e₁.allVars = ∅ then e₂.nonlinVars
      else if e₂.allVars = ∅ then e₁.nonlinVars
      else e₁.allVars ∪ e₂.allVars := by
  rw [nonlinVars_def, analyze_mul, ExprSummary.ofMul_def]
  simp only [allVars_def, nonlinVars_def]
  split_ifs <;> rfl

/-- Nonlinear variable set of a natural-number power `e.pow d`. -/
theorem nonlinVars_pow (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).nonlinVars =
      if d = 0 then ∅ else if d = 1 then e.nonlinVars else e.allVars := by
  rcases d with _ | _ | d <;> rfl

@[simp, grind =] theorem linCoeff_const (c : R) (y : X) :
    (const c : AlgExpr R X).linCoeff y = 0 := by rfl
@[simp, grind =] theorem linCoeff_var (x y : X) :
    (var x : AlgExpr R X).linCoeff y = if y = x then 1 else 0 := by rfl
@[simp, grind =] theorem linCoeff_neg (e : AlgExpr R X) (y : X) :
    e.neg.linCoeff y = -e.linCoeff y := by rfl
@[simp, grind =] theorem linCoeff_add (e₁ e₂ : AlgExpr R X) (y : X) :
    (e₁.add e₂).linCoeff y = e₁.linCoeff y + e₂.linCoeff y := by rfl
@[simp, grind =] theorem linCoeff_sub (e₁ e₂ : AlgExpr R X) (y : X) :
    (e₁.sub e₂).linCoeff y = e₁.linCoeff y - e₂.linCoeff y := by rfl

/-- Extracted linear coefficient of a binary product `e₁.mul e₂`. -/
theorem linCoeff_mul (e₁ e₂ : AlgExpr R X) (y : X) :
    (e₁.mul e₂).linCoeff y =
      if e₁.allVars = ∅ then e₁.constVal * e₂.linCoeff y
      else if e₂.allVars = ∅ then e₂.constVal * e₁.linCoeff y
      else 0 := by
  rw [linCoeff_def, analyze_mul, ExprSummary.ofMul_def]
  simp only [allVars_def, linCoeff_def, constVal_def]
  split_ifs <;> rfl

/-- Extracted linear coefficient of a natural-number power `e.pow d`. -/
theorem linCoeff_pow (e : AlgExpr R X) (d : ℕ) (y : X) :
    (e.pow d).linCoeff y = if d = 1 then e.linCoeff y else 0 := by rcases d with _ | _ | d <;> rfl

@[simp, grind =] theorem constVal_const (c : R) : (const c : AlgExpr R X).constVal = c := by rfl
@[simp, grind =] theorem constVal_var (x : X) : (var x : AlgExpr R X).constVal = 0 := by rfl
@[simp, grind =] theorem constVal_neg (e : AlgExpr R X) : e.neg.constVal = -e.constVal := by rfl
@[simp, grind =] theorem constVal_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).constVal = e₁.constVal + e₂.constVal := by rfl
@[simp, grind =] theorem constVal_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).constVal = e₁.constVal - e₂.constVal := by rfl
@[simp, grind =] theorem constVal_mul (e₁ e₂ : AlgExpr R X) :
    (e₁.mul e₂).constVal = e₁.constVal * e₂.constVal := by
  rw [constVal_def, analyze_mul, ExprSummary.ofMul_def]
  simp only [constVal_def]
  split_ifs <;> rfl
@[simp, grind =] theorem constVal_pow (e : AlgExpr R X) (d : ℕ) :
    (e.pow d).constVal = e.constVal ^ d := by
  rcases d with _ | _ | d <;> simp [constVal_def]

/-- Every syntactically nonlinear variable of `e` participates in `e.allVars`. -/
theorem nonlinVars_subset_allVars (e : AlgExpr R X) : e.nonlinVars ⊆ e.allVars := by
  induction e with
  | const _ => exact Finset.Subset.refl _
  | var _ => exact Finset.empty_subset _
  | neg _ ih => exact ih
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [nonlinVars_mul, allVars_mul]; split_ifs
    · exact ih₂.trans Finset.subset_union_right
    · exact ih₁.trans Finset.subset_union_left
    · exact Finset.Subset.refl _
  | pow _ d ih =>
    rcases d with _ | _ | d; exacts [Finset.Subset.refl _, ih, Finset.Subset.refl _]

/-- The extracted constant value `e.constVal` equals `e.eval 0` for every expression `e`. -/
theorem constVal_eq_eval_zero (e : AlgExpr R X) : e.constVal = e.eval 0 := by
  induction e <;> simp [*]

/-- Evaluation of `e` depends only on the values of `z` on `e.allVars`. -/
theorem eval_congr_allVars {e : AlgExpr R X} {z₁ z₂ : X → R}
    (h : ∀ y ∈ e.allVars, z₁ y = z₂ y) : e.eval z₁ = e.eval z₂ := by
  induction e with
  | const _ => rfl
  | var x => exact h x (Finset.mem_singleton_self x)
  | neg _ ih => exact congrArg Neg.neg (ih h)
  | add _ _ ih₁ ih₂ =>
    rw [eval_add, eval_add, ih₁ fun y hy ↦ h y (by simp [hy]), ih₂ fun y hy ↦ h y (by simp [hy])]
  | sub _ _ ih₁ ih₂ =>
    rw [eval_sub, eval_sub, ih₁ fun y hy ↦ h y (by simp [hy]), ih₂ fun y hy ↦ h y (by simp [hy])]
  | mul _ _ ih₁ ih₂ =>
    rw [eval_mul, eval_mul, ih₁ fun y hy ↦ h y (by simp [hy]), ih₂ fun y hy ↦ h y (by simp [hy])]
  | pow _ d ih =>
    rcases d with _ | d
    · simp
    · exact congrArg (· ^ (d + 1)) (ih fun y hy ↦ h y (by simpa using hy))

/-- If no variables participate in `e`, then `e` evaluates identically to `e.constVal`. -/
theorem eval_eq_constVal_of_allVars_empty {e : AlgExpr R X} (h : e.allVars = ∅) (z : X → R) :
    e.eval z = e.constVal := by
  rw [constVal_eq_eval_zero]
  exact eval_congr_allVars fun y hy ↦ absurd (h ▸ hy) (Finset.notMem_empty y)

/-- Variables not participating in `e` have zero extracted linear coefficient. -/
theorem linCoeff_eq_zero_of_notMem_allVars {e : AlgExpr R X} {x : X} (hx : x ∉ e.allVars) :
    e.linCoeff x = 0 := by
  induction e with
  | const _ => rfl
  | var y => rw [allVars_var, Finset.mem_singleton] at hx; simp [hx]
  | neg _ ih => rw [linCoeff_neg, ih hx, neg_zero]
  | add _ _ ih₁ ih₂ =>
    rw [allVars_add, Finset.mem_union, not_or] at hx
    rw [linCoeff_add, ih₁ hx.1, ih₂ hx.2, add_zero]
  | sub _ _ ih₁ ih₂ =>
    rw [allVars_sub, Finset.mem_union, not_or] at hx
    rw [linCoeff_sub, ih₁ hx.1, ih₂ hx.2, sub_zero]
  | mul _ _ ih₁ ih₂ =>
    rw [allVars_mul, Finset.mem_union, not_or] at hx; rw [linCoeff_mul]
    split_ifs
    · rw [ih₂ hx.2, mul_zero]
    · rw [ih₁ hx.1, mul_zero]
    · rfl
  | pow _ d ih =>
    rcases d with _ | _ | d
    · simp [linCoeff_pow]
    · simpa [linCoeff_pow] using ih hx
    · simp [linCoeff_pow]

/-- Updating a variable outside `e.allVars` leaves `e.eval` unchanged. -/
theorem eval_update_of_notMem_allVars {e : AlgExpr R X} {x : X} (hx : x ∉ e.allVars)
    (z : X → R) (v : R) : e.eval (Function.update z x v) = e.eval z :=
  eval_congr_allVars fun y hy ↦ Function.update_of_ne (fun h : y = x ↦ hx (h ▸ hy)) v z

/-- Exact linear-variable decomposition: for any variable `x ∉ e.nonlinVars` (even when other
variables appear nonlinearly in `e`), `e` decomposes into `e.linCoeff x * z x` plus the residual
evaluated with `z x` set to `0`. -/
theorem eval_eq_linCoeff_mul_add_eval_update_zero {e : AlgExpr R X} {x : X}
    (hx : x ∉ e.nonlinVars) (z : X → R) :
    e.eval z = e.linCoeff x * z x + e.eval (Function.update z x 0) := by
  induction e with
  | const _ => simp
  | var y =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  | neg _ ih => rw [eval_neg, linCoeff_neg, eval_neg, ih hx]; ring
  | add _ _ ih₁ ih₂ =>
    rw [nonlinVars_add, Finset.mem_union, not_or] at hx
    rw [eval_add, linCoeff_add, eval_add, ih₁ hx.1, ih₂ hx.2]; ring
  | sub _ _ ih₁ ih₂ =>
    rw [nonlinVars_sub, Finset.mem_union, not_or] at hx
    rw [eval_sub, linCoeff_sub, eval_sub, ih₁ hx.1, ih₂ hx.2]; ring
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [nonlinVars_mul] at hx
    rw [eval_mul, linCoeff_mul, eval_mul]
    split_ifs at hx ⊢ with h₁ h₂
    · rw [eval_eq_constVal_of_allVars_empty h₁ z,
        eval_eq_constVal_of_allVars_empty h₁ (Function.update z x 0), ih₂ hx]; ring
    · rw [eval_eq_constVal_of_allVars_empty h₂ z,
        eval_eq_constVal_of_allVars_empty h₂ (Function.update z x 0), ih₁ hx]; ring
    · rw [Finset.mem_union, not_or] at hx
      rw [eval_update_of_notMem_allVars hx.1, eval_update_of_notMem_allVars hx.2]; ring
  | pow e₁ d ih =>
    rcases d with _ | _ | d
    · simp [linCoeff_pow]
    · simpa [linCoeff_pow] using ih hx
    · have hx_all : x ∉ e₁.allVars := by simpa [nonlinVars_pow] using hx
      rw [eval_pow, eval_pow, linCoeff_pow]
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_mul, zero_add]
      rw [eval_update_of_notMem_allVars hx_all]

private theorem eval_eq_constVal_add_sum_of_isAffine_aux {e : AlgExpr R X} (he : e.IsAffine) :
    ∀ (s : Finset X) (z : X → R), (∀ y ∈ e.allVars, y ∉ s → z y = 0) →
      e.eval z = e.constVal + ∑ x ∈ s, e.linCoeff x * z x := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    rw [Finset.sum_empty, add_zero, constVal_eq_eval_zero]
    exact eval_congr_allVars fun y hy ↦ hz y hy (Finset.notMem_empty y)
  | insert a s ha ih =>
    intro z hz
    have ha_nonlin : a ∉ e.nonlinVars := isAffine_iff.mp he ▸ Finset.notMem_empty a
    rw [eval_eq_linCoeff_mul_add_eval_update_zero ha_nonlin z]
    have hz' : ∀ y ∈ e.allVars, y ∉ s → Function.update z a 0 y = 0 := by
      intro y hy hys
      by_cases hya : y = a
      · subst hya; simp
      · rw [Function.update_of_ne hya]
        exact hz y hy (by simp [Finset.mem_insert, hya, hys])
    rw [ih (Function.update z a 0) hz', Finset.sum_insert ha]
    have hsum :
        ∑ x ∈ s, e.linCoeff x * Function.update z a 0 x = ∑ x ∈ s, e.linCoeff x * z x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (fun h : x = a ↦ ha (h ▸ hx))]
    rw [hsum]; ring

/-- Every syntactically affine expression expands exactly as its constant term plus the linear
combination of its participating variables. -/
theorem eval_eq_constVal_add_sum_of_isAffine {e : AlgExpr R X} (he : e.IsAffine) (z : X → R) :
    e.eval z = e.constVal + ∑ x ∈ e.allVars, e.linCoeff x * z x :=
  eval_eq_constVal_add_sum_of_isAffine_aux he e.allVars z fun _ hy hny ↦ absurd hy hny

end Analyze

section LinearVars

variable {R X : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- Finite set of variables participating linearly with a nonzero coefficient in `e`. -/
def linearVars (e : AlgExpr R X) : Finset X :=
  (e.allVars \ e.nonlinVars).filter fun x ↦ e.linCoeff x ≠ 0

theorem linearVars_def (e : AlgExpr R X) :
    e.linearVars = (e.allVars \ e.nonlinVars).filter fun x ↦ e.linCoeff x ≠ 0 := by rfl

@[simp, grind =] theorem mem_linearVars {e : AlgExpr R X} {x : X} :
    x ∈ e.linearVars ↔ x ∈ e.allVars ∧ x ∉ e.nonlinVars ∧ e.linCoeff x ≠ 0 := by
  simp [linearVars_def, and_assoc]

@[simp, grind =] theorem linearVars_const (c : R) :
    (const c : AlgExpr R X).linearVars = ∅ := by
  ext x; simp

@[simp, grind =] theorem linearVars_var [Nontrivial R] (x : X) :
    (var x : AlgExpr R X).linearVars = {x} := by
  ext y; by_cases hyx : y = x <;> simp [hyx]

@[simp, grind =] theorem linearVars_neg (e : AlgExpr R X) :
    e.neg.linearVars = e.linearVars := by
  ext x; simp

/-- Every linear variable of `e` is a participating variable of `e`. -/
theorem linearVars_subset_allVars (e : AlgExpr R X) : e.linearVars ⊆ e.allVars :=
  fun _ hx ↦ (mem_linearVars.mp hx).1

/-- Linear and nonlinear variable sets of `e` are disjoint. -/
theorem disjoint_linearVars_nonlinVars (e : AlgExpr R X) :
    Disjoint e.linearVars e.nonlinVars :=
  Finset.disjoint_left.mpr fun _ hx ↦ (mem_linearVars.mp hx).2.1

/-- Any variable in `e.linearVars` has nonzero linear coefficient. -/
theorem linCoeff_ne_zero_of_mem_linearVars {e : AlgExpr R X} {x : X} (hx : x ∈ e.linearVars) :
    e.linCoeff x ≠ 0 :=
  (mem_linearVars.mp hx).2.2

end LinearVars

section PartialDeriv

private theorem add_smul_single_eq_update {X : Type*} [DecidableEq X] (z : X → ℝ) (x : X) (t : ℝ) :
    z + t • Pi.single x (1 : ℝ) = Function.update z x (z x + t) := by
  ext y; by_cases hyx : y = x <;> simp [hyx]

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem hasDerivAt_eval_line (e : AlgExpr ℝ X) (z : X → ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ e.eval (z + t • Pi.single x (1 : ℝ)))
      (fderiv ℝ (fun w : X → ℝ ↦ e.eval w) z (Pi.single x 1)) 0 := by
  cases nonempty_fintype X
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single x (1 : ℝ)) (Pi.single x 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single x (1 : ℝ))).const_add z
  have hf : HasFDerivAt (fun w : X → ℝ ↦ e.eval w)
      (fderiv ℝ (fun w : X → ℝ ↦ e.eval w) z) z := (e.differentiable_eval z).hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)

/-- If `x ∉ e.allVars`, the partial derivative of `e.eval` in coordinate direction `x` vanishes
everywhere. -/
theorem fderiv_eval_single_of_notMem_allVars {e : AlgExpr ℝ X} {x : X} (hx : x ∉ e.allVars)
    (z : X → ℝ) : fderiv ℝ (fun w : X → ℝ ↦ e.eval w) z (Pi.single x 1) = 0 := by
  have hcomp := hasDerivAt_eval_line e z x
  have hconst_eq :
      (fun t : ℝ ↦ e.eval (z + t • Pi.single x (1 : ℝ))) = fun _ : ℝ ↦ e.eval z := by
    ext t; rw [add_smul_single_eq_update, eval_update_of_notMem_allVars hx]
  rw [hconst_eq] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (e.eval z))

/-- If `x ∉ e.nonlinVars`, the partial derivative of `e.eval` in coordinate direction `x` is
constantly `e.linCoeff x`. -/
theorem fderiv_eval_single_of_notMem_nonlinVars {e : AlgExpr ℝ X} {x : X} (hx : x ∉ e.nonlinVars)
    (z : X → ℝ) : fderiv ℝ (fun w : X → ℝ ↦ e.eval w) z (Pi.single x 1) = e.linCoeff x := by
  have hcomp := hasDerivAt_eval_line e z x
  have hlin_eq :
      (fun t : ℝ ↦ e.eval (z + t • Pi.single x (1 : ℝ))) =
        fun t : ℝ ↦ e.linCoeff x * (z x + t) + e.eval (Function.update z x 0) := by
    ext t; rw [add_smul_single_eq_update, eval_eq_linCoeff_mul_add_eval_update_zero hx]; simp
  rw [hlin_eq] at hcomp
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ e.linCoeff x * (z x + t) + e.eval (Function.update z x 0))
        (e.linCoeff x) 0 := by
    simpa using (((hasDerivAt_id 0).const_add (z x)).const_mul (e.linCoeff x)).add_const
      (e.eval (Function.update z x 0))
  exact hcomp.unique hderiv

end PartialDeriv

/-! ### Section 3: Symbolic Variable Substitution and Defining Expressions -/

section SubstVar

variable {R X : Type*} [DecidableEq X]

/-- Substitute expression `rep` for every occurrence of variable `y` in `e`. -/
def substVar (e : AlgExpr R X) (y : X) (rep : AlgExpr R X) : AlgExpr R X :=
  match e with
  | .const c => .const c
  | .var x => if x = y then rep else .var x
  | .neg e₁ => .neg (e₁.substVar y rep)
  | .add e₁ e₂ => .add (e₁.substVar y rep) (e₂.substVar y rep)
  | .sub e₁ e₂ => .sub (e₁.substVar y rep) (e₂.substVar y rep)
  | .mul e₁ e₂ => .mul (e₁.substVar y rep) (e₂.substVar y rep)
  | .pow e₁ d => .pow (e₁.substVar y rep) d

@[simp, grind =] theorem substVar_const (c : R) (y : X) (rep : AlgExpr R X) :
    (const c).substVar y rep = .const c := by rfl
@[simp, grind =] theorem substVar_var (x y : X) (rep : AlgExpr R X) :
    (var x).substVar y rep = if x = y then rep else .var x := by rfl
@[simp, grind =] theorem substVar_neg (e : AlgExpr R X) (y : X) (rep : AlgExpr R X) :
    e.neg.substVar y rep = (e.substVar y rep).neg := by rfl
@[simp, grind =] theorem substVar_add (e₁ e₂ : AlgExpr R X) (y : X) (rep : AlgExpr R X) :
    (e₁.add e₂).substVar y rep = (e₁.substVar y rep).add (e₂.substVar y rep) := by rfl
@[simp, grind =] theorem substVar_sub (e₁ e₂ : AlgExpr R X) (y : X) (rep : AlgExpr R X) :
    (e₁.sub e₂).substVar y rep = (e₁.substVar y rep).sub (e₂.substVar y rep) := by rfl
@[simp, grind =] theorem substVar_mul (e₁ e₂ : AlgExpr R X) (y : X) (rep : AlgExpr R X) :
    (e₁.mul e₂).substVar y rep = (e₁.substVar y rep).mul (e₂.substVar y rep) := by rfl
@[simp, grind =] theorem substVar_pow (e : AlgExpr R X) (d : ℕ) (y : X) (rep : AlgExpr R X) :
    (e.pow d).substVar y rep = (e.substVar y rep).pow d := by rfl

end SubstVar

section SubstVarRing

variable {R X : Type*} [CommRing R] [DecidableEq X]

/-- Evaluating `e.substVar y rep` at `z` equals evaluating `e` with coordinate `y` updated to
`rep.eval z`. -/
@[simp, grind =] theorem eval_substVar (e : AlgExpr R X) (y : X) (rep : AlgExpr R X) (z : X → R) :
    (e.substVar y rep).eval z = e.eval (Function.update z y (rep.eval z)) := by
  induction e with
  | const _ => rfl
  | var x => by_cases hxy : x = y <;> simp [hxy]
  | neg _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | sub _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pow _ _ ih => simp [ih]

/-- Substituting for a variable `y ∉ e.allVars` preserves `allVars` exactly. -/
theorem allVars_substVar_of_notMem {e : AlgExpr R X} {y : X} (hy : y ∉ e.allVars)
    (rep : AlgExpr R X) : (e.substVar y rep).allVars = e.allVars := by
  induction e with
  | const _ => rfl
  | var x =>
    rw [allVars_var, Finset.mem_singleton] at hy
    simp [Ne.symm hy]
  | neg _ ih => exact ih hy
  | add _ _ ih₁ ih₂ =>
    rw [allVars_add, Finset.mem_union, not_or] at hy; simp [ih₁ hy.1, ih₂ hy.2]
  | sub _ _ ih₁ ih₂ =>
    rw [allVars_sub, Finset.mem_union, not_or] at hy; simp [ih₁ hy.1, ih₂ hy.2]
  | mul _ _ ih₁ ih₂ =>
    rw [allVars_mul, Finset.mem_union, not_or] at hy; simp [ih₁ hy.1, ih₂ hy.2]
  | pow _ d ih =>
    rcases d with _ | d
    · simp
    · simp only [substVar_pow, allVars_pow, Nat.add_one_ne_zero, ↓reduceIte] at hy ⊢
      exact ih hy

private theorem substBound_mem_iff (S R_vars : Finset X) (y z : X) :
    z ∈ (if y ∈ S then S.erase y ∪ R_vars else S) ↔
      (z ≠ y ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ R_vars) := by
  by_cases hy : y ∈ S
  · simp [hy]
  · simp only [hy, ↓reduceIte, false_and, or_false]
    exact ⟨fun hz ↦ ⟨fun h ↦ hy (h ▸ hz), hz⟩, And.right⟩

private theorem substBound_union (S₁ S₂ R_vars : Finset X) (y : X) :
    (if y ∈ S₁ ∪ S₂ then (S₁ ∪ S₂).erase y ∪ R_vars else S₁ ∪ S₂) =
      (if y ∈ S₁ then S₁.erase y ∪ R_vars else S₁) ∪
        (if y ∈ S₂ then S₂.erase y ∪ R_vars else S₂) := by
  ext z; rw [substBound_mem_iff]; simp only [Finset.mem_union, substBound_mem_iff]; tauto

/-- Participating variables after substituting `rep` for `y` are contained in
`e.allVars.erase y ∪ rep.allVars` if `y ∈ e.allVars`, and in `e.allVars` otherwise. -/
theorem allVars_substVar_subset (e : AlgExpr R X) (y : X) (rep : AlgExpr R X) :
    (e.substVar y rep).allVars ⊆
      if y ∈ e.allVars then e.allVars.erase y ∪ rep.allVars else e.allVars := by
  induction e with
  | const _ => simp
  | var x =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  | neg _ ih => exact ih
  | add _ _ ih₁ ih₂ =>
    rw [substVar_add, allVars_add, allVars_add, substBound_union]
    exact Finset.union_subset_union ih₁ ih₂
  | sub _ _ ih₁ ih₂ =>
    rw [substVar_sub, allVars_sub, allVars_sub, substBound_union]
    exact Finset.union_subset_union ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [substVar_mul, allVars_mul, allVars_mul, substBound_union]
    exact Finset.union_subset_union ih₁ ih₂
  | pow _ d ih =>
    rcases d with _ | d
    · simp
    · simpa using ih

/-- Degree-2 incidence non-increase: substituting a replacement expression containing at most one
variable never increases the number of participating variables in any constraint. -/
theorem card_allVars_substVar_le {rep : AlgExpr R X} (hrep : rep.allVars.card ≤ 1)
    (e : AlgExpr R X) (y : X) :
    (e.substVar y rep).allVars.card ≤ e.allVars.card := by
  have hsub := e.allVars_substVar_subset y rep
  by_cases hy : y ∈ e.allVars
  · simp only [hy, ↓reduceIte] at hsub
    calc
      (e.substVar y rep).allVars.card ≤ (e.allVars.erase y ∪ rep.allVars).card :=
        Finset.card_le_card hsub
      _ ≤ (e.allVars.erase y).card + rep.allVars.card := Finset.card_union_le _ _
      _ ≤ (e.allVars.erase y).card + 1 := Nat.add_le_add_left hrep _
      _ = e.allVars.card := Finset.card_erase_add_one hy
  · simp only [hy, ↓reduceIte] at hsub
    exact Finset.card_le_card hsub

/-- If `y ∈ e.allVars` and every variable of `rep` already participates in `e.allVars.erase y`,
substituting `rep` for `y` strictly decreases the variable count by at least `1`. -/
theorem card_allVars_substVar_add_one_le {e rep : AlgExpr R X} {y : X}
    (hy : y ∈ e.allVars) (hsub_rep : rep.allVars ⊆ e.allVars.erase y) :
    (e.substVar y rep).allVars.card + 1 ≤ e.allVars.card := by
  have hsub := e.allVars_substVar_subset y rep
  simp only [hy, ↓reduceIte, Finset.union_eq_left.mpr hsub_rep] at hsub
  calc
    (e.substVar y rep).allVars.card + 1 ≤ (e.allVars.erase y).card + 1 :=
      Nat.add_le_add_right (Finset.card_le_card hsub) 1
    _ = e.allVars.card := Finset.card_erase_add_one hy

/-- Every scalar constant expression is syntactically affine. -/
theorem isAffine_const (c : R) : (const c : AlgExpr R X).IsAffine := by simp

/-- Every scalar variable expression is syntactically affine. -/
theorem isAffine_var (x : X) : (var x : AlgExpr R X).IsAffine := by simp

theorem isAffine_neg (e : AlgExpr R X) : e.neg.IsAffine ↔ e.IsAffine := by simp

theorem isAffine_add (e₁ e₂ : AlgExpr R X) :
    (e₁.add e₂).IsAffine ↔ e₁.IsAffine ∧ e₂.IsAffine := by simp

theorem isAffine_sub (e₁ e₂ : AlgExpr R X) :
    (e₁.sub e₂).IsAffine ↔ e₁.IsAffine ∧ e₂.IsAffine := by simp

/-- An expression with empty `allVars` is syntactically affine. -/
theorem isAffine_of_allVars_eq_empty {e : AlgExpr R X} (h : e.allVars = ∅) : e.IsAffine :=
  isAffine_iff.mpr (Finset.subset_empty.mp (h ▸ e.nonlinVars_subset_allVars))

/-- Multiplying an affine expression on the left by a scalar constant preserves affineness. -/
theorem isAffine_const_mul (c : R) {e : AlgExpr R X} (he : e.IsAffine) :
    (mul (.const c) e).IsAffine := by
  rw [isAffine_iff, nonlinVars_mul]
  simp only [allVars_const, ↓reduceIte]
  exact isAffine_iff.mp he

/-- Substituting an affine replacement expression into an affine expression preserves syntactic
affineness. -/
theorem isAffine_substVar {e rep : AlgExpr R X} (he : e.IsAffine) (hrep : rep.IsAffine) (y : X) :
    (e.substVar y rep).IsAffine := by
  induction e with
  | const _ => simp
  | var x => rw [substVar_var]; split_ifs; exacts [hrep, isAffine_var x]
  | neg _ ih => exact (isAffine_neg _).mpr (ih ((isAffine_neg _).mp he))
  | add _ _ ih₁ ih₂ =>
    rw [isAffine_add] at he
    rw [substVar_add, isAffine_add]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | sub _ _ ih₁ ih₂ =>
    rw [isAffine_sub] at he
    rw [substVar_sub, isAffine_sub]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [isAffine_iff, nonlinVars_mul] at he; rw [substVar_mul, isAffine_iff, nonlinVars_mul]
    split_ifs at he with h₁ h₂
    · have h₁' : (e₁.substVar y rep).allVars = ∅ := by
        rw [allVars_substVar_of_notMem (by simp [h₁]) rep, h₁]
      simp only [h₁', ↓reduceIte]
      exact isAffine_iff.mp (ih₂ (isAffine_iff.mpr he))
    · have h₂' : (e₂.substVar y rep).allVars = ∅ := by
        rw [allVars_substVar_of_notMem (by simp [h₂]) rep, h₂]
      split_ifs
      · exact isAffine_iff.mp (isAffine_of_allVars_eq_empty h₂')
      · exact isAffine_iff.mp (ih₁ (isAffine_iff.mpr he))
    · rw [Finset.union_eq_empty] at he; exact absurd he.1 h₁
  | pow e₁ d ih =>
    rcases d with _ | _ | d
    · simp [isAffine_iff, nonlinVars_pow]
    · simpa [isAffine_iff, nonlinVars_pow] using
        ih (by simpa [isAffine_iff, nonlinVars_pow] using he)
    · have hall : e₁.allVars = ∅ := by simpa [isAffine_iff, nonlinVars_pow] using he
      have hall' : (e₁.substVar y rep).allVars = ∅ := by
        rw [allVars_substVar_of_notMem (by simp [hall]) rep, hall]
      simpa [isAffine_iff, nonlinVars_pow] using hall'

end SubstVarRing

section DefiningExpr

variable {K X : Type*} [Field K] [DecidableEq X]

/-- Explicit defining expression solving `e(z) = 0` for a linear variable `x`:
`-(e.linCoeff x)⁻¹ * e[x := 0]`. -/
def definingExpr (e : AlgExpr K X) (x : X) : AlgExpr K X :=
  .mul (.const (-(e.linCoeff x)⁻¹)) (e.substVar x (.const 0))

theorem definingExpr_def (e : AlgExpr K X) (x : X) :
    e.definingExpr x = .mul (.const (-(e.linCoeff x)⁻¹)) (e.substVar x (.const 0)) := by rfl

@[simp, grind =] theorem eval_definingExpr (e : AlgExpr K X) (x : X) (z : X → K) :
    (e.definingExpr x).eval z = -(e.linCoeff x)⁻¹ * e.eval (Function.update z x 0) := by
  simp [definingExpr_def]

/-- Participating variables of `e.definingExpr x` lie strictly inside `e.allVars.erase x`. -/
theorem allVars_definingExpr_subset (e : AlgExpr K X) (x : X) :
    (e.definingExpr x).allVars ⊆ e.allVars.erase x := by
  rw [definingExpr_def, allVars_mul, allVars_const, Finset.empty_union]
  refine (e.allVars_substVar_subset x (.const 0)).trans ?_
  split_ifs with hx; · simp
  rw [Finset.erase_eq_of_notMem hx]

/-- The solved variable `x` never participates in its own defining expression `e.definingExpr x`. -/
theorem notMem_allVars_definingExpr (e : AlgExpr K X) (x : X) :
    x ∉ (e.definingExpr x).allVars :=
  fun hx ↦ Finset.notMem_erase x e.allVars (e.allVars_definingExpr_subset x hx)

/-- If `e` is syntactically affine, then `e.definingExpr x` is also syntactically affine. -/
theorem isAffine_definingExpr {e : AlgExpr K X} (he : e.IsAffine) (x : X) :
    (e.definingExpr x).IsAffine :=
  isAffine_const_mul _ (isAffine_substVar he (isAffine_const 0) x)

/-- If `x ∈ e.linearVars`, `e` factors as
`e.linCoeff x * (z x - (e.definingExpr x).eval z)`. -/
theorem eval_eq_linCoeff_mul_sub_definingExpr [DecidableEq K] {e : AlgExpr K X} {x : X}
    (hx : x ∈ e.linearVars) (z : X → K) :
    e.eval z = e.linCoeff x * (z x - (e.definingExpr x).eval z) := by
  have hx_nonlin : x ∉ e.nonlinVars := (mem_linearVars.mp hx).2.1
  have ha : e.linCoeff x ≠ 0 := (mem_linearVars.mp hx).2.2
  rw [eval_eq_linCoeff_mul_add_eval_update_zero hx_nonlin z, eval_definingExpr]
  calc
    e.linCoeff x * z x + e.eval (Function.update z x 0)
      = e.linCoeff x * z x +
          (e.linCoeff x * (e.linCoeff x)⁻¹) * e.eval (Function.update z x 0) := by
        rw [mul_inv_cancel₀ ha, one_mul]
    _ = e.linCoeff x * (z x - -(e.linCoeff x)⁻¹ * e.eval (Function.update z x 0)) := by ring

/-- If `x ∈ e.linearVars`, the scalar constraint `e.eval z = 0` is equivalent to the explicit
defining equation `z x = (e.definingExpr x).eval z`. -/
theorem eval_eq_zero_iff_eq_definingExpr [DecidableEq K] {e : AlgExpr K X} {x : X}
    (hx : x ∈ e.linearVars) (z : X → K) :
    e.eval z = 0 ↔ z x = (e.definingExpr x).eval z := by
  have ha : e.linCoeff x ≠ 0 := (mem_linearVars.mp hx).2.2
  rw [eval_eq_linCoeff_mul_sub_definingExpr hx z, mul_eq_zero, or_iff_right ha, sub_eq_zero]

end DefiningExpr

section SubstChainRule

private theorem update_eq_add_sub_smul_single {X : Type*} [DecidableEq X]
    (w : X → ℝ) (y : X) (v : ℝ) :
    Function.update w y v = w + (v - w y) • Pi.single y (1 : ℝ) := by
  ext k; by_cases hky : k = y <;> simp [hky]

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem hasFDerivAt_update_eval (rep : AlgExpr ℝ X) (y : X) (z : X → ℝ) :
    HasFDerivAt (fun w : X → ℝ ↦ Function.update w y (rep.eval w))
      (ContinuousLinearMap.id ℝ (X → ℝ) +
        (fderiv ℝ (fun w : X → ℝ ↦ rep.eval w) z -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y).smulRight
          (Pi.single y (1 : ℝ))) z := by
  cases nonempty_fintype X
  have hrep : HasFDerivAt (fun w : X → ℝ ↦ rep.eval w)
      (fderiv ℝ (fun w : X → ℝ ↦ rep.eval w) z) z :=
    (rep.differentiable_eval z).hasFDerivAt
  have hproj : HasFDerivAt (fun w : X → ℝ ↦ w y)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y).hasFDerivAt
  have hsum := (hasFDerivAt_id z).add ((hrep.sub hproj).smul_const (Pi.single y (1 : ℝ)))
  convert hsum using 1
  ext w k
  simpa using congr_fun (update_eq_add_sub_smul_single w y (rep.eval w)) k

/-- General partial-derivative chain rule for variable substitution `e.substVar y rep` in any
coordinate direction `x ≠ y`. -/
theorem fderiv_eval_substVar_single_of_ne (e rep : AlgExpr ℝ X) {x y : X} (hxy : x ≠ y)
    (z : X → ℝ) :
    fderiv ℝ (fun w : X → ℝ ↦ (e.substVar y rep).eval w) z (Pi.single x 1) =
      fderiv ℝ (fun u : X → ℝ ↦ e.eval u) (Function.update z y (rep.eval z)) (Pi.single x 1) +
        fderiv ℝ (fun u : X → ℝ ↦ e.eval u) (Function.update z y (rep.eval z)) (Pi.single y 1) *
          fderiv ℝ (fun w : X → ℝ ↦ rep.eval w) z (Pi.single x 1) := by
  cases nonempty_fintype X
  have hupd := hasFDerivAt_update_eval rep y z
  have he : HasFDerivAt (fun u : X → ℝ ↦ e.eval u)
      (fderiv ℝ (fun u : X → ℝ ↦ e.eval u) (Function.update z y (rep.eval z)))
      (Function.update z y (rep.eval z)) :=
    (e.differentiable_eval _).hasFDerivAt
  have hcomp := he.comp z hupd
  have hfun :
      ((fun u : X → ℝ ↦ e.eval u) ∘ fun w : X → ℝ ↦ Function.update w y (rep.eval w)) =
        fun w : X → ℝ ↦ (e.substVar y rep).eval w := by
    ext w; exact (e.eval_substVar y rep w).symm
  rw [hfun] at hcomp
  rw [hcomp.fderiv]
  have hyx : y ≠ x := hxy.symm
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_of_ne hyx, sub_zero, map_add, map_smul, smul_eq_mul]
  ring

/-- Chain rule when `x ≠ y` and `x ∉ e.allVars`: the partial derivative of `(e.substVar y rep).eval`
with respect to `x` equals `(∂e/∂y) * (∂rep/∂x)`. -/
theorem fderiv_eval_substVar_single_of_notMem_allVars (e rep : AlgExpr ℝ X) {x y : X}
    (hxy : x ≠ y) (hx : x ∉ e.allVars) (z : X → ℝ) :
    fderiv ℝ (fun w : X → ℝ ↦ (e.substVar y rep).eval w) z (Pi.single x 1) =
      fderiv ℝ (fun w : X → ℝ ↦ e.eval w) (Function.update z y (rep.eval z)) (Pi.single y 1) *
        fderiv ℝ (fun w : X → ℝ ↦ rep.eval w) z (Pi.single x 1) := by
  rw [fderiv_eval_substVar_single_of_ne e rep hxy z,
    fderiv_eval_single_of_notMem_allVars hx, zero_add]

/-- Jacobian entry preservation for variables `w ≠ y` outside `rep.allVars`: substituting `rep`
for `y` leaves the partial derivative with respect to `w` unchanged at the lifted point. -/
theorem fderiv_eval_substVar_single_of_notMem_rep (e rep : AlgExpr ℝ X) {w y : X}
    (hwy : w ≠ y) (hw : w ∉ rep.allVars) (z : X → ℝ) :
    fderiv ℝ (fun u : X → ℝ ↦ (e.substVar y rep).eval u) z (Pi.single w 1) =
      fderiv ℝ (fun u : X → ℝ ↦ e.eval u) (Function.update z y (rep.eval z)) (Pi.single w 1) := by
  rw [fderiv_eval_substVar_single_of_ne e rep hwy z,
    fderiv_eval_single_of_notMem_allVars hw, mul_zero, add_zero]

/-- If `y ∉ rep.allVars`, the partial derivative of `(e.substVar y rep).eval` with respect to the
eliminated variable `y` vanishes identically. -/
theorem fderiv_eval_substVar_self_of_notMem (e rep : AlgExpr ℝ X) {y : X}
    (hy : y ∉ rep.allVars) (z : X → ℝ) :
    fderiv ℝ (fun w : X → ℝ ↦ (e.substVar y rep).eval w) z (Pi.single y 1) = 0 := by
  have hy_notMem : y ∉ (e.substVar y rep).allVars := by
    intro hmem
    have hsub := e.allVars_substVar_subset y rep hmem
    by_cases hy_e : y ∈ e.allVars
    · simp only [hy_e, ↓reduceIte, Finset.mem_union] at hsub
      exact hsub.elim (Finset.notMem_erase y e.allVars) hy
    · simp [hy_e] at hsub
  exact fderiv_eval_single_of_notMem_allVars hy_notMem z

end SubstChainRule

end AlgExpr

end Papers.arxiv_2502_13869
