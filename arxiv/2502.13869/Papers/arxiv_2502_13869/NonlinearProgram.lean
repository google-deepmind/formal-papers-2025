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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Space Nonlinear Optimization Problems and Primal-Dual KKT Systems

Full-space constrained nonlinear optimization problems with extended-real box bounds, their
canonical equivalence with `Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin n)`, and
interior-point primal-dual Karush–Kuhn–Tucker (KKT) search-direction linear systems, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.13869».ConstrainedNLP`, `Papers.«arxiv-2502.13869».WithinBounds`,
  `Papers.«arxiv-2502.13869».lowerBoundIneqVal`, `Papers.«arxiv-2502.13869».upperBoundIneqVal`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsFeasible`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.feasibleSet`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsGlobalMinimizer`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsLocalMinimizer`:
  full-space nonlinear programs with equality/inequality constraints and extended-real bounds.
* `Papers.«arxiv-2502.13869».ConstrainedNLP.toNonlinearProgram`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.toNonlinearProgram_isFeasible_iff`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.isGlobalMinimizer_iff_euclidean`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.isLocalMinimizer_iff_euclidean`:
  canonical conversion to `Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin n)` and
  feasibility, global optimality, and local optimality equivalences.
* `Papers.«arxiv-2502.13869».varConstraintJacobian`,
  `Papers.«arxiv-2502.13869».varConstraintJacobian_transpose_mulVec_apply`,
  `Papers.«arxiv-2502.13869».gradVec`, `Papers.«arxiv-2502.13869».nlpLagrangian`,
  `Papers.«arxiv-2502.13869».gradVec_nlpLagrangian`,
  `Papers.«arxiv-2502.13869».lagrangianHessian`, `Papers.«arxiv-2502.13869».barrierSigma`,
  `Papers.«arxiv-2502.13869».posDef_barrierSigma`,
  `Papers.«arxiv-2502.13869».barrierSigma_eq_inv_diagonal`,
  `Papers.«arxiv-2502.13869».ipmKKTMatrix`, `Papers.«arxiv-2502.13869».isSymm_ipmKKTMatrix`,
  `Papers.«arxiv-2502.13869».ipmKKTRhs`,
  `Papers.«arxiv-2502.13869».ipmKKTMatrix_mulVec_eq_ipmKKTRhs_iff`,
  `Papers.«arxiv-2502.13869».ipmKKT_slack_row_iff_complementarity`:
  variable-by-constraint Jacobians, Lagrangian derivatives, barrier diagonal Hessian term, and the
  coupled four-block interior-point search-direction linear system.

## Source correspondence

Anchored to `var-elim.tex` (`arXiv:2502.13869v3`):
* `\label{sec:nlopt}`, `\label{eqn:nlopt}`: `Papers.«arxiv-2502.13869».ConstrainedNLP`,
  `Papers.«arxiv-2502.13869».WithinBounds`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsFeasible`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsGlobalMinimizer`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.IsLocalMinimizer`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.toNonlinearProgram`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.toNonlinearProgram_isFeasible_iff`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.isGlobalMinimizer_iff_euclidean`,
  `Papers.«arxiv-2502.13869».ConstrainedNLP.isLocalMinimizer_iff_euclidean`.
* `\label{sec:nlopt}`, `\label{eqn:kkt}`: `Papers.«arxiv-2502.13869».varConstraintJacobian`,
  `Papers.«arxiv-2502.13869».nlpLagrangian`, `Papers.«arxiv-2502.13869».lagrangianHessian`,
  `Papers.«arxiv-2502.13869».barrierSigma`, `Papers.«arxiv-2502.13869».ipmKKTMatrix`,
  `Papers.«arxiv-2502.13869».ipmKKTRhs`,
  `Papers.«arxiv-2502.13869».ipmKKTMatrix_mulVec_eq_ipmKKTRhs_iff`,
  `Papers.«arxiv-2502.13869».ipmKKT_slack_row_iff_complementarity`.

## Formalization notes

* `var-elim.tex` (`arXiv:2502.13869v3`, Section 2.1, Equation (2), line 212):
  under the paper's variable-by-constraint Jacobian convention (`∇g ∈ ℝ^{n × m_g}`,
  `∇h ∈ ℝ^{n × m_h}`, lines 200 and 230–231), the primal Lagrangian gradient residual in row 1 of
  the right-hand side is `∇f + ∇g λ + ∇h ν` (`gradVec_nlpLagrangian`, `ipmKKTRhs`) rather than
  `∇f + ∇gᵀ λ + ∇hᵀ ν` (refuted even for `n = m_g = m_h = 2` by
  `gradVec_nlpLagrangian_ne_transpose_counterexample`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_13869

open Filter Set
open scoped Matrix Topology

/-! ### 1. Full-space constrained nonlinear optimization problems -/

section FullSpaceNLP

/-- A constrained nonlinear optimization problem on `ℝ^n` with `mG` equality constraints
`g(z) = 0`, `mH` inequality constraints `h(z) ≤ 0`, and extended-real box bounds
`z^l ≤ z ≤ z^u`. -/
@[ext]
structure ConstrainedNLP (n mG mH : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ` to minimize. -/
  obj : (Fin n → ℝ) → ℝ
  /-- Equality constraint map `g : ℝ^n → ℝ^{mG}` required to satisfy `g(z) = 0`. -/
  eqCon : (Fin n → ℝ) → (Fin mG → ℝ)
  /-- Inequality constraint map `h : ℝ^n → ℝ^{mH}` required to satisfy `h(z) ≤ 0`. -/
  ineqCon : (Fin n → ℝ) → (Fin mH → ℝ)
  /-- Coordinatewise lower bound vector `z^l ∈ [-∞, +∞]^n`. -/
  lowerBound : Fin n → EReal
  /-- Coordinatewise upper bound vector `z^u ∈ [-∞, +∞]^n`. -/
  upperBound : Fin n → EReal

/-- Extended-real coordinatewise box bounds `zL i ≤ z i ≤ zU i` for a vector `z : Fin n → ℝ`. -/
@[expose]
def WithinBounds {n : ℕ} (zL zU : Fin n → EReal) (z : Fin n → ℝ) : Prop :=
  ∀ i, zL i ≤ (z i : EReal) ∧ (z i : EReal) ≤ zU i

/-- Unapplied definitional unfolding of `WithinBounds`. -/
theorem withinBounds_def {n : ℕ} (zL zU : Fin n → EReal) (z : Fin n → ℝ) :
    WithinBounds zL zU z = ∀ i, zL i ≤ (z i : EReal) ∧ (z i : EReal) ≤ zU i := rfl

@[simp, grind =] theorem withinBounds_iff {n : ℕ} {zL zU : Fin n → EReal} {z : Fin n → ℝ} :
    WithinBounds zL zU z ↔ ∀ i, zL i ≤ (z i : EReal) ∧ (z i : EReal) ≤ zU i := Iff.rfl

/-- Unbounded coordinates `(-∞, +∞)` contain every real vector `z`. -/
theorem withinBounds_bot_top {n : ℕ} (z : Fin n → ℝ) :
    WithinBounds (fun _ ↦ (⊥ : EReal)) (fun _ ↦ (⊤ : EReal)) z := fun _ ↦ ⟨bot_le, le_top⟩

/-- For finite real bound vectors, `WithinBounds` coincides with coordinatewise real inequalities
`zL ≤ z ∧ z ≤ zU`. -/
theorem withinBounds_coe_iff {n : ℕ} (zL zU z : Fin n → ℝ) :
    WithinBounds (fun i ↦ (zL i : EReal)) (fun i ↦ (zU i : EReal)) z ↔ zL ≤ z ∧ z ≤ zU := by
  simp [withinBounds_iff, Pi.le_def, forall_and]

/-- Real-valued inequality expression representing an extended-real lower bound `b ≤ val` via
`lowerBoundIneqVal b val ≤ 0`. -/
def lowerBoundIneqVal (b : EReal) (val : ℝ) : ℝ := EReal.rec 0 (fun r ↦ r - val) 1 b

/-- Definitional unfolding of `lowerBoundIneqVal`. -/
theorem lowerBoundIneqVal_def (b : EReal) (val : ℝ) :
    lowerBoundIneqVal b val = EReal.rec 0 (fun r ↦ r - val) 1 b := by rfl

/-- `lowerBoundIneqVal b val ≤ 0` holds if and only if `b ≤ (val : EReal)`. -/
@[simp, grind =]
theorem lowerBoundIneqVal_le_zero_iff (b : EReal) (val : ℝ) :
    lowerBoundIneqVal b val ≤ 0 ↔ b ≤ (val : EReal) := by
  induction b using EReal.rec with
  | bot => simp [lowerBoundIneqVal_def]
  | coe r => simp [lowerBoundIneqVal_def]
  | top =>
    simp only [lowerBoundIneqVal_def, EReal.rec_top, top_le_iff, EReal.coe_ne_top, iff_false]
    norm_num

/-- Real-valued inequality expression representing an extended-real upper bound `val ≤ b` via
`upperBoundIneqVal b val ≤ 0`. -/
def upperBoundIneqVal (b : EReal) (val : ℝ) : ℝ := EReal.rec 1 (fun r ↦ val - r) 0 b

/-- Definitional unfolding of `upperBoundIneqVal`. -/
theorem upperBoundIneqVal_def (b : EReal) (val : ℝ) :
    upperBoundIneqVal b val = EReal.rec 1 (fun r ↦ val - r) 0 b := by rfl

/-- `upperBoundIneqVal b val ≤ 0` holds if and only if `(val : EReal) ≤ b`. -/
@[simp, grind =]
theorem upperBoundIneqVal_le_zero_iff (b : EReal) (val : ℝ) :
    upperBoundIneqVal b val ≤ 0 ↔ (val : EReal) ≤ b := by
  induction b using EReal.rec with
  | bot =>
    simp only [upperBoundIneqVal_def, EReal.rec_bot, le_bot_iff, EReal.coe_ne_bot, iff_false]
    norm_num
  | coe r => simp [upperBoundIneqVal_def]
  | top => simp [upperBoundIneqVal_def]

namespace ConstrainedNLP

variable {n mG mH : ℕ}

/-- A point `z : Fin n → ℝ` is feasible for `P` when `g(z) = 0`, `h(z) ≤ 0`, and
`z^l ≤ z ≤ z^u`. -/
@[expose]
def IsFeasible (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) : Prop :=
  P.eqCon z = 0 ∧ P.ineqCon z ≤ 0 ∧ WithinBounds P.lowerBound P.upperBound z

/-- Definitional unfolding of `ConstrainedNLP.IsFeasible`. -/
theorem isFeasible_def (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsFeasible z =
      (P.eqCon z = 0 ∧ P.ineqCon z ≤ 0 ∧ WithinBounds P.lowerBound P.upperBound z) := rfl

@[simp, grind =] theorem isFeasible_iff (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsFeasible z ↔
      P.eqCon z = 0 ∧ P.ineqCon z ≤ 0 ∧ WithinBounds P.lowerBound P.upperBound z := Iff.rfl

/-- The feasible set `{z | P.IsFeasible z}` of a constrained nonlinear program `P`. -/
@[expose]
def feasibleSet (P : ConstrainedNLP n mG mH) : Set (Fin n → ℝ) := {z | P.IsFeasible z}

/-- Definitional unfolding of `ConstrainedNLP.feasibleSet`. -/
theorem feasibleSet_def (P : ConstrainedNLP n mG mH) : P.feasibleSet = {z | P.IsFeasible z} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    z ∈ P.feasibleSet ↔ P.IsFeasible z := Iff.rfl

/-- Global minimizer of `P`: a feasible point minimizing `P.obj` over `P.feasibleSet`. -/
@[expose]
def IsGlobalMinimizer (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) : Prop :=
  P.IsFeasible z ∧ IsMinOn P.obj P.feasibleSet z

/-- Definitional unfolding of `ConstrainedNLP.IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_def (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsGlobalMinimizer z = (P.IsFeasible z ∧ IsMinOn P.obj P.feasibleSet z) := rfl

@[simp, grind =] theorem isGlobalMinimizer_iff (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsGlobalMinimizer z ↔ P.IsFeasible z ∧ IsMinOn P.obj P.feasibleSet z := Iff.rfl

/-- Local minimizer of `P`: a feasible point achieving a local minimum of `P.obj` relative to
`P.feasibleSet`. -/
@[expose]
def IsLocalMinimizer (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) : Prop :=
  P.IsFeasible z ∧ IsLocalMinOn P.obj P.feasibleSet z

/-- Definitional unfolding of `ConstrainedNLP.IsLocalMinimizer`. -/
theorem isLocalMinimizer_def (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsLocalMinimizer z = (P.IsFeasible z ∧ IsLocalMinOn P.obj P.feasibleSet z) := rfl

@[simp, grind =] theorem isLocalMinimizer_iff (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) :
    P.IsLocalMinimizer z ↔ P.IsFeasible z ∧ IsLocalMinOn P.obj P.feasibleSet z := Iff.rfl

/-- Every global minimizer of a constrained nonlinear program is also a local minimizer. -/
theorem IsGlobalMinimizer.isLocalMinimizer {P : ConstrainedNLP n mG mH} {z : Fin n → ℝ}
    (hz : P.IsGlobalMinimizer z) : P.IsLocalMinimizer z := ⟨hz.1, hz.2.isLocalMinOn⟩

/-- Canonical conversion of `P : ConstrainedNLP n mG mH` into an
`Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin n)`, negating `P.ineqCon` and encoding
extended-real lower and upper box bounds as nonnegative inequality constraints. -/
def toNonlinearProgram (P : ConstrainedNLP n mG mH) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin mG) (Fin mH ⊕ Fin n ⊕ Fin n)
    where
  obj x := P.obj x.ofLp
  eqCon i x := P.eqCon x.ofLp i
  ineqCon := Sum.elim
    (fun j x ↦ -P.ineqCon x.ofLp j)
    (Sum.elim
      (fun i x ↦ -lowerBoundIneqVal (P.lowerBound i) (x.ofLp i))
      (fun i x ↦ -upperBoundIneqVal (P.upperBound i) (x.ofLp i)))

/-- Definitional unfolding of `ConstrainedNLP.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : ConstrainedNLP n mG mH) :
    P.toNonlinearProgram =
      { obj := fun x ↦ P.obj x.ofLp
        eqCon := fun i x ↦ P.eqCon x.ofLp i
        ineqCon := Sum.elim
          (fun j x ↦ -P.ineqCon x.ofLp j)
          (Sum.elim
            (fun i x ↦ -lowerBoundIneqVal (P.lowerBound i) (x.ofLp i))
            (fun i x ↦ -upperBoundIneqVal (P.upperBound i) (x.ofLp i))) } := by rfl

@[simp, grind =]
theorem toNonlinearProgram_obj (P : ConstrainedNLP n mG mH) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.obj x = P.obj x.ofLp := by rfl

@[simp, grind =]
theorem toNonlinearProgram_eqCon (P : ConstrainedNLP n mG mH)
    (i : Fin mG) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.eqCon i x = P.eqCon x.ofLp i := by rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inl (P : ConstrainedNLP n mG mH)
    (j : Fin mH) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon (Sum.inl j) x = -P.ineqCon x.ofLp j := by rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inr_inl (P : ConstrainedNLP n mG mH)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl i)) x =
      -lowerBoundIneqVal (P.lowerBound i) (x.ofLp i) := by rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inr_inr (P : ConstrainedNLP n mG mH)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i)) x =
      -upperBoundIneqVal (P.upperBound i) (x.ofLp i) := by rfl

/-- Feasibility of `x : EuclideanSpace ℝ (Fin n)` in `P.toNonlinearProgram` is equivalent to
feasibility of `x.ofLp` in `P`. -/
theorem toNonlinearProgram_isFeasible_iff (P : ConstrainedNLP n mG mH)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x.ofLp := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, toNonlinearProgram_eqCon, Sum.forall,
    toNonlinearProgram_ineqCon_inl, toNonlinearProgram_ineqCon_inr_inl,
    toNonlinearProgram_ineqCon_inr_inr, Left.nonneg_neg_iff, lowerBoundIneqVal_le_zero_iff,
    upperBoundIneqVal_le_zero_iff, isFeasible_iff, funext_iff, Pi.zero_apply, Pi.le_def,
    withinBounds_iff, forall_and]

/-- Global optimality of `x.ofLp` in `P` is equivalent to feasibility and global optimality of `x`
in `P.toNonlinearProgram`. -/
theorem isGlobalMinimizer_iff_euclidean (P : ConstrainedNLP n mG mH)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsGlobalMinimizer x.ofLp ↔
      P.toNonlinearProgram.IsFeasible x ∧
        IsMinOn P.toNonlinearProgram.obj P.toNonlinearProgram.feasibleSet x := by
  rw [isGlobalMinimizer_iff, ← P.toNonlinearProgram_isFeasible_iff x]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · exact h ((P.toNonlinearProgram_isFeasible_iff y).mp hy)
  · exact h ((P.toNonlinearProgram_isFeasible_iff (WithLp.toLp 2 z)).mpr hz)

/-- Local optimality of `x.ofLp` in `P` is equivalent to feasibility and local optimality of `x` in
`P.toNonlinearProgram`. -/
theorem isLocalMinimizer_iff_euclidean (P : ConstrainedNLP n mG mH)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsLocalMinimizer x.ofLp ↔
      P.toNonlinearProgram.IsFeasible x ∧
        IsLocalMinOn P.toNonlinearProgram.obj P.toNonlinearProgram.feasibleSet x := by
  rw [isLocalMinimizer_iff, ← P.toNonlinearProgram_isFeasible_iff x]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
    have htend : Tendsto (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
        (𝓝[P.toNonlinearProgram.feasibleSet] x) (𝓝[P.feasibleSet] x.ofLp) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun y hy ↦
          (P.toNonlinearProgram_isFeasible_iff y).mp hy⟩
    exact (htend.eventually h).mono fun y hy ↦ hy
  · have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
    have htend : Tendsto (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (𝓝[P.feasibleSet] x.ofLp) (𝓝[P.toNonlinearProgram.feasibleSet] x) := by
      have hx : WithLp.toLp 2 x.ofLp = x := WithLp.toLp_ofLp 2 x
      rw [← hx]
      exact tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun z hz ↦
          (P.toNonlinearProgram_isFeasible_iff (WithLp.toLp 2 z)).mpr hz⟩
    exact (htend.eventually h).mono fun z hz ↦ hz

end ConstrainedNLP
end FullSpaceNLP

/-! ### 2. Variable-by-constraint Jacobians and interior-point primal-dual KKT system -/

section PrimalDualKKT

/-- Variable-by-constraint Jacobian matrix of `g : (Fin n → ℝ) → (Fin m → ℝ)` at `z`, whose rows
are indexed by variables `i : Fin n` and columns by constraints `j : Fin m`, with `(i, j)` entry
`∂g_j/∂z_i(z)`. -/
noncomputable def varConstraintJacobian {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun w ↦ g w j) z (Pi.single i 1)

/-- Definitional unfolding of `varConstraintJacobian`. -/
theorem varConstraintJacobian_def {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) :
    varConstraintJacobian g z =
      Matrix.of fun i j ↦ fderiv ℝ (fun w ↦ g w j) z (Pi.single i 1) := by rfl

@[simp, grind =] theorem varConstraintJacobian_apply {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (i : Fin n) (j : Fin m) :
    varConstraintJacobian g z i j = fderiv ℝ (fun w ↦ g w j) z (Pi.single i 1) := by rfl

/-- Entry `(j, i)` of `(varConstraintJacobian g z)ᵀ` equals `∂g_j/∂z_i(z)`. -/
theorem varConstraintJacobian_transpose_apply {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    (varConstraintJacobian g z)ᵀ j i = fderiv ℝ (fun w ↦ g w j) z (Pi.single i 1) := by rfl

private lemma clm_apply_eq_sum_single {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (dz : Fin n → ℝ) :
    L dz = ∑ i : Fin n, L (Pi.single i 1) * dz i := by
  conv_lhs => rw [show dz = ∑ i : Fin n, dz i • Pi.single i (1 : ℝ) from pi_eq_sum_univ' dz]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

/-- When every coordinate of `g` is differentiable at `z`, the Fréchet derivative of `g` at `z` is
represented by matrix-vector multiplication with `(varConstraintJacobian g z)ᵀ`. -/
theorem hasFDerivAt_varConstraintJacobian {n m : ℕ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {z : Fin n → ℝ} (hg : ∀ j, DifferentiableAt ℝ (fun w ↦ g w j) z) :
    HasFDerivAt g (Matrix.toLin' (varConstraintJacobian g z)ᵀ).toContinuousLinearMap z := by
  have hpi : HasFDerivAt g (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun w ↦ g w j) z) z :=
    hasFDerivAt_pi.mpr fun j ↦ (hg j).hasFDerivAt
  convert hpi using 1
  ext dz j
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    varConstraintJacobian_transpose_apply, ContinuousLinearMap.pi_apply]
  exact (clm_apply_eq_sum_single (fderiv ℝ (fun w ↦ g w j) z) dz).symm

/-- When every coordinate of `g` is differentiable at `z`, multiplying
`(varConstraintJacobian g z)ᵀ` by `dz` equals `fderiv ℝ g z dz`. -/
theorem varConstraintJacobian_transpose_mulVec_eq_fderiv {n m : ℕ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {z : Fin n → ℝ}
    (hg : ∀ j, DifferentiableAt ℝ (fun w ↦ g w j) z) (dz : Fin n → ℝ) :
    (varConstraintJacobian g z)ᵀ *ᵥ dz = fderiv ℝ g z dz := by
  rw [(hasFDerivAt_varConstraintJacobian hg).fderiv]; rfl

/-- When every coordinate of `g` is differentiable at `z`, the `j`-th component of
`(varConstraintJacobian g z)ᵀ *ᵥ dz` equals `fderiv ℝ (fun w ↦ g w j) z dz`. -/
theorem varConstraintJacobian_transpose_mulVec_apply {n m : ℕ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {z : Fin n → ℝ} (hg : ∀ j, DifferentiableAt ℝ (fun w ↦ g w j) z) (dz : Fin n → ℝ) (j : Fin m) :
    ((varConstraintJacobian g z)ᵀ *ᵥ dz) j = fderiv ℝ (fun w ↦ g w j) z dz := by
  rw [varConstraintJacobian_transpose_mulVec_eq_fderiv hg,
    (hasFDerivAt_pi.mpr fun k ↦ (hg k).hasFDerivAt).fderiv, ContinuousLinearMap.pi_apply]

/-- Coordinate gradient vector of a scalar function `φ : (Fin n → ℝ) → ℝ` at `z`. -/
noncomputable def gradVec {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ φ z (Pi.single i 1)

/-- Definitional unfolding of `gradVec`. -/
theorem gradVec_def {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    gradVec φ z = fun i ↦ fderiv ℝ φ z (Pi.single i 1) := by rfl

@[simp, grind =] theorem gradVec_apply {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (i : Fin n) :
    gradVec φ z i = fderiv ℝ φ z (Pi.single i 1) := by rfl

/-- When `φ` is differentiable at `z`, `gradVec φ z ⬝ᵥ dz = fderiv ℝ φ z dz`. -/
theorem dotProduct_gradVec_eq_fderiv {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ z) (dz : Fin n → ℝ) :
    gradVec φ z ⬝ᵥ dz = fderiv ℝ φ z dz := by
  rw [hφ.hasFDerivAt.fderiv]; exact (clm_apply_eq_sum_single (fderiv ℝ φ z) dz).symm

section NLPSystem
variable {n mG mH : ℕ}

/-- Lagrangian `L(z, λ, ν) = f(z) + λᵀ g(z) + νᵀ h(z)` of `P`. -/
def nlpLagrangian (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) : ℝ :=
  P.obj z + dotProduct lam (P.eqCon z) + dotProduct nu (P.ineqCon z)

/-- Unapplied definitional unfolding of `nlpLagrangian`. -/
theorem nlpLagrangian_def (P : ConstrainedNLP n mG mH) :
    nlpLagrangian P =
      fun z lam nu ↦ P.obj z + dotProduct lam (P.eqCon z) + dotProduct nu (P.ineqCon z) := by
  rfl

@[simp, grind =] theorem nlpLagrangian_apply (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) :
    nlpLagrangian P z lam nu =
      P.obj z + dotProduct lam (P.eqCon z) + dotProduct nu (P.ineqCon z) := by
  rfl

/-- Under coordinatewise differentiability at `z`, the primal gradient of `nlpLagrangian` equals
`∇f(z) + ∇g(z) λ + ∇h(z) ν` using `varConstraintJacobian`. -/
theorem gradVec_nlpLagrangian {P : ConstrainedNLP n mG mH} {z : Fin n → ℝ}
    (lam : Fin mG → ℝ) (nu : Fin mH → ℝ)
    (hf : DifferentiableAt ℝ P.obj z)
    (hg : ∀ j, DifferentiableAt ℝ (fun w ↦ P.eqCon w j) z)
    (hh : ∀ j, DifferentiableAt ℝ (fun w ↦ P.ineqCon w j) z) :
    gradVec (fun w ↦ nlpLagrangian P w lam nu) z =
      gradVec P.obj z + (varConstraintJacobian P.eqCon z) *ᵥ lam +
        (varConstraintJacobian P.ineqCon z) *ᵥ nu := by
  have hgSum : HasFDerivAt (fun w ↦ dotProduct lam (P.eqCon w))
      (∑ j : Fin mG, lam j • fderiv ℝ (fun w ↦ P.eqCon w j) z) z := by
    convert HasFDerivAt.sum fun j _ ↦ (hg j).hasFDerivAt.const_mul (lam j) using 1
    ext w; simp [dotProduct]
  have hhSum : HasFDerivAt (fun w ↦ dotProduct nu (P.ineqCon w))
      (∑ j : Fin mH, nu j • fderiv ℝ (fun w ↦ P.ineqCon w j) z) z := by
    convert HasFDerivAt.sum fun j _ ↦ (hh j).hasFDerivAt.const_mul (nu j) using 1
    ext w; simp [dotProduct]
  have hLag : HasFDerivAt (fun w ↦ nlpLagrangian P w lam nu)
      (fderiv ℝ P.obj z + (∑ j : Fin mG, lam j • fderiv ℝ (fun w ↦ P.eqCon w j) z) +
        ∑ j : Fin mH, nu j • fderiv ℝ (fun w ↦ P.ineqCon w j) z) z :=
    (hf.hasFDerivAt.add hgSum).add hhSum
  ext i
  simp only [gradVec_apply, hLag.fderiv, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    varConstraintJacobian_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Primal Hessian matrix `W = ∇²_{zz} L(z, λ, ν)` of the Lagrangian with respect to `z`. -/
noncomputable def lagrangianHessian (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ nlpLagrangian P y lam nu) w (Pi.single i 1))
      z (Pi.single j 1)

/-- Definitional unfolding of `lagrangianHessian`. -/
theorem lagrangianHessian_def (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) :
    lagrangianHessian P z lam nu =
      Matrix.of fun i j ↦
        fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ nlpLagrangian P y lam nu) w (Pi.single i 1))
          z (Pi.single j 1) := by rfl

@[simp, grind =]
theorem lagrangianHessian_apply (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) (i j : Fin n) :
    lagrangianHessian P z lam nu i j =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ nlpLagrangian P y lam nu) w (Pi.single i 1))
        z (Pi.single j 1) := by rfl

/-- Diagonal barrier Hessian matrix `Σ = Z_u⁻¹ Γ^u + Z_l⁻¹ Γ^l` for finite variable bounds
`zL, zU : Fin n → ℝ` and bound multipliers `gammaL, gammaU : Fin n → ℝ`. -/
noncomputable def barrierSigma (z zL zU gammaL gammaU : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (zU i - z i)⁻¹ * gammaU i + (z i - zL i)⁻¹ * gammaL i

/-- Definitional unfolding of `barrierSigma`. -/
theorem barrierSigma_def (z zL zU gammaL gammaU : Fin n → ℝ) :
    barrierSigma z zL zU gammaL gammaU =
      Matrix.diagonal fun i ↦ (zU i - z i)⁻¹ * gammaU i + (z i - zL i)⁻¹ * gammaL i := by rfl

@[simp]
theorem barrierSigma_apply_self (z zL zU gammaL gammaU : Fin n → ℝ) (i : Fin n) :
    barrierSigma z zL zU gammaL gammaU i i =
      (zU i - z i)⁻¹ * gammaU i + (z i - zL i)⁻¹ * gammaL i := by
  simp [barrierSigma_def]

/-- At any strictly interior point `zL i < z i < zU i` with positive bound multipliers, every
diagonal entry of `barrierSigma` is strictly positive. -/
theorem barrierSigma_diag_pos {z zL zU gammaL gammaU : Fin n → ℝ}
    (hzL : ∀ i, zL i < z i) (hzU : ∀ i, z i < zU i)
    (hgammaL : ∀ i, 0 < gammaL i) (hgammaU : ∀ i, 0 < gammaU i) (i : Fin n) :
    0 < barrierSigma z zL zU gammaL gammaU i i := by
  rw [barrierSigma_apply_self]
  exact add_pos (mul_pos (inv_pos.mpr (sub_pos.mpr (hzU i))) (hgammaU i))
    (mul_pos (inv_pos.mpr (sub_pos.mpr (hzL i))) (hgammaL i))

/-- At any strictly interior point `zL < z < zU` with positive bound multipliers, `barrierSigma` is
positive definite. -/
theorem posDef_barrierSigma {z zL zU gammaL gammaU : Fin n → ℝ}
    (hzL : ∀ i, zL i < z i) (hzU : ∀ i, z i < zU i)
    (hgammaL : ∀ i, 0 < gammaL i) (hgammaU : ∀ i, 0 < gammaU i) :
    (barrierSigma z zL zU gammaL gammaU).PosDef := by
  rw [barrierSigma_def, Matrix.posDef_diagonal_iff]
  exact fun i ↦ add_pos (mul_pos (inv_pos.mpr (sub_pos.mpr (hzU i))) (hgammaU i))
    (mul_pos (inv_pos.mpr (sub_pos.mpr (hzL i))) (hgammaL i))

/-- At any strictly interior point `zL < z < zU`, the diagonal slack matrices `Z_u = diag(z^u - z)`
and `Z_l = diag(z - z^l)` are nonsingular (`IsUnit`) and satisfy
`Z_u⁻¹ Γ^u + Z_l⁻¹ Γ^l = barrierSigma`. -/
theorem barrierSigma_eq_inv_diagonal {z zL zU : Fin n → ℝ}
    (hzL : ∀ i, zL i < z i) (hzU : ∀ i, z i < zU i) (gammaL gammaU : Fin n → ℝ) :
    IsUnit (Matrix.diagonal (zU - z)) ∧ IsUnit (Matrix.diagonal (z - zL)) ∧
      (Matrix.diagonal (zU - z))⁻¹ * Matrix.diagonal gammaU +
        (Matrix.diagonal (z - zL))⁻¹ * Matrix.diagonal gammaL =
        barrierSigma z zL zU gammaL gammaU := by
  have hU : IsUnit (zU - z) := Pi.isUnit_iff.mpr fun i ↦
    isUnit_iff_ne_zero.mpr (ne_of_gt (sub_pos.mpr (hzU i)))
  have hL : IsUnit (z - zL) := Pi.isUnit_iff.mpr fun i ↦
    isUnit_iff_ne_zero.mpr (ne_of_gt (sub_pos.mpr (hzL i)))
  refine ⟨Matrix.isUnit_diagonal.mpr hU, Matrix.isUnit_diagonal.mpr hL, ?_⟩
  rw [Matrix.inv_diagonal, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Ring.inverse_of_isUnit hU, Ring.inverse_of_isUnit hL]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [barrierSigma_def, hij]

/-- Four-by-four block primal-dual interior-point KKT matrix on
`(Fin n ⊕ Fin mH) ⊕ (Fin mG ⊕ Fin mH)` for search directions `(dz, ds, dλ, dν)`. -/
noncomputable def ipmKKTMatrix (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (s : Fin mH → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ)
    (zL zU gammaL gammaU : Fin n → ℝ) (gammaS : Fin mH → ℝ) :
    Matrix ((Fin n ⊕ Fin mH) ⊕ (Fin mG ⊕ Fin mH)) ((Fin n ⊕ Fin mH) ⊕ (Fin mG ⊕ Fin mH)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (lagrangianHessian P z lam nu + barrierSigma z zL zU gammaL gammaU) 0
      0 (Matrix.diagonal fun j ↦ (s j)⁻¹ * gammaS j))
    (Matrix.fromBlocks (varConstraintJacobian P.eqCon z) (varConstraintJacobian P.ineqCon z) 0 1)
    (Matrix.fromBlocks (varConstraintJacobian P.eqCon z)ᵀ 0 (varConstraintJacobian P.ineqCon z)ᵀ 1)
    0

/-- Definitional unfolding of `ipmKKTMatrix`. -/
theorem ipmKKTMatrix_def (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (s : Fin mH → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ)
    (zL zU gammaL gammaU : Fin n → ℝ) (gammaS : Fin mH → ℝ) :
    ipmKKTMatrix P z s lam nu zL zU gammaL gammaU gammaS =
      Matrix.fromBlocks
        (Matrix.fromBlocks (lagrangianHessian P z lam nu + barrierSigma z zL zU gammaL gammaU) 0
          0 (Matrix.diagonal fun j ↦ (s j)⁻¹ * gammaS j))
        (Matrix.fromBlocks
          (varConstraintJacobian P.eqCon z) (varConstraintJacobian P.ineqCon z) 0 1)
        (Matrix.fromBlocks
          (varConstraintJacobian P.eqCon z)ᵀ 0 (varConstraintJacobian P.ineqCon z)ᵀ 1) 0 := by
  rfl

/-- When the Lagrangian Hessian is symmetric, the full interior-point KKT matrix is symmetric. -/
theorem isSymm_ipmKKTMatrix {P : ConstrainedNLP n mG mH} {z : Fin n → ℝ} {s : Fin mH → ℝ}
    {lam : Fin mG → ℝ} {nu : Fin mH → ℝ} {zL zU gammaL gammaU : Fin n → ℝ} {gammaS : Fin mH → ℝ}
    (hW : (lagrangianHessian P z lam nu).IsSymm) :
    (ipmKKTMatrix P z s lam nu zL zU gammaL gammaU gammaS).IsSymm := by
  rw [Matrix.IsSymm, ipmKKTMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose]
  simp [barrierSigma_def, Matrix.diagonal_transpose, hW.eq]

/-- Four-block right-hand-side residual vector on `(Fin n ⊕ Fin mH) ⊕ (Fin mG ⊕ Fin mH)` for the
interior-point primal-dual KKT linear system with barrier parameter `mu`. -/
noncomputable def ipmKKTRhs (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) (s : Fin mH → ℝ)
    (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) (zL zU : Fin n → ℝ) (mu : ℝ) :
    (Fin n ⊕ Fin mH) ⊕ (Fin mG ⊕ Fin mH) → ℝ :=
  Sum.elim
    (Sum.elim
      (-(gradVec P.obj z + (varConstraintJacobian P.eqCon z) *ᵥ lam +
          (varConstraintJacobian P.ineqCon z) *ᵥ nu +
          fun i ↦ ((zU i - z i)⁻¹ - (z i - zL i)⁻¹) * mu))
      (-(nu - fun j ↦ (s j)⁻¹ * mu)))
    (Sum.elim (-P.eqCon z) (-(P.ineqCon z + s)))

/-- Definitional unfolding of `ipmKKTRhs`. -/
theorem ipmKKTRhs_def (P : ConstrainedNLP n mG mH) (z : Fin n → ℝ) (s : Fin mH → ℝ)
    (lam : Fin mG → ℝ) (nu : Fin mH → ℝ) (zL zU : Fin n → ℝ) (mu : ℝ) :
    ipmKKTRhs P z s lam nu zL zU mu =
      Sum.elim
        (Sum.elim
          (-(gradVec P.obj z + (varConstraintJacobian P.eqCon z) *ᵥ lam +
              (varConstraintJacobian P.ineqCon z) *ᵥ nu +
              fun i ↦ ((zU i - z i)⁻¹ - (z i - zL i)⁻¹) * mu))
          (-(nu - fun j ↦ (s j)⁻¹ * mu)))
        (Sum.elim (-P.eqCon z) (-(P.ineqCon z + s))) := by rfl

private lemma sum_elim_add {α β γ : Type*} [Add γ] (f₁ g₁ : α → γ) (f₂ g₂ : β → γ) :
    Sum.elim f₁ f₂ + Sum.elim g₁ g₂ = Sum.elim (f₁ + g₁) (f₂ + g₂) := by ext (a | b) <;> rfl

private lemma sum_elim_eq_iff {α β γ : Type*} {f₁ g₁ : α → γ} {f₂ g₂ : β → γ} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun a ↦ congrFun h (.inl a), funext fun b ↦ congrFun h (.inr b)⟩,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- Solving `ipmKKTMatrix *ᵥ step = ipmKKTRhs` for `step = (dz, ds, dλ, dν)` is equivalent to the
four coupled interior-point search-direction equations. -/
theorem ipmKKTMatrix_mulVec_eq_ipmKKTRhs_iff (P : ConstrainedNLP n mG mH)
    (z : Fin n → ℝ) (s : Fin mH → ℝ) (lam : Fin mG → ℝ) (nu : Fin mH → ℝ)
    (zL zU gammaL gammaU : Fin n → ℝ) (gammaS : Fin mH → ℝ) (mu : ℝ)
    (dz : Fin n → ℝ) (ds : Fin mH → ℝ) (dlam : Fin mG → ℝ) (dnu : Fin mH → ℝ) :
    ipmKKTMatrix P z s lam nu zL zU gammaL gammaU gammaS *ᵥ
        Sum.elim (Sum.elim dz ds) (Sum.elim dlam dnu) = ipmKKTRhs P z s lam nu zL zU mu ↔
      ((lagrangianHessian P z lam nu + barrierSigma z zL zU gammaL gammaU) *ᵥ dz +
          (varConstraintJacobian P.eqCon z) *ᵥ dlam + (varConstraintJacobian P.ineqCon z) *ᵥ dnu =
        -(gradVec P.obj z + (varConstraintJacobian P.eqCon z) *ᵥ lam +
            (varConstraintJacobian P.ineqCon z) *ᵥ nu +
            fun i ↦ ((zU i - z i)⁻¹ - (z i - zL i)⁻¹) * mu)) ∧
      ((fun j ↦ (s j)⁻¹ * gammaS j * ds j) + dnu = -(nu - fun j ↦ (s j)⁻¹ * mu)) ∧
      ((varConstraintJacobian P.eqCon z)ᵀ *ᵥ dz = -P.eqCon z) ∧
      ((varConstraintJacobian P.ineqCon z)ᵀ *ᵥ dz + ds = -(P.ineqCon z + s)) := by
  simp only [ipmKKTMatrix_def, ipmKKTRhs_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sum_elim_add, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add,
    sum_elim_eq_iff]
  have hdiag : (Matrix.diagonal fun j ↦ (s j)⁻¹ * gammaS j) *ᵥ ds =
      fun j ↦ (s j)⁻¹ * gammaS j * ds j := by
    ext j; simp [Matrix.mulVec_diagonal]
  rw [hdiag]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨?_, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨?_, h2⟩, h3, h4⟩⟩
  · rw [← h1, add_assoc]
  · rw [← add_assoc, h1]

/-- For strictly positive slack variables `0 < s j`, the slack row of the interior-point KKT system
is equivalent to `Γ^s ds + S dν = -(S ν - μ 1)`. -/
theorem ipmKKT_slack_row_iff_complementarity {s nu gammaS ds dnu : Fin mH → ℝ}
    (hs : ∀ j, 0 < s j) (mu : ℝ) :
    (fun j ↦ (s j)⁻¹ * gammaS j * ds j) + dnu = -(nu - fun j ↦ (s j)⁻¹ * mu) ↔
      ∀ j, gammaS j * ds j + s j * dnu j = -(s j * nu j - mu) := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hsj : s j ≠ 0 := ne_of_gt (hs j)
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination (norm := ring) congrArg (s j * ·) h -
      (mul_inv_cancel₀ hsj) * (gammaS j * ds j - mu)
  · linear_combination (norm := ring) congrArg ((s j)⁻¹ * ·) h -
      (inv_mul_cancel₀ hsj) * (dnu j + nu j)

/-- Counterexample on a smooth `ConstrainedNLP 2 2 2` at a strictly interior point (`zL < z < zU`,
`0 < s`) showing that under the variable-by-constraint Jacobian convention `varConstraintJacobian`,
the transposed product `(varConstraintJacobian P.eqCon z)ᵀ *ᵥ lam +
(varConstraintJacobian P.ineqCon z)ᵀ *ᵥ nu` differs from the primal Lagrangian gradient
`gradVec (fun w ↦ nlpLagrangian P w lam nu) z`. -/
theorem gradVec_nlpLagrangian_ne_transpose_counterexample :
    ∃ (P : ConstrainedNLP 2 2 2) (z s lam nu zL zU : Fin 2 → ℝ),
      (∀ i, zL i < z i ∧ z i < zU i) ∧ (∀ j, 0 < s j) ∧
      DifferentiableAt ℝ P.obj z ∧
      (∀ j, DifferentiableAt ℝ (fun w ↦ P.eqCon w j) z) ∧
      (∀ j, DifferentiableAt ℝ (fun w ↦ P.ineqCon w j) z) ∧
      gradVec (fun w ↦ nlpLagrangian P w lam nu) z ≠
        gradVec P.obj z + (varConstraintJacobian P.eqCon z)ᵀ *ᵥ lam +
          (varConstraintJacobian P.ineqCon z)ᵀ *ᵥ nu := by
  let P : ConstrainedNLP 2 2 2 :=
    { obj := fun _ ↦ 0
      eqCon := fun w j ↦ if j = 0 then w 1 else 0
      ineqCon := fun _ _ ↦ -1
      lowerBound := fun _ ↦ (-1 : ℝ)
      upperBound := fun _ ↦ (1 : ℝ) }
  have hgDiff : ∀ j : Fin 2, DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ P.eqCon w j) 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simpa [P] using differentiableAt_pi.mp differentiableAt_id 1
    · simp [P, hj]
  refine ⟨P, 0, fun _ ↦ 1, ![1, 0], 0, fun _ ↦ -1, fun _ ↦ 1,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, differentiableAt_const 0,
    hgDiff, fun _ ↦ differentiableAt_const (-1), ?_⟩
  intro hEq
  have hLag := gradVec_nlpLagrangian (P := P) (z := 0) ![1, 0] 0 (differentiableAt_const 0)
    hgDiff (fun _ ↦ differentiableAt_const (-1))
  have h1 := congrFun (hLag.symm.trans hEq) 1
  have hfderiv : fderiv ℝ (fun w : Fin 2 → ℝ ↦ w 1) 0 =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv
  simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, varConstraintJacobian_apply, hfderiv] at h1

end NLPSystem
end PrimalDualKKT

end Papers.arxiv_2502_13869
