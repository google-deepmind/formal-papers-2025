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
public import Papers.arxiv_2502_13869.NonlinearProgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Reduced-Space Variable Aggregation and Semilinear Forward Substitution

Partitioned nonlinear optimization problems, reduced-space variable elimination reformulations,
feasibility and global/local optimality equivalences, constraint-count bounds, local
implicit-function-theorem elimination, and global explicit forward substitution for semilinear
strictly lower-triangular constraint systems, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.13869».PartitionedNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.toConstrainedNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isFeasible_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.feasibleSetEquiv`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isGlobalMinimizer_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.feasibleObjImage_eq_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isLocalMinimizer_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.reducedNonBoundConstraints_le`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.reducedNonBoundConstraints_eq_sub_of_unbounded`,
  `Papers.«arxiv-2502.13869».exists_local_implicit_elimMap`:
  partitioned problems, reduced-space reformulation, global/local optimality equivalences,
  constraint-count bounds, and the local implicit-function-theorem elimination bridge.
* `Papers.«arxiv-2502.13869».semilinearConstraint`,
  `Papers.«arxiv-2502.13869».varConstraintJacobian_semilinearConstraint_transpose`,
`Papers.«arxiv-2502.13869».isLowerTriangular_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».det_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».isUnit_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».isUnit_varConstraintJacobian_semilinearConstraint`,
  `Papers.«arxiv-2502.13869».gDef_eq_of_lt_eq`, `Papers.«arxiv-2502.13869».semilinearElimMap`,
  `Papers.«arxiv-2502.13869».semilinearElimMap_eq_gDef`,
  `Papers.«arxiv-2502.13869».semilinearConstraint_eq_zero_iff`,
  `Papers.«arxiv-2502.13869».existsUnique_semilinearConstraint_eq_zero`,
  `Papers.«arxiv-2502.13869».contDiff_semilinearElimMap`,
  `Papers.«arxiv-2502.13869».continuous_semilinearElimMap`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isFeasible_iff`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isGlobalMinimizer_iff`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isLocalMinimizer_iff`:
  everywhere unit lower-triangular nonsingularity, coordinate independence, explicit forward
  substitution via `Fin.foldl`, global unique solvability, and $C^r$ smoothness preservation.
* `Papers.«arxiv-2502.13869».introCircleNLP`,
  `Papers.«arxiv-2502.13869».introCircleNLP_global_local_witness`,
  `Papers.«arxiv-2502.13869».cascadedGDef`, `Papers.«arxiv-2502.13869».cascadedNLP`,
  `Papers.«arxiv-2502.13869».cascadedNLP_semilinear_witness`:
  concrete nonlinear intended-domain witnesses.

## Source correspondence

Anchored to `var-elim.tex` (`arXiv:2502.13869v3`):
* `\label{sec:aggregation}`, `\label{eqn:reduced-nlopt}`:
  `Papers.«arxiv-2502.13869».PartitionedNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.toConstrainedNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isFeasible_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.feasibleSetEquiv`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isGlobalMinimizer_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.feasibleObjImage_eq_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.isLocalMinimizer_iff_toReducedSpaceNLP`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.reducedNonBoundConstraints_le`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.reducedNonBoundConstraints_eq_sub_of_unbounded`,
  `Papers.«arxiv-2502.13869».exists_local_implicit_elimMap`.
* `\label{sec:aggregation}`, `\label{lma:semilinear}`:
  `Papers.«arxiv-2502.13869».semilinearConstraint`,
  `Papers.«arxiv-2502.13869».varConstraintJacobian_semilinearConstraint_transpose`,
`Papers.«arxiv-2502.13869».isLowerTriangular_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».det_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».isUnit_varConstraintJacobian_semilinearConstraint_transpose`,
  `Papers.«arxiv-2502.13869».isUnit_varConstraintJacobian_semilinearConstraint`,
  `Papers.«arxiv-2502.13869».gDef_eq_of_lt_eq`, `Papers.«arxiv-2502.13869».semilinearElimMap`,
  `Papers.«arxiv-2502.13869».semilinearElimMap_eq_gDef`,
  `Papers.«arxiv-2502.13869».semilinearConstraint_eq_zero_iff`,
  `Papers.«arxiv-2502.13869».existsUnique_semilinearConstraint_eq_zero`,
  `Papers.«arxiv-2502.13869».contDiff_semilinearElimMap`,
  `Papers.«arxiv-2502.13869».continuous_semilinearElimMap`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isFeasible_iff`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isGlobalMinimizer_iff`,
  `Papers.«arxiv-2502.13869».PartitionedNLP.semilinear_isLocalMinimizer_iff`.

-/

public section

namespace Papers.arxiv_2502_13869

open Filter Set
open scoped Matrix Topology

/-! ### 1. Partitioned problems, reduced-space reformulation, and local IFT bridge -/

section ReducedSpaceNLP

/-- A full-space nonlinear program partitioned into independent variables `u : Fin nU → ℝ` and
eliminated variables `v : Fin nV → ℝ`, with retained equality constraints `eqConBar`, eliminated
equality constraints `eqConElim`, inequality constraints `ineqCon`, and extended-real bounds on
`u` and `v`. -/
@[ext]
structure PartitionedNLP (nU nV mGBar mH : ℕ) where
  /-- Objective function `f(u, v)`. -/
  obj : (Fin nU → ℝ) → (Fin nV → ℝ) → ℝ
  /-- Retained equality constraints `ḡ(u, v) = 0`. -/
  eqConBar : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin mGBar → ℝ)
  /-- Equality constraints `g̃(u, v) = 0` used to eliminate `v`. -/
  eqConElim : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)
  /-- Inequality constraints `h(u, v) ≤ 0`. -/
  ineqCon : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin mH → ℝ)
  /-- Lower bounds `u^l` on `u`. -/
  uLower : Fin nU → EReal
  /-- Upper bounds `u^u` on `u`. -/
  uUpper : Fin nU → EReal
  /-- Lower bounds `v^l` on `v`. -/
  vLower : Fin nV → EReal
  /-- Upper bounds `v^u` on `v`. -/
  vUpper : Fin nV → EReal

/-- Boolean test identifying whether an extended-real lower bound `b` is active (`b ≠ ⊥`). -/
def hasLowerBound (b : EReal) : Bool := EReal.rec false (fun _ ↦ true) true b

/-- Definitional unfolding of `hasLowerBound`. -/
theorem hasLowerBound_def (b : EReal) :
    hasLowerBound b = EReal.rec false (fun _ ↦ true) true b := by rfl

@[simp] theorem hasLowerBound_bot : hasLowerBound ⊥ = false := by rfl

@[simp] theorem hasLowerBound_coe (r : ℝ) : hasLowerBound (r : EReal) = true := by rfl

@[simp] theorem hasLowerBound_top : hasLowerBound ⊤ = true := by rfl

private lemma hasLowerBound_eq_true_iff {b : EReal} : hasLowerBound b = true ↔ b ≠ ⊥ := by
  induction b using EReal.rec <;> simp

/-- Boolean test identifying whether an extended-real upper bound `b` is active (`b ≠ ⊤`). -/
def hasUpperBound (b : EReal) : Bool := EReal.rec true (fun _ ↦ true) false b

/-- Definitional unfolding of `hasUpperBound`. -/
theorem hasUpperBound_def (b : EReal) :
    hasUpperBound b = EReal.rec true (fun _ ↦ true) false b := by rfl

@[simp] theorem hasUpperBound_bot : hasUpperBound ⊥ = true := by rfl

@[simp] theorem hasUpperBound_coe (r : ℝ) : hasUpperBound (r : EReal) = true := by rfl

@[simp] theorem hasUpperBound_top : hasUpperBound ⊤ = false := by rfl

private lemma hasUpperBound_eq_true_iff {b : EReal} : hasUpperBound b = true ↔ b ≠ ⊤ := by
  induction b using EReal.rec <;> simp

/-- Total number of non-bound constraints `(mGBar + nV) + mH` of a partitioned full-space NLP. -/
def fullNonBoundConstraints (mGBar nV mH : ℕ) : ℕ := (mGBar + nV) + mH

/-- Definitional unfolding of `fullNonBoundConstraints`. -/
theorem fullNonBoundConstraints_def (mGBar nV mH : ℕ) :
    fullNonBoundConstraints mGBar nV mH = (mGBar + nV) + mH := by rfl

namespace PartitionedNLP

variable {nU nV mGBar mH : ℕ}

/-- Feasibility of a pair `(u, v)` for a partitioned nonlinear program `P`. -/
@[expose]
def IsFeasible (P : PartitionedNLP nU nV mGBar mH) (p : (Fin nU → ℝ) × (Fin nV → ℝ)) : Prop :=
  P.eqConBar p.1 p.2 = 0 ∧ P.eqConElim p.1 p.2 = 0 ∧ P.ineqCon p.1 p.2 ≤ 0 ∧
    WithinBounds P.uLower P.uUpper p.1 ∧ WithinBounds P.vLower P.vUpper p.2

/-- Definitional unfolding of `PartitionedNLP.IsFeasible`. -/
theorem isFeasible_def (P : PartitionedNLP nU nV mGBar mH) (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsFeasible p =
      (P.eqConBar p.1 p.2 = 0 ∧ P.eqConElim p.1 p.2 = 0 ∧ P.ineqCon p.1 p.2 ≤ 0 ∧
        WithinBounds P.uLower P.uUpper p.1 ∧ WithinBounds P.vLower P.vUpper p.2) := rfl

@[simp, grind =] theorem isFeasible_iff (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsFeasible p ↔
      P.eqConBar p.1 p.2 = 0 ∧ P.eqConElim p.1 p.2 = 0 ∧ P.ineqCon p.1 p.2 ≤ 0 ∧
        WithinBounds P.uLower P.uUpper p.1 ∧ WithinBounds P.vLower P.vUpper p.2 := Iff.rfl

/-- Feasible set `{p | P.IsFeasible p}` of a partitioned nonlinear program `P`. -/
@[expose]
def feasibleSet (P : PartitionedNLP nU nV mGBar mH) : Set ((Fin nU → ℝ) × (Fin nV → ℝ)) :=
  {p | P.IsFeasible p}

/-- Definitional unfolding of `PartitionedNLP.feasibleSet`. -/
theorem feasibleSet_def (P : PartitionedNLP nU nV mGBar mH) :
    P.feasibleSet = {p | P.IsFeasible p} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) : p ∈ P.feasibleSet ↔ P.IsFeasible p := Iff.rfl

/-- Global minimizer of a partitioned nonlinear program `P`. -/
@[expose]
def IsGlobalMinimizer (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) : Prop :=
  P.IsFeasible p ∧ IsMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p

/-- Definitional unfolding of `PartitionedNLP.IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_def (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsGlobalMinimizer p =
      (P.IsFeasible p ∧ IsMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p) := rfl

@[simp, grind =] theorem isGlobalMinimizer_iff (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsGlobalMinimizer p ↔
      P.IsFeasible p ∧ IsMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p := Iff.rfl

/-- Local minimizer of a partitioned nonlinear program `P`. -/
@[expose]
def IsLocalMinimizer (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) : Prop :=
  P.IsFeasible p ∧ IsLocalMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p

/-- Definitional unfolding of `PartitionedNLP.IsLocalMinimizer`. -/
theorem isLocalMinimizer_def (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsLocalMinimizer p =
      (P.IsFeasible p ∧ IsLocalMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p) := rfl

@[simp, grind =] theorem isLocalMinimizer_iff (P : PartitionedNLP nU nV mGBar mH)
    (p : (Fin nU → ℝ) × (Fin nV → ℝ)) :
    P.IsLocalMinimizer p ↔
      P.IsFeasible p ∧ IsLocalMinOn (fun q ↦ P.obj q.1 q.2) P.feasibleSet p := Iff.rfl

/-- Every global minimizer of a partitioned nonlinear program is also a local minimizer. -/
theorem IsGlobalMinimizer.isLocalMinimizer {P : PartitionedNLP nU nV mGBar mH}
    {p : (Fin nU → ℝ) × (Fin nV → ℝ)} (hp : P.IsGlobalMinimizer p) :
    P.IsLocalMinimizer p := ⟨hp.1, hp.2.isLocalMinOn⟩

/-- Canonical unpartitioned `ConstrainedNLP (nU + nV) (mGBar + nV) mH` associated to `P` via
`Fin.append` / `Fin.castAdd` / `Fin.natAdd`. -/
def toConstrainedNLP (P : PartitionedNLP nU nV mGBar mH) :
    ConstrainedNLP (nU + nV) (mGBar + nV) mH where
  obj z := P.obj (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j))
  eqCon z := Fin.append
    (P.eqConBar (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j)))
    (P.eqConElim (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j)))
  ineqCon z := P.ineqCon (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j))
  lowerBound := Fin.append P.uLower P.vLower
  upperBound := Fin.append P.uUpper P.vUpper

@[simp, grind =] theorem toConstrainedNLP_obj (P : PartitionedNLP nU nV mGBar mH)
    (z : Fin (nU + nV) → ℝ) :
    P.toConstrainedNLP.obj z =
      P.obj (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j)) := by rfl

@[simp, grind =] theorem toConstrainedNLP_eqCon (P : PartitionedNLP nU nV mGBar mH)
    (z : Fin (nU + nV) → ℝ) :
    P.toConstrainedNLP.eqCon z =
      Fin.append
        (P.eqConBar (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j)))
        (P.eqConElim (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j))) := by rfl

@[simp, grind =] theorem toConstrainedNLP_ineqCon (P : PartitionedNLP nU nV mGBar mH)
    (z : Fin (nU + nV) → ℝ) :
    P.toConstrainedNLP.ineqCon z =
      P.ineqCon (fun i ↦ z (Fin.castAdd nV i)) (fun j ↦ z (Fin.natAdd nU j)) := by rfl

@[simp] theorem toConstrainedNLP_lowerBound (P : PartitionedNLP nU nV mGBar mH) :
    P.toConstrainedNLP.lowerBound = Fin.append P.uLower P.vLower := by rfl

@[simp] theorem toConstrainedNLP_upperBound (P : PartitionedNLP nU nV mGBar mH) :
    P.toConstrainedNLP.upperBound = Fin.append P.uUpper P.vUpper := by rfl

private lemma append_eq_zero_iff {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ} :
    Fin.append x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [Fin.append_left] using congrFun h (Fin.castAdd b i)
    · simpa [Fin.append_right] using congrFun h (Fin.natAdd a j)
  · rintro ⟨hx, hy⟩
    subst hx hy
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma append_le_zero_iff {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ} :
    Fin.append x y ≤ 0 ↔ x ≤ 0 ∧ y ≤ 0 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hx, hy⟩ k ↦ ?_⟩
  · simpa [Fin.append_left] using h (Fin.castAdd b i)
  · simpa [Fin.append_right] using h (Fin.natAdd a j)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hx i
    · simpa [Fin.append_right] using hy j

private lemma fin_append_split {a b : ℕ} (z : Fin (a + b) → ℝ) :
    Fin.append (fun i ↦ z (Fin.castAdd b i)) (fun j ↦ z (Fin.natAdd a j)) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Feasibility of `Fin.append u v` in `P.toConstrainedNLP` is equivalent to feasibility of
`(u, v)` in `P`. -/
theorem toConstrainedNLP_isFeasible_iff (P : PartitionedNLP nU nV mGBar mH)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.toConstrainedNLP.IsFeasible (Fin.append u v) ↔ P.IsFeasible (u, v) := by
  have hu : (fun i ↦ Fin.append u v (Fin.castAdd nV i)) = u := funext fun i ↦ by simp
  have hv : (fun j ↦ Fin.append u v (Fin.natAdd nU j)) = v := funext fun j ↦ by simp
  simp only [ConstrainedNLP.isFeasible_iff, toConstrainedNLP_eqCon, toConstrainedNLP_ineqCon,
    toConstrainedNLP_lowerBound, toConstrainedNLP_upperBound, hu, hv, append_eq_zero_iff,
    isFeasible_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hU, hV⟩ k ↦ ?_⟩
  · simpa [Fin.append_left] using h (Fin.castAdd nV i)
  · simpa [Fin.append_right] using h (Fin.natAdd nU j)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hU i
    · simpa [Fin.append_right] using hV j

/-- Global optimality of `Fin.append u v` in `P.toConstrainedNLP` is equivalent to global
optimality of `(u, v)` in `P`. -/
theorem toConstrainedNLP_isGlobalMinimizer_iff (P : PartitionedNLP nU nV mGBar mH)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.toConstrainedNLP.IsGlobalMinimizer (Fin.append u v) ↔ P.IsGlobalMinimizer (u, v) := by
  simp only [ConstrainedNLP.isGlobalMinimizer_iff, isGlobalMinimizer_iff,
    toConstrainedNLP_isFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [toConstrainedNLP_obj] using h ((P.toConstrainedNLP_isFeasible_iff q.1 q.2).mpr hq)
  · have hpf : ((fun i ↦ z (Fin.castAdd nV i)), (fun j ↦ z (Fin.natAdd nU j))) ∈ P.feasibleSet := by
      rw [mem_feasibleSet_iff, ← P.toConstrainedNLP_isFeasible_iff, fin_append_split]
      exact hz
    simpa [toConstrainedNLP_obj] using h hpf

/-- Local optimality of `Fin.append u v` in `P.toConstrainedNLP` is equivalent to local
optimality of `(u, v)` in `P`. -/
theorem toConstrainedNLP_isLocalMinimizer_iff (P : PartitionedNLP nU nV mGBar mH)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.toConstrainedNLP.IsLocalMinimizer (Fin.append u v) ↔ P.IsLocalMinimizer (u, v) := by
  simp only [ConstrainedNLP.isLocalMinimizer_iff, isLocalMinimizer_iff,
    toConstrainedNLP_isFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (fun q : (Fin nU → ℝ) × (Fin nV → ℝ) ↦ Fin.append q.1 q.2) := by
      refine continuous_pi fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
      · simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd
    have htend : Tendsto (fun q : (Fin nU → ℝ) × (Fin nV → ℝ) ↦ Fin.append q.1 q.2)
        (𝓝[P.feasibleSet] (u, v)) (𝓝[P.toConstrainedNLP.feasibleSet] (Fin.append u v)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun q hq ↦
          (P.toConstrainedNLP_isFeasible_iff q.1 q.2).mpr hq⟩
    exact (htend.eventually h).mono fun q hq ↦ by simpa [toConstrainedNLP_obj] using hq
  · let splitMap : (Fin (nU + nV) → ℝ) → (Fin nU → ℝ) × (Fin nV → ℝ) :=
      fun z ↦ (fun i ↦ z (Fin.castAdd nV i), fun j ↦ z (Fin.natAdd nU j))
    have hcont : Continuous splitMap :=
      (continuous_pi fun i ↦ continuous_apply _).prodMk (continuous_pi fun j ↦ continuous_apply _)
    have hsplit_uv : splitMap (Fin.append u v) = (u, v) := by ext i <;> simp [splitMap]
    have htend : Tendsto splitMap
        (𝓝[P.toConstrainedNLP.feasibleSet] (Fin.append u v)) (𝓝[P.feasibleSet] (u, v)) := by
      rw [← hsplit_uv]
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun z hz ↦ ?_⟩
      rw [mem_feasibleSet_iff, ← P.toConstrainedNLP_isFeasible_iff]
      simpa [splitMap, fin_append_split] using hz
    exact (htend.eventually h).mono fun z hz ↦ by simpa [toConstrainedNLP_obj, splitMap] using hz

/-- Indices `i : Fin nV` carrying an active lower bound (`P.vLower i ≠ ⊥`). -/
def activeLowerIndices (P : PartitionedNLP nU nV mGBar mH) : Finset (Fin nV) :=
  Finset.univ.filter fun i ↦ hasLowerBound (P.vLower i)

/-- Definitional unfolding of `PartitionedNLP.activeLowerIndices`. -/
theorem activeLowerIndices_def (P : PartitionedNLP nU nV mGBar mH) :
    P.activeLowerIndices = Finset.univ.filter fun i ↦ hasLowerBound (P.vLower i) := by rfl

/-- Indices `i : Fin nV` carrying an active upper bound (`P.vUpper i ≠ ⊤`). -/
def activeUpperIndices (P : PartitionedNLP nU nV mGBar mH) : Finset (Fin nV) :=
  Finset.univ.filter fun i ↦ hasUpperBound (P.vUpper i)

/-- Definitional unfolding of `PartitionedNLP.activeUpperIndices`. -/
theorem activeUpperIndices_def (P : PartitionedNLP nU nV mGBar mH) :
    P.activeUpperIndices = Finset.univ.filter fun i ↦ hasUpperBound (P.vUpper i) := by rfl

/-- Total number of inequality constraints added by converting active `v`-bounds. -/
abbrev numAddedIneq (P : PartitionedNLP nU nV mGBar mH) : ℕ :=
  P.activeLowerIndices.card + P.activeUpperIndices.card

/-- Total number of non-bound constraints `mGBar + (mH + P.numAddedIneq)` in the reduced NLP. -/
def reducedNonBoundConstraints (P : PartitionedNLP nU nV mGBar mH) : ℕ :=
  mGBar + (mH + P.numAddedIneq)

/-- Definitional unfolding of `PartitionedNLP.reducedNonBoundConstraints`. -/
theorem reducedNonBoundConstraints_def (P : PartitionedNLP nU nV mGBar mH) :
    P.reducedNonBoundConstraints = mGBar + (mH + P.numAddedIneq) := by rfl

/-- Vector of active lower-bound inequality residuals for eliminated variables `w`. -/
def lowerBoundViolations (P : PartitionedNLP nU nV mGBar mH)
    (w : Fin nV → ℝ) : Fin P.activeLowerIndices.card → ℝ :=
  fun k ↦ lowerBoundIneqVal (P.vLower (P.activeLowerIndices.orderIsoOfFin rfl k).1)
    (w (P.activeLowerIndices.orderIsoOfFin rfl k).1)

/-- Definitional unfolding of `PartitionedNLP.lowerBoundViolations`. -/
theorem lowerBoundViolations_def (P : PartitionedNLP nU nV mGBar mH) (w : Fin nV → ℝ) :
    P.lowerBoundViolations w =
      fun k ↦ lowerBoundIneqVal (P.vLower (P.activeLowerIndices.orderIsoOfFin rfl k).1)
        (w (P.activeLowerIndices.orderIsoOfFin rfl k).1) := by rfl

/-- Vector of active upper-bound inequality residuals for eliminated variables `w`. -/
def upperBoundViolations (P : PartitionedNLP nU nV mGBar mH)
    (w : Fin nV → ℝ) : Fin P.activeUpperIndices.card → ℝ :=
  fun k ↦ upperBoundIneqVal (P.vUpper (P.activeUpperIndices.orderIsoOfFin rfl k).1)
    (w (P.activeUpperIndices.orderIsoOfFin rfl k).1)

/-- Definitional unfolding of `PartitionedNLP.upperBoundViolations`. -/
theorem upperBoundViolations_def (P : PartitionedNLP nU nV mGBar mH) (w : Fin nV → ℝ) :
    P.upperBoundViolations w =
      fun k ↦ upperBoundIneqVal (P.vUpper (P.activeUpperIndices.orderIsoOfFin rfl k).1)
        (w (P.activeUpperIndices.orderIsoOfFin rfl k).1) := by rfl

/-- Reduced-space nonlinear optimization problem in `u : Fin nU → ℝ` obtained by substituting
`v = gV u`, dropping `eqConElim`, and converting active lower and upper bounds on `v` into
inequality constraints. -/
def toReducedSpaceNLP (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) : ConstrainedNLP nU mGBar (mH + P.numAddedIneq) where
  obj u := P.obj u (gV u)
  eqCon u := P.eqConBar u (gV u)
  ineqCon u := Fin.append (P.ineqCon u (gV u))
    (Fin.append (P.lowerBoundViolations (gV u)) (P.upperBoundViolations (gV u)))
  lowerBound := P.uLower
  upperBound := P.uUpper

@[simp, grind =] theorem toReducedSpaceNLP_obj (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) (u : Fin nU → ℝ) :
    (P.toReducedSpaceNLP gV).obj u = P.obj u (gV u) := by rfl

@[simp, grind =] theorem toReducedSpaceNLP_eqCon (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) (u : Fin nU → ℝ) :
    (P.toReducedSpaceNLP gV).eqCon u = P.eqConBar u (gV u) := by rfl

@[simp, grind =] theorem toReducedSpaceNLP_ineqCon (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) (u : Fin nU → ℝ) :
    (P.toReducedSpaceNLP gV).ineqCon u =
      Fin.append (P.ineqCon u (gV u))
        (Fin.append (P.lowerBoundViolations (gV u)) (P.upperBoundViolations (gV u))) := by rfl

@[simp] theorem toReducedSpaceNLP_lowerBound (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) : (P.toReducedSpaceNLP gV).lowerBound = P.uLower := by rfl

@[simp] theorem toReducedSpaceNLP_upperBound (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) : (P.toReducedSpaceNLP gV).upperBound = P.uUpper := by rfl

private lemma active_bounds_ineq_iff (P : PartitionedNLP nU nV mGBar mH) (w : Fin nV → ℝ) :
    (P.lowerBoundViolations w ≤ 0 ∧ P.upperBoundViolations w ≤ 0) ↔
      WithinBounds P.vLower P.vUpper w := by
  simp only [lowerBoundViolations_def, upperBoundViolations_def, Pi.le_def, Pi.zero_apply,
    lowerBoundIneqVal_le_zero_iff, upperBoundIneqVal_le_zero_iff, withinBounds_iff]
  refine ⟨fun ⟨hL, hU⟩ i ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun k ↦ (h _).1, fun k ↦ (h _).2⟩⟩
  · by_cases hi : P.vLower i = ⊥
    · simp [hi]
    · have hmem : i ∈ P.activeLowerIndices := by
        simp [activeLowerIndices_def, hasLowerBound_eq_true_iff, hi]
      simpa using hL ((P.activeLowerIndices.orderIsoOfFin rfl).symm ⟨i, hmem⟩)
  · by_cases hi : P.vUpper i = ⊤
    · simp [hi]
    · have hmem : i ∈ P.activeUpperIndices := by
        simp [activeUpperIndices_def, hasUpperBound_eq_true_iff, hi]
      simpa using hU ((P.activeUpperIndices.orderIsoOfFin rfl).symm ⟨i, hmem⟩)

/-- Feasibility of `u` in `P.toReducedSpaceNLP gV` is unconditionally equivalent to satisfying the
substituted constraints `ḡ(u, gV u) = 0`, `h(u, gV u) ≤ 0`, `u^l ≤ u ≤ u^u`, and
`v^l ≤ gV u ≤ v^u`. -/
theorem toReducedSpaceNLP_isFeasible_iff (P : PartitionedNLP nU nV mGBar mH)
    (gV : (Fin nU → ℝ) → (Fin nV → ℝ)) (u : Fin nU → ℝ) :
    (P.toReducedSpaceNLP gV).IsFeasible u ↔
      P.eqConBar u (gV u) = 0 ∧ P.ineqCon u (gV u) ≤ 0 ∧
        WithinBounds P.uLower P.uUpper u ∧ WithinBounds P.vLower P.vUpper (gV u) := by
  have hineq : (P.toReducedSpaceNLP gV).ineqCon u ≤ 0 ↔
      P.ineqCon u (gV u) ≤ 0 ∧ WithinBounds P.vLower P.vUpper (gV u) := by
    rw [toReducedSpaceNLP_ineqCon, append_le_zero_iff, append_le_zero_iff, active_bounds_ineq_iff]
  rw [ConstrainedNLP.isFeasible_iff, toReducedSpaceNLP_eqCon, toReducedSpaceNLP_lowerBound,
    toReducedSpaceNLP_upperBound, hineq]; tauto

/-- **Feasible-set bijection**: when `P.eqConElim u v = 0 ↔ v = gV u`, `(u, v)` is feasible for `P`
if and only if `u` is feasible for `P.toReducedSpaceNLP gV` and `v = gV u`. -/
theorem isFeasible_iff_toReducedSpaceNLP {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)}
    (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsFeasible (u, v) ↔ (P.toReducedSpaceNLP gV).IsFeasible u ∧ v = gV u := by
  rw [isFeasible_iff, toReducedSpaceNLP_isFeasible_iff]; dsimp only; rw [hElim]
  refine ⟨fun ⟨hbar, hv, hineq, hu, hvb⟩ ↦ ?_, fun ⟨⟨hbar, hineq, hu, hvb⟩, hv⟩ ↦ ?_⟩
  · subst hv; exact ⟨⟨hbar, hineq, hu, hvb⟩, rfl⟩
  · subst hv; exact ⟨hbar, rfl, hineq, hu, hvb⟩

/-- Canonical bijection between `P.feasibleSet` and `(P.toReducedSpaceNLP gV).feasibleSet`. -/
def feasibleSetEquiv {P : PartitionedNLP nU nV mGBar mH} {gV : (Fin nU → ℝ) → (Fin nV → ℝ)}
    (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) :
    P.feasibleSet ≃ (P.toReducedSpaceNLP gV).feasibleSet where
  toFun p := ⟨p.1.1, ((P.isFeasible_iff_toReducedSpaceNLP hElim p.1.1 p.1.2).mp p.2).1⟩
  invFun u :=
    ⟨(u.1, gV u.1), (P.isFeasible_iff_toReducedSpaceNLP hElim u.1 (gV u.1)).mpr ⟨u.2, rfl⟩⟩
  left_inv p := Subtype.ext <| Prod.ext rfl
    (((P.isFeasible_iff_toReducedSpaceNLP hElim p.1.1 p.1.2).mp p.2).2).symm
  right_inv u := Subtype.ext (show u.1 = u.1 from rfl)

@[simp] theorem feasibleSetEquiv_apply {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)} (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u)
    (p : P.feasibleSet) : (P.feasibleSetEquiv hElim p : Fin nU → ℝ) = p.1.1 := by rfl

@[simp] theorem feasibleSetEquiv_symm_apply {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)} (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u)
    (u : (P.toReducedSpaceNLP gV).feasibleSet) :
    (P.feasibleSetEquiv hElim).symm u = ⟨(u.1, gV u.1),
      (P.isFeasible_iff_toReducedSpaceNLP hElim u.1 (gV u.1)).mpr ⟨u.2, rfl⟩⟩ := by rfl

/-- **Global optimality equivalence**: under `∀ u v, P.eqConElim u v = 0 ↔ v = gV u`, `(u, v)` is a
global minimizer of `P` iff `u` is a global minimizer of `P.toReducedSpaceNLP gV` and `v = gV u`. -/
theorem isGlobalMinimizer_iff_toReducedSpaceNLP {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)}
    (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsGlobalMinimizer (u, v) ↔ (P.toReducedSpaceNLP gV).IsGlobalMinimizer u ∧ v = gV u := by
  simp only [isGlobalMinimizer_iff, ConstrainedNLP.isGlobalMinimizer_iff,
    isFeasible_iff_toReducedSpaceNLP hElim]
  refine ⟨fun ⟨⟨hu, hveq⟩, hmin⟩ ↦ ?_, fun ⟨⟨hu, hmin⟩, hveq⟩ ↦ ?_⟩
  · subst hveq
    exact ⟨⟨hu, fun u' hu' ↦ hmin
      ((P.isFeasible_iff_toReducedSpaceNLP hElim u' (gV u')).mpr ⟨hu', rfl⟩)⟩, rfl⟩
  · subst hveq
    refine ⟨⟨hu, rfl⟩, fun q hq ↦ ?_⟩
    obtain ⟨hq_red, hqv⟩ := (P.isFeasible_iff_toReducedSpaceNLP hElim q.1 q.2).mp hq
    simpa [hqv] using hmin hq_red

/-- Under `∀ u v, P.eqConElim u v = 0 ↔ v = gV u`, the feasible objective-value image of `P` equals
that of `P.toReducedSpaceNLP gV`. -/
theorem feasibleObjImage_eq_toReducedSpaceNLP {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)} (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) :
    (fun q ↦ P.obj q.1 q.2) '' P.feasibleSet =
      (P.toReducedSpaceNLP gV).obj '' (P.toReducedSpaceNLP gV).feasibleSet := by
  ext val
  simp only [Set.mem_image, mem_feasibleSet_iff, ConstrainedNLP.mem_feasibleSet_iff,
    toReducedSpaceNLP_obj]
  refine ⟨fun ⟨⟨u, v⟩, hp, hval⟩ ↦ ?_, fun ⟨u, hu, hval⟩ ↦ ?_⟩
  · obtain ⟨hu, rfl⟩ := (P.isFeasible_iff_toReducedSpaceNLP hElim u v).mp hp; exact ⟨u, hu, hval⟩
  · exact ⟨(u, gV u), (P.isFeasible_iff_toReducedSpaceNLP hElim u (gV u)).mpr ⟨hu, rfl⟩, hval⟩

/-- Attained global optimal objective values of `P` and `P.toReducedSpaceNLP gV` coincide. -/
theorem isLeast_feasibleObjImage_iff_toReducedSpaceNLP {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)} (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) (val : ℝ) :
    IsLeast ((fun q ↦ P.obj q.1 q.2) '' P.feasibleSet) val ↔
      IsLeast ((P.toReducedSpaceNLP gV).obj '' (P.toReducedSpaceNLP gV).feasibleSet) val := by
  rw [P.feasibleObjImage_eq_toReducedSpaceNLP hElim]

/-- **Local optimality equivalence**: when `gV` is continuous and
`∀ u v, P.eqConElim u v = 0 ↔ v = gV u`, `(u, v)` is a local minimizer of `P` if and only if `u` is
a local minimizer of `P.toReducedSpaceNLP gV` and `v = gV u`. -/
theorem isLocalMinimizer_iff_toReducedSpaceNLP {P : PartitionedNLP nU nV mGBar mH}
    {gV : (Fin nU → ℝ) → (Fin nV → ℝ)} (hgV : Continuous gV)
    (hElim : ∀ u v, P.eqConElim u v = 0 ↔ v = gV u) (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsLocalMinimizer (u, v) ↔
      (P.toReducedSpaceNLP gV).IsLocalMinimizer u ∧ v = gV u := by
  simp only [isLocalMinimizer_iff, ConstrainedNLP.isLocalMinimizer_iff,
    isFeasible_iff_toReducedSpaceNLP hElim]
  constructor
  · rintro ⟨⟨hu, rfl⟩, hloc⟩
    refine ⟨⟨hu, ?_⟩, rfl⟩
    have hgraph : Continuous (fun u' : Fin nU → ℝ ↦ (u', gV u')) := continuous_id.prodMk hgV
    have htend : Tendsto (fun u' : Fin nU → ℝ ↦ (u', gV u'))
        (𝓝[(P.toReducedSpaceNLP gV).feasibleSet] u) (𝓝[P.feasibleSet] (u, gV u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hgraph.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun u' hu' ↦
          (P.isFeasible_iff_toReducedSpaceNLP hElim u' (gV u')).mpr ⟨hu', rfl⟩⟩
    exact (htend.eventually hloc).mono fun u' hu' ↦ hu'
  · rintro ⟨⟨hu, hloc⟩, rfl⟩
    refine ⟨⟨hu, rfl⟩, ?_⟩
    have htend : Tendsto Prod.fst
        (𝓝[P.feasibleSet] (u, gV u)) (𝓝[(P.toReducedSpaceNLP gV).feasibleSet] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun q hq ↦
          ((P.isFeasible_iff_toReducedSpaceNLP hElim q.1 q.2).mp hq).1⟩
    filter_upwards [htend.eventually hloc, self_mem_nhdsWithin] with q hq hqf
    obtain ⟨_, hqv⟩ := (P.isFeasible_iff_toReducedSpaceNLP hElim q.1 q.2).mp hqf
    simpa [hqv] using hq

/-- Eliminating `nV` variables introduces at most `2 * nV` inequality constraints from variable
bounds. -/
theorem numAddedIneq_le_two_mul (P : PartitionedNLP nU nV mGBar mH) :
    P.numAddedIneq ≤ 2 * nV := by
  have hL : P.activeLowerIndices.card ≤ nV :=
    (Finset.card_filter_le (Finset.univ : Finset (Fin nV)) _).trans (by simp)
  have hU : P.activeUpperIndices.card ≤ nV :=
    (Finset.card_filter_le (Finset.univ : Finset (Fin nV)) _).trans (by simp)
  dsimp only [numAddedIneq]; omega

/-- Eliminating `nV` variables removes `nV` equality constraints and introduces at most `2 * nV`
inequality constraints, so `P.reducedNonBoundConstraints ≤ fullNonBoundConstraints + nV`. -/
theorem reducedNonBoundConstraints_le (P : PartitionedNLP nU nV mGBar mH) :
    P.reducedNonBoundConstraints ≤ fullNonBoundConstraints mGBar nV mH + nV := by
  have h := P.numAddedIneq_le_two_mul
  rw [reducedNonBoundConstraints_def, fullNonBoundConstraints_def]; omega

/-- When all eliminated variables are unbounded (`v^l = -∞` and `v^u = +∞`), zero additional
inequality constraints are introduced. -/
theorem numAddedIneq_eq_zero_of_unbounded {P : PartitionedNLP nU nV mGBar mH}
    (hvL : P.vLower = fun _ ↦ ⊥) (hvU : P.vUpper = fun _ ↦ ⊤) : P.numAddedIneq = 0 := by
  simp [numAddedIneq, activeLowerIndices_def, activeUpperIndices_def, hvL, hvU]

/-- When all eliminated variables are unbounded (`v^l = -∞` and `v^u = +∞`), the reduced non-bound
constraint count equals `fullNonBoundConstraints mGBar nV mH - nV = mGBar + mH`. -/
theorem reducedNonBoundConstraints_eq_sub_of_unbounded {P : PartitionedNLP nU nV mGBar mH}
    (hvL : P.vLower = fun _ ↦ ⊥) (hvU : P.vUpper = fun _ ↦ ⊤) :
    P.reducedNonBoundConstraints = fullNonBoundConstraints mGBar nV mH - nV := by
  rw [reducedNonBoundConstraints_def, P.numAddedIneq_eq_zero_of_unbounded hvL hvU,
    fullNonBoundConstraints_def]; omega

end PartitionedNLP

/-- **Local implicit-function-theorem elimination bridge**: if `gTilde` is `C^1` at `(u₀, v₀)` with
`gTilde (u₀, v₀) = 0` and `IsUnit (varConstraintJacobian (fun v ↦ gTilde (u₀, v)) v₀)`, then there
exists a local map `gV` strictly differentiable (hence continuous) at `u₀` satisfying `gV u₀ = v₀`
and locally solving `gTilde (u, v) = 0 ↔ v = gV u` on a neighborhood of `(u₀, v₀)`. -/
theorem exists_local_implicit_elimMap {nU nV : ℕ}
    {gTilde : (Fin nU → ℝ) × (Fin nV → ℝ) → (Fin nV → ℝ)}
    {u₀ : Fin nU → ℝ} {v₀ : Fin nV → ℝ}
    (hSmooth : ContDiffAt ℝ 1 gTilde (u₀, v₀))
    (hZero : gTilde (u₀, v₀) = 0)
    (hUnit : IsUnit (varConstraintJacobian (fun v ↦ gTilde (u₀, v)) v₀)) :
    ∃ gV : (Fin nU → ℝ) → (Fin nV → ℝ),
      gV u₀ = v₀ ∧ ContinuousAt gV u₀ ∧
      (∃ gV' : (Fin nU → ℝ) →L[ℝ] (Fin nV → ℝ), HasStrictFDerivAt gV gV' u₀) ∧
      (∀ᶠ p in 𝓝 (u₀, v₀), gTilde p = 0 ↔ p.2 = gV p.1) := by
  have df : HasStrictFDerivAt gTilde (fderiv ℝ gTilde (u₀, v₀)) (u₀, v₀) :=
    hSmooth.hasStrictFDerivAt_fderiv one_ne_zero
  set L₂ : (Fin nV → ℝ) →L[ℝ] (Fin nV → ℝ) :=
    fderiv ℝ gTilde (u₀, v₀) ∘L ContinuousLinearMap.inr ℝ (Fin nU → ℝ) (Fin nV → ℝ)
  have hSlice : HasFDerivAt (fun v ↦ gTilde (u₀, v)) L₂ v₀ :=
    df.hasFDerivAt.comp v₀ (hasFDerivAt_prodMk_right u₀ v₀)
  have hSliceCoord : ∀ j : Fin nV, DifferentiableAt ℝ (fun v ↦ gTilde (u₀, v) j) v₀ := fun j ↦ by
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nV ↦ ℝ) j).hasFDerivAt
      (x := gTilde (u₀, v₀))
    exact (hproj.comp v₀ hSlice).differentiableAt
  set J := varConstraintJacobian (fun v ↦ gTilde (u₀, v)) v₀
  have hL₂_eq : L₂ = (Matrix.toLin' Jᵀ).toContinuousLinearMap := by
    ext dv j
    have h1 := varConstraintJacobian_transpose_mulVec_eq_fderiv hSliceCoord dv
    rw [hSlice.fderiv] at h1
    exact (congrFun h1 j).symm
  have hdetJT : IsUnit Jᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det J).mp hUnit
  let L₂Inv : (Fin nV → ℝ) →L[ℝ] (Fin nV → ℝ) := (Matrix.toLin' (Jᵀ)⁻¹).toContinuousLinearMap
  have hInv1 : L₂ ∘L L₂Inv = ContinuousLinearMap.id ℝ (Fin nV → ℝ) := by
    ext dv j
    have hm : Jᵀ *ᵥ ((Jᵀ)⁻¹ *ᵥ dv) = dv := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Jᵀ hdetJT, Matrix.one_mulVec]
    simpa [hL₂_eq, L₂Inv] using congrFun hm j
  have hInv2 : L₂Inv ∘L L₂ = ContinuousLinearMap.id ℝ (Fin nV → ℝ) := by
    ext dv j
    have hm : (Jᵀ)⁻¹ *ᵥ (Jᵀ *ᵥ dv) = dv := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Jᵀ hdetJT, Matrix.one_mulVec]
    simpa [hL₂_eq, L₂Inv] using congrFun hm j
  have if₂u : L₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hInv1 hInv2
  let gV := df.implicitFunctionOfProdDomain if₂u
  have hev := df.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
  have hstrict := df.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u
  refine ⟨gV, hev.self_of_nhds.mp rfl, hstrict.continuousAt, ⟨_, hstrict⟩, ?_⟩
  filter_upwards [hev] with p hp
  rw [hZero] at hp
  exact hp.trans eq_comm

end ReducedSpaceNLP

/-! ### 2. Semilinear strictly lower-triangular variable elimination -/

section SemilinearElimination

variable {nU nV : ℕ}

/-- Semilinear constraint map `g̃(u, v) = v - g̃^def(u, v)` defining `v` in terms of `u` and earlier
coordinates of `v`. -/
def semilinearConstraint (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) : Fin nV → ℝ := v - gDef u v

/-- Definitional unfolding of `semilinearConstraint`. -/
theorem semilinearConstraint_def (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) : semilinearConstraint gDef u v = v - gDef u v := by rfl

@[simp, grind =] theorem semilinearConstraint_apply
    (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) (i : Fin nV) :
    semilinearConstraint gDef u v i = v i - gDef u v i := by rfl

/-- When `gDef u` is coordinatewise differentiable in `v`, the transposed partial Jacobian of
`semilinearConstraint gDef u` equals `I - (varConstraintJacobian (gDef u) v)ᵀ`. -/
theorem varConstraintJacobian_semilinearConstraint_transpose
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    (varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ =
      1 - (varConstraintJacobian (gDef u) v)ᵀ := by
  ext i j
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nV ↦ ℝ) i).hasFDerivAt (x := v)
  have hsub : HasFDerivAt (fun w : Fin nV → ℝ ↦ semilinearConstraint gDef u w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nV ↦ ℝ) i -
        fderiv ℝ (fun w ↦ gDef u w i) v) v := hproj.sub (hDiff u i v).hasFDerivAt
  rw [varConstraintJacobian_transpose_apply, hsub.fderiv]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]

/-- When `(varConstraintJacobian (gDef u) v)ᵀ` is strictly lower triangular, the transposed
Jacobian `(varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ` is lower triangular. -/
theorem isLowerTriangular_varConstraintJacobian_semilinearConstraint_transpose
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    ((varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ).IsLowerTriangular := by
  rw [varConstraintJacobian_semilinearConstraint_transpose hDiff]; intro i j hij
  have hij_lt : i < j := hij
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hij_lt),
    hStrictLT u v i j (le_of_lt hij_lt), sub_zero]

/-- Diagonal entries of `(varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ` equal `1`. -/
theorem varConstraintJacobian_semilinearConstraint_transpose_diag
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) (i : Fin nV) :
    (varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ i i = 1 := by
  rw [varConstraintJacobian_semilinearConstraint_transpose hDiff, Matrix.sub_apply,
    Matrix.one_apply_eq, hStrictLT u v i i le_rfl, sub_zero]

/-- Determinant of `(varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ` equals `1`. -/
theorem det_varConstraintJacobian_semilinearConstraint_transpose
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    Matrix.det ((varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ) = 1 := by
  rw [Matrix.det_of_isLowerTriangular _
    (isLowerTriangular_varConstraintJacobian_semilinearConstraint_transpose hDiff hStrictLT u v)]
  simp_rw [varConstraintJacobian_semilinearConstraint_transpose_diag hDiff hStrictLT u v,
    Finset.prod_const_one]

/-- `(varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ` is nonsingular everywhere. -/
theorem isUnit_varConstraintJacobian_semilinearConstraint_transpose
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    IsUnit ((varConstraintJacobian (semilinearConstraint gDef u) v)ᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    det_varConstraintJacobian_semilinearConstraint_transpose hDiff hStrictLT u v]; exact isUnit_one

/-- `varConstraintJacobian (semilinearConstraint gDef u) v` is nonsingular everywhere. -/
theorem isUnit_varConstraintJacobian_semilinearConstraint
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    IsUnit (varConstraintJacobian (semilinearConstraint gDef u) v) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose,
    det_varConstraintJacobian_semilinearConstraint_transpose hDiff hStrictLT u v]; exact isUnit_one

/-- **Coordinate independence of strictly lower-triangular defining maps**: `gDef u v i` depends
only on coordinates `v j` with `j < i`. -/
theorem gDef_eq_of_lt_eq {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (i : Fin nV) {v₁ v₂ : Fin nV → ℝ} (hEq : ∀ j : Fin nV, j < i → v₁ j = v₂ j) :
    gDef u v₁ i = gDef u v₂ i := by
  let seg : ℝ → Fin nV → ℝ := fun t ↦ (1 - t) • v₁ + t • v₂
  have hseg : ∀ t : ℝ, HasDerivAt seg (v₂ - v₁) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const v₁
    have h2 := (hasDerivAt_id t).smul_const v₂
    have h12 : HasDerivAt seg ((0 - 1 : ℝ) • v₁ + (1 : ℝ) • v₂) t := h1.add h2
    convert h12 using 1; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let φ : ℝ → ℝ := fun t ↦ gDef u (seg t) i
  have hφ : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have hcomp : HasDerivAt φ (fderiv ℝ (fun v ↦ gDef u v i) (seg t) (v₂ - v₁)) t :=
      (hDiff u i (seg t)).hasFDerivAt.comp_hasDerivAt t (hseg t)
    convert hcomp using 1
    rw [← varConstraintJacobian_transpose_mulVec_apply (fun k ↦ hDiff u k (seg t)) (v₂ - v₁) i]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_or_ge j i with hji | hij
    · rw [hEq j hji, sub_self, mul_zero]
    · rw [hStrictLT u (seg t) i j hij, zero_mul]
  simpa [φ, seg] using is_const_of_deriv_eq_zero
    (fun t ↦ (hφ t).differentiableAt) (fun t ↦ (hφ t).deriv) 0 1

/-- Explicit recursive forward-substitution map solving `v = gDef u v` via `Fin.foldl`, starting
from `0` and sequentially updating `v_i := gDef u v i` for `i = 0, …, nV - 1`. -/
def semilinearElimMap (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (u : Fin nU → ℝ) : Fin nV → ℝ :=
  Fin.foldl nV (fun v i ↦ Function.update v i (gDef u v i)) 0

/-- Definitional unfolding of `semilinearElimMap`. -/
theorem semilinearElimMap_def (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (u : Fin nU → ℝ) :
    semilinearElimMap gDef u =
      Fin.foldl nV (fun v i ↦ Function.update v i (gDef u v i)) 0 := by rfl

private def semilinearElimPartial (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (k : ℕ) (hk : k ≤ nV) (u : Fin nU → ℝ) : Fin nV → ℝ :=
  Fin.foldl k
    (fun v (i : Fin k) ↦
      let idx : Fin nV := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      Function.update v idx (gDef u v idx))
    0

private lemma semilinearElimPartial_succ (gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ))
    (m : ℕ) (hm1 : m + 1 ≤ nV) (u : Fin nU → ℝ) :
    semilinearElimPartial gDef (m + 1) hm1 u =
      Function.update (semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u) ⟨m, hm1⟩
        (gDef u (semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u) ⟨m, hm1⟩) := by
  simp [semilinearElimPartial, Fin.foldl_succ_last]

private lemma semilinearElimPartial_invariant
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ nV) (j : Fin nV), j.1 < k →
      semilinearElimPartial gDef k hk u j =
        gDef u (semilinearElimPartial gDef k hk u) j := by
  intro k
  induction k with
  | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm1 j hj
    have hlow : ∀ l : Fin nV, l.1 < m →
        Function.update (semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u) ⟨m, hm1⟩
          (gDef u (semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u) ⟨m, hm1⟩) l =
          semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u l :=
      fun l hl ↦ Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hl)) _ _
    rw [semilinearElimPartial_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
    · rw [hlow j hjm, ih (Nat.le_of_succ_le hm1) j hjm]
      exact gDef_eq_of_lt_eq hDiff hStrictLT u j fun l hlj ↦
        (hlow l (Nat.lt_trans hlj hjm)).symm
    · have hj_eq : j = ⟨m, hm1⟩ := Fin.ext hjm
      rw [hj_eq, Function.update_self]
      exact gDef_eq_of_lt_eq hDiff hStrictLT u ⟨m, hm1⟩ fun l hlm ↦ (hlow l hlm).symm

/-- `semilinearElimMap gDef u` is a fixed point of `gDef u`:
`semilinearElimMap gDef u = gDef u (semilinearElimMap gDef u)`. -/
theorem semilinearElimMap_eq_gDef {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) :
    semilinearElimMap gDef u = gDef u (semilinearElimMap gDef u) :=
  funext fun j ↦ semilinearElimPartial_invariant hDiff hStrictLT u nV le_rfl j j.2

/-- `semilinearElimMap gDef u` satisfies
`semilinearConstraint gDef u (semilinearElimMap gDef u) = 0` for every `u`. -/
theorem semilinearConstraint_semilinearElimMap
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) :
    semilinearConstraint gDef u (semilinearElimMap gDef u) = 0 := by
  rw [semilinearConstraint_def, sub_eq_zero]; exact semilinearElimMap_eq_gDef hDiff hStrictLT u

/-- **Global unique solvability**: under coordinatewise differentiability and strict lower
triangularity of `(varConstraintJacobian (gDef u) v)ᵀ`, `semilinearConstraint gDef u v = 0` holds if
and only if `v = semilinearElimMap gDef u`. -/
theorem semilinearConstraint_eq_zero_iff
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    semilinearConstraint gDef u v = 0 ↔ v = semilinearElimMap gDef u := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ semilinearConstraint_semilinearElimMap hDiff hStrictLT u⟩
  have hv_fp : v = gDef u v := sub_eq_zero.mp (by rwa [semilinearConstraint_def] at hv)
  have hw_fp : semilinearElimMap gDef u = gDef u (semilinearElimMap gDef u) :=
    semilinearElimMap_eq_gDef hDiff hStrictLT u
  suffices ∀ (m : ℕ) (hm : m < nV), v ⟨m, hm⟩ = semilinearElimMap gDef u ⟨m, hm⟩ from
    funext fun i ↦ this i.1 i.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [congrFun hv_fp ⟨m, hm⟩, congrFun hw_fp ⟨m, hm⟩]
    exact gDef_eq_of_lt_eq hDiff hStrictLT u ⟨m, hm⟩ fun j hj ↦ ih j.1 hj j.2

/-- For every `u`, there exists a unique `v : Fin nV → ℝ` solving
`semilinearConstraint gDef u v = 0` when `gDef` is differentiable and strictly lower triangular. -/
theorem existsUnique_semilinearConstraint_eq_zero
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) :
    ∃! v : Fin nV → ℝ, semilinearConstraint gDef u v = 0 :=
  ⟨semilinearElimMap gDef u, semilinearConstraint_semilinearElimMap hDiff hStrictLT u,
    fun v hv ↦ (semilinearConstraint_eq_zero_iff hDiff hStrictLT u v).mp hv⟩

/-- **Smoothness preservation**: if `(u, v) ↦ gDef u v` is `C^r` (for any `r : WithTop ℕ∞`), then
the explicit forward-substitution map `semilinearElimMap gDef` is also `C^r`. -/
theorem contDiff_semilinearElimMap {r : WithTop ℕ∞}
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hSmooth : ContDiff ℝ r (fun p : (Fin nU → ℝ) × (Fin nV → ℝ) ↦ gDef p.1 p.2)) :
    ContDiff ℝ r (semilinearElimMap gDef) := by
  suffices ∀ (k : ℕ) (hk : k ≤ nV), ContDiff ℝ r (semilinearElimPartial gDef k hk) from
    this nV le_rfl
  intro k
  induction k with
  | zero => intro _; exact contDiff_const
  | succ m ih =>
    intro hm1
    have ihm := ih (Nat.le_of_succ_le hm1)
    have hg_comp : ContDiff ℝ r
        (fun u ↦ gDef u (semilinearElimPartial gDef m (Nat.le_of_succ_le hm1) u) ⟨m, hm1⟩) :=
      ((contDiff_pi.mp hSmooth) ⟨m, hm1⟩).comp (contDiff_id.prodMk ihm)
    rw [funext (semilinearElimPartial_succ gDef m hm1)]
    refine contDiff_pi.mpr fun j ↦ ?_
    by_cases hjm : j = ⟨m, hm1⟩
    · subst hjm; simpa using hg_comp
    · simpa [Function.update_of_ne hjm] using (contDiff_pi.mp ihm) j

/-- If `(u, v) ↦ gDef u v` is `C^r`, then `semilinearElimMap gDef` is continuous. -/
theorem continuous_semilinearElimMap {r : WithTop ℕ∞}
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hSmooth : ContDiff ℝ r (fun p : (Fin nU → ℝ) × (Fin nV → ℝ) ↦ gDef p.1 p.2)) :
    Continuous (semilinearElimMap gDef) :=
  (contDiff_semilinearElimMap hSmooth).continuous

namespace PartitionedNLP
variable {mGBar mH : ℕ}

/-- Full-to-reduced feasibility equivalence for `P.eqConElim = semilinearConstraint gDef`. -/
theorem semilinear_isFeasible_iff {P : PartitionedNLP nU nV mGBar mH}
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hEqCon : P.eqConElim = semilinearConstraint gDef)
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsFeasible (u, v) ↔
      (P.toReducedSpaceNLP (semilinearElimMap gDef)).IsFeasible u ∧ v = semilinearElimMap gDef u :=
  P.isFeasible_iff_toReducedSpaceNLP
    (fun u' v' ↦ by rw [hEqCon]; exact semilinearConstraint_eq_zero_iff hDiff hStrictLT u' v') u v

/-- Full-to-reduced global optimality equivalence for `P.eqConElim = semilinearConstraint gDef`. -/
theorem semilinear_isGlobalMinimizer_iff {P : PartitionedNLP nU nV mGBar mH}
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hEqCon : P.eqConElim = semilinearConstraint gDef)
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsGlobalMinimizer (u, v) ↔
      (P.toReducedSpaceNLP (semilinearElimMap gDef)).IsGlobalMinimizer u ∧
        v = semilinearElimMap gDef u :=
  P.isGlobalMinimizer_iff_toReducedSpaceNLP
    (fun u' v' ↦ by rw [hEqCon]; exact semilinearConstraint_eq_zero_iff hDiff hStrictLT u' v') u v

/-- Full-to-reduced local optimality equivalence for smooth semilinear constraints. -/
theorem semilinear_isLocalMinimizer_iff {P : PartitionedNLP nU nV mGBar mH} {r : WithTop ℕ∞}
    {gDef : (Fin nU → ℝ) → (Fin nV → ℝ) → (Fin nV → ℝ)}
    (hEqCon : P.eqConElim = semilinearConstraint gDef)
    (hDiff : ∀ u (i : Fin nV), Differentiable ℝ (fun v ↦ gDef u v i))
    (hStrictLT : ∀ u v (i j : Fin nV), i ≤ j → (varConstraintJacobian (gDef u) v)ᵀ i j = 0)
    (hSmooth : ContDiff ℝ r (fun p : (Fin nU → ℝ) × (Fin nV → ℝ) ↦ gDef p.1 p.2))
    (u : Fin nU → ℝ) (v : Fin nV → ℝ) :
    P.IsLocalMinimizer (u, v) ↔
      (P.toReducedSpaceNLP (semilinearElimMap gDef)).IsLocalMinimizer u ∧
        v = semilinearElimMap gDef u :=
  P.isLocalMinimizer_iff_toReducedSpaceNLP (continuous_semilinearElimMap hSmooth)
    (fun u' v' ↦ by rw [hEqCon]; exact semilinearConstraint_eq_zero_iff hDiff hStrictLT u' v') u v

end PartitionedNLP
end SemilinearElimination

/-! ### 3. Concrete intended-domain non-vacuity witnesses -/

section ConcreteWitnesses

/-- Defining map `y = 2z + 1` for the motivating nonlinear problem `x^2 + y^2 ≤ 1, y = 2z + 1`. -/
def introCircleGDef (u : Fin 2 → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  Function.const (Fin 1 → ℝ) (fun _ : Fin 1 ↦ 2 * u 1 + 1)

@[simp] theorem introCircleGDef_apply (u : Fin 2 → ℝ) (v : Fin 1 → ℝ) (i : Fin 1) :
    introCircleGDef u v i = 2 * u 1 + 1 := by rfl

/-- Concrete partitioned NLP minimizing `x^2 + y^2` subject to `x^2 + y^2 ≤ 1` and `y = 2z + 1`. -/
noncomputable def introCircleNLP : PartitionedNLP 2 1 0 1 where
  obj u v := (u 0) ^ 2 + (v 0) ^ 2
  eqConBar := Function.const (Fin 2 → ℝ) (Function.const (Fin 1 → ℝ) 0)
  eqConElim := semilinearConstraint introCircleGDef
  ineqCon u v := Function.const (Fin 1) ((u 0) ^ 2 + (v 0) ^ 2 - 1)
  uLower := Function.const (Fin 2) ⊥
  uUpper := Function.const (Fin 2) ⊤
  vLower := Function.const (Fin 1) ⊥
  vUpper := Function.const (Fin 1) ⊤

/-- Non-vacuity witness for `x^2 + y^2 ≤ 1, y = 2z + 1` attaining global/local minima at
`u = (0, -1/2), v = (0)`. -/
theorem introCircleNLP_global_local_witness :
    (∀ u (i : Fin 1), Differentiable ℝ (fun v ↦ introCircleGDef u v i)) ∧
    (∀ u v (i j : Fin 1), i ≤ j → (varConstraintJacobian (introCircleGDef u) v)ᵀ i j = 0) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ introCircleGDef p.1 p.2) ∧
    (∀ u : Fin 2 → ℝ, semilinearElimMap introCircleGDef u 0 = 2 * u 1 + 1) ∧
    introCircleNLP.IsGlobalMinimizer (![0, -(1 / 2 : ℝ)], ![0]) ∧
    (introCircleNLP.toReducedSpaceNLP (semilinearElimMap introCircleGDef)).IsGlobalMinimizer
      ![0, -(1 / 2 : ℝ)] ∧
    (introCircleNLP.toReducedSpaceNLP (semilinearElimMap introCircleGDef)).IsLocalMinimizer
      ![0, -(1 / 2 : ℝ)] := by
  have hDiff : ∀ u (i : Fin 1), Differentiable ℝ (fun v ↦ introCircleGDef u v i) :=
    fun _ _ ↦ differentiable_const _
  have hStrictLT :
      ∀ u v (i j : Fin 1), i ≤ j → (varConstraintJacobian (introCircleGDef u) v)ᵀ i j = 0 := by
    intro u v i j _; simp
  have hSmooth : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ introCircleGDef p.1 p.2) := by
    have hu1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 1) :=
      (contDiff_pi.mp contDiff_fst) 1
    exact contDiff_pi.mpr fun _ ↦ (contDiff_const.mul hu1).add contDiff_const
  have hElimVal : ∀ u : Fin 2 → ℝ, semilinearElimMap introCircleGDef u 0 = 2 * u 1 + 1 := fun u ↦ by
    simpa using congrFun (semilinearElimMap_eq_gDef hDiff hStrictLT u) 0
  let uStar : Fin 2 → ℝ := ![0, -(1 / 2 : ℝ)]
  let vStar : Fin 1 → ℝ := ![0]
  have hFeas : introCircleNLP.IsFeasible (uStar, vStar) := by
    refine ⟨rfl, ?_, ?_, withinBounds_bot_top _, withinBounds_bot_top _⟩
    · ext i; fin_cases i
      norm_num [introCircleNLP, uStar, vStar]
    · intro i; fin_cases i; norm_num [introCircleNLP, uStar, vStar]
  have hMin : introCircleNLP.IsGlobalMinimizer (uStar, vStar) := by
    refine ⟨hFeas, fun q _ ↦ ?_⟩
    change introCircleNLP.obj uStar vStar ≤ introCircleNLP.obj q.1 q.2
    have h0 : introCircleNLP.obj uStar vStar = 0 := by simp [introCircleNLP, uStar, vStar]
    rw [h0]; simp only [introCircleNLP]; positivity
  have hRedMin :
      (introCircleNLP.toReducedSpaceNLP (semilinearElimMap introCircleGDef)).IsGlobalMinimizer
        uStar :=
    ((introCircleNLP.semilinear_isGlobalMinimizer_iff rfl hDiff hStrictLT uStar vStar).mp hMin).1
  exact ⟨hDiff, hStrictLT, hSmooth, hElimVal, hMin, hRedMin, hRedMin.isLocalMinimizer⟩

/-- Two-variable cascaded nonlinear semilinear defining map `v₀ = 2 u₀ + 1`, `v₁ = u₀^2 + v₀^2`. -/
def cascadedGDef (u : Fin 1 → ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * u 0 + 1, (u 0) ^ 2 + (v 0) ^ 2]

/-- Definitional unfolding of `cascadedGDef`. -/
theorem cascadedGDef_def (u : Fin 1 → ℝ) (v : Fin 2 → ℝ) :
    cascadedGDef u v = ![2 * u 0 + 1, (u 0) ^ 2 + (v 0) ^ 2] := by rfl

/-- Concrete partitioned NLP with cascaded nonlinear elimination `v₀ = 2 u₀ + 1`,
`v₁ = u₀^2 + v₀^2` and finite bounds `-10 ≤ v₀ ≤ 10`, `0 ≤ v₁ ≤ 20`. -/
noncomputable def cascadedNLP : PartitionedNLP 1 2 0 0 where
  obj u v := (u 0) ^ 2 + (v 1 - 1) ^ 2
  eqConBar := Function.const (Fin 1 → ℝ) (Function.const (Fin 2 → ℝ) 0)
  eqConElim := semilinearConstraint cascadedGDef
  ineqCon := Function.const (Fin 1 → ℝ) (Function.const (Fin 2 → ℝ) 0)
  uLower := Function.const (Fin 1) ⊥
  uUpper := Function.const (Fin 1) ⊤
  vLower i := (![(-10 : ℝ), 0] i : EReal)
  vUpper i := (![(10 : ℝ), 20] i : EReal)

/-- Non-vacuity witness for `v₀ = 2 u₀ + 1, v₁ = u₀^2 + v₀^2` with nonzero below-diagonal Jacobian
entry `2 v₀`, closed-form forward substitution, four converted bound inequalities, and global/local
minimizers at `u = (0), v = (1, 1)`. -/
theorem cascadedNLP_semilinear_witness :
    (∀ u (i : Fin 2), Differentiable ℝ (fun v ↦ cascadedGDef u v i)) ∧
    (∀ u v (i j : Fin 2), i ≤ j → (varConstraintJacobian (cascadedGDef u) v)ᵀ i j = 0) ∧
    (∀ u (v : Fin 2 → ℝ), (varConstraintJacobian (cascadedGDef u) v)ᵀ 1 0 = 2 * v 0) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ cascadedGDef p.1 p.2) ∧
    (∀ u : Fin 1 → ℝ,
      semilinearElimMap cascadedGDef u = ![2 * u 0 + 1, (u 0) ^ 2 + (2 * u 0 + 1) ^ 2]) ∧
    cascadedNLP.numAddedIneq = 4 ∧ cascadedNLP.IsGlobalMinimizer (![0], ![1, 1]) ∧
    (cascadedNLP.toReducedSpaceNLP (semilinearElimMap cascadedGDef)).IsGlobalMinimizer ![0] ∧
    (cascadedNLP.toReducedSpaceNLP (semilinearElimMap cascadedGDef)).IsLocalMinimizer ![0] := by
  have hJ1 : ∀ u (v : Fin 2 → ℝ), HasFDerivAt (fun w : Fin 2 → ℝ ↦ cascadedGDef u w 1)
      ((2 * v 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v := by
    intro u v
    have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v := hasFDerivAt_apply 0 v
    have hadd := (hasFDerivAt_const ((u 0) ^ 2) v).add (h0.mul h0)
    convert hadd using 1
    · ext w; simp [cascadedGDef_def, sq]
    · ext dw; simp; ring
  have hDiff : ∀ u (i : Fin 2), Differentiable ℝ (fun v ↦ cascadedGDef u v i) := by
    intro u i; fin_cases i
    · simp [cascadedGDef_def]
    · exact fun v ↦ (hJ1 u v).differentiableAt
  have hStrictLT :
      ∀ u v (i j : Fin 2), i ≤ j → (varConstraintJacobian (cascadedGDef u) v)ᵀ i j = 0 := by
    intro u v i j hij; fin_cases i <;> fin_cases j
    · simp [cascadedGDef_def]
    · simp [cascadedGDef_def]
    · exact absurd hij (by decide)
    · simp [(hJ1 u v).fderiv]
  have hSubDiag : ∀ u (v : Fin 2 → ℝ), (varConstraintJacobian (cascadedGDef u) v)ᵀ 1 0 = 2 * v 0 :=
    fun u v ↦ by simp [(hJ1 u v).fderiv]
  have hSmooth : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ cascadedGDef p.1 p.2) := by
    have hu0 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
      (contDiff_pi.mp contDiff_fst) 0
    have hv0 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
      (contDiff_pi.mp contDiff_snd) 0
    refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (contDiff_const.mul hu0).add contDiff_const
    · exact (hu0.pow 2).add (hv0.pow 2)
  have hFormula : ∀ u : Fin 1 → ℝ,
      semilinearElimMap cascadedGDef u = ![2 * u 0 + 1, (u 0) ^ 2 + (2 * u 0 + 1) ^ 2] := by
    intro u
    have hfp := semilinearElimMap_eq_gDef hDiff hStrictLT u
    have h0 : semilinearElimMap cascadedGDef u 0 = 2 * u 0 + 1 := by
      simpa [cascadedGDef_def] using congrFun hfp 0
    have h1 : semilinearElimMap cascadedGDef u 1 = (u 0) ^ 2 + (2 * u 0 + 1) ^ 2 := by
      simpa [cascadedGDef_def, h0] using congrFun hfp 1
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hCount : cascadedNLP.numAddedIneq = 4 := by
    have hL : cascadedNLP.activeLowerIndices = Finset.univ := by
      ext i; fin_cases i <;> simp [PartitionedNLP.activeLowerIndices_def, cascadedNLP]
    have hU : cascadedNLP.activeUpperIndices = Finset.univ := by
      ext i; fin_cases i <;> simp [PartitionedNLP.activeUpperIndices_def, cascadedNLP]
    simp [PartitionedNLP.numAddedIneq, hL, hU]
  let uStar : Fin 1 → ℝ := ![0]
  let vStar : Fin 2 → ℝ := ![1, 1]
  have hFeas : cascadedNLP.IsFeasible (uStar, vStar) := by
    refine ⟨rfl, ?_, le_rfl, withinBounds_bot_top _, ?_⟩
    · change semilinearConstraint cascadedGDef uStar vStar = 0
      rw [semilinearConstraint_eq_zero_iff hDiff hStrictLT, hFormula]
      ext i; fin_cases i <;> norm_num [uStar, vStar]
    · change WithinBounds (fun i ↦ (![(-10 : ℝ), 0] i : EReal))
        (fun i ↦ (![(10 : ℝ), 20] i : EReal)) vStar
      rw [withinBounds_coe_iff]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num [vStar],
        fun i ↦ by fin_cases i <;> norm_num [vStar]⟩
  have hMin : cascadedNLP.IsGlobalMinimizer (uStar, vStar) := by
    refine ⟨hFeas, fun q _ ↦ ?_⟩
    change cascadedNLP.obj uStar vStar ≤ cascadedNLP.obj q.1 q.2
    have h0 : cascadedNLP.obj uStar vStar = 0 := by norm_num [cascadedNLP, uStar, vStar]
    rw [h0]; simp only [cascadedNLP]; positivity
  have hRedMin :
      (cascadedNLP.toReducedSpaceNLP (semilinearElimMap cascadedGDef)).IsGlobalMinimizer uStar :=
    ((cascadedNLP.semilinear_isGlobalMinimizer_iff rfl hDiff hStrictLT uStar vStar).mp hMin).1
  exact ⟨hDiff, hStrictLT, hSubDiag, hSmooth, hFormula, hCount, hMin, hRedMin,
    hRedMin.isLocalMinimizer⟩

end ConcreteWitnesses

end Papers.arxiv_2502_13869
