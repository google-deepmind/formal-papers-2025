module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.SystemAndConstraints
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Prediction-Based Terminal Constraint Set and Algorithm 1

This module formalizes the prediction-based terminal constraint set construction and Algorithm 1
finite-termination theory from Amiri and Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing
Robust-to-Early Termination Model Predictive Control*, `arXiv:2507.00863`, Section 3.6):

- Closed-loop predicted state and input trajectories `predTermState` and `predTermInput` under the
  terminal feedback law $\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$, together
  with steady-state error contraction `predTermState_sub_steadyState` and one-step time-shift
  identities `predTermState_shift` and `predTermInput_shift`.
- The finite-horizon prediction terminal set `predTerminalSet`
  ($\Omega_{\mathrm{pred}}(\omega^\ast)$) and infinite-horizon maximal output admissible set
  `maximalOutputAdmissibleSet` ($\mathcal{O}_\infty$) over extended-real boxes and constrained to
  the target reference `q.2 = r`.
- Extended-real inequality residuals `boxUpperResidual` / `boxLowerResidual`, constraint count
  `algo1ConstraintCount` ($2(n + p)$), constraint functions `algo1ConstraintFun`
  ($\Phi_i(\phi \mid x)$), termination predicate `IsAlgo1TerminatedAt`, and `WithTop ℝ`
  supremum characterization `algo1SupVal` ($J_i^\ast = \sup \Phi_i(\phi + 1 \mid x)$).
- Exact equivalence `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`, positive
  invariance `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`, finite termination
  `exists_isAlgo1TerminatedAt_of_isSchurStable` over extended-real boxes (where every coordinate is
  either unconstrained `(-Inf, Inf)` or finite two-sided), and Kalman observability rank check
  `isObservable_output_iff_kalmanRank`.

## Main declarations

- `predTermState`, `predTermInput`, `printedPredTermInput`, `predTermInput_eq_terminalControl`,
  `predTermState_step`, `predTermState_shift`, `predTermInput_shift`,
  `predTermState_sub_steadyState`.
- `predTerminalSet`, `maximalOutputAdmissibleSet`,
  `maximalOutputAdmissibleSet_subset_predTerminalSet`.
- `boxUpperResidual`, `boxLowerResidual`, `algo1ConstraintCount`, `algo1ConstraintFun`,
  `algo1ConstraintFun_nonpos_iff`, `IsAlgo1TerminatedAt`, `algo1SupVal`,
  `isAlgo1TerminatedAt_iff_forall_algo1SupVal_nonpos`,
  `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`,
  `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`,
  `exists_isAlgo1TerminatedAt_of_isSchurStable`, `isObservable_output_iff_kalmanRank`.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

section PredictionTerminalSet

/-- Closed-loop predicted state trajectory $\tilde{x}(\omega \mid x)$ under the terminal control
law $\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$. -/
@[expose] def predTermState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) : ℕ → n → ℝ
  | 0 => x
  | ω + 1 =>
    (sys.A + sys.B * K) ^ (ω + 1) *ᵥ x +
      ∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))

/-- Closed-form power-and-sum representation of `predTermState` for every step `ω : ℕ`. -/
theorem predTermState_eq_pow_add_sum {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω =
      (sys.A + sys.B * K) ^ ω *ᵥ x +
        ∑ j ∈ Finset.range ω,
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := by
  cases ω with
  | zero =>
    have h0 : predTermState sys K xr ur x 0 = x := rfl
    simp [h0]
  | succ ω =>
    exact (rfl : predTermState sys K xr ur x (ω + 1) = _)

/-- Function-level characterization of `predTermState`. -/
theorem predTermState_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermState sys K xr ur x = fun ω ↦
      (sys.A + sys.B * K) ^ ω *ᵥ x +
        ∑ j ∈ Finset.range ω,
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) :=
  funext (predTermState_eq_pow_add_sum sys K xr ur x)

/-- At step `0`, `predTermState sys K xr ur x 0` equals `x`. -/
@[simp, grind =]
lemma predTermState_zero {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermState sys K xr ur x 0 = x := rfl

/-- Step-`ω + 1` evaluation of `predTermState`. -/
@[simp, grind =]
lemma predTermState_succ {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      (sys.A + sys.B * K) ^ (ω + 1) *ᵥ x +
        ∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := rfl

/-- Closed-loop predicted control input sequence $\tilde{u}(\omega \mid x)$ under
$\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$. -/
@[expose] def predTermInput {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) : ℕ → p → ℝ
  | 0 => K *ᵥ (x - xr) + ur
  | ω + 1 =>
    K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
      K *ᵥ (∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
      (ur - K *ᵥ xr)

/-- Function-level characterization of `predTermInput`. -/
theorem predTermInput_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermInput sys K xr ur x =
      Nat.rec (K *ᵥ (x - xr) + ur) fun ω _ ↦
        K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
          K *ᵥ (∑ j ∈ Finset.range (ω + 1),
            (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
          (ur - K *ᵥ xr) := by
  funext ω
  cases ω with
  | zero => exact (rfl : predTermInput sys K xr ur x 0 = _)
  | succ ω => exact (rfl : predTermInput sys K xr ur x (ω + 1) = _)

/-- At step `0`, `predTermInput sys K xr ur x 0` equals `K *ᵥ (x - xr) + ur`. -/
@[simp, grind =]
lemma predTermInput_zero {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermInput sys K xr ur x 0 = K *ᵥ (x - xr) + ur := rfl

/-- Step-`ω + 1` evaluation of `predTermInput`. -/
@[simp, grind =]
lemma predTermInput_succ {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x (ω + 1) =
      K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
        K *ᵥ (∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
        (ur - K *ᵥ xr) := rfl

/-- Exact terminal feedback law identity: for every `ω : ℕ`,
`predTermInput sys K xr ur x ω = ur + K *ᵥ (predTermState sys K xr ur x ω - xr)`. -/
theorem predTermInput_eq_terminalControl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x ω = ur + K *ᵥ (predTermState sys K xr ur x ω - xr) := by
  cases ω with
  | zero =>
    rw [predTermInput_zero sys, predTermState_zero sys, add_comm]
  | succ ω =>
    rw [predTermInput_succ sys, predTermState_succ sys, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel

/-- One-step closed-loop dynamics recurrence for `predTermState`. -/
theorem predTermState_step {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      sys.A *ᵥ predTermState sys K xr ur x ω +
        sys.B *ᵥ (ur + K *ᵥ (predTermState sys K xr ur x ω - xr)) := by
  let Acl : Matrix n n ℝ := sys.A + sys.B * K
  let v : n → ℝ := sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)
  have hcl : ∀ z : n → ℝ,
      sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr)) = Acl *ᵥ z + v := by
    intro z
    dsimp only [Acl, v]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hcl, predTermState_eq_pow_add_sum sys K xr ur x ω, predTermState_succ]
  change Acl ^ (ω + 1) *ᵥ x + ∑ j ∈ Finset.range (ω + 1), Acl ^ j *ᵥ v =
    Acl *ᵥ (Acl ^ ω *ᵥ x + ∑ j ∈ Finset.range ω, Acl ^ j *ᵥ v) + v
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
    show Acl *ᵥ ∑ j ∈ Finset.range ω, Acl ^ j *ᵥ v =
      ∑ j ∈ Finset.range ω, Acl *ᵥ (Acl ^ j *ᵥ v) from map_sum Acl.mulVecLin _ _,
    Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
  have hsum :
      (∑ j ∈ Finset.range ω, Acl ^ (j + 1) *ᵥ v) =
        ∑ j ∈ Finset.range ω, Acl *ᵥ (Acl ^ j *ᵥ v) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Matrix.mulVec_mulVec]
  rw [hsum]
  abel

/-- One-step time-shift identity for `predTermState`. -/
theorem predTermState_shift {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      predTermState sys K xr ur (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) ω := by
  induction ω with
  | zero => rw [predTermState_zero, predTermState_step, predTermState_zero]
  | succ ω ih => rw [predTermState_step sys K xr ur x (ω + 1), ih, predTermState_step]

/-- One-step time-shift identity for `predTermInput`. -/
theorem predTermInput_shift {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x (ω + 1) =
      predTermInput sys K xr ur (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) ω := by
  rw [predTermInput_eq_terminalControl, predTermInput_eq_terminalControl, predTermState_shift]

lemma closedLoop_sub_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (z : n → ℝ) :
    (sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr))) - xr =
      (sys.A + sys.B * K) *ᵥ (z - xr) := by
  have hxeq : xr = sys.A *ᵥ xr + sys.B *ᵥ ur := (isSteadyState_iff.mp hss).1
  nth_rw 2 [hxeq]
  simp only [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- Closed-loop error contraction identity at a steady-state configuration `(xr, ur)`:
$\tilde{x}(\omega \mid x) - \bar{\mathbf{x}}_r = (A + BK)^\omega (x - \bar{\mathbf{x}}_r)$. -/
theorem predTermState_sub_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω - xr = (sys.A + sys.B * K) ^ ω *ᵥ (x - xr) := by
  induction ω with
  | zero => simp [predTermState_zero]
  | succ ω ih =>
    rw [predTermState_step, closedLoop_sub_steadyState hss (predTermState sys K xr ur x ω), ih,
      pow_succ', Matrix.mulVec_mulVec]

/-- At the steady state `xr`, `predTermState sys K xr ur xr ω = xr` for all `ω : ℕ`. -/
theorem predTermState_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (ω : ℕ) :
    predTermState sys K xr ur xr ω = xr := by
  have hsub := predTermState_sub_steadyState (K := K) hss xr ω
  rw [sub_self, Matrix.mulVec_zero, sub_eq_zero] at hsub
  exact hsub

/-- At the steady state `xr`, `predTermInput sys K xr ur xr ω = ur` for all `ω : ℕ`. -/
theorem predTermInput_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (ω : ℕ) :
    predTermInput sys K xr ur xr ω = ur := by
  rw [predTermInput_eq_terminalControl, predTermState_steadyState K hss ω,
    sub_self, Matrix.mulVec_zero, add_zero]

/-- Literal printed expression for $\hat{u}(\omega \mid x)$ in the square-dimension case $n = p$,
with trailing term $+(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r)$ for $\omega \ge 1$. -/
@[expose] def printedPredTermInput {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) : ℕ → n → ℝ
  | 0 => K *ᵥ (x - xr) + ur
  | ω + 1 =>
    K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
      K *ᵥ (∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
      (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))

/-- At step `0`, `printedPredTermInput sys K xr ur x 0` equals `K *ᵥ (x - xr) + ur`. -/
@[simp, grind =]
lemma printedPredTermInput_zero {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) :
    printedPredTermInput sys K xr ur x 0 = K *ᵥ (x - xr) + ur := rfl

/-- Step-`ω + 1` evaluation of `printedPredTermInput`. -/
@[simp, grind =]
lemma printedPredTermInput_succ {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    printedPredTermInput sys K xr ur x (ω + 1) =
      K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
        K *ᵥ (∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
        (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := rfl

/-- Counterexample showing that `printedPredTermInput` fails both steady-state consistency and
input box feasibility on a controllable, observable, Schur-stable 1-state system with interior
steady state `(xr, ur)`. -/
theorem printedPredTermInput_steadyState_counterexample :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1))
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (uMin uMax : Fin 1 → ℝ) (r xr ur : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      IsSteadyState sys r xr ur ∧
      ur ∈ interior (inputBox uMin uMax) ∧
      predTermInput sys K xr ur xr 1 ∈ inputBox uMin uMax ∧
      printedPredTermInput sys K xr ur xr 1 ≠ ur ∧
      printedPredTermInput sys K xr ur xr 1 ∉ inputBox uMin uMax := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1) :=
    { A := 0
      B := !![2]
      C := 1
      D := 0 }
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let uMin : Fin 1 → ℝ := ![-3 / 2]
  let uMax : Fin 1 → ℝ := ![3 / 2]
  let r : Fin 1 → ℝ := ![2]
  let xr : Fin 1 → ℝ := ![2]
  let ur : Fin 1 → ℝ := ![1]
  have hss : IsSteadyState sys r xr ur := by
    rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  refine ⟨sys, K, uMin, uMax, r, xr, ur, ?_, ?_, ?_, hss, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hB : sys.B *ᵥ ![(1 / 2 : ℝ) * x 0] = x := by
      ext i
      fin_cases i
      simp [sys, Matrix.mulVec, dotProduct]
    rw [← hB]
    exact Matrix.mulVec_mem_reachableSubmodule sys.A sys.B _
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    ext i
    fin_cases i
    simpa [sys] using congrFun (hx 0) 0
  · simpa [sys, K] using (Matrix.isSchurStable_zero (n := Fin 1))
  · rw [mem_interior_inputBox_iff]
    intro i
    fin_cases i
    norm_num [uMin, uMax, ur]
  · rw [predTermInput_steadyState K hss 1, mem_inputBox_iff]
    intro i
    fin_cases i
    norm_num [uMin, uMax, ur]
  · intro heq
    have h0 := congrFun heq 0
    simp [printedPredTermInput, sys, K, xr, ur] at h0
  · intro hmem
    have h0 := (mem_inputBox_iff.mp hmem 0).2
    simp [printedPredTermInput, sys, K, xr, ur, uMax] at h0
    norm_num at h0

/-- Finite-horizon prediction-based terminal constraint set
$\Omega_{\mathrm{pred}}(\omega^\ast) = \{(x, r) : \tilde{x}(\omega \mid x) \in \mathcal{X},\;
\tilde{u}(\omega \mid x) \in \mathcal{U},\; \omega = 0, \dots, \omega^\ast\}$. -/
@[expose] def predTerminalSet {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    q.2 = r ∧
    ∀ ω ≤ ωStar,
      predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
        predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax}

/-- Definitional unfolding of `predTerminalSet`. -/
theorem predTerminalSet_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) :
    predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar =
      {q : (n → ℝ) × (m → ℝ) |
        q.2 = r ∧
        ∀ ω ≤ ωStar,
          predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
            predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax} := rfl

/-- Membership characterization for `predTerminalSet`. -/
@[simp, grind =]
lemma mem_predTerminalSet_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar ↔
      q.2 = r ∧
      ∀ ω ≤ ωStar,
        predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
          predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax := Iff.rfl

/-- Infinite-horizon maximal output admissible set
$\mathcal{O}_\infty = \{(x, r) : \tilde{x}(\omega \mid x) \in \mathcal{X},\;
\tilde{u}(\omega \mid x) \in \mathcal{U},\; \forall \omega \in \mathbb{N}\}$. -/
@[expose] def maximalOutputAdmissibleSet {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    q.2 = r ∧
    ∀ ω : ℕ,
      predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
        predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax}

/-- Definitional unfolding of `maximalOutputAdmissibleSet`. -/
theorem maximalOutputAdmissibleSet_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) :
    maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur =
      {q : (n → ℝ) × (m → ℝ) |
        q.2 = r ∧
        ∀ ω : ℕ,
          predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
            predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax} := rfl

/-- Membership characterization for `maximalOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_maximalOutputAdmissibleSet_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur ↔
      q.2 = r ∧
      ∀ ω : ℕ,
        predTermState sys K xr ur q.1 ω ∈ extendedStateBox xMin xMax ∧
          predTermInput sys K xr ur q.1 ω ∈ extendedInputBox uMin uMax := Iff.rfl

/-- For every horizon `ωStar : ℕ`, `maximalOutputAdmissibleSet` is contained in
`predTerminalSet ... ωStar`. -/
theorem maximalOutputAdmissibleSet_subset_predTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) :
    maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar :=
  fun _ ⟨hr, hq⟩ ↦ ⟨hr, fun ω _ ↦ hq ω⟩

/-- Antitonicity of `predTerminalSet` with respect to the horizon `ωStar`. -/
theorem predTerminalSet_antitone {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) :
    Antitone (predTerminalSet sys K xMin xMax uMin uMax r xr ur) :=
  fun _ _ hle _ ⟨hr, hq⟩ ↦ ⟨hr, fun ω hω ↦ hq ω (hω.trans hle)⟩

/-- Total number of inequality constraints $2(n + p)$ at each prediction step in Algorithm 1. -/
@[expose] def algo1ConstraintCount (n p : Type*) [Fintype n] [Fintype p] : ℕ :=
  2 * (Fintype.card n + Fintype.card p)

/-- Definitional unfolding of `algo1ConstraintCount`. -/
theorem algo1ConstraintCount_def (n p : Type*) [Fintype n] [Fintype p] :
    algo1ConstraintCount n p = 2 * (Fintype.card n + Fintype.card p) := rfl

/-- The sum index type `(n ⊕ n) ⊕ (p ⊕ p)` has cardinality `algo1ConstraintCount n p`. -/
theorem card_sum_sum_eq_algo1ConstraintCount (n p : Type*) [Fintype n] [Fintype p] :
    Fintype.card ((n ⊕ n) ⊕ (p ⊕ p)) = algo1ConstraintCount n p := by
  simp only [Fintype.card_sum, algo1ConstraintCount]
  ring

/-- Scalar residual for an extended-real upper bound `(v : EReal) ≤ b`: returns `-1` when `b = ⊤`,
`1` when `b = ⊥`, and `v - c` when `b = (c : ℝ)`. -/
@[expose] def boxUpperResidual (b : EReal) (v : ℝ) : ℝ :=
  match b with
  | ⊤ => -1
  | ⊥ => 1
  | (c : ℝ) => v - c

/-- Scalar residual for an extended-real lower bound `a ≤ (v : EReal)`: returns `-1` when `a = ⊥`,
`1` when `a = ⊤`, and `c - v` when `a = (c : ℝ)`. -/
@[expose] def boxLowerResidual (a : EReal) (v : ℝ) : ℝ :=
  match a with
  | ⊥ => -1
  | ⊤ => 1
  | (c : ℝ) => c - v

@[simp, grind =]
lemma boxUpperResidual_coe (c v : ℝ) : boxUpperResidual (c : EReal) v = v - c := rfl

@[simp, grind =]
lemma boxLowerResidual_coe (c v : ℝ) : boxLowerResidual (c : EReal) v = c - v := rfl

lemma boxUpperResidual_nonpos_iff (b : EReal) (v : ℝ) :
    boxUpperResidual b v ≤ 0 ↔ (v : EReal) ≤ b := by
  cases b with
  | top =>
    change (-1 : ℝ) ≤ 0 ↔ (v : EReal) ≤ ⊤
    simp
  | bot =>
    change (1 : ℝ) ≤ 0 ↔ (v : EReal) ≤ ⊥
    exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (not_le.mpr (EReal.bot_lt_coe v))⟩
  | coe c =>
    change v - c ≤ 0 ↔ (v : EReal) ≤ (c : EReal)
    rw [sub_nonpos, EReal.coe_le_coe_iff]

lemma boxLowerResidual_nonpos_iff (a : EReal) (v : ℝ) :
    boxLowerResidual a v ≤ 0 ↔ a ≤ (v : EReal) := by
  cases a with
  | bot =>
    change (-1 : ℝ) ≤ 0 ↔ ⊥ ≤ (v : EReal)
    simp
  | top =>
    change (1 : ℝ) ≤ 0 ↔ ⊤ ≤ (v : EReal)
    exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (not_le.mpr (EReal.coe_lt_top v))⟩
  | coe c =>
    change c - v ≤ 0 ↔ (c : EReal) ≤ (v : EReal)
    rw [sub_nonpos, EReal.coe_le_coe_iff]

/-- Inequality constraint function $\Phi_i(\phi \mid x)$ in Algorithm 1 indexed by
`idx : (n ⊕ n) ⊕ (p ⊕ p)` for extended-real box bounds `xMin xMax : n → EReal` and
`uMin uMax : p → EReal`. -/
@[expose] def algo1ConstraintFun {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) :
    (n ⊕ n) ⊕ (p ⊕ p) → ℕ → (n → ℝ) → ℝ
  | Sum.inl (Sum.inl i), φ, x => boxUpperResidual (xMax i) (predTermState sys K xr ur x φ i)
  | Sum.inl (Sum.inr i), φ, x => boxLowerResidual (xMin i) (predTermState sys K xr ur x φ i)
  | Sum.inr (Sum.inl j), φ, x => boxUpperResidual (uMax j) (predTermInput sys K xr ur x φ j)
  | Sum.inr (Sum.inr j), φ, x => boxLowerResidual (uMin j) (predTermInput sys K xr ur x φ j)

/-- Evaluation of `algo1ConstraintFun` on upper state index `Sum.inl (Sum.inl i)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inl_inl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) φ x =
      boxUpperResidual (xMax i) (predTermState sys K xr ur x φ i) := rfl

/-- Evaluation of `algo1ConstraintFun` on lower state index `Sum.inl (Sum.inr i)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inl_inr {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) φ x =
      boxLowerResidual (xMin i) (predTermState sys K xr ur x φ i) := rfl

/-- Evaluation of `algo1ConstraintFun` on upper input index `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inr_inl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) φ x =
      boxUpperResidual (uMax j) (predTermInput sys K xr ur x φ j) := rfl

/-- Evaluation of `algo1ConstraintFun` on lower input index `Sum.inr (Sum.inr j)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inr_inr {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) φ x =
      boxLowerResidual (uMin j) (predTermInput sys K xr ur x φ j) := rfl

/-- Equivalence between `∀ idx, algo1ConstraintFun ... idx φ x ≤ 0` and extended-real box
feasibility of the step-`φ` predicted state and control input. -/
theorem algo1ConstraintFun_nonpos_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) (φ : ℕ) :
    (∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx φ x ≤ 0) ↔
      predTermState sys K xr ur x φ ∈ extendedStateBox xMin xMax ∧
        predTermInput sys K xr ur x φ ∈ extendedInputBox uMin uMax := by
  rw [mem_extendedStateBox_iff, mem_extendedInputBox_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨(boxLowerResidual_nonpos_iff _ _).mp (h (Sum.inl (Sum.inr i))),
        (boxUpperResidual_nonpos_iff _ _).mp (h (Sum.inl (Sum.inl i)))⟩
    · exact ⟨(boxLowerResidual_nonpos_iff _ _).mp (h (Sum.inr (Sum.inr j))),
        (boxUpperResidual_nonpos_iff _ _).mp (h (Sum.inr (Sum.inl j)))⟩
  · rintro ⟨hx, hu⟩ ((i | i) | (j | j))
    · exact (boxUpperResidual_nonpos_iff _ _).mpr (hx i).2
    · exact (boxLowerResidual_nonpos_iff _ _).mpr (hx i).1
    · exact (boxUpperResidual_nonpos_iff _ _).mpr (hu j).2
    · exact (boxLowerResidual_nonpos_iff _ _).mpr (hu j).1

/-- Termination predicate for Algorithm 1 at horizon index `φ`: every initial state `x`
satisfying $\Phi_i(q \mid x) \le 0$ for all $i$ and $0 \le q \le \phi$ automatically satisfies
$\Phi_i(\phi + 1 \mid x) \le 0$ for all $i$. -/
@[expose] def IsAlgo1TerminatedAt {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) : Prop :=
  ∀ x : n → ℝ,
    (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
      ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0

/-- Definitional unfolding of `IsAlgo1TerminatedAt`. -/
theorem isAlgo1TerminatedAt_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ =
      (∀ x : n → ℝ,
        (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
          ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0) := rfl

/-- Characterization of `IsAlgo1TerminatedAt`. -/
@[simp, grind =]
lemma isAlgo1TerminatedAt_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {xr : n → ℝ} {ur : p → ℝ} {φ : ℕ} :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ ↔
      ∀ x : n → ℝ,
        (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
          ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0 := Iff.rfl

/-- Supremum objective value $J_i^\ast$ at step `φ` for constraint `idx` in Algorithm 1 in
`WithTop ℝ` (returning `⊤` if the feasible slice of $\Phi_i(\phi + 1 \mid x)$ is unbounded
above). -/
@[expose] noncomputable def algo1SupVal {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) (idx : (n ⊕ n) ⊕ (p ⊕ p)) : WithTop ℝ :=
  let S : Set ℝ := {v : ℝ | ∃ x : n → ℝ,
    (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q x ≤ 0) ∧
      v = algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x}
  @ite (WithTop ℝ) (BddAbove S) (Classical.propDecidable _) ((sSup S : ℝ) : WithTop ℝ) ⊤

/-- Definitional unfolding of `algo1SupVal`. -/
theorem algo1SupVal_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) (idx : (n ⊕ n) ⊕ (p ⊕ p)) :
    algo1SupVal sys K xMin xMax uMin uMax xr ur φ idx =
      let S : Set ℝ := {v : ℝ | ∃ x : n → ℝ,
        (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q x ≤ 0) ∧
          v = algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x}
      @ite (WithTop ℝ) (BddAbove S) (Classical.propDecidable _)
        ((sSup S : ℝ) : WithTop ℝ) ⊤ := rfl

/-- Exact equivalence between Algorithm 1 termination at `φ` and nonpositivity of all supremum
objective values `algo1SupVal ... φ idx ≤ 0`. -/
theorem isAlgo1TerminatedAt_iff_forall_algo1SupVal_nonpos
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ ↔
      ∀ idx, algo1SupVal sys K xMin xMax uMin uMax xr ur φ idx ≤ 0 := by
  rw [isAlgo1TerminatedAt_iff]
  constructor
  · intro h idx
    rw [algo1SupVal_def]
    dsimp only
    have hbdd : BddAbove {v : ℝ | ∃ x : n → ℝ,
        (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q x ≤ 0) ∧
          v = algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x} :=
      ⟨0, by rintro v ⟨x, hx, rfl⟩; exact h x hx idx⟩
    split_ifs
    · rw [← WithTop.coe_zero, WithTop.coe_le_coe]
      refine Real.sSup_le ?_ le_rfl
      rintro v ⟨x, hx, rfl⟩
      exact h x hx idx
  · intro h x hx idx
    have hidx := h idx
    rw [algo1SupVal_def] at hidx
    dsimp only at hidx
    split_ifs at hidx with hbdd
    · rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hidx
      exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hidx
    · exact absurd hidx (by simp)

private lemma predTermState_eq_iterate {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω =
      (fun z : n → ℝ ↦ sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr)))^[ω] x := by
  induction ω generalizing x with
  | zero => rfl
  | succ ω ih => rw [predTermState_shift, ih, ← Function.iterate_succ_apply]

lemma mem_maximalOutputAdmissibleSet_of_invariant
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {S : Set (n → ℝ)}
    (hbox : ∀ x ∈ S,
      x ∈ extendedStateBox xMin xMax ∧ ur + K *ᵥ (x - xr) ∈ extendedInputBox uMin uMax)
    (hstep : ∀ x ∈ S, sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)) ∈ S)
    {x : n → ℝ} (hx : x ∈ S) :
    (x, r) ∈ maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur := by
  rw [mem_maximalOutputAdmissibleSet_iff]
  refine ⟨rfl, fun ω ↦ ?_⟩
  let f : (n → ℝ) → (n → ℝ) := fun z ↦ sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr))
  have horbit : ∀ k : ℕ, f^[k] x ∈ S := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hmem := hbox (f^[ω] x) (horbit ω)
  rw [← predTermState_eq_iterate sys K xr ur x ω] at hmem
  rw [predTermInput_eq_terminalControl]
  exact hmem

private lemma predTerminalSet_step_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar)
    {x : n → ℝ}
    (hx : (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) :
    (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)), r) ∈
      predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar := by
  rw [mem_predTerminalSet_iff] at hx ⊢
  refine ⟨rfl, fun q hq ↦ ?_⟩
  have hnext :
      predTermState sys K xr ur x (ωStar + 1) ∈ extendedStateBox xMin xMax ∧
        predTermInput sys K xr ur x (ωStar + 1) ∈ extendedInputBox uMin uMax := by
    rw [← algo1ConstraintFun_nonpos_iff]
    refine (isAlgo1TerminatedAt_iff.mp hTerm) x fun idx k hk ↦ ?_
    exact (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x k).mpr (hx.2 k hk) idx
  rw [← predTermState_shift, ← predTermInput_shift]
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact hnext
  · exact hx.2 (q + 1) hlt

/-- **Positive invariance of the prediction-based terminal constraint set**: once Algorithm 1
terminates at `ωStar`, `{x | (x, r) ∈ predTerminalSet ... ωStar}` is positive invariant under
`x ↦ A x + B (ur + K (x - xr))` inside `extendedStateBox xMin xMax`, and every state in the slice
satisfies the terminal extended input box constraint. -/
theorem isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar) :
    Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)))
        (extendedStateBox xMin xMax)
        {x | (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar} ∧
      ∀ x, (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar →
        ur + K *ᵥ (x - xr) ∈ extendedInputBox uMin uMax := by
  refine ⟨Dynamics.isPositiveInvariantSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have h0 := (mem_predTerminalSet_iff.mp hx).2 0 (Nat.zero_le ωStar)
    simpa [predTermState_zero] using h0.1
  · intro x hx
    exact predTerminalSet_step_of_isAlgo1TerminatedAt hTerm hx
  · intro x hx
    have h0 := (mem_predTerminalSet_iff.mp hx).2 0 (Nat.zero_le ωStar)
    simpa [predTermInput_zero, add_comm] using h0.2

/-- **Exactness of Algorithm 1 termination**: whenever `IsAlgo1TerminatedAt ... ωStar` holds,
`predTerminalSet ... ωStar` coincides with `maximalOutputAdmissibleSet` ($\mathcal{O}_\infty$). -/
theorem predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar) :
    predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar =
      maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur := by
  refine Set.Subset.antisymm ?_
    (maximalOutputAdmissibleSet_subset_predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar)
  rintro ⟨x, r'⟩ hx
  have hr : r' = r := (mem_predTerminalSet_iff.mp hx).1
  subst hr
  have hinv := isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt (r := r') hTerm
  exact mem_maximalOutputAdmissibleSet_of_invariant
    (fun z hz ↦ ⟨hinv.1.subset hz, hinv.2 z hz⟩)
    (fun z hz ↦ hinv.1.mapsTo hz) hx

private lemma exists_nat_finset_sum_mul_lt {ι : Type*} (s : Finset ι)
    {a : ι → ℕ → ℝ} (ha : ∀ k ∈ s, Tendsto (fun ω : ℕ ↦ a k ω) atTop (𝓝 0))
    (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ω ≥ N, ∑ k ∈ s, |a k ω| * b k < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  | insert k s hks ih =>
    obtain ⟨N₁, hN₁⟩ :=
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)) (ε := ε / 2) (half_pos hε)
    have hterm : Tendsto (fun ω : ℕ ↦ |a k ω| * b k) atTop (𝓝 0) := by
      simpa using ((ha k (Finset.mem_insert_self k s)).abs).mul_const (b k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hterm (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun ω hω ↦ ?_⟩
    rw [Finset.sum_insert hks]
    have h1 : ∑ j ∈ s, |a j ω| * b j < ε / 2 := hN₁ ω ((le_max_left N₁ N₂).trans hω)
    have h2 : |a k ω| * b k < ε / 2 := by
      have hd := hN₂ ω ((le_max_right N₁ N₂).trans hω)
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    linarith

private lemma exists_nat_sum_mul_lt_of_tendsto_zero {ι : Type*} [Fintype ι]
    {a : ι → ℕ → ℝ} (ha : ∀ k, Tendsto (fun ω : ℕ ↦ a k ω) atTop (𝓝 0))
    (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ω ≥ N, ∑ k : ι, |a k ω| * b k < ε :=
  exists_nat_finset_sum_mul_lt Finset.univ (fun k _ ↦ ha k) b hε

private lemma matrix_pow_mulVec_mem_span_lt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) (ω : ℕ) :
    M ^ ω *ᵥ v ∈
      Submodule.span ℝ (Set.range fun q : Fin (Fintype.card n) ↦ M ^ q.1 *ᵥ v) := by
  let d := Fintype.card n
  let W : Submodule ℝ (n → ℝ) :=
    Submodule.span ℝ (Set.range fun q : Fin d ↦ M ^ q.1 *ᵥ v)
  have hMd : M ^ d *ᵥ v ∈ W := by
    have hdeg : M.charpoly.natDegree = d := M.charpoly_natDegree_eq_dim
    have hmonic : M.charpoly.Monic := M.charpoly_monic
    have hpoly : M.charpoly =
        (∑ k ∈ Finset.range d, Polynomial.C (M.charpoly.coeff k) * Polynomial.X ^ k) +
          Polynomial.X ^ d := by
      have hc : M.charpoly.coeff d = 1 := hdeg ▸ hmonic.coeff_natDegree
      have hsum := Polynomial.as_sum_range_C_mul_X_pow M.charpoly
      rw [hdeg, Finset.sum_range_succ, hc, map_one, one_mul] at hsum
      exact hsum
    have haeval : (∑ k ∈ Finset.range d, M.charpoly.coeff k • M ^ k) + M ^ d = 0 := by
      have h0 := Matrix.aeval_self_charpoly M
      rw [hpoly, map_add, map_sum, map_pow, Polynomial.aeval_X] at h0
      simpa [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h0
    have hMd_eq : M ^ d = - ∑ k ∈ Finset.range d, M.charpoly.coeff k • M ^ k :=
      eq_neg_of_add_eq_zero_right haeval
    have hvec : M ^ d *ᵥ v = - ∑ k : Fin d, M.charpoly.coeff k.1 • (M ^ k.1 *ᵥ v) := by
      rw [hMd_eq, Matrix.neg_mulVec,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ M.charpoly.coeff k • M ^ k)]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [hvec]
    exact W.neg_mem (W.sum_mem fun k _ ↦ W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
  have hinv : ∀ w ∈ W, M *ᵥ w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨q, rfl⟩
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hq : q.1 + 1 < d
      · exact Submodule.subset_span ⟨⟨q.1 + 1, hq⟩, rfl⟩
      · have hqd : q.1 + 1 = d := by omega
        rw [hqd]
        exact hMd
    | zero => rw [Matrix.mulVec_zero]; exact W.zero_mem
    | add _ _ _ _ ha hb => rw [Matrix.mulVec_add]; exact W.add_mem ha hb
    | smul a _ _ ha => rw [Matrix.mulVec_smul]; exact W.smul_mem a ha
  induction ω with
  | zero =>
    by_cases hd0 : d = 0
    · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hd0
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
    · have h0d : 0 < d := Nat.pos_of_ne_zero hd0
      have h0mem : M ^ 0 *ᵥ v ∈ Set.range fun q : Fin d ↦ M ^ q.1 *ᵥ v := ⟨⟨0, h0d⟩, rfl⟩
      exact Submodule.subset_span h0mem
  | succ ω ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hinv _ ih

/-- **Finite termination of Algorithm 1 over extended-real boxes**: whenever
`(sys.A + sys.B * K).IsSchurStable`, `(xr, ur)` is a steady-state pair lying strictly in
`interior (extendedStateBox xMin xMax) × interior (extendedInputBox uMin uMax)`, and every
coordinate is either unconstrained (`⊥` and `⊤`) or bounded on both sides (`≠ ⊥` and `≠ ⊤`),
Algorithm 1 terminates at some finite horizon `ωStar : ℕ`. -/
theorem exists_isAlgo1TerminatedAt_of_isSchurStable
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hSchur : (sys.A + sys.B * K).IsSchurStable)
    (hxr : xr ∈ interior (extendedStateBox xMin xMax))
    (hur : ur ∈ interior (extendedInputBox uMin uMax))
    (hxBounds : ∀ i, (xMin i = ⊥ ∧ xMax i = ⊤) ∨ (xMin i ≠ ⊥ ∧ xMax i ≠ ⊤))
    (huBounds : ∀ j, (uMin j = ⊥ ∧ uMax j = ⊤) ∨ (uMin j ≠ ⊥ ∧ uMax j ≠ ⊤)) :
    ∃ ωStar : ℕ, IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar := by
  classical
  let Acl : Matrix n n ℝ := sys.A + sys.B * K
  let d : ℕ := Fintype.card n
  by_cases hd0 : d = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hd0
    refine ⟨0, isAlgo1TerminatedAt_iff.mpr fun x _ ↦
      (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 1).mpr ?_⟩
    have hxeq : x = xr := Subsingleton.elim x xr
    subst hxeq
    rw [predTermState_steadyState K hss 1, predTermInput_steadyState K hss 1]
    exact ⟨interior_subset hxr, interior_subset hur⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hxr' := (mem_interior_extendedStateBox_iff xMin xMax xr).mp hxr
  have hur' := (mem_interior_extendedInputBox_iff uMin uMax ur).mp hur
  let Q : (n → ℝ) →ₗ[ℝ]
      (Fin d → ({i : n // xMin i ≠ ⊥} → ℝ) × ({j : p // uMin j ≠ ⊥} → ℝ)) :=
    { toFun := fun v q ↦
        (fun i ↦ (Acl ^ q.1 *ᵥ v) i.1, fun j ↦ ((K * Acl ^ q.1) *ᵥ v) j.1)
      map_add' := fun u v ↦ by
        ext q i <;> simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        ext q i <;> simp [Matrix.mulVec_smul] }
  have hker_vanish : ∀ v₀ ∈ LinearMap.ker Q, ∀ ω : ℕ,
      (∀ i : n, xMin i ≠ ⊥ → (Acl ^ ω *ᵥ v₀) i = 0) ∧
      (∀ j : p, uMin j ≠ ⊥ → ((K * Acl ^ ω) *ᵥ v₀) j = 0) := by
    intro v₀ hv₀ ω
    have hmem := matrix_pow_mulVec_mem_span_lt Acl v₀ ω
    let W₀ : Submodule ℝ (n → ℝ) :=
      { carrier := {w | (∀ i, xMin i ≠ ⊥ → w i = 0) ∧ (∀ j, uMin j ≠ ⊥ → (K *ᵥ w) j = 0)}
        zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
        add_mem' := fun ha hb ↦ ⟨fun i hi ↦ by simp [ha.1 i hi, hb.1 i hi],
          fun j hj ↦ by simp [Matrix.mulVec_add, ha.2 j hj, hb.2 j hj]⟩
        smul_mem' := fun c _ ha ↦ ⟨fun i hi ↦ by simp [ha.1 i hi],
          fun j hj ↦ by simp [Matrix.mulVec_smul, ha.2 j hj]⟩ }
    have hspan_le :
        Submodule.span ℝ (Set.range fun q : Fin d ↦ Acl ^ q.1 *ᵥ v₀) ≤ W₀ := by
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      have hQq : Q v₀ q = 0 := congrFun (LinearMap.mem_ker.mp hv₀) q
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · exact congrFun (congrArg Prod.fst hQq) ⟨i, hi⟩
      · have h0 := congrFun (congrArg Prod.snd hQq) ⟨j, hj⟩
        simpa [Q, Matrix.mulVec_mulVec] using h0
    have hW₀ := hspan_le hmem
    refine ⟨hW₀.1, fun j hj ↦ ?_⟩
    rw [← Matrix.mulVec_mulVec]
    exact hW₀.2 j hj
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl (LinearMap.ker Q)
  have hQ_coercive : ∃ c > 0, ∀ v₁ ∈ L, c * ‖v₁‖ ≤ ‖Q v₁‖ := by
    by_cases hL_sub : Subsingleton L
    · refine ⟨1, zero_lt_one, fun v₁ hv₁ ↦ ?_⟩
      have hv0 : (⟨v₁, hv₁⟩ : L) = 0 := Subsingleton.elim _ 0
      have hv1 : v₁ = 0 := congrArg Subtype.val hv0
      simp [hv1]
    · rw [not_subsingleton_iff_nontrivial] at hL_sub
      obtain ⟨u0, hu0⟩ := exists_ne (0 : L)
      have hu0_ne : ‖u0‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      let s0 : L := (‖u0‖⁻¹) • u0
      have hs0_mem : s0 ∈ Metric.sphere (0 : L) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hu0_ne]
      have hcont : Continuous (fun w : L ↦ ‖Q (w : n → ℝ)‖) :=
        continuous_norm.comp Q.continuous_of_finiteDimensional |>.comp continuous_subtype_val
      obtain ⟨wmin, hwmin_mem, hwmin_min⟩ :=
        (isCompact_sphere (0 : L) 1).exists_isMinOn ⟨s0, hs0_mem⟩ hcont.continuousOn
      have hwmin_ne : wmin ≠ 0 := by
        intro h0; simp [h0] at hwmin_mem
      have hQw_ne : Q (wmin : n → ℝ) ≠ 0 := by
        intro hQ0
        have hker_mem : (wmin : n → ℝ) ∈ LinearMap.ker Q := LinearMap.mem_ker.mpr hQ0
        have hbot : (wmin : n → ℝ) ∈ L ⊓ LinearMap.ker Q := ⟨wmin.2, hker_mem⟩
        rw [inf_comm, hL.inf_eq_bot, Submodule.mem_bot] at hbot
        exact hwmin_ne (Subtype.ext hbot)
      have hc_pos : 0 < ‖Q (wmin : n → ℝ)‖ := norm_pos_iff.mpr hQw_ne
      refine ⟨‖Q (wmin : n → ℝ)‖, hc_pos, fun v₁ hv₁ ↦ ?_⟩
      by_cases hv0 : v₁ = 0
      · simp [hv0]
      · have hnorm_ne : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        let w : L := (‖v₁‖⁻¹) • ⟨v₁, hv₁⟩
        have hw_mem : w ∈ Metric.sphere (0 : L) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← Submodule.norm_coe,
            inv_mul_cancel₀ hnorm_ne]
        have hmin := hwmin_min hw_mem
        change ‖Q (wmin : n → ℝ)‖ ≤ ‖Q ((‖v₁‖⁻¹) • v₁)‖ at hmin
        rw [Q.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₁)),
          inv_mul_eq_div] at hmin
        exact (le_div_iff₀ (norm_pos_iff.mpr hv0)).mp hmin
  obtain ⟨c, hc_pos, hc_bound⟩ := hQ_coercive
  have hx_fin : ∀ i : {i : n // xMin i ≠ ⊥},
      ∃ ax bx : ℝ, xMin i.1 = (ax : EReal) ∧ xMax i.1 = (bx : EReal) ∧
        ax < xr i.1 ∧ xr i.1 < bx := by
    intro ⟨i, hi⟩
    have hmax : xMax i ≠ ⊤ := ((hxBounds i).resolve_left (fun h ↦ hi h.1)).2
    have hmin_nt : xMin i ≠ ⊤ := fun h ↦ not_top_lt (h ▸ (hxr' i).1)
    have hmax_nb : xMax i ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ (hxr' i).2)
    refine ⟨(xMin i).toReal, (xMax i).toReal,
      (EReal.coe_toReal hmin_nt hi).symm, (EReal.coe_toReal hmax hmax_nb).symm, ?_, ?_⟩
    · rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hmin_nt hi]; exact (hxr' i).1
    · rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hmax hmax_nb]; exact (hxr' i).2
  have hu_fin : ∀ j : {j : p // uMin j ≠ ⊥},
      ∃ au bu : ℝ, uMin j.1 = (au : EReal) ∧ uMax j.1 = (bu : EReal) ∧
        au < ur j.1 ∧ ur j.1 < bu := by
    intro ⟨j, hj⟩
    have hmax : uMax j ≠ ⊤ := ((huBounds j).resolve_left (fun h ↦ hj h.1)).2
    have hmin_nt : uMin j ≠ ⊤ := fun h ↦ not_top_lt (h ▸ (hur' j).1)
    have hmax_nb : uMax j ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ (hur' j).2)
    refine ⟨(uMin j).toReal, (uMax j).toReal,
      (EReal.coe_toReal hmin_nt hj).symm, (EReal.coe_toReal hmax hmax_nb).symm, ?_, ?_⟩
    · rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hmin_nt hj]; exact (hur' j).1
    · rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hmax hmax_nb]; exact (hur' j).2
  choose ax bx hax hbx hxr_lo hxr_hi using hx_fin
  choose au bu hau hbu hur_lo hur_hi using hu_fin
  let M : ℝ :=
    (∑ i : {i : n // xMin i ≠ ⊥}, max (bx i - xr i.1) (xr i.1 - ax i)) +
    (∑ j : {j : p // uMin j ≠ ⊥}, max (bu j - ur j.1) (ur j.1 - au j))
  have hM_nn : 0 ≤ M := add_nonneg
    (Finset.sum_nonneg fun i _ ↦ le_max_of_le_left (sub_nonneg.mpr (hxr_hi i).le))
    (Finset.sum_nonneg fun j _ ↦ le_max_of_le_left (sub_nonneg.mpr (hur_hi j).le))
  let R : ℝ := M / c
  have hR_nn : 0 ≤ R := div_nonneg hM_nn hc_pos.le
  have hAcl : Tendsto (fun ω : ℕ ↦ Acl ^ ω) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hSchur
  have hKAcl : Tendsto (fun ω : ℕ ↦ K * Acl ^ ω) atTop (𝓝 0) := by
    have hcont : Continuous (fun A : Matrix n n ℝ ↦ K * A) :=
      continuous_const.matrix_mul continuous_id
    simpa [Function.comp_def, Matrix.mul_zero] using (hcont.tendsto 0).comp hAcl
  have hNx : ∀ i : {i : n // xMin i ≠ ⊥}, ∃ N : ℕ, ∀ ω ≥ N,
      ∑ k : n, |(Acl ^ ω) i.1 k| * R < min (bx i - xr i.1) (xr i.1 - ax i) := fun i ↦
    exists_nat_sum_mul_lt_of_tendsto_zero
      (fun k ↦ by simpa using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAcl) i.1)) k)
      (fun _ ↦ R) (lt_min (sub_pos.mpr (hxr_hi i)) (sub_pos.mpr (hxr_lo i)))
  have hNu : ∀ j : {j : p // uMin j ≠ ⊥}, ∃ N : ℕ, ∀ ω ≥ N,
      ∑ k : n, |(K * Acl ^ ω) j.1 k| * R < min (bu j - ur j.1) (ur j.1 - au j) := fun j ↦
    exists_nat_sum_mul_lt_of_tendsto_zero
      (fun k ↦ by simpa using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hKAcl) j.1)) k)
      (fun _ ↦ R) (lt_min (sub_pos.mpr (hur_hi j)) (sub_pos.mpr (hur_lo j)))
  choose Nx hNx_spec using hNx
  choose Nu hNu_spec using hNu
  let ωStar : ℕ := max (d - 1) (max (Finset.univ.sup Nx) (Finset.univ.sup Nu))
  refine ⟨ωStar, isAlgo1TerminatedAt_iff.mpr fun x hx ↦
    (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x (ωStar + 1)).mpr ⟨?_, ?_⟩⟩
  all_goals
    have hQ_bound : ‖Q (x - xr)‖ ≤ M := by
      rw [pi_norm_le_iff_of_nonneg hM_nn]
      intro q
      have hq_le : q.1 ≤ ωStar := (Nat.le_pred_of_lt q.2).trans (le_max_left _ _)
      have hq_box := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x q.1).mp
        fun idx ↦ hx idx q.1 hq_le
      rw [mem_extendedStateBox_iff] at hq_box
      have hx_q := hq_box.1
      have hu_q := hq_box.2
      rw [mem_extendedInputBox_iff] at hu_q
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ ?_,
        (pi_norm_le_iff_of_nonneg hM_nn).mpr fun j ↦ ?_⟩
      · have hi_mem := hx_q i.1
        rw [hax i, hbx i, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at hi_mem
        have hdiff :
            (Acl ^ q.1 *ᵥ (x - xr)) i.1 = predTermState sys K xr ur x q.1 i.1 - xr i.1 := by
          rw [← Pi.sub_apply, predTermState_sub_steadyState hss x q.1]
        rw [Real.norm_eq_abs]
        change |(Acl ^ q.1 *ᵥ (x - xr)) i.1| ≤ M
        rw [hdiff, abs_sub_le_iff]
        have hsup_i : max (bx i - xr i.1) (xr i.1 - ax i) ≤ M := by
          calc
            max (bx i - xr i.1) (xr i.1 - ax i)
                ≤ ∑ i', max (bx i' - xr i'.1) (xr i'.1 - ax i') :=
                  Finset.single_le_sum (f := fun i' ↦ max (bx i' - xr i'.1) (xr i'.1 - ax i'))
                    (fun i' _ ↦ le_max_of_le_left (sub_nonneg.mpr (hxr_hi i').le))
                    (Finset.mem_univ i)
            _ ≤ M := le_add_of_nonneg_right
                  (Finset.sum_nonneg fun j' _ ↦ le_max_of_le_left (sub_nonneg.mpr (hur_hi j').le))
        exact ⟨by linarith [hi_mem.2, le_max_left (bx i - xr i.1) (xr i.1 - ax i)],
          by linarith [hi_mem.1, le_max_right (bx i - xr i.1) (xr i.1 - ax i)]⟩
      · have hj_mem := hu_q j.1
        rw [hau j, hbu j, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at hj_mem
        have hdiff : ((K * Acl ^ q.1) *ᵥ (x - xr)) j.1 =
            predTermInput sys K xr ur x q.1 j.1 - ur j.1 := by
          rw [← Pi.sub_apply, predTermInput_eq_terminalControl, add_sub_cancel_left,
            predTermState_sub_steadyState hss x q.1, Matrix.mulVec_mulVec]
        rw [Real.norm_eq_abs]
        change |((K * Acl ^ q.1) *ᵥ (x - xr)) j.1| ≤ M
        rw [hdiff, abs_sub_le_iff]
        have hsup_j : max (bu j - ur j.1) (ur j.1 - au j) ≤ M := by
          calc
            max (bu j - ur j.1) (ur j.1 - au j)
                ≤ ∑ j', max (bu j' - ur j'.1) (ur j'.1 - au j') :=
                  Finset.single_le_sum (f := fun j' ↦ max (bu j' - ur j'.1) (ur j'.1 - au j'))
                    (fun j' _ ↦ le_max_of_le_left (sub_nonneg.mpr (hur_hi j').le))
                    (Finset.mem_univ j)
            _ ≤ M := le_add_of_nonneg_left
                  (Finset.sum_nonneg fun i' _ ↦ le_max_of_le_left (sub_nonneg.mpr (hxr_hi i').le))
        exact ⟨by linarith [hj_mem.2, le_max_left (bu j - ur j.1) (ur j.1 - au j)],
          by linarith [hj_mem.1, le_max_right (bu j - ur j.1) (ur j.1 - au j)]⟩
    have hdecomp : ∃ v₀ ∈ LinearMap.ker Q, ∃ v₁ ∈ L, v₀ + v₁ = x - xr := by
      have htop : x - xr ∈ LinearMap.ker Q ⊔ L := by rw [hL.sup_eq_top]; exact Submodule.mem_top
      exact Submodule.mem_sup.mp htop
    obtain ⟨v₀, hv₀, v₁, hv₁, hv_eq⟩ := hdecomp
    have hv₁_norm : ‖v₁‖ ≤ R := by
      have hQv : Q (x - xr) = Q v₁ := by
        rw [← hv_eq, Q.map_add, LinearMap.mem_ker.mp hv₀, zero_add]
      have hc := hc_bound v₁ hv₁
      rw [← hQv] at hc
      exact (le_div_iff₀' hc_pos).mpr (hc.trans hQ_bound)
  · rw [mem_extendedStateBox_iff]
    intro i
    by_cases hi : xMin i = ⊥
    · have hmax_top : xMax i = ⊤ := ((hxBounds i).resolve_right (fun h ↦ h.1 hi)).2
      rw [hi, hmax_top]
      exact ⟨bot_le, le_top⟩
    · let i' : {i : n // xMin i ≠ ⊥} := ⟨i, hi⟩
      have hω : Nx i' ≤ ωStar + 1 :=
        (Finset.le_sup (Finset.mem_univ i')).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_succ ωStar)))
      have h0 : (Acl ^ (ωStar + 1) *ᵥ v₀) i = 0 := (hker_vanish v₀ hv₀ (ωStar + 1)).1 i hi
      have hbound : |predTermState sys K xr ur x (ωStar + 1) i - xr i| <
          min (bx i' - xr i) (xr i - ax i') := by
        calc
          |predTermState sys K xr ur x (ωStar + 1) i - xr i|
              = |(Acl ^ (ωStar + 1) *ᵥ (x - xr)) i| := by
                rw [← Pi.sub_apply, predTermState_sub_steadyState hss x (ωStar + 1)]
          _ = |(Acl ^ (ωStar + 1) *ᵥ v₁) i| := by
                rw [← hv_eq, Matrix.mulVec_add, Pi.add_apply, h0, zero_add]
          _ = |∑ k : n, (Acl ^ (ωStar + 1)) i k * v₁ k| := by
                simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ k : n, |(Acl ^ (ωStar + 1)) i k * v₁ k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : n, |(Acl ^ (ωStar + 1)) i k| * |v₁ k| := by
                refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
          _ ≤ ∑ k : n, |(Acl ^ (ωStar + 1)) i k| * R := by
                refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                  ((Real.norm_eq_abs (v₁ k) ▸ norm_le_pi_norm v₁ k).trans hv₁_norm) (abs_nonneg _)
          _ < min (bx i' - xr i) (xr i - ax i') := hNx_spec i' (ωStar + 1) hω
      have habs := abs_sub_lt_iff.mp hbound
      rw [hax i', hbx i', EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨by linarith [habs.2, min_le_right (bx i' - xr i) (xr i - ax i')],
        by linarith [habs.1, min_le_left (bx i' - xr i) (xr i - ax i')]⟩
  · rw [mem_extendedInputBox_iff]
    intro j
    by_cases hj : uMin j = ⊥
    · have hmax_top : uMax j = ⊤ := ((huBounds j).resolve_right (fun h ↦ h.1 hj)).2
      rw [hj, hmax_top]
      exact ⟨bot_le, le_top⟩
    · let j' : {j : p // uMin j ≠ ⊥} := ⟨j, hj⟩
      have hω : Nu j' ≤ ωStar + 1 :=
        (Finset.le_sup (Finset.mem_univ j')).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_succ ωStar)))
      have h0 : ((K * Acl ^ (ωStar + 1)) *ᵥ v₀) j = 0 := (hker_vanish v₀ hv₀ (ωStar + 1)).2 j hj
      have hbound : |predTermInput sys K xr ur x (ωStar + 1) j - ur j| <
          min (bu j' - ur j) (ur j - au j') := by
        have hdiff : predTermInput sys K xr ur x (ωStar + 1) - ur =
            (K * Acl ^ (ωStar + 1)) *ᵥ (x - xr) := by
          rw [predTermInput_eq_terminalControl, add_sub_cancel_left,
            predTermState_sub_steadyState hss x (ωStar + 1), Matrix.mulVec_mulVec]
        calc
          |predTermInput sys K xr ur x (ωStar + 1) j - ur j|
              = |((K * Acl ^ (ωStar + 1)) *ᵥ (x - xr)) j| := by rw [← Pi.sub_apply, hdiff]
          _ = |((K * Acl ^ (ωStar + 1)) *ᵥ v₁) j| := by
                rw [← hv_eq, Matrix.mulVec_add, Pi.add_apply, h0, zero_add]
          _ = |∑ k : n, (K * Acl ^ (ωStar + 1)) j k * v₁ k| := by
                simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k * v₁ k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k| * |v₁ k| := by
                refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
          _ ≤ ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k| * R := by
                refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                  ((Real.norm_eq_abs (v₁ k) ▸ norm_le_pi_norm v₁ k).trans hv₁_norm) (abs_nonneg _)
          _ < min (bu j' - ur j) (ur j - au j') := hNu_spec j' (ωStar + 1) hω
      have habs := abs_sub_lt_iff.mp hbound
      rw [hau j', hbu j', EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨by linarith [habs.2, min_le_right (bu j' - ur j) (ur j - au j')],
        by linarith [habs.1, min_le_left (bu j' - ur j) (ur j - au j')]⟩

/-- Remark 3.4 observability check: `(C, A)` is observable if and only if its Kalman observability
rank equals `Fintype.card n`. -/
theorem isObservable_output_iff_kalmanRank {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (sys : DiscreteLTISystem n p m) :
    Matrix.IsObservable sys.A sys.C ↔
      Matrix.observabilityRank sys.A sys.C = Fintype.card n :=
  (Matrix.observabilityRank_eq_card_iff_isObservable sys.A sys.C).symm

end PredictionTerminalSet

end Papers.arxiv_2507_00863

end
