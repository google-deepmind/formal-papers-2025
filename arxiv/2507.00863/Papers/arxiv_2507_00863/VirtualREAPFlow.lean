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

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Virtual Primal-Dual Gradient Flow, Polyak Barrier KKT Equivalence, and LET One-Step Delay

This module formalizes the virtual discrete-time primal-dual gradient flow, Polyak modified barrier
KKT characterization, and Logical Execution Time (LET) one-step actuation delay augmentation from
Amiri and Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination
Model Predictive Control*, `arXiv:2507.00863`):

1. **Virtual discrete-time primal-dual gradient flow**: `reapVirtualStep`, `reapVirtualTraj`,
   semigroup time-shift identity `reapVirtualTraj_add`, stationary fixed-point theorem
   `reapVirtualTraj_eq_const_of_stationary`, Polyak dual projection `polyakDualProjection`,
   projected step identity `polyakDualProjection_step_eq_max`, and dual nonnegativity invariance
   `reapVirtualTraj_dual_nonneg`.
2. **Polyak modified barrier and KKT equivalence**: `polyakModifiedBarrier`,
   `polyakBarrierPrimalGrad`, `polyakBarrierDualGrad`, Fréchet differentiability
   `hasFDerivAt_polyakModifiedBarrier`, dual coordinate derivative
   `hasDerivAt_polyakModifiedBarrier_dual`, exact equivalence between projected barrier
   stationarity and KKT optimality (`polyakBarrier_stationary_iff_kkt` and
   `polyakBarrier_stationary_iff_isKKTPoint`), and KKT fixed-point invariance
   `reapVirtualTraj_barrier_eq_const_of_kkt`.
3. **Logical Execution Time (LET) one-step delay augmentation**: `letAugmentedA`,
   `letAugmentedB`, `delayedControlTrajectory`, exact one-sample actuation delay trajectory
   equivalence (`letAugmentedTraj_eq` and `letAugmentedTraj_inl_eq_delayedControlTrajectory`), and
   controllability preservation (`isControllable_letAugmented`).
4. **Concrete finite-dimensional benchmark witnesses**: explicit verification on a two-state
   double integrator with one-sample delay and a constrained quadratic program with active and
   inactive inequality constraints.

## Main declarations

- `Papers.arxiv_2507_00863.reapVirtualStep`, `Papers.arxiv_2507_00863.reapVirtualTraj`,
  `Papers.arxiv_2507_00863.reapVirtualTraj_add`,
  `Papers.arxiv_2507_00863.reapVirtualTraj_eq_const_of_stationary`.
- `Papers.arxiv_2507_00863.polyakDualProjection`,
  `Papers.arxiv_2507_00863.polyakDualProjection_step_eq_max`,
  `Papers.arxiv_2507_00863.polyakDualProjection_add_eq_zero_iff`,
  `Papers.arxiv_2507_00863.reapVirtualTraj_dual_nonneg`.
- `Papers.arxiv_2507_00863.polyakModifiedBarrier`,
  `Papers.arxiv_2507_00863.polyakBarrierPrimalGrad`,
  `Papers.arxiv_2507_00863.polyakBarrierDualGrad`,
  `Papers.arxiv_2507_00863.hasFDerivAt_polyakModifiedBarrier`,
  `Papers.arxiv_2507_00863.fderiv_polyakModifiedBarrier`,
  `Papers.arxiv_2507_00863.hasDerivAt_polyakModifiedBarrier_dual`,
  `Papers.arxiv_2507_00863.polyakBarrier_stationary_iff_kkt`,
  `Papers.arxiv_2507_00863.polyakBarrier_stationary_iff_isKKTPoint`,
  `Papers.arxiv_2507_00863.reapVirtualTraj_barrier_eq_const_of_kkt`.
- `Papers.arxiv_2507_00863.letAugmentedA`, `Papers.arxiv_2507_00863.letAugmentedB`,
  `Papers.arxiv_2507_00863.delayedControlTrajectory`,
  `Papers.arxiv_2507_00863.letAugmentedTraj_eq`,
  `Papers.arxiv_2507_00863.letAugmentedTraj_inl_eq_delayedControlTrajectory`,
  `Papers.arxiv_2507_00863.isControllable_letAugmented`.

## Source correspondence

- `mainarXive.tex`, Section 2.2: virtual discrete-time primal-dual gradient flow,
  dual projection, and Polyak modified barrier stationarity.
- `mainarXive.tex`, Section 3.8 (One-step Delay Implementation):
  augmented state-input dynamics under the Logical Execution Time (LET) paradigm.

## Formalization Notes

None.
-/

public section

open Filter Finset Set
open scoped Matrix

namespace Papers.arxiv_2507_00863

/-! ### 1. Virtual Discrete-Time Primal-Dual Gradient Flow -/

section VirtualGradientFlow

variable {U C : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup C] [Module ℝ C]

/-- One step of the virtual discrete-time primal-dual gradient flow at computation index `τ`
using step size `σ (τ + 1) * dtau` and dual projection term `Phi τ u lam`. -/
@[expose] def reapVirtualStep (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (τ : ℕ) (state : U × C) : U × C :=
  (state.1 - (σ (τ + 1) * dtau) • gradU state.1 state.2,
   state.2 + (σ (τ + 1) * dtau) • (gradLam state.1 state.2 + Phi τ state.1 state.2))

/-- Definitional unfolding of `reapVirtualStep`. -/
theorem reapVirtualStep_def (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) :
    reapVirtualStep gradU gradLam σ dtau Phi = fun τ state ↦
      (state.1 - (σ (τ + 1) * dtau) • gradU state.1 state.2,
       state.2 + (σ (τ + 1) * dtau) • (gradLam state.1 state.2 + Phi τ state.1 state.2)) :=
  rfl

/-- Pointwise evaluation of `reapVirtualStep` on `(u, lam)`. -/
@[simp, grind =]
lemma reapVirtualStep_apply (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (τ : ℕ) (u : U) (lam : C) :
    reapVirtualStep gradU gradLam σ dtau Phi τ (u, lam) =
      (u - (σ (τ + 1) * dtau) • gradU u lam,
       lam + (σ (τ + 1) * dtau) • (gradLam u lam + Phi τ u lam)) :=
  rfl

/-- Primal component of `reapVirtualStep`. -/
@[simp]
lemma reapVirtualStep_fst (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (τ : ℕ) (state : U × C) :
    (reapVirtualStep gradU gradLam σ dtau Phi τ state).1 =
      state.1 - (σ (τ + 1) * dtau) • gradU state.1 state.2 :=
  rfl

/-- Dual component of `reapVirtualStep`. -/
@[simp]
lemma reapVirtualStep_snd (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (τ : ℕ) (state : U × C) :
    (reapVirtualStep gradU gradLam σ dtau Phi τ state).2 =
      state.2 + (σ (τ + 1) * dtau) • (gradLam state.1 state.2 + Phi τ state.1 state.2) :=
  rfl

/-- Virtual discrete-time primal-dual gradient flow trajectory starting at `(u₀, lam₀)`. -/
@[expose] def reapVirtualTraj (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (u₀ : U) (lam₀ : C) : ℕ → U × C
  | 0 => (u₀, lam₀)
  | τ + 1 =>
    reapVirtualStep gradU gradLam σ dtau Phi τ
      (reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ τ)

/-- Structural recursion characterization of `reapVirtualTraj`. -/
theorem reapVirtualTraj_def (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (u₀ : U) (lam₀ : C) :
    reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ =
      Nat.rec (u₀, lam₀) (reapVirtualStep gradU gradLam σ dtau Phi) := by
  funext τ
  induction τ with
  | zero => rfl
  | succ τ ih => simp only [reapVirtualTraj, ih]

/-- Initial value of `reapVirtualTraj` at computation step `0`. -/
@[simp, grind =]
lemma reapVirtualTraj_zero (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (u₀ : U) (lam₀ : C) :
    reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ 0 = (u₀, lam₀) :=
  rfl

/-- One-step transition of `reapVirtualTraj` at computation step `τ + 1`. -/
@[simp, grind =]
lemma reapVirtualTraj_succ (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (u₀ : U) (lam₀ : C) (τ : ℕ) :
    reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ (τ + 1) =
      reapVirtualStep gradU gradLam σ dtau Phi τ
        (reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ τ) :=
  rfl

/-- Time-shift semigroup identity for the virtual primal-dual trajectory `reapVirtualTraj`. -/
theorem reapVirtualTraj_add (gradU : U → C → U) (gradLam : U → C → C) (σ : ℕ → ℝ) (dtau : ℝ)
    (Phi : ℕ → U → C → C) (u₀ : U) (lam₀ : C) (N k : ℕ) :
    reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ (N + k) =
      reapVirtualTraj gradU gradLam (fun j ↦ σ (N + j)) dtau (fun j ↦ Phi (N + j))
        (reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ N).1
        (reapVirtualTraj gradU gradLam σ dtau Phi u₀ lam₀ N).2 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, reapVirtualTraj_succ, reapVirtualTraj_succ, ih]
    simp [reapVirtualStep, Nat.add_assoc]

/-- Stationary fixed-point theorem: if `(uStar, lamStar)` annihilates both the primal velocity
and the projected dual velocity at all virtual steps, then the trajectory remains constant. -/
theorem reapVirtualTraj_eq_const_of_stationary (gradU : U → C → U) (gradLam : U → C → C)
    (σ : ℕ → ℝ) (dtau : ℝ) (Phi : ℕ → U → C → C) {uStar : U} {lamStar : C}
    (hu : gradU uStar lamStar = 0)
    (hlam : ∀ τ, gradLam uStar lamStar + Phi τ uStar lamStar = 0) (τ : ℕ) :
    reapVirtualTraj gradU gradLam σ dtau Phi uStar lamStar τ = (uStar, lamStar) := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [reapVirtualTraj_succ, ih, reapVirtualStep_apply, hu, hlam τ, smul_zero, smul_zero,
      sub_zero, add_zero]

end VirtualGradientFlow

section DualProjection

/-- Polyak dual projection operator keeping dual multipliers nonnegative along discrete steps. -/
@[expose] noncomputable def polyakDualProjection {q : Type*} (gradLam : q → ℝ) (step : ℝ)
    (lam : q → ℝ) (i : q) : ℝ :=
  max (-gradLam i - lam i / step) 0

/-- Definitional unfolding of `polyakDualProjection`. -/
theorem polyakDualProjection_def {q : Type*} (gradLam : q → ℝ) (step : ℝ) (lam : q → ℝ) :
    polyakDualProjection gradLam step lam = fun i ↦ max (-gradLam i - lam i / step) 0 :=
  rfl

/-- Pointwise evaluation of `polyakDualProjection`. -/
@[simp, grind =]
lemma polyakDualProjection_apply {q : Type*} (gradLam : q → ℝ) (step : ℝ) (lam : q → ℝ)
    (i : q) :
    polyakDualProjection gradLam step lam i = max (-gradLam i - lam i / step) 0 :=
  rfl

/-- Exact algebraic equivalence between a discrete step with `polyakDualProjection` and
Euclidean projection onto `ℝ≥0` when `0 < step`. -/
theorem polyakDualProjection_step_eq_max {q : Type*} (gradLam : q → ℝ) {step : ℝ}
    (hstep : 0 < step) (lam : q → ℝ) (i : q) :
    lam i + step * (gradLam i + polyakDualProjection gradLam step lam i) =
      max (lam i + step * gradLam i) 0 := by
  rw [polyakDualProjection_apply, mul_add, mul_max_of_nonneg _ _ hstep.le, mul_zero]
  have hmul : step * (-gradLam i - lam i / step) = -(lam i + step * gradLam i) := by
    have hne : step ≠ 0 := hstep.ne'
    field_simp
    ring
  rw [hmul, ← add_assoc]
  rcases le_total 0 (lam i + step * gradLam i) with h | h
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, add_zero]
  · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, add_neg_cancel]

/-- Characterization of projected dual stationarity in terms of `polyakDualProjection`. -/
theorem polyakDualProjection_add_eq_zero_iff {q : Type*} (gradLam : q → ℝ) {step : ℝ}
    (hstep : 0 < step) (lam : q → ℝ) (i : q) :
    gradLam i + polyakDualProjection gradLam step lam i = 0 ↔
      max (lam i + step * gradLam i) 0 = lam i := by
  rw [← polyakDualProjection_step_eq_max gradLam hstep lam i, eq_comm]
  constructor
  · intro h
    rw [← h, mul_zero, add_zero]
  · intro h
    have hmul : step * (gradLam i + polyakDualProjection gradLam step lam i) = 0 := by
      linarith
    exact ((mul_eq_zero.mp hmul).resolve_left hstep.ne').symm

/-- Nonnegativity invariance of dual variables along `reapVirtualTraj` equipped with
`polyakDualProjection`. -/
theorem reapVirtualTraj_dual_nonneg {U q : Type*} [AddCommGroup U] [Module ℝ U]
    (gradU : U → (q → ℝ) → U) (gradLam : U → (q → ℝ) → (q → ℝ))
    (σ : ℕ → ℝ) (dtau : ℝ) (u₀ : U) (lam₀ : q → ℝ)
    (hstep : ∀ τ, 0 < σ (τ + 1) * dtau) (hlam₀ : ∀ i, 0 ≤ lam₀ i) (τ : ℕ) (i : q) :
    0 ≤ (reapVirtualTraj gradU gradLam σ dtau
      (fun τ u lam ↦ polyakDualProjection (gradLam u lam) (σ (τ + 1) * dtau) lam)
      u₀ lam₀ τ).2 i := by
  induction τ with
  | zero => exact hlam₀ i
  | succ τ _ =>
    rw [reapVirtualTraj_succ, reapVirtualStep_snd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [polyakDualProjection_step_eq_max (gradLam _ _) (hstep τ)]
    exact le_max_right _ 0

end DualProjection

/-! ### 2. Polyak's Modified Barrier Function and KKT Equivalence -/

section PolyakBarrier

/-- Polyak's modified barrier function for objective `f` and inequality constraints `g i u ≤ 0`
with barrier parameter `μ`. -/
@[expose] noncomputable def polyakModifiedBarrier {E q : Type*} [Fintype q] (f : E → ℝ)
    (g : q → E → ℝ) (μ : ℝ) (u : E) (lam : q → ℝ) : ℝ :=
  f u - μ * ∑ i, lam i * Real.log (1 - g i u / μ)

/-- Definitional unfolding of `polyakModifiedBarrier`. -/
theorem polyakModifiedBarrier_def {E q : Type*} [Fintype q] (f : E → ℝ) (g : q → E → ℝ)
    (μ : ℝ) :
    polyakModifiedBarrier f g μ = fun u lam ↦
      f u - μ * ∑ i, lam i * Real.log (1 - g i u / μ) :=
  rfl

/-- Pointwise evaluation of `polyakModifiedBarrier`. -/
@[simp, grind =]
lemma polyakModifiedBarrier_apply {E q : Type*} [Fintype q] (f : E → ℝ) (g : q → E → ℝ)
    (μ : ℝ) (u : E) (lam : q → ℝ) :
    polyakModifiedBarrier f g μ u lam = f u - μ * ∑ i, lam i * Real.log (1 - g i u / μ) :=
  rfl

/-- Primal gradient (or Fréchet derivative) of Polyak's modified barrier function with respect to
the decision variable `u`. -/
@[expose] noncomputable def polyakBarrierPrimalGrad {E V q : Type*} [Fintype q] [AddCommGroup V]
    [Module ℝ V] (gradf : V) (g : q → E → ℝ) (gradg : q → V) (μ : ℝ) (u : E)
    (lam : q → ℝ) : V :=
  gradf + ∑ i, (μ * lam i / (μ - g i u)) • gradg i

/-- Definitional unfolding of `polyakBarrierPrimalGrad`. -/
theorem polyakBarrierPrimalGrad_def {E V q : Type*} [Fintype q] [AddCommGroup V] [Module ℝ V]
    (gradf : V) (g : q → E → ℝ) (gradg : q → V) (μ : ℝ) :
    polyakBarrierPrimalGrad gradf g gradg μ = fun u lam ↦
      gradf + ∑ i, (μ * lam i / (μ - g i u)) • gradg i :=
  rfl

/-- Pointwise evaluation of `polyakBarrierPrimalGrad`. -/
@[simp, grind =]
lemma polyakBarrierPrimalGrad_apply {E V q : Type*} [Fintype q] [AddCommGroup V] [Module ℝ V]
    (gradf : V) (g : q → E → ℝ) (gradg : q → V) (μ : ℝ) (u : E) (lam : q → ℝ) :
    polyakBarrierPrimalGrad gradf g gradg μ u lam =
      gradf + ∑ i, (μ * lam i / (μ - g i u)) • gradg i :=
  rfl

/-- Normalized-denominator form of `polyakBarrierPrimalGrad` for `μ ≠ 0` and `∀ i, g i u ≠ μ`. -/
theorem polyakBarrierPrimalGrad_eq_sum_div {E V q : Type*} [Fintype q] [AddCommGroup V]
    [Module ℝ V] (gradf : V) (g : q → E → ℝ) (gradg : q → V) {μ : ℝ} (hμ : μ ≠ 0)
    (u : E) (lam : q → ℝ) (hstrict : ∀ i, g i u ≠ μ) :
    polyakBarrierPrimalGrad gradf g gradg μ u lam =
      gradf + ∑ i, (lam i / (1 - g i u / μ)) • gradg i := by
  rw [polyakBarrierPrimalGrad_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub_ne : μ - g i u ≠ 0 := sub_ne_zero.mpr (hstrict i).symm
  congr 1
  field_simp

/-- Dual gradient of Polyak's modified barrier function with respect to `lam i`. -/
@[expose] noncomputable def polyakBarrierDualGrad {E q : Type*} (g : q → E → ℝ) (μ : ℝ) (u : E)
    (i : q) : ℝ :=
  -μ * Real.log (1 - g i u / μ)

/-- Definitional unfolding of `polyakBarrierDualGrad`. -/
theorem polyakBarrierDualGrad_def {E q : Type*} (g : q → E → ℝ) (μ : ℝ) (u : E) :
    polyakBarrierDualGrad g μ u = fun i ↦ -μ * Real.log (1 - g i u / μ) :=
  rfl

/-- Pointwise evaluation of `polyakBarrierDualGrad`. -/
@[simp, grind =]
lemma polyakBarrierDualGrad_apply {E q : Type*} (g : q → E → ℝ) (μ : ℝ) (u : E) (i : q) :
    polyakBarrierDualGrad g μ u i = -μ * Real.log (1 - g i u / μ) :=
  rfl

/-- Fréchet differentiability of Polyak's modified barrier function with respect to `u` on the
strict barrier domain `∀ i, g i u < μ` for `0 < μ`. -/
theorem hasFDerivAt_polyakModifiedBarrier {E q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype q] (f : E → ℝ) (g : q → E → ℝ) (μ : ℝ) (u : E) (lam : q → ℝ)
    (f' : StrongDual ℝ E) (g' : q → StrongDual ℝ E) (hf : HasFDerivAt f f' u)
    (hg : ∀ i, HasFDerivAt (g i) (g' i) u) (hμ : 0 < μ) (hstrict : ∀ i, g i u < μ) :
    HasFDerivAt (fun y ↦ polyakModifiedBarrier f g μ y lam)
      (polyakBarrierPrimalGrad f' g g' μ u lam) u := by
  have hterm : ∀ i : q, HasFDerivAt (fun y ↦ lam i * Real.log (1 - g i y / μ))
      (lam i • ((1 - μ⁻¹ * g i u)⁻¹ • -(μ⁻¹ • g' i))) u := by
    intro i
    have hdiv : HasFDerivAt (fun y ↦ g i y / μ) (μ⁻¹ • g' i) u := by
      simpa only [div_eq_inv_mul] using (hg i).const_mul μ⁻¹
    have hsub : HasFDerivAt (fun y ↦ 1 - g i y / μ) (-(μ⁻¹ • g' i)) u :=
      hdiv.const_sub 1
    have hsub_ne : μ - g i u ≠ 0 := sub_ne_zero.mpr (hstrict i).ne'
    have harg_pos : 0 < 1 - g i u / μ := sub_pos.mpr ((div_lt_one hμ).mpr (hstrict i))
    have hlog := (hsub.log harg_pos.ne').const_mul (lam i)
    simpa only [div_eq_inv_mul] using hlog
  have hsum : HasFDerivAt (fun y ↦ ∑ i : q, lam i * Real.log (1 - g i y / μ))
      (∑ i : q, lam i • ((1 - μ⁻¹ * g i u)⁻¹ • -(μ⁻¹ • g' i))) u :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have htot := hf.fun_sub (hsum.const_mul μ)
  have hderiv_eq : f' - μ • ∑ i : q, lam i • ((1 - μ⁻¹ * g i u)⁻¹ • -(μ⁻¹ • g' i)) =
      polyakBarrierPrimalGrad f' g g' μ u lam := by
    rw [polyakBarrierPrimalGrad_apply, sub_eq_add_neg, smul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_ne : μ - g i u ≠ 0 := sub_ne_zero.mpr (hstrict i).ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hsc : μ * (lam i * ((1 - μ⁻¹ * g i u)⁻¹ * μ⁻¹)) =
        μ * lam i / (μ - g i u) := by
      field_simp
    simp_rw [smul_neg, neg_neg, smul_smul]
    rw [hsc]
  simpa only [polyakModifiedBarrier_apply, hderiv_eq] using htot

/-- Fréchet derivative formula `fderiv ℝ (fun y ↦ polyakModifiedBarrier f g μ y lam) u` on the
strict barrier domain `∀ i, g i u < μ` for `0 < μ`. -/
theorem fderiv_polyakModifiedBarrier {E q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype q] (f : E → ℝ) (g : q → E → ℝ) (μ : ℝ) (u : E) (lam : q → ℝ)
    (hf : DifferentiableAt ℝ f u) (hg : ∀ i, DifferentiableAt ℝ (g i) u)
    (hμ : 0 < μ) (hstrict : ∀ i, g i u < μ) :
    fderiv ℝ (fun y ↦ polyakModifiedBarrier f g μ y lam) u =
      polyakBarrierPrimalGrad (fderiv ℝ f u) g (fun i ↦ fderiv ℝ (g i) u) μ u lam :=
  (hasFDerivAt_polyakModifiedBarrier f g μ u lam (fderiv ℝ f u) (fun i ↦ fderiv ℝ (g i) u)
    hf.hasFDerivAt (fun i ↦ (hg i).hasFDerivAt) hμ hstrict).fderiv

/-- Coordinate derivative of `polyakModifiedBarrier` with respect to the `i`-th dual multiplier
`lam i` on the strict barrier domain `∀ j, g j u < μ` for `0 < μ`. -/
theorem hasDerivAt_polyakModifiedBarrier_dual {E q : Type*} [Fintype q] [DecidableEq q]
    (f : E → ℝ) (g : q → E → ℝ) {μ : ℝ} (hμ : 0 < μ) (u : E) (lam : q → ℝ)
    (hstrict : ∀ j, g j u < μ) (i : q) :
    HasDerivAt (fun t ↦ polyakModifiedBarrier f g μ u (Function.update lam i t))
      (polyakBarrierDualGrad g μ u i) (lam i) := by
  have harg_pos : ∀ j, 0 < 1 - g j u / μ := fun j ↦ sub_pos.mpr ((div_lt_one hμ).mpr (hstrict j))
  let _ := harg_pos
  have hfun : (fun t ↦ polyakModifiedBarrier f g μ u (Function.update lam i t)) =
      fun t ↦ f u - μ * ((∑ j ∈ Finset.univ.erase i, lam j * Real.log (1 - g j u / μ)) +
        t * Real.log (1 - g i u / μ)) := by
    funext t
    rw [polyakModifiedBarrier_apply]
    congr 2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ f u - μ *
      ((∑ j ∈ Finset.univ.erase i, lam j * Real.log (1 - g j u / μ)) +
        t * Real.log (1 - g i u / μ)))
      (0 - μ * (0 + 1 * Real.log (1 - g i u / μ))) (lam i) := by
    exact (hasDerivAt_const (lam i) (f u)).sub
      (((hasDerivAt_const (lam i) _).add
        ((hasDerivAt_id (lam i)).mul_const (Real.log (1 - g i u / μ)))).const_mul μ)
  simpa [polyakBarrierDualGrad_apply] using hd

private lemma max_add_mul_dualGrad_eq_self_iff {μ step gVal lamVal : ℝ}
    (hμ : 0 < μ) (hstep : 0 < step) (hstrict : gVal < μ) (hlam : 0 ≤ lamVal) :
    max (lamVal + step * (-μ * Real.log (1 - gVal / μ))) 0 = lamVal ↔
      gVal ≤ 0 ∧ lamVal * gVal = 0 := by
  set d := -μ * Real.log (1 - gVal / μ)
  have harg_pos : 0 < 1 - gVal / μ := sub_pos.mpr ((div_lt_one hμ).mpr hstrict)
  have hd_nonpos : d ≤ 0 ↔ gVal ≤ 0 := by
    change -μ * Real.log (1 - gVal / μ) ≤ 0 ↔ gVal ≤ 0
    rw [neg_mul, neg_nonpos, mul_nonneg_iff_of_pos_left hμ, Real.log_nonneg_iff harg_pos]
    constructor
    · intro h
      have hdiv : gVal / μ ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_left ((div_eq_mul_inv gVal μ) ▸ hdiv) (inv_pos.mpr hμ)
    · intro hg
      have hdiv : gVal / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg hμ.le
      linarith
  have hd_zero : d = 0 ↔ gVal = 0 := by
    change -μ * Real.log (1 - gVal / μ) = 0 ↔ gVal = 0
    rw [mul_eq_zero, or_iff_right (neg_ne_zero.mpr hμ.ne'), Real.log_eq_zero]
    have hne0 : 1 - gVal / μ ≠ 0 := harg_pos.ne'
    have hne_neg1 : 1 - gVal / μ ≠ -1 := by linarith
    simp only [hne0, hne_neg1, false_or, or_false]
    constructor
    · intro h
      have hdiv : gVal / μ = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hμ.ne'
    · intro hg
      rw [hg, zero_div, sub_zero]
  have hmax_iff : max (lamVal + step * d) 0 = lamVal ↔ d ≤ 0 ∧ lamVal * d = 0 := by
    constructor
    · intro hmax
      have hle : lamVal + step * d ≤ lamVal := by
        conv_rhs => rw [← hmax]
        exact le_max_left _ 0
      have hsd : step * d ≤ 0 := by linarith
      have hd0 : d ≤ 0 := nonpos_of_mul_nonpos_right hsd hstep
      refine ⟨hd0, mul_eq_zero.mpr ?_⟩
      by_cases hlam0 : lamVal = 0
      · exact Or.inl hlam0
      · right
        have hpos : 0 < lamVal := lt_of_le_of_ne hlam (Ne.symm hlam0)
        have hlt : 0 < lamVal + step * d := by
          by_contra hle0
          rw [not_lt] at hle0
          rw [max_eq_right hle0] at hmax
          linarith
        have hsum : lamVal + step * d = lamVal := by rwa [max_eq_left hlt.le] at hmax
        have hsd0 : step * d = 0 := by linarith
        exact (mul_eq_zero.mp hsd0).resolve_left hstep.ne'
    · rintro ⟨hd0, hcomp⟩
      rcases mul_eq_zero.mp hcomp with hlam0 | hd_eq
      · rw [hlam0, zero_add]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hstep.le hd0)
      · rw [hd_eq, mul_zero, add_zero]
        exact max_eq_left hlam
  change max (lamVal + step * d) 0 = lamVal ↔ gVal ≤ 0 ∧ lamVal * gVal = 0
  rw [hmax_iff, hd_nonpos]
  simp only [mul_eq_zero, hd_zero]

/-- Exact equivalence between projected primal-dual stationarity of Polyak's modified barrier
and the Karush–Kuhn–Tucker optimality conditions. -/
theorem polyakBarrier_stationary_iff_kkt {E V q : Type*} [Fintype q]
    [AddCommGroup V] [Module ℝ V] (gradf : V) (g : q → E → ℝ) (gradg : q → V)
    {μ step : ℝ} (hμ : 0 < μ) (hstep : 0 < step) (u : E) (lam : q → ℝ)
    (hstrict : ∀ i, g i u < μ) (hlam : ∀ i, 0 ≤ lam i) :
    (polyakBarrierPrimalGrad gradf g gradg μ u lam = 0 ∧
      ∀ i, max (lam i + step * polyakBarrierDualGrad g μ u i) 0 = lam i) ↔
    ((∀ i, g i u ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i u = 0) ∧
      gradf + ∑ i, lam i • gradg i = 0) := by
  have hdual_iff : (∀ i, max (lam i + step * polyakBarrierDualGrad g μ u i) 0 = lam i) ↔
      (∀ i, g i u ≤ 0) ∧ (∀ i, lam i * g i u = 0) := by
    simp only [polyakBarrierDualGrad_apply,
      fun i ↦ max_add_mul_dualGrad_eq_self_iff hμ hstep (hstrict i) (hlam i), forall_and]
  have hprimal_eq : (∀ i, lam i * g i u = 0) →
      polyakBarrierPrimalGrad gradf g gradg μ u lam = gradf + ∑ i, lam i • gradg i := by
    intro hcomp
    rw [polyakBarrierPrimalGrad_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mul_eq_zero.mp (hcomp i) with hlam0 | hg0
    · rw [hlam0, mul_zero, zero_div]
    · rw [hg0, sub_zero, mul_div_cancel_left₀ _ hμ.ne']
  constructor
  · rintro ⟨hprim, hdual⟩
    obtain ⟨hg, hcomp⟩ := hdual_iff.mp hdual
    refine ⟨hg, hlam, hcomp, ?_⟩
    rwa [← hprimal_eq hcomp]
  · rintro ⟨hg, _, hcomp, hstat⟩
    refine ⟨?_, hdual_iff.mpr ⟨hg, hcomp⟩⟩
    rwa [hprimal_eq hcomp]

/-- Bridge between projected Polyak barrier stationarity and
`Optimization.NonlinearProgram.IsKKTPoint` for inequality-constrained programs `g i u ≤ 0`. -/
theorem polyakBarrier_stationary_iff_isKKTPoint {E q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype q] (f : E → ℝ) (g : q → E → ℝ) {μ step : ℝ}
    (hμ : 0 < μ) (hstep : 0 < step) (u : E) (lam : q → ℝ)
    (hf : DifferentiableAt ℝ f u) (hg : ∀ i, DifferentiableAt ℝ (g i) u)
    (hstrict : ∀ i, g i u < μ) (hlam : ∀ i, 0 ≤ lam i) :
    (polyakBarrierPrimalGrad (fderiv ℝ f u) g (fun i ↦ fderiv ℝ (g i) u) μ u lam = 0 ∧
      ∀ i, max (lam i + step * polyakBarrierDualGrad g μ u i) 0 = lam i) ↔
    Optimization.NonlinearProgram.IsKKTPoint
      { obj := f, eqCon := Empty.elim, ineqCon := fun i x ↦ -g i x } u Empty.elim lam := by
  let _ := And.intro hf hg
  rw [polyakBarrier_stationary_iff_kkt _ g _ hμ hstep u lam hstrict hlam,
    Optimization.NonlinearProgram.isKKTPoint_iff, Optimization.NonlinearProgram.isFeasible_iff]
  have hcongr : (∑ i : q, lam i • fderiv ℝ (fun x ↦ -g i x) u) =
      -∑ i : q, lam i • fderiv ℝ (g i) u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun x ↦ -g i x) = -g i from rfl, fderiv_neg, smul_neg]
  simp only [IsEmpty.forall_iff, true_and, Fintype.sum_empty, sub_zero, hcongr, sub_neg_eq_add,
    neg_nonneg, mul_neg, neg_eq_zero]

/-- Bridge between projected Polyak barrier stationarity and
`Optimization.NonlinearProgram.IsKKTPoint` given explicit Fréchet derivatives `(f', g')`. -/
theorem polyakBarrier_stationary_iff_isKKTPoint_of_hasFDerivAt {E q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype q] (f : E → ℝ) (g : q → E → ℝ)
    {μ step : ℝ} (hμ : 0 < μ) (hstep : 0 < step) (u : E) (lam : q → ℝ)
    (f' : StrongDual ℝ E) (g' : q → StrongDual ℝ E) (hf : HasFDerivAt f f' u)
    (hg : ∀ i, HasFDerivAt (g i) (g' i) u)
    (hstrict : ∀ i, g i u < μ) (hlam : ∀ i, 0 ≤ lam i) :
    (polyakBarrierPrimalGrad f' g g' μ u lam = 0 ∧
      ∀ i, max (lam i + step * polyakBarrierDualGrad g μ u i) 0 = lam i) ↔
    Optimization.NonlinearProgram.IsKKTPoint
      { obj := f, eqCon := Empty.elim, ineqCon := fun i x ↦ -g i x } u Empty.elim lam := by
  rw [← hf.fderiv, ← funext fun i ↦ (hg i).fderiv]
  exact polyakBarrier_stationary_iff_isKKTPoint f g hμ hstep u lam
    hf.differentiableAt (fun i ↦ (hg i).differentiableAt) hstrict hlam

/-- Any KKT pair `(uStar, lamStar)` strictly inside the barrier domain `∀ i, g i uStar < μ` is a
fixed point of the projected discrete-time REAP virtual trajectory. -/
theorem reapVirtualTraj_barrier_eq_const_of_kkt {E q : Type*} [Fintype q]
    [AddCommGroup E] [Module ℝ E] (gradf : E → E) (g : q → E → ℝ) (gradg : q → E → E)
    (σ : ℕ → ℝ) (dtau μ : ℝ) (hμ : 0 < μ)
    (hstep : ∀ τ, 0 < σ (τ + 1) * dtau) {uStar : E} {lamStar : q → ℝ}
    (hstrict : ∀ i, g i uStar < μ) (hfeas : ∀ i, g i uStar ≤ 0)
    (hlam : ∀ i, 0 ≤ lamStar i) (hcomp : ∀ i, lamStar i * g i uStar = 0)
    (hstat : gradf uStar + ∑ i, lamStar i • gradg i uStar = 0) (τ : ℕ) :
    reapVirtualTraj
      (fun (u : E) (lam : q → ℝ) ↦
        polyakBarrierPrimalGrad (gradf u) g (fun i ↦ gradg i u) μ u lam)
      (fun (u : E) (_ : q → ℝ) ↦ polyakBarrierDualGrad g μ u)
      σ dtau
      (fun τ u lam ↦
        polyakDualProjection (polyakBarrierDualGrad g μ u) (σ (τ + 1) * dtau) lam)
      uStar lamStar τ = (uStar, lamStar) := by
  have hkkt : (∀ i, g i uStar ≤ 0) ∧ (∀ i, 0 ≤ lamStar i) ∧
      (∀ i, lamStar i * g i uStar = 0) ∧
      gradf uStar + ∑ i, lamStar i • gradg i uStar = 0 :=
    ⟨hfeas, hlam, hcomp, hstat⟩
  obtain ⟨hprim, _⟩ :=
    (polyakBarrier_stationary_iff_kkt (gradf uStar) g (fun i ↦ gradg i uStar) hμ (hstep 0)
      uStar lamStar hstrict hlam).2 hkkt
  refine reapVirtualTraj_eq_const_of_stationary
    (fun (u : E) (lam : q → ℝ) ↦
      polyakBarrierPrimalGrad (gradf u) g (fun i ↦ gradg i u) μ u lam)
    (fun (u : E) (_ : q → ℝ) ↦ polyakBarrierDualGrad g μ u)
    σ dtau
    (fun τ u lam ↦
      polyakDualProjection (polyakBarrierDualGrad g μ u) (σ (τ + 1) * dtau) lam)
    hprim (fun k ↦ ?_) τ
  funext i
  rw [Pi.add_apply, Pi.zero_apply, polyakDualProjection_add_eq_zero_iff _ (hstep k) lamStar i]
  obtain ⟨_, hmaxk⟩ :=
    (polyakBarrier_stationary_iff_kkt (gradf uStar) g (fun i ↦ gradg i uStar) hμ (hstep k)
      uStar lamStar hstrict hlam).2 hkkt
  exact hmaxk i

end PolyakBarrier

/-! ### 3. Logical Execution Time (LET) One-Step Delay Augmentation -/

section LETAugmentation

/-- Augmented state transition matrix `A_z = [A, B; 0, 0]` for one-sample actuation delay under
the Logical Execution Time (LET) paradigm. -/
@[expose] def letAugmentedA {n p : Type*} (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  Matrix.fromBlocks A B 0 0

/-- Definitional unfolding of `letAugmentedA`. -/
theorem letAugmentedA_def {n p : Type*} (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    letAugmentedA A B = Matrix.fromBlocks A B 0 0 :=
  rfl

/-- Augmented input matrix `B_z = [0; I_p]` for one-sample actuation delay under the Logical
Execution Time (LET) paradigm. -/
@[expose] def letAugmentedB (n p : Type*) [DecidableEq p] : Matrix (n ⊕ p) p ℝ :=
  Matrix.fromRows 0 1

/-- Definitional unfolding of `letAugmentedB`. -/
theorem letAugmentedB_def (n p : Type*) [DecidableEq p] :
    letAugmentedB n p = Matrix.fromRows 0 1 :=
  rfl

/-- Discrete-time state trajectory with one-sample actuation delay:
`x(0) = x₀` and `x(k + 1) = A x(k) + B u(k - 1)` with `u(-1) = uPrev`. -/
@[expose] def delayedControlTrajectory {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
    A *ᵥ delayedControlTrajectory A B x₀ uPrev u k +
      B *ᵥ (if k = 0 then uPrev else u (k - 1))

/-- Structural recursion characterization of `delayedControlTrajectory`. -/
theorem delayedControlTrajectory_def {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) :
    delayedControlTrajectory A B x₀ uPrev u =
      Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ (if k = 0 then uPrev else u (k - 1))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [delayedControlTrajectory, ih]

/-- Initial state of `delayedControlTrajectory` at time step `0`. -/
@[simp, grind =]
lemma delayedControlTrajectory_zero {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) :
    delayedControlTrajectory A B x₀ uPrev u 0 = x₀ :=
  rfl

/-- One-step state transition of `delayedControlTrajectory` at time step `k + 1`. -/
@[simp, grind =]
lemma delayedControlTrajectory_succ {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) (k : ℕ) :
    delayedControlTrajectory A B x₀ uPrev u (k + 1) =
      A *ᵥ delayedControlTrajectory A B x₀ uPrev u k +
        B *ᵥ (if k = 0 then uPrev else u (k - 1)) :=
  rfl

private lemma letAugmented_step_vec {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (z : n ⊕ p → ℝ) (w : p → ℝ) :
    letAugmentedA A B *ᵥ z + letAugmentedB n p *ᵥ w =
      Sum.elim (A *ᵥ (fun j ↦ z (Sum.inl j)) + B *ᵥ (fun r ↦ z (Sum.inr r))) w := by
  ext (i | j)
  · simp [letAugmentedA, letAugmentedB, Matrix.fromBlocks_mulVec, Function.comp_def]
  · simp [letAugmentedA, letAugmentedB, Matrix.fromBlocks_mulVec]

/-- Exact one-sample actuation delay equivalence for the LET augmented system
`(letAugmentedA A B, letAugmentedB n p)`: at every step `k + 1`, the plant state block evolves
under `A` and the previous input `(if k = 0 then uPrev else u (k - 1))`, while the memory block
stores the current input `u k`. -/
theorem letAugmentedTraj_eq {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) (k : ℕ) :
    let traj := Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
      (Sum.elim x₀ uPrev) u
    (∀ i, traj (k + 1) (Sum.inl i) =
      (A *ᵥ (fun j ↦ traj k (Sum.inl j)) +
        B *ᵥ (if k = 0 then uPrev else u (k - 1))) i) ∧
    (∀ j, traj (k + 1) (Sum.inr j) = u k j) := by
  dsimp only
  set traj := Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
    (Sum.elim x₀ uPrev) u
  have hinr : ∀ m : ℕ, (fun r ↦ traj m (Sum.inr r)) = if m = 0 then uPrev else u (m - 1) := by
    intro m
    cases m with
    | zero =>
      ext r
      simp [traj]
    | succ m =>
      ext r
      change Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
        (Sum.elim x₀ uPrev) u (m + 1) (Sum.inr r) = u m r
      rw [Matrix.controlTrajectory_succ, letAugmented_step_vec, Sum.elim_inr]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · change Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
      (Sum.elim x₀ uPrev) u (k + 1) (Sum.inl i) = _
    rw [Matrix.controlTrajectory_succ, letAugmented_step_vec, Sum.elim_inl, hinr k]
  · change Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
      (Sum.elim x₀ uPrev) u (k + 1) (Sum.inr j) = u k j
    rw [Matrix.controlTrajectory_succ, letAugmented_step_vec, Sum.elim_inr]

/-- Exact agreement between the plant-state block of the LET augmented trajectory and
`delayedControlTrajectory` at every time step `k`. -/
theorem letAugmentedTraj_inl_eq_delayedControlTrajectory {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (x₀ : n → ℝ) (uPrev : p → ℝ)
    (u : ℕ → p → ℝ) (k : ℕ) (i : n) :
    Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p)
      (Sum.elim x₀ uPrev) u k (Sum.inl i) =
      delayedControlTrajectory A B x₀ uPrev u k i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [(letAugmentedTraj_eq A B x₀ uPrev u k).1 i, delayedControlTrajectory_succ, funext ih]

/-- LET one-step delay augmentation preserves controllability: if `(A, B)` is controllable,
then `(letAugmentedA A B, letAugmentedB n p)` is also controllable. -/
theorem isControllable_letAugmented {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {A : Matrix n n ℝ} {B : Matrix n p ℝ}
    (hAB : Matrix.IsControllable A B) :
    Matrix.IsControllable (letAugmentedA A B) (letAugmentedB n p) := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero] at hAB ⊢
  intro zTarget
  obtain ⟨N, v, hv⟩ := hAB (fun i ↦ zTarget (Sum.inl i))
  let u : ℕ → p → ℝ := fun k ↦ if k < N then v k else fun j ↦ zTarget (Sum.inr j)
  refine ⟨N + 1, u, ?_⟩
  have htraj : ∀ k ≤ N + 1,
      Matrix.controlTrajectory (letAugmentedA A B) (letAugmentedB n p) 0 u k =
        Sum.elim (Matrix.controlTrajectory A B 0 v (k - 1))
          (if k = 0 then 0 else u (k - 1)) := by
    intro k hk
    induction k with
    | zero =>
      ext (i | j) <;> simp
    | succ k ih =>
      rw [Matrix.controlTrajectory_succ, letAugmented_step_vec, ih (Nat.le_of_succ_le hk)]
      ext (i | j)
      · simp only [Sum.elim_inl, Nat.add_sub_cancel]
        cases k with
        | zero => simp [Matrix.mulVec]
        | succ m =>
          have hm : m < N := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_le hk)
          simp [u, hm]
      · simp
  rw [htraj (N + 1) le_rfl, Nat.add_sub_cancel, hv]
  ext (i | j) <;> simp [u]

end LETAugmentation

/-! ### 4. Concrete Finite-Dimensional Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Two-state discrete-time double integrator transition matrix. -/
@[expose] def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 1]

/-- Two-state discrete-time double integrator input matrix. -/
@[expose] def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

/-- Explicit verification of the one-sample actuation delay on the two-state double integrator:
from `x₀ = [1, 0]`, previous input `uPrev = [2]`, and input sequence `u 0 = [-1]`, `u 1 = [3]`,
step `1` uses `uPrev = 2` to reach plant state `[1, 2]` while storing `-1`, and step `2` uses
`u 0 = -1` to reach plant state `[3, 1]` while storing `3`. -/
theorem doubleIntegrator_letAugmentedTraj_witness :
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let uPrev : Fin 1 → ℝ := ![2]
    let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then -1 else 3
    let traj := Matrix.controlTrajectory
      (letAugmentedA doubleIntegratorA doubleIntegratorB)
      (letAugmentedB (Fin 2) (Fin 1)) (Sum.elim x₀ uPrev) u
    traj 1 (Sum.inl 0) = 1 ∧ traj 1 (Sum.inl 1) = 2 ∧ traj 1 (Sum.inr 0) = -1 ∧
    traj 2 (Sum.inl 0) = 3 ∧ traj 2 (Sum.inl 1) = 1 ∧ traj 2 (Sum.inr 0) = 3 := by
  intro x₀ uPrev u traj
  have h0 := letAugmentedTraj_eq doubleIntegratorA doubleIntegratorB x₀ uPrev u 0
  have h1 := letAugmentedTraj_eq doubleIntegratorA doubleIntegratorB x₀ uPrev u 1
  have hz0 : traj 1 (Sum.inl 0) = 1 := by
    have heq : traj 1 (Sum.inl 0) = _ := h0.1 0
    rw [heq]
    simp [doubleIntegratorA, doubleIntegratorB, x₀, uPrev]
  have hz1 : traj 1 (Sum.inl 1) = 2 := by
    have heq : traj 1 (Sum.inl 1) = _ := h0.1 1
    rw [heq]
    simp [doubleIntegratorA, doubleIntegratorB, x₀, uPrev]
  have hz2 : traj 1 (Sum.inr 0) = -1 := by
    have heq : traj 1 (Sum.inr 0) = _ := h0.2 0
    rw [heq]
    simp [u]
  dsimp only [traj] at hz0 hz1
  refine ⟨hz0, hz1, hz2, ?_, ?_, ?_⟩
  · have heq : traj 2 (Sum.inl 0) = _ := h1.1 0
    rw [heq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hz0, hz1]
    simp [doubleIntegratorA, doubleIntegratorB, u]
    norm_num
  · have heq : traj 2 (Sum.inl 1) = _ := h1.1 1
    rw [heq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hz0, hz1]
    simp [doubleIntegratorA, doubleIntegratorB, u]
    norm_num
  · have heq : traj 2 (Sum.inr 0) = _ := h1.2 0
    rw [heq]
    simp [u]

/-- Concrete KKT and virtual-flow fixed-point witness for Polyak's modified barrier on
`f(u) = (u - 2)^2 / 2` subject to `g₀(u) = u - 1 ≤ 0` and `g₁(u) = -u - 1 ≤ 0` at `u* = 1`
and `lam* = (1, 0)` with `μ = 1`. -/
theorem polyakBarrier_quadratic_kkt_witness :
    let f : ℝ → ℝ := fun u ↦ (u - 2) ^ 2 / 2
    let g : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u - 1 else -u - 1
    let uStar : ℝ := 1
    let lamStar : Fin 2 → ℝ := ![1, 0]
    let μ : ℝ := 1
    let step : ℝ := 1 / 2
    (polyakBarrierPrimalGrad (fderiv ℝ f uStar) g (fun i ↦ fderiv ℝ (g i) uStar) μ uStar
        lamStar = 0 ∧
      ∀ i, max (lamStar i + step * polyakBarrierDualGrad g μ uStar i) 0 = lamStar i) ∧
    Optimization.NonlinearProgram.IsKKTPoint
      { obj := f, eqCon := Empty.elim, ineqCon := fun i x ↦ -g i x } uStar Empty.elim
      lamStar := by
  intro f g uStar lamStar μ step
  have hf_deriv : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (uStar - 2)) uStar := by
    have h1 : HasDerivAt f (uStar - 2) uStar := by
      have hd := ((hasDerivAt_id uStar).sub_const 2).pow 2
      simpa [f, mul_comm] using hd.div_const 2
    exact h1.hasFDerivAt
  have hg0_deriv : HasFDerivAt (g 0) (1 : ℝ →L[ℝ] ℝ) uStar := by
    have hfun : g 0 = fun u : ℝ ↦ u - 1 := by funext u; simp [g]
    rw [hfun]
    exact (hasFDerivAt_id uStar).sub_const 1
  have hg1_deriv : HasFDerivAt (g 1) (-(1 : ℝ →L[ℝ] ℝ)) uStar := by
    have hfun : g 1 = fun u : ℝ ↦ -u - 1 := by funext u; simp [g]
    rw [hfun]
    exact (hasFDerivAt_id uStar).neg.sub_const 1
  have hstrict : ∀ i, g i uStar < μ := by
    intro i
    fin_cases i <;> norm_num [g, uStar, μ]
  have hlam : ∀ i, 0 ≤ lamStar i := by
    intro i
    fin_cases i <;> norm_num [lamStar]
  have hstat : polyakBarrierPrimalGrad (fderiv ℝ f uStar) g (fun i ↦ fderiv ℝ (g i) uStar)
      μ uStar lamStar = 0 ∧
      ∀ i, max (lamStar i + step * polyakBarrierDualGrad g μ uStar i) 0 = lamStar i := by
    refine ⟨?_, ?_⟩
    · rw [polyakBarrierPrimalGrad_apply, Fin.sum_univ_two, hf_deriv.fderiv, hg0_deriv.fderiv,
        hg1_deriv.fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [g, uStar, lamStar, μ]
      ring
    · intro i
      fin_cases i
      · simp [polyakBarrierDualGrad_apply, g, uStar, lamStar, μ, step]
      · simp only [polyakBarrierDualGrad_apply, g, uStar, lamStar, μ, step]
        norm_num
        exact Real.log_nonneg (by norm_num)
  refine ⟨hstat, ?_⟩
  exact (polyakBarrier_stationary_iff_isKKTPoint f g (by norm_num) (by norm_num) uStar lamStar
    hf_deriv.differentiableAt
    (fun i ↦ by
      fin_cases i
      · exact hg0_deriv.differentiableAt
      · exact hg1_deriv.differentiableAt)
    hstrict hlam).1 hstat

end BenchmarkWitnesses

end Papers.arxiv_2507_00863
