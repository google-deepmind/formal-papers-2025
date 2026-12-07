module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pulsating Swarmalators on a Ring: Model and Order Parameters

Formalizes the 1D Winfree-coupled (pulsating) swarmalator model on the circle, its complex
order parameters, exact trigonometric and sum/difference coordinate reformulations, and
equilibrium properties of the collective states.

## Main declarations

- `winfreePulse`, `winfreeResponse`: Winfree pulse $P(\theta) = 1 + \cos \theta$ and phase
  response $R(\theta) = -\sin \theta$.
- `velocityX`, `velocityTheta`: spatial and phase velocities of the homogeneous pulsating
  swarmalator model with zero natural frequencies and velocities.
- `orderParamX`, `orderParamTheta`, `orderParamPlus`, `orderParamMinus`, `orderParam2X`,
  `orderParam2Theta`: complex order parameters $R_x, R_\theta, W_\pm, R_{2x}, R_{2\theta}$
  and their moduli.
- `velocityX_eq_orderParam`, `velocityTheta_eq_orderParam`: exact order-parameter form of
  the equations of motion.
- `velocityX_add_velocityTheta_eq_velocityXi`, `velocityX_sub_velocityTheta_eq_velocityEta`,
  `velocityXi_eq_orderParam`, `velocityEta_eq_orderParam`: dynamics in sum/difference
  coordinates $(\xi_i, \eta_i)$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section II
  (Eqs. (1)–(15)) and Section III.A (`Collective states`).

## Formalization Notes

None for the model equations and order-parameter identities in this module.
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators

/-! ### Winfree Coupling Functions and Equations of Motion -/

/-- Winfree pulse function $P(\theta) = 1 + \cos \theta$. -/
noncomputable def winfreePulse (θ : ℝ) : ℝ := 1 + Real.cos θ

@[simp]
lemma winfreePulse_apply (θ : ℝ) : winfreePulse θ = 1 + Real.cos θ := by
  rfl

/-- Winfree phase response function $R(\theta) = -\sin \theta$. -/
noncomputable def winfreeResponse (θ : ℝ) : ℝ := -Real.sin θ

@[simp]
lemma winfreeResponse_apply (θ : ℝ) : winfreeResponse θ = -Real.sin θ := by
  rfl

/-- Spatial velocity in the 1D Kuramoto-type swarmalator model with natural velocities `v`. -/
noncomputable def kuramotoVelocityX {N : ℕ} (J : ℝ) (v x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  v i + (J / N) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i)

@[simp]
lemma kuramotoVelocityX_apply {N : ℕ} (J : ℝ) (v x θ : Fin N → ℝ) (i : Fin N) :
    kuramotoVelocityX J v x θ i =
      v i + (J / N) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
  rfl

/-- Phase velocity in the 1D Kuramoto-type swarmalator model with natural frequencies `ω`. -/
noncomputable def kuramotoVelocityTheta {N : ℕ} (K : ℝ) (ω x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (K / N) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i)

@[simp]
lemma kuramotoVelocityTheta_apply {N : ℕ} (K : ℝ) (ω x θ : Fin N → ℝ) (i : Fin N) :
    kuramotoVelocityTheta K ω x θ i =
      ω i + (K / N) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
  rfl

/-- Spatial velocity in the 1D pulsating swarmalator model with zero natural velocities. -/
noncomputable def velocityX {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  (J / N) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i)

@[simp]
lemma velocityX_apply {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityX J x θ i =
      (J / N) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
  rfl

/-- Phase velocity in the 1D pulsating swarmalator model with zero natural frequencies,
$P(\theta) = 1 + \cos \theta$, and $R(\theta) = -\sin \theta$. -/
noncomputable def velocityTheta {N : ℕ} (K : ℝ) (x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  (K / N) * ∑ j : Fin N, winfreeResponse (θ i) * winfreePulse (θ j) * Real.cos (x j - x i)

@[simp]
lemma velocityTheta_apply {N : ℕ} (K : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityTheta K x θ i =
      -(K / N) * ∑ j : Fin N, Real.sin (θ i) * (1 + Real.cos (θ j)) * Real.cos (x j - x i) := by
  dsimp [velocityTheta, winfreeResponse, winfreePulse]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Equilibrium predicate for the 1D pulsating swarmalator system. -/
def IsEquilibrium {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, velocityX J x θ i = 0) ∧ (∀ i : Fin N, velocityTheta K x θ i = 0)

@[simp]
lemma isEquilibrium_iff {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ) :
    IsEquilibrium J K x θ ↔
      (∀ i : Fin N, velocityX J x θ i = 0) ∧ (∀ i : Fin N, velocityTheta K x θ i = 0) := by
  rfl

/-! ### Complex Order Parameters -/

/-- Spatial Kuramoto order parameter $R_x = \frac{1}{N} \sum_{j=1}^N e^{i x_j}$. -/
noncomputable def orderParamX {N : ℕ} (x : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (x j : ℂ))

@[simp]
lemma orderParamX_apply {N : ℕ} (x : Fin N → ℝ) :
    orderParamX x = ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (x j : ℂ)) := by
  rfl

/-- Phase Kuramoto order parameter $R_\theta = \frac{1}{N} \sum_{j=1}^N e^{i \theta_j}$. -/
noncomputable def orderParamTheta {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))

@[simp]
lemma orderParamTheta_apply {N : ℕ} (θ : Fin N → ℝ) :
    orderParamTheta θ =
      ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

/-- Sum-angle correlation order parameter $W_+ = \frac{1}{N} \sum_{j=1}^N e^{i(x_j + \theta_j)}$. -/
noncomputable def orderParamPlus {N : ℕ} (x θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ))

@[simp]
lemma orderParamPlus_apply {N : ℕ} (x θ : Fin N → ℝ) :
    orderParamPlus x θ =
      ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) := by
  rfl

/-- Difference-angle correlation order parameter
$W_- = \frac{1}{N} \sum_{j=1}^N e^{i(x_j - \theta_j)}$. -/
noncomputable def orderParamMinus {N : ℕ} (x θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ))

@[simp]
lemma orderParamMinus_apply {N : ℕ} (x θ : Fin N → ℝ) :
    orderParamMinus x θ =
      ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) := by
  rfl

/-- Second-harmonic spatial order parameter
$R_{2x} = \frac{1}{N} \sum_{j=1}^N e^{2 i x_j}$. -/
noncomputable def orderParam2X {N : ℕ} (x : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * x j : ℝ) : ℂ))

@[simp]
lemma orderParam2X_apply {N : ℕ} (x : Fin N → ℝ) :
    orderParam2X x =
      ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * x j : ℝ) : ℂ)) := by
  rfl

/-- Second-harmonic phase order parameter
$R_{2\theta} = \frac{1}{N} \sum_{j=1}^N e^{2 i \theta_j}$. -/
noncomputable def orderParam2Theta {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))

@[simp]
lemma orderParam2Theta_apply {N : ℕ} (θ : Fin N → ℝ) :
    orderParam2Theta θ =
      ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)) := by
  rfl

/-- Modulus $r_x = \|R_x\|$ of the spatial order parameter. -/
noncomputable def syncRadiusX {N : ℕ} (x : Fin N → ℝ) : ℝ := ‖orderParamX x‖

@[simp]
lemma syncRadiusX_apply {N : ℕ} (x : Fin N → ℝ) : syncRadiusX x = ‖orderParamX x‖ := by rfl

/-- Modulus $r_\theta = \|R_\theta\|$ of the phase order parameter. -/
noncomputable def syncRadiusTheta {N : ℕ} (θ : Fin N → ℝ) : ℝ := ‖orderParamTheta θ‖

@[simp]
lemma syncRadiusTheta_apply {N : ℕ} (θ : Fin N → ℝ) :
    syncRadiusTheta θ = ‖orderParamTheta θ‖ := by rfl

/-- Modulus $S_+ = \|W_+\|$ of the sum-angle correlation order parameter. -/
noncomputable def corrRadiusPlus {N : ℕ} (x θ : Fin N → ℝ) : ℝ := ‖orderParamPlus x θ‖

@[simp]
lemma corrRadiusPlus_apply {N : ℕ} (x θ : Fin N → ℝ) :
    corrRadiusPlus x θ = ‖orderParamPlus x θ‖ := by rfl

/-- Modulus $S_- = \|W_-\|$ of the difference-angle correlation order parameter. -/
noncomputable def corrRadiusMinus {N : ℕ} (x θ : Fin N → ℝ) : ℝ := ‖orderParamMinus x θ‖

@[simp]
lemma corrRadiusMinus_apply {N : ℕ} (x θ : Fin N → ℝ) :
    corrRadiusMinus x θ = ‖orderParamMinus x θ‖ := by rfl

/-- Combined correlation order parameter $S = \max(S_+, S_-)$. -/
noncomputable def corrRadiusMax {N : ℕ} (x θ : Fin N → ℝ) : ℝ :=
  max (corrRadiusPlus x θ) (corrRadiusMinus x θ)

@[simp]
lemma corrRadiusMax_apply {N : ℕ} (x θ : Fin N → ℝ) :
    corrRadiusMax x θ = max (corrRadiusPlus x θ) (corrRadiusMinus x θ) := by rfl

/-- Modulus $r_{2x} = \|R_{2x}\|$ of the second-harmonic spatial order parameter. -/
noncomputable def antiphaseRadiusX {N : ℕ} (x : Fin N → ℝ) : ℝ := ‖orderParam2X x‖

@[simp]
lemma antiphaseRadiusX_apply {N : ℕ} (x : Fin N → ℝ) :
    antiphaseRadiusX x = ‖orderParam2X x‖ := by rfl

/-- Modulus $r_{2\theta} = \|R_{2\theta}\|$ of the second-harmonic phase order parameter. -/
noncomputable def antiphaseRadiusTheta {N : ℕ} (θ : Fin N → ℝ) : ℝ := ‖orderParam2Theta θ‖

@[simp]
lemma antiphaseRadiusTheta_apply {N : ℕ} (θ : Fin N → ℝ) :
    antiphaseRadiusTheta θ = ‖orderParam2Theta θ‖ := by rfl

private lemma norm_inv_nat_mul_exp_sum_le_one {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) :
    ‖((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ))‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ))‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Complex.exp (Complex.I * (α j : ℂ))‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I (α j)
    _ = 1 := by
        simp [inv_mul_cancel₀ hNpos.ne']

/-- For $N \ge 1$, the spatial order parameter modulus satisfies $0 \le r_x \le 1$. -/
theorem syncRadiusX_mem_Icc {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    syncRadiusX x ∈ Set.Icc 0 1 :=
  ⟨norm_nonneg _, norm_inv_nat_mul_exp_sum_le_one hN x⟩

/-- For $N \ge 1$, the phase order parameter modulus satisfies $0 \le r_\theta \le 1$. -/
theorem syncRadiusTheta_mem_Icc {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) :
    syncRadiusTheta θ ∈ Set.Icc 0 1 :=
  ⟨norm_nonneg _, norm_inv_nat_mul_exp_sum_le_one hN θ⟩

/-- For $N \ge 1$, the correlation moduli satisfy $0 \le S_\pm \le 1$ and $0 \le S \le 1$. -/
theorem corrRadiusMax_mem_Icc {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ) :
    corrRadiusMax x θ ∈ Set.Icc 0 1 := by
  refine ⟨le_max_of_le_left (norm_nonneg _), max_le ?_ ?_⟩
  · exact norm_inv_nat_mul_exp_sum_le_one hN (fun j => x j + θ j)
  · exact norm_inv_nat_mul_exp_sum_le_one hN (fun j => x j - θ j)

/-- For $N \ge 1$, the second-harmonic spatial order parameter modulus satisfies
$0 \le r_{2x} \le 1$. -/
theorem antiphaseRadiusX_mem_Icc {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    antiphaseRadiusX x ∈ Set.Icc 0 1 :=
  ⟨norm_nonneg _, norm_inv_nat_mul_exp_sum_le_one hN (fun j => 2 * x j)⟩

/-- For $N \ge 1$, the second-harmonic phase order parameter modulus satisfies
$0 \le r_{2\theta} \le 1$. -/
theorem antiphaseRadiusTheta_mem_Icc {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) :
    antiphaseRadiusTheta θ ∈ Set.Icc 0 1 :=
  ⟨norm_nonneg _, norm_inv_nat_mul_exp_sum_le_one hN (fun j => 2 * θ j)⟩

/-! ### Trigonometric Identities and Order-Parameter Reformulation -/

private lemma im_exp_ofReal_mul_I (r : ℝ) :
    (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r := by
  rw [Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    add_zero]
  norm_cast
  simp

private lemma avg_sin_sub_eq_im {N : ℕ} (α : Fin N → ℝ) (y : ℝ) :
    ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (α j - y) =
      (((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ)) *
        Complex.exp (-Complex.I * (y : ℂ))).im := by
  have hterm : ∀ j : Fin N,
      (Complex.exp (Complex.I * (α j : ℂ)) * Complex.exp (-Complex.I * (y : ℂ))).im =
        Real.sin (α j - y) := by
    intro j
    rw [← Complex.exp_add]
    have harg : Complex.I * (α j : ℂ) + -Complex.I * (y : ℂ) =
        ((α j - y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact im_exp_ofReal_mul_I (α j - y)
  have hsum : (∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ)) *
      Complex.exp (-Complex.I * (y : ℂ))).im = ∑ j : Fin N, Real.sin (α j - y) := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hinv : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hinv, Complex.im_ofReal_mul, hsum]

private lemma avg_sin_sub_polar {N : ℕ} (α : Fin N → ℝ) (y : ℝ) :
    ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (α j - y) =
      ‖((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ))‖ *
        Real.sin (Complex.arg (((N : ℂ))⁻¹ *
          ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ))) - y) := by
  set Z : ℂ := ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ))
  have h1 : (((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (α j : ℂ)) *
      Complex.exp (-Complex.I * (y : ℂ))) = Z * Complex.exp (-Complex.I * (y : ℂ)) := by
    dsimp [Z]
    rw [← Finset.sum_mul, mul_assoc]
  rw [avg_sin_sub_eq_im, h1]
  have hpolar : Z = (‖Z‖ : ℂ) * Complex.exp ((Complex.arg Z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I Z).symm
  conv_lhs => rw [hpolar]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : (Complex.arg Z : ℂ) * Complex.I + -Complex.I * (y : ℂ) =
      ((Complex.arg Z - y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.im_ofReal_mul, im_exp_ofReal_mul_I]

private lemma sin_mul_cos_eq (a b : ℝ) :
    Real.sin a * Real.cos b = (Real.sin (a + b) + Real.sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma winfree_kernel_trig (θi θj dx : ℝ) :
    Real.sin θi * (1 + Real.cos θj) * Real.cos dx =
      ((Real.sin ((dx + θj) + θi) - Real.sin ((dx + θj) - θi)) +
        (Real.sin ((dx - θj) + θi) - Real.sin ((dx - θj) - θi))) / 4 +
      (Real.sin (dx + θi) - Real.sin (dx - θi)) / 2 := by
  have h1 : Real.sin ((dx + θj) + θi) - Real.sin ((dx + θj) - θi) =
      2 * Real.cos (dx + θj) * Real.sin θi := by
    rw [Real.sin_add (dx + θj) θi, Real.sin_sub (dx + θj) θi]
    ring
  have h2 : Real.sin ((dx - θj) + θi) - Real.sin ((dx - θj) - θi) =
      2 * Real.cos (dx - θj) * Real.sin θi := by
    rw [Real.sin_add (dx - θj) θi, Real.sin_sub (dx - θj) θi]
    ring
  have h3 : Real.sin (dx + θi) - Real.sin (dx - θi) = 2 * Real.cos dx * Real.sin θi := by
    rw [Real.sin_add dx θi, Real.sin_sub dx θi]
    ring
  rw [h1, h2, h3, Real.cos_add dx θj, Real.cos_sub dx θj]
  ring

/-- Order-parameter form of the spatial velocity equation (Eq. (10)):
$\dot{x}_i = \frac{J}{2} \big[ S_+ \sin(\phi_+ - (x_i + \theta_i))
  + S_- \sin(\phi_- - (x_i - \theta_i)) \big]$. -/
theorem velocityX_eq_orderParam {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityX J x θ i =
      (J / 2) * (corrRadiusPlus x θ *
        Real.sin (Complex.arg (orderParamPlus x θ) - (x i + θ i)) +
        corrRadiusMinus x θ *
        Real.sin (Complex.arg (orderParamMinus x θ) - (x i - θ i))) := by
  simp only [velocityX_apply, corrRadiusPlus_apply, corrRadiusMinus_apply, orderParamPlus_apply,
    orderParamMinus_apply]
  have hsum : ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) =
      ((∑ j : Fin N, Real.sin ((x j + θ j) - (x i + θ i))) +
        ∑ j : Fin N, Real.sin ((x j - θ j) - (x i - θ i))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (x j - x i) + (θ j - θ i) = (x j + θ j) - (x i + θ i) := by ring
    have h2 : (x j - x i) - (θ j - θ i) = (x j - θ j) - (x i - θ i) := by ring
    rw [sin_mul_cos_eq, h1, h2]
  rw [hsum, ← avg_sin_sub_polar (fun j => x j + θ j) (x i + θ i),
    ← avg_sin_sub_polar (fun j => x j - θ j) (x i - θ i)]
  ring

/-- Order-parameter form of the phase velocity equation (Eq. (11)). -/
theorem velocityTheta_eq_orderParam {N : ℕ} (K : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityTheta K x θ i =
      -(K / 4) *
        (corrRadiusPlus x θ * Real.sin (Complex.arg (orderParamPlus x θ) - (x i - θ i)) -
         corrRadiusPlus x θ * Real.sin (Complex.arg (orderParamPlus x θ) - (x i + θ i)) +
         corrRadiusMinus x θ * Real.sin (Complex.arg (orderParamMinus x θ) - (x i - θ i)) -
         corrRadiusMinus x θ * Real.sin (Complex.arg (orderParamMinus x θ) - (x i + θ i))) -
      (K / 2) * syncRadiusX x *
        (Real.sin (Complex.arg (orderParamX x) - (x i - θ i)) -
         Real.sin (Complex.arg (orderParamX x) - (x i + θ i))) := by
  simp only [velocityTheta_apply, corrRadiusPlus_apply, corrRadiusMinus_apply, syncRadiusX_apply,
    orderParamPlus_apply, orderParamMinus_apply, orderParamX_apply]
  have hsum : ∑ j : Fin N, Real.sin (θ i) * (1 + Real.cos (θ j)) * Real.cos (x j - x i) =
      (((∑ j : Fin N, Real.sin ((x j + θ j) - (x i - θ i))) -
        ∑ j : Fin N, Real.sin ((x j + θ j) - (x i + θ i))) +
       ((∑ j : Fin N, Real.sin ((x j - θ j) - (x i - θ i))) -
        ∑ j : Fin N, Real.sin ((x j - θ j) - (x i + θ i)))) / 4 +
      ((∑ j : Fin N, Real.sin (x j - (x i - θ i))) -
       ∑ j : Fin N, Real.sin (x j - (x i + θ i))) / 2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (x j - x i) + θ i = x j - (x i - θ i) := by ring
    have h2 : (x j - x i) - θ i = x j - (x i + θ i) := by ring
    have h3 : (x j - x i + θ j) + θ i = (x j + θ j) - (x i - θ i) := by ring
    have h4 : (x j - x i + θ j) - θ i = (x j + θ j) - (x i + θ i) := by ring
    have h5 : (x j - x i - θ j) + θ i = (x j - θ j) - (x i - θ i) := by ring
    have h6 : (x j - x i - θ j) - θ i = (x j - θ j) - (x i + θ i) := by ring
    rw [winfree_kernel_trig, h1, h2, h3, h4, h5, h6]
  have hp1 := avg_sin_sub_polar (fun j => x j + θ j) (x i - θ i)
  have hp2 := avg_sin_sub_polar (fun j => x j + θ j) (x i + θ i)
  have hm1 := avg_sin_sub_polar (fun j => x j - θ j) (x i - θ i)
  have hm2 := avg_sin_sub_polar (fun j => x j - θ j) (x i + θ i)
  have hx1 := avg_sin_sub_polar x (x i - θ i)
  have hx2 := avg_sin_sub_polar x (x i + θ i)
  rw [hsum, ← hp1, ← hp2, ← hm1, ← hm2]
  have hrhs :
      (K / 2) * ‖((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (x j : ℂ))‖ *
        (Real.sin (Complex.arg (((N : ℂ))⁻¹ *
            ∑ j : Fin N, Complex.exp (Complex.I * (x j : ℂ))) - (x i - θ i)) -
         Real.sin (Complex.arg (((N : ℂ))⁻¹ *
            ∑ j : Fin N, Complex.exp (Complex.I * (x j : ℂ))) - (x i + θ i))) =
      (K / 2) * (((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (x j - (x i - θ i)) -
        ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (x j - (x i + θ i))) := by
    rw [hx1, hx2]
    ring
  rw [hrhs]
  ring

/-! ### Sum and Difference Coordinates $(\xi_i, \eta_i) = (x_i + \theta_i, x_i - \theta_i)$ -/

/-- Sum coordinate $\xi_i = x_i + \theta_i$. -/
def sumCoord {N : ℕ} (x θ : Fin N → ℝ) (i : Fin N) : ℝ := x i + θ i

@[simp]
lemma sumCoord_apply {N : ℕ} (x θ : Fin N → ℝ) (i : Fin N) :
    sumCoord x θ i = x i + θ i := by
  rfl

/-- Difference coordinate $\eta_i = x_i - \theta_i$. -/
def diffCoord {N : ℕ} (x θ : Fin N → ℝ) (i : Fin N) : ℝ := x i - θ i

@[simp]
lemma diffCoord_apply {N : ℕ} (x θ : Fin N → ℝ) (i : Fin N) :
    diffCoord x θ i = x i - θ i := by
  rfl

/-- Velocity $\dot{\xi}_i = \dot{x}_i + \dot{\theta}_i$ in sum/difference coordinates
(Eqs. (12) / (14)). -/
noncomputable def velocityXi {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(K / (2 * N)) * ∑ j : Fin N,
      (Real.sin ((ξ j + η j) / 2 - η i) - Real.sin ((ξ j + η j) / 2 - ξ i)) +
    (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i) +
    (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (η j - η i) -
    (K / (4 * N)) * ∑ j : Fin N, (Real.sin (ξ j - η i) - Real.sin (η j - ξ i))

@[simp]
lemma velocityXi_apply {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i : Fin N) :
    velocityXi J K ξ η i =
      -(K / (2 * N)) * ∑ j : Fin N,
          (Real.sin ((ξ j + η j) / 2 - η i) - Real.sin ((ξ j + η j) / 2 - ξ i)) +
        (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i) +
        (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (η j - η i) -
        (K / (4 * N)) * ∑ j : Fin N, (Real.sin (ξ j - η i) - Real.sin (η j - ξ i)) := by
  rfl

/-- Velocity $\dot{\eta}_i = \dot{x}_i - \dot{\theta}_i$ in sum/difference coordinates
(Eqs. (13) / (15)). -/
noncomputable def velocityEta {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i : Fin N) : ℝ :=
  (K / (2 * N)) * ∑ j : Fin N,
      (Real.sin ((ξ j + η j) / 2 - η i) - Real.sin ((ξ j + η j) / 2 - ξ i)) +
    (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (η j - η i) +
    (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i) +
    (K / (4 * N)) * ∑ j : Fin N, (Real.sin (ξ j - η i) - Real.sin (η j - ξ i))

@[simp]
lemma velocityEta_apply {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i : Fin N) :
    velocityEta J K ξ η i =
      (K / (2 * N)) * ∑ j : Fin N,
          (Real.sin ((ξ j + η j) / 2 - η i) - Real.sin ((ξ j + η j) / 2 - ξ i)) +
        (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (η j - η i) +
        (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i) +
        (K / (4 * N)) * ∑ j : Fin N, (Real.sin (ξ j - η i) - Real.sin (η j - ξ i)) := by
  rfl

private lemma mid_sum_diff (a b : ℝ) : ((a + b) + (a - b)) / 2 = a := by ring

private lemma sum_sin_mul_cos_eq {N : ℕ} (x θ : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) =
      ((∑ j : Fin N, Real.sin (x j + θ j - (x i + θ i))) +
        ∑ j : Fin N, Real.sin (x j - θ j - (x i - θ i))) / 2 := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (x j - x i) + (θ j - θ i) = x j + θ j - (x i + θ i) := by ring
  have h2 : (x j - x i) - (θ j - θ i) = x j - θ j - (x i - θ i) := by ring
  rw [sin_mul_cos_eq, h1, h2]

/-- Exact equivalence $\dot{x}_i + \dot{\theta}_i = \dot{\xi}_i$ (Eq. (12)). -/
theorem velocityX_add_velocityTheta_eq_velocityXi {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ)
    (i : Fin N) :
    velocityX J x θ i + velocityTheta K x θ i =
      velocityXi J K (sumCoord x θ) (diffCoord x θ) i := by
  simp only [velocityX_apply, velocityTheta_apply, velocityXi_apply, sumCoord_apply,
    diffCoord_apply, mid_sum_diff]
  have h2 : ∑ j : Fin N, Real.sin (θ i) * (1 + Real.cos (θ j)) * Real.cos (x j - x i) =
      ((∑ j : Fin N, (Real.sin (x j + θ j - (x i - θ i)) - Real.sin (x j - θ j - (x i + θ i)))) -
       (∑ j : Fin N, Real.sin (x j + θ j - (x i + θ i))) +
        ∑ j : Fin N, Real.sin (x j - θ j - (x i - θ i))) / 4 +
      (∑ j : Fin N, (Real.sin (x j - (x i - θ i)) - Real.sin (x j - (x i + θ i)))) / 2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha : (x j - x i) + θ i = x j - (x i - θ i) := by ring
    have hb : (x j - x i) - θ i = x j - (x i + θ i) := by ring
    have hc : (x j - x i + θ j) + θ i = x j + θ j - (x i - θ i) := by ring
    have hd : (x j - x i + θ j) - θ i = x j + θ j - (x i + θ i) := by ring
    have he : (x j - x i - θ j) + θ i = x j - θ j - (x i - θ i) := by ring
    have hf : (x j - x i - θ j) - θ i = x j - θ j - (x i + θ i) := by ring
    rw [winfree_kernel_trig, ha, hb, hc, hd, he, hf]
    ring
  rw [sum_sin_mul_cos_eq, h2]
  ring

/-- Exact equivalence $\dot{x}_i - \dot{\theta}_i = \dot{\eta}_i$ (Eq. (13)). -/
theorem velocityX_sub_velocityTheta_eq_velocityEta {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ)
    (i : Fin N) :
    velocityX J x θ i - velocityTheta K x θ i =
      velocityEta J K (sumCoord x θ) (diffCoord x θ) i := by
  have hsum := velocityX_add_velocityTheta_eq_velocityXi J K x θ i
  have hdiff :
      velocityXi J K (sumCoord x θ) (diffCoord x θ) i +
        velocityEta J K (sumCoord x θ) (diffCoord x θ) i =
      2 * velocityX J x θ i := by
    simp only [velocityXi_apply, velocityEta_apply, velocityX_apply, sumCoord_apply,
      diffCoord_apply, mid_sum_diff]
    rw [sum_sin_mul_cos_eq]
    ring
  linarith

/-- Order-parameter form of $\dot{\xi}_i$ (Eq. (14)). -/
theorem velocityXi_eq_orderParam {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityXi J K (sumCoord x θ) (diffCoord x θ) i =
      -(K / 2) * syncRadiusX x *
        (Real.sin (Complex.arg (orderParamX x) - diffCoord x θ i) -
         Real.sin (Complex.arg (orderParamX x) - sumCoord x θ i)) +
      corrRadiusPlus x θ * (J / 2 + K / 4) *
        Real.sin (Complex.arg (orderParamPlus x θ) - sumCoord x θ i) +
      corrRadiusMinus x θ * (J / 2 - K / 4) *
        Real.sin (Complex.arg (orderParamMinus x θ) - diffCoord x θ i) -
      (K / 4) *
        (corrRadiusPlus x θ * Real.sin (Complex.arg (orderParamPlus x θ) - diffCoord x θ i) -
         corrRadiusMinus x θ * Real.sin (Complex.arg (orderParamMinus x θ) - sumCoord x θ i)) := by
  rw [← velocityX_add_velocityTheta_eq_velocityXi, velocityX_eq_orderParam,
    velocityTheta_eq_orderParam]
  simp only [sumCoord_apply, diffCoord_apply]
  ring

/-- Order-parameter form of $\dot{\eta}_i$ (Eq. (15)). -/
theorem velocityEta_eq_orderParam {N : ℕ} (J K : ℝ) (x θ : Fin N → ℝ) (i : Fin N) :
    velocityEta J K (sumCoord x θ) (diffCoord x θ) i =
      (K / 2) * syncRadiusX x *
        (Real.sin (Complex.arg (orderParamX x) - diffCoord x θ i) -
         Real.sin (Complex.arg (orderParamX x) - sumCoord x θ i)) +
      corrRadiusMinus x θ * (J / 2 + K / 4) *
        Real.sin (Complex.arg (orderParamMinus x θ) - diffCoord x θ i) +
      corrRadiusPlus x θ * (J / 2 - K / 4) *
        Real.sin (Complex.arg (orderParamPlus x θ) - sumCoord x θ i) +
      (K / 4) *
        (corrRadiusPlus x θ * Real.sin (Complex.arg (orderParamPlus x θ) - diffCoord x θ i) -
         corrRadiusMinus x θ * Real.sin (Complex.arg (orderParamMinus x θ) - sumCoord x θ i)) := by
  rw [← velocityX_sub_velocityTheta_eq_velocityEta, velocityX_eq_orderParam,
    velocityTheta_eq_orderParam]
  simp only [sumCoord_apply, diffCoord_apply]
  ring

/-! ### Full $2N$-Dimensional Vector Fields and Fréchet Differentiability -/

/-- Full $2N$-dimensional swarmalator vector field in $(x, \theta)$ coordinates. -/
noncomputable def swarmalatorVecXTheta {N : ℕ} (J K : ℝ) (z : Fin N ⊕ Fin N → ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  Sum.elim (velocityX J (z ∘ Sum.inl) (z ∘ Sum.inr))
    (velocityTheta K (z ∘ Sum.inl) (z ∘ Sum.inr))

@[simp]
lemma swarmalatorVecXTheta_apply_inl {N : ℕ} (J K : ℝ) (z : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    swarmalatorVecXTheta J K z (Sum.inl i) = velocityX J (z ∘ Sum.inl) (z ∘ Sum.inr) i := by
  rfl

@[simp]
lemma swarmalatorVecXTheta_apply_inr {N : ℕ} (J K : ℝ) (z : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    swarmalatorVecXTheta J K z (Sum.inr i) = velocityTheta K (z ∘ Sum.inl) (z ∘ Sum.inr) i := by
  rfl

/-- Full $2N$-dimensional swarmalator vector field in $(\xi, \eta) = (x+\theta, x-\theta)$
coordinates. -/
noncomputable def swarmalatorVecXiEta {N : ℕ} (J K : ℝ) (w : Fin N ⊕ Fin N → ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  Sum.elim (velocityXi J K (w ∘ Sum.inl) (w ∘ Sum.inr))
    (velocityEta J K (w ∘ Sum.inl) (w ∘ Sum.inr))

@[simp]
lemma swarmalatorVecXiEta_apply_inl {N : ℕ} (J K : ℝ) (w : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    swarmalatorVecXiEta J K w (Sum.inl i) = velocityXi J K (w ∘ Sum.inl) (w ∘ Sum.inr) i := by
  rfl

@[simp]
lemma swarmalatorVecXiEta_apply_inr {N : ℕ} (J K : ℝ) (w : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    swarmalatorVecXiEta J K w (Sum.inr i) = velocityEta J K (w ∘ Sum.inl) (w ∘ Sum.inr) i := by
  rfl

private lemma differentiableAt_proj_sub {N : ℕ} (z : Fin N ⊕ Fin N → ℝ)
    (a b : Fin N ⊕ Fin N) :
    DifferentiableAt ℝ (fun w : Fin N ⊕ Fin N → ℝ => w a - w b) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).differentiableAt).sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) b).differentiableAt)

private lemma differentiableAt_sin_proj_sub {N : ℕ} (z : Fin N ⊕ Fin N → ℝ)
    (a b : Fin N ⊕ Fin N) :
    DifferentiableAt ℝ (fun w : Fin N ⊕ Fin N → ℝ => Real.sin (w a - w b)) z :=
  (Real.differentiableAt_sin).comp z (differentiableAt_proj_sub z a b)

private lemma differentiableAt_sin_mid_sub {N : ℕ} (z : Fin N ⊕ Fin N → ℝ)
    (j : Fin N) (b : Fin N ⊕ Fin N) :
    DifferentiableAt ℝ
      (fun w : Fin N ⊕ Fin N → ℝ => Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w b)) z := by
  have h1 : DifferentiableAt ℝ
      (fun w : Fin N ⊕ Fin N → ℝ => (w (Sum.inl j) + w (Sum.inr j)) / 2 - w b) z := by
    have hsum : DifferentiableAt ℝ
        (fun w : Fin N ⊕ Fin N → ℝ => w (Sum.inl j) + w (Sum.inr j)) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
        (Sum.inl j)).differentiableAt).add
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr j)).differentiableAt)
    have hdiv : DifferentiableAt ℝ
        (fun w : Fin N ⊕ Fin N → ℝ => (w (Sum.inl j) + w (Sum.inr j)) / 2) z := by
      simpa only [div_eq_mul_inv] using hsum.mul_const ((2 : ℝ)⁻¹)
    exact hdiv.sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) b).differentiableAt)
  exact (Real.differentiableAt_sin).comp z h1

/-- The $(\xi, \eta)$ vector field `swarmalatorVecXiEta J K` is Fréchet differentiable
everywhere on `Fin N ⊕ Fin N → ℝ`. -/
theorem differentiableAt_swarmalatorVecXiEta {N : ℕ} (J K : ℝ) (z : Fin N ⊕ Fin N → ℝ) :
    DifferentiableAt ℝ (swarmalatorVecXiEta J K) z := by
  refine differentiableAt_pi.mpr fun p => ?_
  cases p with
  | inl i =>
    have hfun : (fun w => swarmalatorVecXiEta J K w (Sum.inl i)) = fun w =>
        -(K / (2 * N)) * ∑ j : Fin N,
          (Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inr i)) -
           Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inl i))) +
        (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (w (Sum.inl j) - w (Sum.inl i)) +
        (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (w (Sum.inr j) - w (Sum.inr i)) -
        (K / (4 * N)) * ∑ j : Fin N,
          (Real.sin (w (Sum.inl j) - w (Sum.inr i)) -
           Real.sin (w (Sum.inr j) - w (Sum.inl i))) := by
      ext w
      simp [swarmalatorVecXiEta_apply_inl, velocityXi_apply]
    rw [hfun]
    have hs1 : DifferentiableAt ℝ (fun w => ∑ j : Fin N,
        (Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inr i)) -
         Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inl i)))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_sin_mid_sub z j (Sum.inr i)).sub
          (differentiableAt_sin_mid_sub z j (Sum.inl i))
    have hs2 : DifferentiableAt ℝ
        (fun w => ∑ j : Fin N, Real.sin (w (Sum.inl j) - w (Sum.inl i))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        differentiableAt_sin_proj_sub z (Sum.inl j) (Sum.inl i)
    have hs3 : DifferentiableAt ℝ
        (fun w => ∑ j : Fin N, Real.sin (w (Sum.inr j) - w (Sum.inr i))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        differentiableAt_sin_proj_sub z (Sum.inr j) (Sum.inr i)
    have hs4 : DifferentiableAt ℝ (fun w => ∑ j : Fin N,
        (Real.sin (w (Sum.inl j) - w (Sum.inr i)) -
         Real.sin (w (Sum.inr j) - w (Sum.inl i)))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_sin_proj_sub z (Sum.inl j) (Sum.inr i)).sub
          (differentiableAt_sin_proj_sub z (Sum.inr j) (Sum.inl i))
    exact (((hs1.const_mul _).add (hs2.const_mul _)).add (hs3.const_mul _)).sub
      (hs4.const_mul _)
  | inr i =>
    have hfun : (fun w => swarmalatorVecXiEta J K w (Sum.inr i)) = fun w =>
        (K / (2 * N)) * ∑ j : Fin N,
          (Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inr i)) -
           Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inl i))) +
        (1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (w (Sum.inr j) - w (Sum.inr i)) +
        (1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (w (Sum.inl j) - w (Sum.inl i)) +
        (K / (4 * N)) * ∑ j : Fin N,
          (Real.sin (w (Sum.inl j) - w (Sum.inr i)) -
           Real.sin (w (Sum.inr j) - w (Sum.inl i))) := by
      ext w
      simp [swarmalatorVecXiEta_apply_inr, velocityEta_apply]
    rw [hfun]
    have hs1 : DifferentiableAt ℝ (fun w => ∑ j : Fin N,
        (Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inr i)) -
         Real.sin ((w (Sum.inl j) + w (Sum.inr j)) / 2 - w (Sum.inl i)))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_sin_mid_sub z j (Sum.inr i)).sub
          (differentiableAt_sin_mid_sub z j (Sum.inl i))
    have hs2 : DifferentiableAt ℝ
        (fun w => ∑ j : Fin N, Real.sin (w (Sum.inr j) - w (Sum.inr i))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        differentiableAt_sin_proj_sub z (Sum.inr j) (Sum.inr i)
    have hs3 : DifferentiableAt ℝ
        (fun w => ∑ j : Fin N, Real.sin (w (Sum.inl j) - w (Sum.inl i))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        differentiableAt_sin_proj_sub z (Sum.inl j) (Sum.inl i)
    have hs4 : DifferentiableAt ℝ (fun w => ∑ j : Fin N,
        (Real.sin (w (Sum.inl j) - w (Sum.inr i)) -
         Real.sin (w (Sum.inr j) - w (Sum.inl i)))) z :=
      DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_sin_proj_sub z (Sum.inl j) (Sum.inr i)).sub
          (differentiableAt_sin_proj_sub z (Sum.inr j) (Sum.inl i))
    exact (((hs1.const_mul _).add (hs2.const_mul _)).add (hs3.const_mul _)).add
      (hs4.const_mul _)

end Papers.arxiv_2504_14912
