module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2503_05334.GaussianSobolev
public import Papers.arxiv_2503_05334.MedianQMC

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Log-Normal Random Elliptic PDE in Weighted Unanchored Sobolev Spaces (Section 4.3)

This module formalizes Example 3 (Section 4.3) of Ye, Dick, and Wang (arXiv:2503.05334):
the one-dimensional elliptic boundary value problem
`-(d/dx) (a^s(x, y) du^s/dx) = 1` on `[0, 1]` with `u^s(0, y) = u^s(1, y) = 0`, where
`a^s(x, y) = exp (∑_{j=1}^s j^{-2} sin(2 j π x) y_j)` and `y_1, ..., y_s` are i.i.d. standard
normal random variables.

## Main declarations

* `pdeCoeffCoord`, `pdeCoeff`, `pdeIntegrationConst`, `pdeSolution`:
  diffusion coefficient `a^s(x, y)`, normalization constant `c(y)`, and closed-form solution
  `u^s(x, y)` (`Eq. (4.5)`).
* `pdeSolution_zero`, `pdeSolution_one`, `hasDerivAt_pdeSolution`, `contDiff_pdeSolution_space`,
  `hasDerivAt_pdeCoeff_mul_deriv_pdeSolution`, `pdeSolution_ode`, `eq_pdeSolution_of_ode`:
  verification of the Dirichlet boundary conditions, smoothness, differential equation, and
  uniqueness on `[0, 1]`.
* `contDiff_pdeIntegrationConst`, `contDiff_pdeSolution_param`, `isMixedSmoothReal_pdeSolution`,
  `exists_exp_bound_mixedPartialDeriv_pdeSolution`: smoothness and exact exponential derivative
  bounds `|∂^u u^s(x₀, y)| ≤ K u * ∏ j, exp(((j : ℝ) + 1)^(-2 : ℤ) * |y j|)` for `x₀ ∈ [0, 1]`.
* `pdeLambda`, `pdeEta`, `pdeAlpha`, `pdeWeight`, `pdeRho`, `pdeBTildeSq`, `pdeGamma`,
  `pdeSolution_mem_weightedSobolevSpace`: Graham et al. (2015) parameters, positivity and Fourier
  decay estimates, and `WeightedSobolevSpace` membership under standard Lean axioms.
* `pdeCor1Eps`, `pdeSolution_prob_abs_medianQMC_sub_gt_le`,
  `pdeSolution_prob_abs_medianQMC_sub_ge_le`, `pdeBenchmark_mem_weightedSobolevSpace`,
  `pdeBenchmark_medianQMC_prob_gt_le`, `pdeBenchmark_medianQMC_prob_ge_le`:
  general median QMC bounds and Section 4.3 instantiation (`s = 30`, `x₀ ∈ {1/3, 2/3}`, `k = 11`,
  `N = 2^m` for `m ∈ {4, ..., 15}`).

## Source correspondence

Corresponds to Section 4.3 (`lines 667–730`, `Eq. (4.5)` and `Eq. (4.6)`) of
`median_main.tex`.
-/

public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Diffusion Coefficient, Integration Constant, Solution, and ODE Verification -/

section PdeDefinition

/-- Coordinate decay coefficient `b_j = (j + 1)^(-2)` (0-based indexing). -/
@[expose, nolint defsWithUnderscore]
def pdeCoeffCoord (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (-2 : ℤ)

/-- Definitional equation for `pdeCoeffCoord`. -/
lemma pdeCoeffCoord_def (j : ℕ) : pdeCoeffCoord j = ((j : ℝ) + 1) ^ (-2 : ℤ) := rfl

/-- Pointwise simplification of `pdeCoeffCoord`. -/
@[simp]
lemma pdeCoeffCoord_apply (j : ℕ) : pdeCoeffCoord j = (((j : ℝ) + 1) ^ 2)⁻¹ := by
  rw [pdeCoeffCoord, zpow_neg, zpow_two, sq]

/-- Positivity of `pdeCoeffCoord j` for every `j : ℕ`. -/
lemma pdeCoeffCoord_pos (j : ℕ) : 0 < pdeCoeffCoord j := by
  rw [pdeCoeffCoord_apply]
  positivity

/-- Monotonicity bound `pdeCoeffCoord j ≤ pdeCoeffCoord 1` for `j ≥ 1`. -/
lemma pdeCoeffCoord_le_one_of_pos {j : ℕ} (hj : 1 ≤ j) :
    pdeCoeffCoord j ≤ pdeCoeffCoord 1 := by
  rw [pdeCoeffCoord_apply, pdeCoeffCoord_apply]
  refine inv_anti₀ (by norm_num) ?_
  have hj' : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h1 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h1]
  nlinarith

/-- Log-normal random diffusion coefficient
`a^s(x, y) = exp (∑_{j=0}^{s-1} (j + 1)^{-2} sin(2 (j + 1) π x) y_j)`. -/
@[expose, nolint defsWithUnderscore]
def pdeCoeff (s : ℕ) (x : ℝ) (y : Fin s → ℝ) : ℝ :=
  Real.exp (∑ j : Fin s, pdeCoeffCoord j.1 * Real.sin (2 * ((j : ℝ) + 1) * Real.pi * x) * y j)

/-- Definitional equation for `pdeCoeff`. -/
lemma pdeCoeff_def (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    pdeCoeff s x y = Real.exp (∑ j : Fin s,
      pdeCoeffCoord j.1 * Real.sin (2 * ((j : ℝ) + 1) * Real.pi * x) * y j) := rfl

/-- Pointwise evaluation of `pdeCoeff`. -/
@[simp]
lemma pdeCoeff_apply (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    pdeCoeff s x y = Real.exp (∑ j : Fin s,
      pdeCoeffCoord j.1 * Real.sin (2 * ((j : ℝ) + 1) * Real.pi * x) * y j) := rfl

/-- Strict positivity of `pdeCoeff s x y`. -/
lemma pdeCoeff_pos (s : ℕ) (x : ℝ) (y : Fin s → ℝ) : 0 < pdeCoeff s x y :=
  Real.exp_pos _

/-- Nonvanishing of `pdeCoeff s x y`. -/
lemma pdeCoeff_ne_zero (s : ℕ) (x : ℝ) (y : Fin s → ℝ) : pdeCoeff s x y ≠ 0 :=
  (pdeCoeff_pos s x y).ne'

/-- At `y = 0`, `pdeCoeff s x 0 = 1`. -/
lemma pdeCoeff_zero_y (s : ℕ) (x : ℝ) : pdeCoeff s x 0 = 1 := by simp [pdeCoeff]

/-- Joint `C^∞` smoothness of `(x, y) ↦ pdeCoeff s x y`. -/
theorem contDiff_pdeCoeff (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin s → ℝ) ↦ pdeCoeff s p.1 p.2) := by
  refine (Real.contDiff_exp.of_le le_top).comp (ContDiff.sum fun j _ ↦ ?_)
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin s → ℝ) ↦
      Real.sin (2 * ((j : ℝ) + 1) * Real.pi * p.1)) :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul hsin).mul ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd)

/-- Continuity of `x ↦ pdeCoeff s x y` for fixed `y`. -/
lemma continuous_pdeCoeff_space (s : ℕ) (y : Fin s → ℝ) :
    Continuous (fun x : ℝ ↦ pdeCoeff s x y) := by
  simp only [pdeCoeff_apply]
  fun_prop

/-- Integration constant `c(y) = (∫_0^1 x / a^s(x, y) dx) / (∫_0^1 1 / a^s(x, y) dx)`. -/
@[expose, nolint defsWithUnderscore]
def pdeIntegrationConst (s : ℕ) (y : Fin s → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, x / pdeCoeff s x y) / (∫ x in (0 : ℝ)..1, (pdeCoeff s x y)⁻¹)

/-- Definitional equation for `pdeIntegrationConst`. -/
lemma pdeIntegrationConst_def (s : ℕ) (y : Fin s → ℝ) :
    pdeIntegrationConst s y =
      (∫ x in (0 : ℝ)..1, x / pdeCoeff s x y) / (∫ x in (0 : ℝ)..1, (pdeCoeff s x y)⁻¹) := rfl

/-- Strict positivity of the normalizing denominator `∫ x in 0..1, (pdeCoeff s x y)⁻¹`. -/
lemma integral_inv_pdeCoeff_pos (s : ℕ) (y : Fin s → ℝ) :
    0 < ∫ x in (0 : ℝ)..1, (pdeCoeff s x y)⁻¹ := by
  have hcont : Continuous (fun x : ℝ ↦ (pdeCoeff s x y)⁻¹) :=
    (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x _ ↦ (inv_pos.mpr (pdeCoeff_pos s x y)).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, inv_pos.mpr (pdeCoeff_pos s 0 y)⟩

/-- `pdeIntegrationConst s y` lies in `[0, 1]` for every `y : Fin s → ℝ`. -/
theorem pdeIntegrationConst_mem_Icc (s : ℕ) (y : Fin s → ℝ) :
    pdeIntegrationConst s y ∈ Icc (0 : ℝ) 1 := by
  have hden_pos := integral_inv_pdeCoeff_pos s y
  have hcont_inv : Continuous (fun x : ℝ ↦ (pdeCoeff s x y)⁻¹) :=
    (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
  have hcont_num : Continuous (fun x : ℝ ↦ x / pdeCoeff s x y) :=
    continuous_id.div (continuous_pdeCoeff_space s y) (pdeCoeff_ne_zero s · y)
  have hnum_nn : 0 ≤ ∫ x in (0 : ℝ)..1, x / pdeCoeff s x y :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ div_nonneg hx.1 (pdeCoeff_pos s x y).le
  have hnum_le : ∫ x in (0 : ℝ)..1, x / pdeCoeff s x y ≤ ∫ x in (0 : ℝ)..1, (pdeCoeff s x y)⁻¹ :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_num.intervalIntegrable 0 1)
      (hcont_inv.intervalIntegrable 0 1) fun x hx ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.mpr (pdeCoeff_pos s x y)).le hx.2
  rw [pdeIntegrationConst_def]
  exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

/-- At `y = 0`, `pdeIntegrationConst s 0 = 1 / 2`. -/
@[simp]
lemma pdeIntegrationConst_zero (s : ℕ) : pdeIntegrationConst s 0 = 1 / 2 := by
  rw [pdeIntegrationConst_def]
  simp_rw [pdeCoeff_zero_y, div_one, inv_one, integral_id, intervalIntegral.integral_const]
  norm_num

/-- Closed-form solution `u^s(x, y) = ∫_0^x (c(y) - t) / a^s(t, y) dt` (`Eq. (4.5)`). -/
@[expose, nolint defsWithUnderscore]
def pdeSolution (s : ℕ) (x : ℝ) (y : Fin s → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (pdeIntegrationConst s y - t) / pdeCoeff s t y

/-- Definitional equation for `pdeSolution`. -/
lemma pdeSolution_def (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    pdeSolution s x y = ∫ t in (0 : ℝ)..x, (pdeIntegrationConst s y - t) / pdeCoeff s t y := rfl

/-- At `y = 0`, `pdeSolution s x 0 = x * (1 - x) / 2`. -/
theorem pdeSolution_zero_y (s : ℕ) (x : ℝ) :
    pdeSolution s x 0 = x * (1 - x) / 2 := by
  rw [pdeSolution_def]
  simp_rw [pdeIntegrationConst_zero, pdeCoeff_zero_y, div_one]
  rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun t ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 x),
    intervalIntegral.integral_const, integral_id]
  ring

/-- For `x₀ ∈ (0, 1)`, the slice `y ↦ pdeSolution s x₀ y` is nonzero. -/
lemma pdeSolution_ne_zero_of_mem_Ioo (s : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    pdeSolution s x₀ ≠ 0 := by
  intro h
  have h0 : pdeSolution s x₀ 0 = 0 := congrFun h 0
  rw [pdeSolution_zero_y] at h0
  have hpos : 0 < x₀ * (1 - x₀) / 2 := div_pos (mul_pos hx₀.1 (sub_pos.mpr hx₀.2)) zero_lt_two
  linarith

/-- Left Dirichlet boundary condition `u^s(0, y) = 0`. -/
@[simp]
theorem pdeSolution_zero (s : ℕ) (y : Fin s → ℝ) : pdeSolution s 0 y = 0 := by
  rw [pdeSolution_def, intervalIntegral.integral_same]

/-- Right Dirichlet boundary condition `u^s(1, y) = 0`. -/
@[simp]
theorem pdeSolution_one (s : ℕ) (y : Fin s → ℝ) : pdeSolution s 1 y = 0 := by
  rw [pdeSolution_def]
  have hinv_cont : Continuous (fun t : ℝ ↦ (pdeCoeff s t y)⁻¹) :=
    (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
  have hid_cont : Continuous (fun t : ℝ ↦ t / pdeCoeff s t y) :=
    continuous_id.div (continuous_pdeCoeff_space s y) (pdeCoeff_ne_zero s · y)
  have hsplit : (fun t : ℝ ↦ (pdeIntegrationConst s y - t) / pdeCoeff s t y) =
      fun t ↦ pdeIntegrationConst s y * (pdeCoeff s t y)⁻¹ - t / pdeCoeff s t y := by
    ext t; ring
  rw [hsplit, intervalIntegral.integral_sub
    ((hinv_cont.intervalIntegrable 0 1).const_mul _) (hid_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, pdeIntegrationConst_def,
    div_mul_cancel₀ _ (integral_inv_pdeCoeff_pos s y).ne', sub_self]

/-- Spatial derivative `HasDerivAt` of `t ↦ pdeSolution s t y` at every `x : ℝ`. -/
theorem hasDerivAt_pdeSolution (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    HasDerivAt (fun t ↦ pdeSolution s t y) ((pdeIntegrationConst s y - x) / pdeCoeff s x y) x := by
  have hg : Continuous (fun t ↦ (pdeIntegrationConst s y - t) / pdeCoeff s t y) :=
    (continuous_const.sub continuous_id).div (continuous_pdeCoeff_space s y)
      (pdeCoeff_ne_zero s · y)
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- Explicit `deriv` formula for `t ↦ pdeSolution s t y`. -/
lemma deriv_pdeSolution (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    deriv (fun t ↦ pdeSolution s t y) x = (pdeIntegrationConst s y - x) / pdeCoeff s x y :=
  (hasDerivAt_pdeSolution s x y).deriv

/-- `C^∞` spatial regularity of `t ↦ pdeSolution s t y` on `ℝ`. -/
theorem contDiff_pdeSolution_space (s : ℕ) (y : Fin s → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ pdeSolution s t y) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_pdeSolution s t y).differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ pdeSolution s t y) =
      fun t ↦ (pdeIntegrationConst s y - t) / pdeCoeff s t y from funext (deriv_pdeSolution s · y)]
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ pdeCoeff s t y) := by
    refine (Real.contDiff_exp.of_le le_top).comp (ContDiff.sum fun j _ ↦ ?_)
    exact (contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp
      (contDiff_const.mul contDiff_id))).mul contDiff_const
  exact (contDiff_const.sub contDiff_id).div ha (pdeCoeff_ne_zero s · y)

/-- Exact differential identity `d/dx (a^s(x, y) u'^s(x, y)) = -1` for every `x : ℝ`. -/
theorem hasDerivAt_pdeCoeff_mul_deriv_pdeSolution (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    HasDerivAt (fun t ↦ pdeCoeff s t y * deriv (fun z ↦ pdeSolution s z y) t) (-1) x := by
  have hflux : (fun t ↦ pdeCoeff s t y * deriv (fun z ↦ pdeSolution s z y) t) =
      fun t ↦ pdeIntegrationConst s y - t := by
    ext t; rw [deriv_pdeSolution, mul_div_cancel₀ _ (pdeCoeff_ne_zero s t y)]
  rw [hflux]
  simpa using (hasDerivAt_const x (pdeIntegrationConst s y)).fun_sub (hasDerivAt_id x)

/-- Exact second-order ODE `-(a^s(x, y) u'^s(x, y))' = 1` for every `x : ℝ`. -/
theorem pdeSolution_ode (s : ℕ) (x : ℝ) (y : Fin s → ℝ) :
    -deriv (fun t ↦ pdeCoeff s t y * deriv (fun z ↦ pdeSolution s z y) t) x = 1 := by
  rw [(hasDerivAt_pdeCoeff_mul_deriv_pdeSolution s x y).deriv]
  norm_num

/-- Uniqueness of the BVP solution on `[0, 1]`. -/
theorem eq_pdeSolution_of_ode {s : ℕ} {y : Fin s → ℝ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc (0 : ℝ) 1))
    (hw_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ w x)
    (hw_0 : w 0 = 0) (hw_1 : w 1 = 0)
    (hw_ode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ pdeCoeff s t y * deriv w t) (-1) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, w x = pdeSolution s x y := by
  let g : ℝ → ℝ := fun t ↦ pdeCoeff s t y * deriv w t + t
  have hg_diff : DifferentiableOn ℝ g (Ioo (0 : ℝ) 1) := fun t ht ↦
    ((hw_ode t ht).differentiableAt.add differentiableAt_id).differentiableWithinAt
  have hg_deriv : (Ioo (0 : ℝ) 1).EqOn (deriv g) 0 := fun t ht ↦ by
    have hd : HasDerivAt g (-1 + 1) t := (hw_ode t ht).fun_add (hasDerivAt_id t)
    simpa [add_neg_cancel] using hd.deriv
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv
  have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w ((C - t) / pdeCoeff s t y) t := fun t ht ↦ by
    have hgt : pdeCoeff s t y * deriv w t + t = C := hC t ht
    have hd_eq : deriv w t = (C - t) / pdeCoeff s t y := by
      rw [eq_div_iff (pdeCoeff_ne_zero s t y), mul_comm]; linarith
    rw [← hd_eq]
    exact (hw_diff t ht).hasDerivAt
  have hw_int : ∀ x ∈ Icc (0 : ℝ) 1, w x = ∫ t in (0 : ℝ)..x, (C - t) / pdeCoeff s t y := by
    intro x hx
    have hf_cont : Continuous (fun t : ℝ ↦ (C - t) / pdeCoeff s t y) :=
      (continuous_const.sub continuous_id).div (continuous_pdeCoeff_space s y)
        (pdeCoeff_ne_zero s · y)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hw_cont.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht ↦ hw_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩) (hf_cont.intervalIntegrable 0 x)
    linarith [hw_0]
  have hC_eq : C = pdeIntegrationConst s y := by
    have h1 := hw_int 1 ⟨zero_le_one, le_rfl⟩
    rw [hw_1] at h1
    have hinv_cont : Continuous (fun t : ℝ ↦ (pdeCoeff s t y)⁻¹) :=
      (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
    have hid_cont : Continuous (fun t : ℝ ↦ t / pdeCoeff s t y) :=
      continuous_id.div (continuous_pdeCoeff_space s y) (pdeCoeff_ne_zero s · y)
    have hsplit : (fun t : ℝ ↦ (C - t) / pdeCoeff s t y) =
        fun t ↦ C * (pdeCoeff s t y)⁻¹ - t / pdeCoeff s t y := by ext t; ring
    rw [hsplit, intervalIntegral.integral_sub
      ((hinv_cont.intervalIntegrable 0 1).const_mul _) (hid_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul] at h1
    rw [pdeIntegrationConst_def, eq_div_iff (integral_inv_pdeCoeff_pos s y).ne']
    linarith
  intro x hx
  rw [hw_int x hx, hC_eq, pdeSolution_def]

end PdeDefinition

/-! ### Part 2: Smoothness Bridge, `InPDENormRing`, `InPDEFunc`, and Exponential Bounds -/

section SmoothBridge

private lemma contDiff_finCons_real (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (X × ℝ) × (Fin s → ℝ) ↦
      (q.1.1, (Fin.cons q.1.2 q.2 : Fin (s + 1) → ℝ))) :=
  (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun i ↦
    Fin.cases (contDiff_snd.comp contDiff_fst)
      (fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd) i)

private lemma contDiff_prodCons_split (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : X × (Fin (s + 1) → ℝ) ↦ ((p.1, p.2 0), Fin.tail p.2)) :=
  (contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd)).prodMk
    (contDiff_pi.mpr fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j.succ).comp contDiff_snd)

private lemma contDiff_mixedPartialDeriv_param :
    ∀ {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {G : X × (Fin s → ℝ) → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) G → ∀ u : Finset (Fin s),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : X × (Fin s → ℝ) ↦
          QMC.mixedPartialDeriv (mixedSubsetIndicator u) (fun z ↦ G (p.1, z)) p.2)
  | 0, _, _, _, G, hG, _ => by simpa [QMC.mixedPartialDeriv] using hG
  | s + 1, X, _, _, G, hG, u => by
    let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let H : (X × ℝ) × (Fin s → ℝ) → ℝ := fun q ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ G (q.1.1, Fin.cons q.1.2 z)) q.2
    have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
      contDiff_mixedPartialDeriv_param (hG.comp (contDiff_finCons_real X)) u'
    have htail : Fin.tail (mixedSubsetIndicator u) = mixedSubsetIndicator u' := by
      ext j; simp [Fin.tail, u']
    have heq : (fun p : X × (Fin (s + 1) → ℝ) ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator u) (fun z ↦ G (p.1, z)) p.2) =
        if (0 : Fin (s + 1)) ∈ u then
          fun p ↦ fderiv ℝ H ((p.1, p.2 0), Fin.tail p.2) (((0 : X), (1 : ℝ)), (0 : Fin s → ℝ))
        else fun p ↦ H ((p.1, p.2 0), Fin.tail p.2) := by
      ext p
      rw [QMC.mixedPartialDeriv_succ, htail]
      by_cases h0 : (0 : Fin (s + 1)) ∈ u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
        have hidx : mixedSubsetIndicator u 0 = 1 := by simp [h0]
        rw [hidx, iteratedDeriv_one]
        have hline : HasDerivAt (fun t : ℝ ↦ ((p.1, t), Fin.tail p.2))
            (((0 : X), (1 : ℝ)), (0 : Fin s → ℝ)) (p.2 0) :=
          ((hasDerivAt_const (p.2 0) p.1).prodMk (hasDerivAt_id (p.2 0))).prodMk
            (hasDerivAt_const (p.2 0) (Fin.tail p.2))
        have hderiv := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (p.2 0) hline
        change deriv (H ∘ fun t : ℝ ↦ ((p.1, t), Fin.tail p.2)) (p.2 0) = _
        rw [hderiv.deriv]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        have hidx : mixedSubsetIndicator u 0 = 0 := by simp [h0]
        rw [hidx, iteratedDeriv_zero]
    rw [heq]
    split_ifs
    · exact ((hH.fderiv_right (by simp)).clm_apply contDiff_const).comp (contDiff_prodCons_split X)
    · exact hH.comp (contDiff_prodCons_split X)

private lemma contDiff_infty_isMixedSmoothReal {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsMixedSmoothReal f := by
  induction s with
  | zero => trivial
  | succ s ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro u
      have hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin (s + 1) → ℝ) ↦ f p.2) :=
        hf.comp contDiff_snd
      have hmap : Continuous (fun x : Fin (s + 1) → ℝ ↦ ((0 : ℝ), x)) :=
        (continuous_const : Continuous (fun _ : Fin (s + 1) → ℝ ↦ (0 : ℝ))).prodMk continuous_id
      exact (contDiff_mixedPartialDeriv_param hG u).continuous.comp hmap
    · intro u' y t
      have hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin s → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
        hf.comp (contDiff_pi.mpr fun i ↦ Fin.cases contDiff_fst
          (fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd) i)
      have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ QMC.mixedPartialDeriv
          (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons r z)) y) t := by
        have h1 : DifferentiableAt ℝ (fun p : ℝ × (Fin s → ℝ) ↦ QMC.mixedPartialDeriv
            (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons p.1 z)) p.2) (t, y) :=
          (contDiff_mixedPartialDeriv_param hG u').differentiable (by simp) (t, y)
        exact h1.comp t ((differentiableAt_fun_id : DifferentiableAt ℝ (fun r : ℝ ↦ r) t).prodMk
          (differentiableAt_const y))
      have hderiv_eq : QMC.mixedPartialDeriv
          (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) f (Fin.cons t y) =
          deriv (fun r ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u')
            (fun z ↦ f (Fin.cons r z)) y) t := by
        have h0 : mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s))) 0 = 1 := by simp
        have htail : Fin.tail (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) =
            mixedSubsetIndicator u' := by ext j; simp [Fin.tail]
        rw [QMC.mixedPartialDeriv_succ, h0, htail, iteratedDeriv_one]
        simp [Fin.cons_zero, Fin.tail_cons]
      rw [hderiv_eq]
      exact hdiff.hasDerivAt
    · intro r
      exact ih (hf.comp (contDiff_pi.mpr fun i ↦
        Fin.cases contDiff_const (fun j ↦ contDiff_apply ℝ (fun _ ↦ ℝ) j) i))

end SmoothBridge

section ExponentialBounds

private def pdeInvCoeff (s : ℕ) (t : ℝ) (y : Fin s → ℝ) : ℝ :=
  (pdeCoeff s t y)⁻¹

private def pdeTrigMode (j : ℕ) (t : ℝ) : ℝ :=
  -pdeCoeffCoord j * Real.sin (2 * ((j : ℝ) + 1) * Real.pi * t)

private def pdeNormExpect (s : ℕ) (w : ℝ → ℝ) (y : Fin s → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, w t * pdeInvCoeff s t y) / (∫ t in (0 : ℝ)..1, pdeInvCoeff s t y)

private def pdePrefixInt (s : ℕ) (x₀ : ℝ) (w : ℝ → ℝ) (y : Fin s → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x₀, w t * pdeInvCoeff s t y

private lemma contDiff_pdeTrigMode (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (pdeTrigMode j) :=
  contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id))

private lemma abs_pdeTrigMode_le (j : ℕ) (t : ℝ) :
    |pdeTrigMode j t| ≤ pdeCoeffCoord j := by
  rw [pdeTrigMode, abs_mul, abs_neg, abs_of_pos (pdeCoeffCoord_pos j)]
  exact mul_le_of_le_one_right (pdeCoeffCoord_pos j).le (Real.abs_sin_le_one _)

private lemma pdeInvCoeff_eq_exp (s : ℕ) (t : ℝ) (y : Fin s → ℝ) :
    pdeInvCoeff s t y = Real.exp (∑ j : Fin s, pdeTrigMode j.1 t * y j) := by
  rw [pdeInvCoeff, pdeCoeff_apply, ← Real.exp_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [pdeTrigMode]; ring

private lemma pdeInvCoeff_pos (s : ℕ) (t : ℝ) (y : Fin s → ℝ) : 0 < pdeInvCoeff s t y :=
  inv_pos.mpr (pdeCoeff_pos s t y)

private lemma pdeInvCoeff_le_prod_exp (s : ℕ) (t : ℝ) (y : Fin s → ℝ) :
    pdeInvCoeff s t y ≤ ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|) := by
  rw [pdeInvCoeff_eq_exp, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_)
  calc
    pdeTrigMode j.1 t * y j ≤ |pdeTrigMode j.1 t * y j| := le_abs_self _
    _ = |pdeTrigMode j.1 t| * |y j| := abs_mul _ _
    _ ≤ pdeCoeffCoord j.1 * |y j| :=
      mul_le_mul_of_nonneg_right (abs_pdeTrigMode_le j.1 t) (abs_nonneg _)

private lemma pdeInvCoeff_add_single (s : ℕ) (t : ℝ) (y : Fin s → ℝ) (j : Fin s) (r : ℝ) :
    pdeInvCoeff s t (y + r • (Pi.single j 1 : Fin s → ℝ)) =
      pdeInvCoeff s t y * Real.exp (r * pdeTrigMode j.1 t) := by
  rw [pdeInvCoeff_eq_exp, pdeInvCoeff_eq_exp, ← Real.exp_add]
  congr 1
  have hterm : ∀ i : Fin s,
      pdeTrigMode i.1 t * (y + r • (Pi.single j 1 : Fin s → ℝ)) i =
        pdeTrigMode i.1 t * y i + if i = j then r * pdeTrigMode j.1 t else 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        mul_one, ite_true]; ring
    · simp [hij]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma contDiff_pdeInvCoeff (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin s → ℝ) × ℝ ↦ pdeInvCoeff s p.2 p.1) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin s → ℝ) × ℝ ↦ pdeCoeff s p.2 p.1) := by
    refine (Real.contDiff_exp.of_le le_top).comp (ContDiff.sum fun j _ ↦ ?_)
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin s → ℝ) × ℝ ↦
        Real.sin (2 * ((j : ℝ) + 1) * Real.pi * p.2)) :=
      (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_snd)
    exact (contDiff_const.mul hsin).mul ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_fst)
  exact hexp.inv fun p ↦ pdeCoeff_ne_zero s p.2 p.1

private lemma contDiff_pdeInt {s : ℕ} (a b : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin s → ℝ ↦ ∫ t in a..b, w t * pdeInvCoeff s t y) :=
  ((hw.comp contDiff_snd).mul (contDiff_pdeInvCoeff s)).parametric_intervalIntegral (n := (⊤ : ℕ∞))

private lemma hasDerivAt_single_cd {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : Fin d) (y : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • (Pi.single j 1 : Fin d → ℝ)))
      (fderiv ℝ f y (Pi.single j 1 : Fin d → ℝ)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (Pi.single j 1 : Fin d → ℝ))
      (Pi.single j 1 : Fin d → ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)).const_add y
  have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • (Pi.single j 1 : Fin d → ℝ)) := by
    simpa only [zero_smul, add_zero] using (hf.differentiable (by simp) y).hasFDerivAt
  exact hfd.comp_hasDerivAt 0 hline

private lemma fderiv_single_eq_deriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : Fin d) (y : Fin d → ℝ) :
    fderiv ℝ f y (Pi.single j 1 : Fin d → ℝ) =
      deriv (fun t : ℝ ↦ f (y + t • (Pi.single j 1 : Fin d → ℝ))) 0 :=
  (hasDerivAt_single_cd hf j y).deriv.symm

private lemma hasDerivAt_pdeInt_single {s : ℕ} (a b : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (j : Fin s) (y : Fin s → ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ t in a..b, w t * pdeInvCoeff s t (y + r • (Pi.single j 1)))
      (∫ t in a..b, w t * pdeTrigMode j.1 t * pdeInvCoeff s t y) 0 := by
  let F : ℝ → ℝ → ℝ := fun r t ↦ w t * pdeInvCoeff s t y * Real.exp (r * pdeTrigMode j.1 t)
  let F' : ℝ → ℝ → ℝ := fun r t ↦
    (w t * pdeTrigMode j.1 t * pdeInvCoeff s t y) * Real.exp (r * pdeTrigMode j.1 t)
  let bound : ℝ → ℝ := fun t ↦
    |w t * pdeTrigMode j.1 t * pdeInvCoeff s t y| * Real.exp (pdeCoeffCoord j.1)
  have hF_eq : ∀ r t : ℝ, w t * pdeInvCoeff s t (y + r • (Pi.single j 1)) = F r t := fun r t ↦ by
    simp only [F, pdeInvCoeff_add_single]; ring
  simp_rw [hF_eq]
  have hinv_c : Continuous (fun t ↦ pdeInvCoeff s t y) :=
    (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
  have hcont_F : ∀ r : ℝ, Continuous (F r) := fun r ↦
    (hw.continuous.mul hinv_c).mul
      (Real.continuous_exp.comp (continuous_const.mul (contDiff_pdeTrigMode j.1).continuous))
  have hcont_F' : Continuous (F' 0) :=
    ((hw.continuous.mul (contDiff_pdeTrigMode j.1).continuous).mul hinv_c).mul
      (Real.continuous_exp.comp (continuous_const.mul (contDiff_pdeTrigMode j.1).continuous))
  have hcont_bound : Continuous bound :=
    (((hw.continuous.mul (contDiff_pdeTrigMode j.1).continuous).mul hinv_c).abs).mul
      continuous_const
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1)
    (F := F) (F' := F') (bound := bound)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun r ↦ (hcont_F r).aestronglyMeasurable)
    ((hcont_F 0).intervalIntegrable a b) hcont_F'.aestronglyMeasurable
    (ae_of_all _ fun t _ r hr ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      calc
        r * pdeTrigMode j.1 t ≤ |r * pdeTrigMode j.1 t| := le_abs_self _
        _ = |r| * |pdeTrigMode j.1 t| := abs_mul _ _
        _ ≤ 1 * pdeCoeffCoord j.1 :=
          mul_le_mul hr_abs (abs_pdeTrigMode_le j.1 t) (abs_nonneg _) zero_le_one
        _ = pdeCoeffCoord j.1 := one_mul _)
    (hcont_bound.intervalIntegrable a b)
    (ae_of_all _ fun t _ r _ ↦ by
      have hexp : HasDerivAt (fun r' : ℝ ↦ Real.exp (r' * pdeTrigMode j.1 t))
          (pdeTrigMode j.1 t * Real.exp (r * pdeTrigMode j.1 t)) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).mul_const (pdeTrigMode j.1 t)).exp
      refine (hexp.const_mul (w t * pdeInvCoeff s t y)).congr_deriv ?_
      simp only [F']; ring)
  refine hdom.2.congr_deriv ?_
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ by simp [F'])

private inductive InPDENormRing (s : ℕ) : ((Fin s → ℝ) → ℝ) → Prop where
  | const (r : ℝ) : InPDENormRing s (fun _ ↦ r)
  | expect (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) : InPDENormRing s (pdeNormExpect s w)
  | add {f g : (Fin s → ℝ) → ℝ} : InPDENormRing s f → InPDENormRing s g →
      InPDENormRing s (fun y ↦ f y + g y)
  | mul {f g : (Fin s → ℝ) → ℝ} : InPDENormRing s f → InPDENormRing s g →
      InPDENormRing s (fun y ↦ f y * g y)

private lemma inPDENormRing_neg {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : InPDENormRing s f) :
    InPDENormRing s (fun y ↦ -f y) := by
  have heq : (fun y ↦ -f y) = fun y ↦ (-1 : ℝ) * f y := by ext y; ring
  rw [heq]; exact .mul (.const (-1)) hf

private lemma inPDENormRing_sub {s : ℕ} {f g : (Fin s → ℝ) → ℝ}
    (hf : InPDENormRing s f) (hg : InPDENormRing s g) :
    InPDENormRing s (fun y ↦ f y - g y) := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) := by ext y; ring
  rw [heq]; exact .add hf (inPDENormRing_neg hg)

private lemma contDiff_inPDENormRing {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : InPDENormRing s f) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  induction hf with
  | const _ => exact contDiff_const
  | expect w hw =>
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin s → ℝ ↦ ∫ t in (0 : ℝ)..1, pdeInvCoeff s t y) := by
      simpa only [one_mul] using contDiff_pdeInt (s := s) 0 1 (w := fun _ ↦ (1 : ℝ)) contDiff_const
    refine (contDiff_pdeInt 0 1 hw).div hden fun y ↦ ?_
    simpa [pdeInvCoeff] using (integral_inv_pdeCoeff_pos s y).ne'
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

private lemma bounded_inPDENormRing {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : InPDENormRing s f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Fin s → ℝ, |f y| ≤ M := by
  induction hf with
  | const r => exact ⟨|r|, abs_nonneg r, fun _ ↦ le_rfl⟩
  | expect w hw =>
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hw.continuous.abs.continuousOn
    refine ⟨|w t₀|, abs_nonneg _, fun y ↦ ?_⟩
    have hden_pos : 0 < ∫ t in (0 : ℝ)..1, pdeInvCoeff s t y := by
      simpa [pdeInvCoeff] using integral_inv_pdeCoeff_pos s y
    have hcont_den : Continuous (fun t : ℝ ↦ pdeInvCoeff s t y) :=
      (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
    have hcont_num : Continuous (fun t : ℝ ↦ w t * pdeInvCoeff s t y) := hw.continuous.mul hcont_den
    have hle : |∫ t in (0 : ℝ)..1, w t * pdeInvCoeff s t y| ≤
        |w t₀| * ∫ t in (0 : ℝ)..1, pdeInvCoeff s t y := by
      calc
        |∫ t in (0 : ℝ)..1, w t * pdeInvCoeff s t y|
            ≤ ∫ t in (0 : ℝ)..1, |w t * pdeInvCoeff s t y| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, |w t₀| * pdeInvCoeff s t y := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_num.abs.intervalIntegrable 0 1) ((hcont_den.intervalIntegrable 0 1).const_mul _)
            fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (pdeInvCoeff_pos s t y)]
          exact mul_le_mul_of_nonneg_right (ht₀ ht) (pdeInvCoeff_pos s t y).le
        _ = |w t₀| * ∫ t in (0 : ℝ)..1, pdeInvCoeff s t y := intervalIntegral.integral_const_mul _ _
    rw [pdeNormExpect, abs_div, abs_of_pos hden_pos]
    exact (div_le_iff₀ hden_pos).mpr hle
  | add _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, h1⟩ := ih₁; obtain ⟨M₂, hM₂, h2⟩ := ih₂
    exact ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun y ↦ (abs_add_le _ _).trans (add_le_add (h1 y) (h2 y))⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, h1⟩ := ih₁; obtain ⟨M₂, hM₂, h2⟩ := ih₂
    refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun y ↦ ?_⟩
    rw [abs_mul]; exact mul_le_mul (h1 y) (h2 y) (abs_nonneg _) hM₁

private lemma fderiv_pdeNormExpect_single {s : ℕ} {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (j : Fin s) (y : Fin s → ℝ) :
    fderiv ℝ (pdeNormExpect s w) y (Pi.single j 1) =
      pdeNormExpect s (fun t ↦ w t * pdeTrigMode j.1 t) y -
        pdeNormExpect s w y * pdeNormExpect s (pdeTrigMode j.1) y := by
  rw [fderiv_single_eq_deriv (contDiff_inPDENormRing (.expect w hw)) j y]
  have hnum := hasDerivAt_pdeInt_single (s := s) 0 1 hw j y
  have hden := hasDerivAt_pdeInt_single (s := s) 0 1 (w := fun _ ↦ (1 : ℝ)) contDiff_const j y
  have hden_ne : (∫ t in (0 : ℝ)..1, (1 : ℝ) * pdeInvCoeff s t (y + (0 : ℝ) • Pi.single j 1)) ≠
      0 := by simpa [one_mul, pdeInvCoeff] using (integral_inv_pdeCoeff_pos s y).ne'
  have hdiv := hnum.fun_div hden hden_ne
  have heq_line : (fun r : ℝ ↦ pdeNormExpect s w (y + r • Pi.single j 1)) =
      fun r : ℝ ↦ (∫ t in (0 : ℝ)..1, w t * pdeInvCoeff s t (y + r • Pi.single j 1)) /
        (∫ t in (0 : ℝ)..1, (1 : ℝ) * pdeInvCoeff s t (y + r • Pi.single j 1)) := by
    ext r; simp [pdeNormExpect, one_mul]
  rw [heq_line, hdiv.deriv]
  simp only [zero_smul, add_zero, one_mul, pdeNormExpect]
  have hD_ne : ∫ t in (0 : ℝ)..1, pdeInvCoeff s t y ≠ 0 := by
    simpa [pdeInvCoeff] using (integral_inv_pdeCoeff_pos s y).ne'
  field_simp [hD_ne]

private lemma inPDENormRing_fderiv_single {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : InPDENormRing s f)
    (j : Fin s) : InPDENormRing s (fun y ↦ fderiv ℝ f y (Pi.single j 1)) := by
  induction hf with
  | const r =>
    have heq : (fun y : Fin s → ℝ ↦ fderiv ℝ (fun _ ↦ r) y (Pi.single j 1)) = fun _ ↦ 0 := by
      ext y; simp
    rw [heq]; exact .const 0
  | expect w hw =>
    rw [show (fun y : Fin s → ℝ ↦ fderiv ℝ (pdeNormExpect s w) y (Pi.single j 1)) =
        fun y ↦ pdeNormExpect s (fun t ↦ w t * pdeTrigMode j.1 t) y -
          pdeNormExpect s w y * pdeNormExpect s (pdeTrigMode j.1) y from
      funext (fderiv_pdeNormExpect_single hw j)]
    exact inPDENormRing_sub (.expect _ (hw.mul (contDiff_pdeTrigMode j.1)))
      (.mul (.expect w hw) (.expect _ (contDiff_pdeTrigMode j.1)))
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hcd₁ := contDiff_inPDENormRing hf₁; have hcd₂ := contDiff_inPDENormRing hf₂
    have heq : (fun y : Fin s → ℝ ↦ fderiv ℝ (fun z ↦ f₁ z + f₂ z) y (Pi.single j 1)) =
        fun y ↦ fderiv ℝ f₁ y (Pi.single j 1) + fderiv ℝ f₂ y (Pi.single j 1) := by
      ext y; rw [fderiv_single_eq_deriv (hcd₁.add hcd₂) j y]
      exact ((hasDerivAt_single_cd hcd₁ j y).fun_add (hasDerivAt_single_cd hcd₂ j y)).deriv
    rw [heq]; exact .add ih₁ ih₂
  | @mul f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hcd₁ := contDiff_inPDENormRing hf₁; have hcd₂ := contDiff_inPDENormRing hf₂
    have heq : (fun y : Fin s → ℝ ↦ fderiv ℝ (fun z ↦ f₁ z * f₂ z) y (Pi.single j 1)) =
        fun y ↦ fderiv ℝ f₁ y (Pi.single j 1) * f₂ y + f₁ y * fderiv ℝ f₂ y (Pi.single j 1) := by
      ext y; rw [fderiv_single_eq_deriv (hcd₁.mul hcd₂) j y]
      simpa using ((hasDerivAt_single_cd hcd₁ j y).fun_mul (hasDerivAt_single_cd hcd₂ j y)).deriv
    rw [heq]; exact .add (.mul ih₁ hf₂) (.mul hf₁ ih₂)

private inductive InPDEFunc (s : ℕ) (x₀ : ℝ) : ((Fin s → ℝ) → ℝ) → Prop where
  | zero : InPDEFunc s x₀ (fun _ ↦ 0)
  | term (c : (Fin s → ℝ) → ℝ) (w : ℝ → ℝ) (hc : InPDENormRing s c) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
      InPDEFunc s x₀ (fun y ↦ c y * pdePrefixInt s x₀ w y)
  | add {f g : (Fin s → ℝ) → ℝ} : InPDEFunc s x₀ f → InPDEFunc s x₀ g →
      InPDEFunc s x₀ (fun y ↦ f y + g y)

private lemma contDiff_inPDEFunc {s : ℕ} {x₀ : ℝ} {f : (Fin s → ℝ) → ℝ} (hf : InPDEFunc s x₀ f) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  induction hf with
  | zero => exact contDiff_const
  | term _ _ hc hw => exact (contDiff_inPDENormRing hc).mul (contDiff_pdeInt 0 x₀ hw)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

private lemma exp_bound_inPDEFunc {s : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {f : (Fin s → ℝ) → ℝ} (hf : InPDEFunc s x₀ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Fin s → ℝ,
      |f y| ≤ M * ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|) := by
  induction hf with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | term c w hc hw =>
    obtain ⟨M_c, hM_c_nn, hc_bd⟩ := bounded_inPDENormRing hc
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hw.continuous.abs.continuousOn
    refine ⟨M_c * |w t₀|, mul_nonneg hM_c_nn (abs_nonneg _), fun y ↦ ?_⟩
    let Eprod := ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|)
    have hE_nn : 0 ≤ Eprod := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hcont : Continuous (fun t : ℝ ↦ w t * pdeInvCoeff s t y) :=
      hw.continuous.mul ((continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y))
    have hint_bd : |pdePrefixInt s x₀ w y| ≤ |w t₀| * Eprod := by
      rw [pdePrefixInt]
      calc
        |∫ t in (0 : ℝ)..x₀, w t * pdeInvCoeff s t y|
            ≤ ∫ t in (0 : ℝ)..x₀, |w t * pdeInvCoeff s t y| :=
          intervalIntegral.abs_integral_le_integral_abs hx₀.1
        _ ≤ ∫ _t in (0 : ℝ)..x₀, |w t₀| * Eprod := by
          refine intervalIntegral.integral_mono_on hx₀.1 (hcont.abs.intervalIntegrable 0 x₀)
            intervalIntegrable_const fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (pdeInvCoeff_pos s t y)]
          exact mul_le_mul (ht₀ ⟨ht.1, ht.2.trans hx₀.2⟩) (pdeInvCoeff_le_prod_exp s t y)
            (pdeInvCoeff_pos s t y).le (abs_nonneg _)
        _ = (x₀ - 0) * (|w t₀| * Eprod) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * (|w t₀| * Eprod) :=
          mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) (mul_nonneg (abs_nonneg _) hE_nn)
        _ = |w t₀| * Eprod := one_mul _
    rw [abs_mul]
    calc
      |c y| * |pdePrefixInt s x₀ w y| ≤ M_c * (|w t₀| * Eprod) :=
        mul_le_mul (hc_bd y) hint_bd (abs_nonneg _) hM_c_nn
      _ = M_c * |w t₀| * Eprod := by ring
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, h1⟩ := ih₁; obtain ⟨M₂, hM₂, h2⟩ := ih₂
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun y ↦ ?_⟩
    calc
      |f₁ y + f₂ y| ≤ |f₁ y| + |f₂ y| := abs_add_le _ _
      _ ≤ M₁ * (∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|)) +
            M₂ * (∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|)) := add_le_add (h1 y) (h2 y)
      _ = (M₁ + M₂) * ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|) := by ring

private lemma inPDEFunc_fderiv_single {s : ℕ} {x₀ : ℝ} {f : (Fin s → ℝ) → ℝ} (hf : InPDEFunc s x₀ f)
    (j : Fin s) : InPDEFunc s x₀ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) := by
  induction hf with
  | zero =>
    have heq : (fun y : Fin s → ℝ ↦ fderiv ℝ (fun _ : Fin s → ℝ ↦ (0 : ℝ)) y (Pi.single j 1)) =
        fun _ ↦ 0 := by ext y; simp
    rw [heq]; exact .zero
  | term c w hc hw =>
    have hc_cd := contDiff_inPDENormRing hc
    have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (pdePrefixInt s x₀ w) := contDiff_pdeInt 0 x₀ hw
    have hp_deriv : ∀ y, fderiv ℝ (pdePrefixInt s x₀ w) y (Pi.single j 1) =
        pdePrefixInt s x₀ (fun t ↦ w t * pdeTrigMode j.1 t) y := fun y ↦ by
      rw [fderiv_single_eq_deriv hp_cd j y]
      exact (hasDerivAt_pdeInt_single 0 x₀ hw j y).deriv
    have heq : (fun y : Fin s → ℝ ↦
        fderiv ℝ (fun z ↦ c z * pdePrefixInt s x₀ w z) y (Pi.single j 1)) =
        fun y ↦ fderiv ℝ c y (Pi.single j 1) * pdePrefixInt s x₀ w y +
          c y * pdePrefixInt s x₀ (fun t ↦ w t * pdeTrigMode j.1 t) y := by
      ext y; rw [fderiv_single_eq_deriv (hc_cd.mul hp_cd) j y]
      simpa [hp_deriv y] using
        ((hasDerivAt_single_cd hc_cd j y).fun_mul (hasDerivAt_single_cd hp_cd j y)).deriv
    rw [heq]
    exact .add (.term _ _ (inPDENormRing_fderiv_single hc j) hw)
      (.term _ _ hc (hw.mul (contDiff_pdeTrigMode j.1)))
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hcd₁ := contDiff_inPDEFunc hf₁; have hcd₂ := contDiff_inPDEFunc hf₂
    have heq : (fun y : Fin s → ℝ ↦ fderiv ℝ (fun z ↦ f₁ z + f₂ z) y (Pi.single j 1)) =
        fun y ↦ fderiv ℝ f₁ y (Pi.single j 1) + fderiv ℝ f₂ y (Pi.single j 1) := by
      ext y; rw [fderiv_single_eq_deriv (hcd₁.add hcd₂) j y]
      exact ((hasDerivAt_single_cd hcd₁ j y).fun_add (hasDerivAt_single_cd hcd₂ j y)).deriv
    rw [heq]; exact .add ih₁ ih₂

private def applyCoordDerivs {d : ℕ} :
    ∀ {s : ℕ}, Finset (Fin s) → (Fin s → Fin d) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _, g => g
  | s + 1, u, ι, g =>
    let u' := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let g' := applyCoordDerivs u' (fun i ↦ ι i.succ) g
    if (0 : Fin (s + 1)) ∈ u then (fun y ↦ fderiv ℝ g' y (Pi.single (ι 0) 1)) else g'

private lemma applyCoordDerivs_mem {d : ℕ} {x₀ : ℝ} :
    ∀ {s : ℕ} (u : Finset (Fin s)) (ι : Fin s → Fin d) {g : (Fin d → ℝ) → ℝ},
      InPDEFunc d x₀ g → InPDEFunc d x₀ (applyCoordDerivs u ι g)
  | 0, _, _, _, hg => hg
  | s + 1, u, ι, g, hg => by
    dsimp only [applyCoordDerivs]
    have hg' := applyCoordDerivs_mem (u.preimage Fin.succ (Fin.succ_injective s).injOn)
      (fun i ↦ ι i.succ) hg
    split_ifs
    · exact inPDEFunc_fderiv_single hg' (ι 0)
    · exact hg'

private lemma mixedPartialDeriv_comp_sum_single {d : ℕ} {x₀ : ℝ} :
    ∀ {s : ℕ} (u : Finset (Fin s)) (ι : Fin s → Fin d) {g : (Fin d → ℝ) → ℝ},
      InPDEFunc d x₀ g →
      ∀ (y₀ : Fin d → ℝ) (z : Fin s → ℝ),
        QMC.mixedPartialDeriv (mixedSubsetIndicator u)
            (fun w : Fin s → ℝ ↦ g (y₀ + ∑ i : Fin s, w i • (Pi.single (ι i) 1 : Fin d → ℝ))) z =
          applyCoordDerivs u ι g (y₀ + ∑ i : Fin s, z i • (Pi.single (ι i) 1 : Fin d → ℝ))
  | 0, _, _, _, _, y₀, z => by simp [QMC.mixedPartialDeriv, applyCoordDerivs]
  | s + 1, u, ι, g, hg, y₀, z => by
    let u' := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let g' := applyCoordDerivs u' (fun i ↦ ι i.succ) g
    have hg'_cd := contDiff_inPDEFunc (applyCoordDerivs_mem u' (fun i ↦ ι i.succ) hg)
    have htail : Fin.tail (mixedSubsetIndicator u) = mixedSubsetIndicator u' := by
      ext j; simp [Fin.tail, u']
    have hsplit_sum : ∀ (t : ℝ) (z' : Fin s → ℝ),
        y₀ + ∑ i : Fin (s + 1),
          (Fin.cons t z' : Fin (s + 1) → ℝ) i • (Pi.single (ι i) 1 : Fin d → ℝ) =
        (y₀ + t • (Pi.single (ι 0) 1 : Fin d → ℝ)) +
          ∑ i : Fin s, z' i • (Pi.single (ι i.succ) 1 : Fin d → ℝ) := fun t z' ↦ by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; abel
    have hinner : (fun t : ℝ ↦ QMC.mixedPartialDeriv (Fin.tail (mixedSubsetIndicator u))
        (fun z' ↦ g (y₀ + ∑ i : Fin (s + 1),
          (Fin.cons t z' : Fin (s + 1) → ℝ) i • (Pi.single (ι i) 1 : Fin d → ℝ))) (Fin.tail z)) =
        fun t : ℝ ↦ g' ((y₀ + ∑ i : Fin s,
          (Fin.tail z) i • (Pi.single (ι i.succ) 1 : Fin d → ℝ)) +
          t • (Pi.single (ι 0) 1 : Fin d → ℝ)) := by
      ext t; rw [htail]
      have harg : (fun z' : Fin s → ℝ ↦ g (y₀ + ∑ i : Fin (s + 1),
          (Fin.cons t z' : Fin (s + 1) → ℝ) i • (Pi.single (ι i) 1 : Fin d → ℝ))) =
          fun z' : Fin s → ℝ ↦ g ((y₀ + t • (Pi.single (ι 0) 1 : Fin d → ℝ)) +
            ∑ i : Fin s, z' i • (Pi.single (ι i.succ) 1 : Fin d → ℝ)) := by
        ext z'; rw [hsplit_sum]
      rw [harg, mixedPartialDeriv_comp_sum_single u' (fun i ↦ ι i.succ) hg]
      congr 1; abel
    rw [QMC.mixedPartialDeriv_succ, hinner]
    have hcomb : (y₀ + ∑ i : Fin s, (Fin.tail z) i • (Pi.single (ι i.succ) 1 : Fin d → ℝ)) +
        (z 0) • (Pi.single (ι 0) 1 : Fin d → ℝ) =
        y₀ + ∑ i : Fin (s + 1), z i • (Pi.single (ι i) 1 : Fin d → ℝ) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.tail]; abel
    dsimp only [applyCoordDerivs]
    by_cases h0 : (0 : Fin (s + 1)) ∈ u
    · have hidx : mixedSubsetIndicator u 0 = 1 := by simp [h0]
      rw [hidx, iteratedDeriv_one, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      have hline : HasDerivAt (fun t : ℝ ↦ (y₀ + ∑ i : Fin s,
          (Fin.tail z) i • (Pi.single (ι i.succ) 1 : Fin d → ℝ)) +
          t • (Pi.single (ι 0) 1 : Fin d → ℝ)) (Pi.single (ι 0) 1 : Fin d → ℝ) (z 0) := by
        simpa using ((hasDerivAt_id (z 0)).smul_const (Pi.single (ι 0) 1 : Fin d → ℝ)).const_add
          (y₀ + ∑ i : Fin s, (Fin.tail z) i • (Pi.single (ι i.succ) 1 : Fin d → ℝ))
      have hcomp := (hg'_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (z 0) hline
      change deriv (g' ∘ fun t : ℝ ↦ (y₀ + ∑ i : Fin s,
          (Fin.tail z) i • (Pi.single (ι i.succ) 1 : Fin d → ℝ)) +
          t • (Pi.single (ι 0) 1 : Fin d → ℝ)) (z 0) = _
      rw [hcomp.deriv, hcomb]
    · have hidx : mixedSubsetIndicator u 0 = 0 := by simp [h0]
      rw [hidx, iteratedDeriv_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hcomb]

private lemma pdeIntegrationConst_eq_normExpect (s : ℕ) :
    pdeIntegrationConst s = pdeNormExpect s id := by
  ext y; simp [pdeIntegrationConst_def, pdeNormExpect, pdeInvCoeff, div_eq_mul_inv]

private lemma pdeSolution_mem_inPDEFunc (s : ℕ) (x₀ : ℝ) :
    InPDEFunc s x₀ (pdeSolution s x₀) := by
  have heq : pdeSolution s x₀ = fun y ↦ pdeIntegrationConst s y * pdePrefixInt s x₀ (fun _ ↦ 1) y +
      (-1 : ℝ) * pdePrefixInt s x₀ id y := by
    ext y; rw [pdeSolution_def]
    have hinv_cont : Continuous (fun t : ℝ ↦ pdeInvCoeff s t y) :=
      (continuous_pdeCoeff_space s y).inv₀ (pdeCoeff_ne_zero s · y)
    have hsplit : (fun t : ℝ ↦ (pdeIntegrationConst s y - t) / pdeCoeff s t y) =
        fun t ↦ pdeIntegrationConst s y * ((1 : ℝ) * pdeInvCoeff s t y) -
          id t * pdeInvCoeff s t y := by ext t; simp only [pdeInvCoeff, id_eq]; ring
    rw [hsplit, intervalIntegral.integral_sub
      (f := fun t ↦ pdeIntegrationConst s y * ((1 : ℝ) * pdeInvCoeff s t y))
      (g := fun t ↦ id t * pdeInvCoeff s t y)
      (((hinv_cont.const_mul 1).intervalIntegrable 0 x₀).const_mul _)
      ((continuous_id.mul hinv_cont).intervalIntegrable 0 x₀),
      intervalIntegral.integral_const_mul]
    simp only [pdePrefixInt]; ring
  rw [heq, pdeIntegrationConst_eq_normExpect]
  exact .add (.term _ _ (.expect id contDiff_id) contDiff_const)
    (.term _ _ (.const (-1)) contDiff_id)

/-- `C^∞` smoothness of the integration constant `y ↦ pdeIntegrationConst s y`. -/
theorem contDiff_pdeIntegrationConst (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdeIntegrationConst s) := by
  rw [pdeIntegrationConst_eq_normExpect]
  exact contDiff_inPDENormRing (.expect id contDiff_id)

/-- `C^∞` parameter smoothness of `y ↦ pdeSolution s x₀ y`. -/
theorem contDiff_pdeSolution_param (s : ℕ) (x₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdeSolution s x₀) :=
  contDiff_inPDEFunc (pdeSolution_mem_inPDEFunc s x₀)

/-- Recursive mixed-`C^1` smoothness `IsMixedSmoothReal (pdeSolution s x₀)`. -/
theorem isMixedSmoothReal_pdeSolution (s : ℕ) (x₀ : ℝ) :
    IsMixedSmoothReal (pdeSolution s x₀) :=
  contDiff_infty_isMixedSmoothReal (contDiff_pdeSolution_param s x₀)

/-- Exact exponential bound on all mixed partial derivatives of `y ↦ pdeSolution s x₀ y` for
`x₀ ∈ [0, 1]`: `|∂^u u^s(x₀, y)| ≤ K u * ∏ j, exp(b_j * |y_j|)` with `b_j = (j + 1)^(-2)`. -/
theorem exists_exp_bound_mixedPartialDeriv_pdeSolution {s : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ∃ K : Finset (Fin s) → ℝ, ∀ u y,
      |QMC.mixedPartialDeriv (mixedSubsetIndicator u) (pdeSolution s x₀) y| ≤
        K u * ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|) := by
  have hmem := pdeSolution_mem_inPDEFunc s x₀
  have hbd : ∀ u : Finset (Fin s), ∃ M : ℝ, ∀ y : Fin s → ℝ,
      |QMC.mixedPartialDeriv (mixedSubsetIndicator u) (pdeSolution s x₀) y| ≤
        M * ∏ j : Fin s, Real.exp (pdeCoeffCoord j.1 * |y j|) := fun u ↦ by
    obtain ⟨M, _, hM⟩ := exp_bound_inPDEFunc hx₀ (applyCoordDerivs_mem u id hmem)
    refine ⟨M, fun y ↦ ?_⟩
    have hsum_id : ∀ w : Fin s → ℝ,
        (0 : Fin s → ℝ) + ∑ i : Fin s, w i • (Pi.single i 1 : Fin s → ℝ) = w := fun w ↦ by
      rw [zero_add]; ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hfun : (fun w : Fin s → ℝ ↦
        pdeSolution s x₀ ((0 : Fin s → ℝ) + ∑ i : Fin s, w i • (Pi.single (id i) 1 : Fin s → ℝ))) =
        pdeSolution s x₀ := funext fun w ↦ congrArg (pdeSolution s x₀) (hsum_id w)
    have hderiv := mixedPartialDeriv_comp_sum_single u id hmem 0 y
    simp only [id_eq] at hderiv hfun
    rw [hfun, hsum_id] at hderiv
    rw [hderiv]; exact hM y
  choose K hK using hbd
  exact ⟨K, hK⟩

end ExponentialBounds

/-! ### Part 3: Graham et al. (2015) Parameters and `WeightedSobolevSpace` Membership -/

section GrahamParameters

/-- Moment exponent `λ = 0.55` (`11 / 20`) from Section 4.3 / Graham et al. (2015). -/
@[expose, nolint defsWithUnderscore]
def pdeLambda : ℝ := 11 / 20

/-- Definitional equation for `pdeLambda`. -/
lemma pdeLambda_def : pdeLambda = 11 / 20 := rfl

/-- Fourier decay parameter `η = (2λ - 1) / (4λ) = 1 / 22`. -/
@[expose, nolint defsWithUnderscore]
def pdeEta : ℝ := (2 * pdeLambda - 1) / (4 * pdeLambda)

/-- Definitional equation for `pdeEta`. -/
lemma pdeEta_def : pdeEta = (2 * pdeLambda - 1) / (4 * pdeLambda) := rfl

/-- Exact rational value `pdeEta = 1 / 22`. -/
lemma pdeEta_eq : pdeEta = 1 / 22 := by rw [pdeEta_def, pdeLambda_def]; norm_num

/-- `pdeEta ∈ (0, 1 / 2)`. -/
lemma pdeEta_mem_Ioo : pdeEta ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [pdeEta_eq]; exact ⟨by norm_num, by norm_num⟩

/-- Exponential decay rates `α_j` (`j = 0` uses `b₁ = 1`, `j ≥ 1` uses `b₂ = 1/4`). -/
@[expose, nolint defsWithUnderscore]
def pdeAlpha (j : ℕ) : ℝ :=
  if j = 0 then (pdeCoeffCoord 0 + √((pdeCoeffCoord 0) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2
  else (pdeCoeffCoord 1 + √((pdeCoeffCoord 1) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2

/-- Definitional equation for `pdeAlpha`. -/
lemma pdeAlpha_def (j : ℕ) :
    pdeAlpha j =
      if j = 0 then (pdeCoeffCoord 0 + √((pdeCoeffCoord 0) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2
      else (pdeCoeffCoord 1 + √((pdeCoeffCoord 1) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2 := rfl

/-- Explicit `j = 0` formula for `pdeAlpha`. -/
lemma pdeAlpha_zero :
    pdeAlpha 0 = (pdeCoeffCoord 0 + √((pdeCoeffCoord 0) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2 := by
  rw [pdeAlpha_def, ite_eq_left_iff.mpr (by simp)]

/-- Explicit `j ≠ 0` formula for `pdeAlpha`. -/
lemma pdeAlpha_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    pdeAlpha j = (pdeCoeffCoord 1 + √((pdeCoeffCoord 1) ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2 := by
  rw [pdeAlpha_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- Strict ordering `b_j < α_j` for every coordinate index `j : ℕ`. -/
theorem pdeCoeffCoord_lt_pdeAlpha (j : ℕ) : pdeCoeffCoord j < pdeAlpha j := by
  have hrem : (0 : ℝ) < 1 - (2 * pdeLambda)⁻¹ := by rw [pdeLambda_def]; norm_num
  have hhalf_lt : ∀ b : ℝ, 0 < b → b < (b + √(b ^ 2 + 1 - (2 * pdeLambda)⁻¹)) / 2 := fun b hb ↦ by
    have hsq : b ^ 2 < b ^ 2 + 1 - (2 * pdeLambda)⁻¹ := by linarith
    have hsqrt : b < √(b ^ 2 + 1 - (2 * pdeLambda)⁻¹) := by
      calc b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ < √(b ^ 2 + 1 - (2 * pdeLambda)⁻¹) := Real.sqrt_lt_sqrt (sq_nonneg b) hsq
    linarith
  by_cases hj : j = 0
  · subst hj; rw [pdeAlpha_zero]; exact hhalf_lt _ (pdeCoeffCoord_pos 0)
  · rw [pdeAlpha_of_ne_zero hj]
    exact (pdeCoeffCoord_le_one_of_pos (Nat.pos_of_ne_zero hj)).trans_lt
      (hhalf_lt _ (pdeCoeffCoord_pos 1))

/-- Strict positivity of `pdeAlpha j` for every `j : ℕ`. -/
lemma pdeAlpha_pos (j : ℕ) : 0 < pdeAlpha j :=
  (pdeCoeffCoord_pos j).trans (pdeCoeffCoord_lt_pdeAlpha j)

/-- Exponential coordinate weight function `ψ_j(t) = exp (-α_j |t|)` (`Eq. (4.6)`). -/
@[expose, nolint defsWithUnderscore]
def pdeWeight (s : ℕ) (j : Fin s) (t : ℝ) : ℝ :=
  expWeight 1 (pdeAlpha j.1) t

/-- Definitional equation for `pdeWeight`. -/
lemma pdeWeight_def (s : ℕ) (j : Fin s) (t : ℝ) :
    pdeWeight s j t = expWeight 1 (pdeAlpha j.1) t := rfl

/-- Pointwise evaluation of `pdeWeight`. -/
@[simp]
lemma pdeWeight_apply (s : ℕ) (j : Fin s) (t : ℝ) :
    pdeWeight s j t = Real.exp (-pdeAlpha j.1 * |t|) := by
  rw [pdeWeight_def, expWeight_apply, one_mul]

/-- Squared coordinate weight `(ψ_j(t))^2 = exp (-2 α_j |t|)` matching `Eq. (4.6)`. -/
lemma pdeWeight_sq_eq (s : ℕ) (j : Fin s) (t : ℝ) :
    (pdeWeight s j t) ^ 2 = Real.exp (-2 * pdeAlpha j.1 * |t|) := by
  rw [pdeWeight_apply, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `pdeWeight s` satisfies `IsPositiveWeight`. -/
lemma isPositiveWeight_pdeWeight (s : ℕ) : IsPositiveWeight (pdeWeight s) :=
  isPositiveWeight_expWeight (α := fun j : Fin s ↦ pdeAlpha j.1) fun _ ↦ zero_lt_one

/-- `pdeWeight s` satisfies `StrongerCondition` with respect to `stdGaussianDensity`. -/
lemma strongerCondition_pdeWeight (s : ℕ) :
    StrongerCondition stdGaussianDensity (pdeWeight s) :=
  strongerCondition_stdGaussian_exp (α := fun j : Fin s ↦ pdeAlpha j.1) fun _ ↦ one_ne_zero

/-- Explicit Fourier coefficient decay bound for `pdeWeight s j` and `stdGaussianDensity`. -/
theorem thetaFourierCoeff_pdeWeight_le {s : ℕ} (j : Fin s) {h : ℤ} (hh : h ≠ 0) :
    thetaFourierCoeff stdGaussianDensity (pdeWeight s j) h ≤
      gaussianExpFourierConst 1 (pdeAlpha j.1) pdeEta / |(h : ℝ)| ^ (2 * (1 - pdeEta)) := by
  rw [show pdeWeight s j = expWeight 1 (pdeAlpha j.1) from funext fun t ↦ pdeWeight_def s j t]
  exact thetaFourierCoeff_stdGaussian_exp_le (c := 1) (α := pdeAlpha j.1) (η := pdeEta)
    zero_lt_one (pdeAlpha_pos j.1).le pdeEta_mem_Ioo.1 pdeEta_mem_Ioo.2 hh

/-- Parameter `ρ_j(λ) = 2 (C_j)^λ ζ(λ + 1/2)` from Section 4.3 / Graham et al. (2015). -/
@[expose, nolint defsWithUnderscore]
def pdeRho (j : ℕ) : ℝ :=
  2 * (gaussianExpFourierConst 1 (pdeAlpha j) pdeEta) ^ pdeLambda *
    (riemannZeta (pdeLambda + 1 / 2)).re

/-- Definitional equation for `pdeRho`. -/
lemma pdeRho_def (j : ℕ) :
    pdeRho j = 2 * (gaussianExpFourierConst 1 (pdeAlpha j) pdeEta) ^ pdeLambda *
      (riemannZeta (pdeLambda + 1 / 2)).re := rfl

/-- Expanded formula for `pdeRho j` matching `median_main.tex` line 710. -/
lemma pdeRho_eq (j : ℕ) :
    pdeRho j = 2 * (√(2 * Real.pi) * Real.exp ((pdeAlpha j) ^ 2 / pdeEta) /
        (Real.pi ^ (2 - 2 * pdeEta) * (1 - pdeEta) * pdeEta)) ^ pdeLambda *
      (riemannZeta (pdeLambda + 1 / 2)).re := by
  rw [pdeRho_def, gaussianExpFourierConst_def, one_pow, one_mul]

/-- Exact match between the `WorstCaseMoments` Fourier product factor and `pdeRho`. -/
lemma two_mul_fourierConst_rpow_mul_riemannZeta_eq_pdeRho (j : ℕ) :
    2 * (gaussianExpFourierConst 1 (pdeAlpha j) pdeEta) ^ pdeLambda *
        (riemannZeta (2 * (1 - pdeEta) * pdeLambda)).re = pdeRho j := by
  have hexp : (2 : ℂ) * (1 - (pdeEta : ℂ)) * (pdeLambda : ℂ) = (pdeLambda : ℂ) + 1 / 2 := by
    have hre : 2 * (1 - pdeEta) * pdeLambda = pdeLambda + 1 / 2 := by
      rw [pdeEta_eq, pdeLambda_def]; norm_num
    have hc := congrArg (Complex.ofReal) hre
    simpa using hc
  rw [pdeRho_def, hexp]

/-- Strict positivity of `gaussianExpFourierConst 1 (pdeAlpha j) pdeEta`. -/
lemma gaussianExpFourierConst_pde_pos (j : ℕ) :
    0 < gaussianExpFourierConst 1 (pdeAlpha j) pdeEta := by
  rw [gaussianExpFourierConst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1η : 0 < 1 - pdeEta := by linarith [pdeEta_mem_Ioo.2]
  have hη : 0 < pdeEta := pdeEta_mem_Ioo.1
  positivity

/-- Strict positivity of `pdeRho j` for every `j : ℕ`. -/
lemma pdeRho_pos (j : ℕ) : 0 < pdeRho j := by
  rw [pdeRho_def]
  have hzeta_gt : (1 : ℝ) < pdeLambda + 1 / 2 := by rw [pdeLambda_def]; norm_num
  have hzeta_pos : 0 < (riemannZeta (pdeLambda + 1 / 2)).re := by
    simpa using riemannZeta_re_pos_of_one_lt hzeta_gt
  exact mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (gaussianExpFourierConst_pde_pos j) _))
    hzeta_pos

/-- Effective coordinate factor `b̃_j^2 = b_j^2 / (2 exp(b_j^2 / 2) Φ(b_j))`. -/
@[expose, nolint defsWithUnderscore]
def pdeBTildeSq (j : ℕ) : ℝ :=
  (pdeCoeffCoord j) ^ 2 / (2 * Real.exp ((pdeCoeffCoord j) ^ 2 / 2) *
    cdf (gaussianReal 0 1) (pdeCoeffCoord j))

/-- Definitional equation for `pdeBTildeSq`. -/
lemma pdeBTildeSq_def (j : ℕ) :
    pdeBTildeSq j = (pdeCoeffCoord j) ^ 2 / (2 * Real.exp ((pdeCoeffCoord j) ^ 2 / 2) *
      cdf (gaussianReal 0 1) (pdeCoeffCoord j)) := rfl

/-- Strict positivity of `pdeBTildeSq j` for every `j : ℕ`. -/
lemma pdeBTildeSq_pos (j : ℕ) : 0 < pdeBTildeSq j := by
  rw [pdeBTildeSq_def]
  exact div_pos (sq_pos_of_pos (pdeCoeffCoord_pos j)) (mul_pos
    (mul_pos zero_lt_two (Real.exp_pos _))
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (pdeCoeffCoord j)))

/-- Graham et al. (2015) POD weight parameters `γ_u` for Section 4.3. -/
@[expose, nolint defsWithUnderscore]
def pdeGamma (s : ℕ) (u : Finset (Fin s)) : ℝ :=
  ((u.card.factorial : ℝ) ^ 2 / (Real.log 2) ^ (2 * u.card) *
    ∏ j ∈ u, pdeBTildeSq j.1 / ((pdeAlpha j.1 - pdeCoeffCoord j.1) * pdeRho j.1)) ^
    (1 / (1 + pdeLambda))

/-- Definitional equation for `pdeGamma`. -/
lemma pdeGamma_def (s : ℕ) (u : Finset (Fin s)) :
    pdeGamma s u = ((u.card.factorial : ℝ) ^ 2 / (Real.log 2) ^ (2 * u.card) *
      ∏ j ∈ u, pdeBTildeSq j.1 / ((pdeAlpha j.1 - pdeCoeffCoord j.1) * pdeRho j.1)) ^
      (1 / (1 + pdeLambda)) := rfl

/-- Strict positivity of `pdeGamma s u` for every subset `u : Finset (Fin s)`. -/
lemma pdeGamma_pos (s : ℕ) (u : Finset (Fin s)) : 0 < pdeGamma s u := by
  rw [pdeGamma_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfac : (0 : ℝ) < (u.card.factorial : ℝ) ^ 2 := by positivity
  have hprod : 0 < ∏ j ∈ u, pdeBTildeSq j.1 / ((pdeAlpha j.1 - pdeCoeffCoord j.1) * pdeRho j.1) :=
    Finset.prod_pos fun j _ ↦ div_pos (pdeBTildeSq_pos j.1)
      (mul_pos (sub_pos.mpr (pdeCoeffCoord_lt_pdeAlpha j.1)) (pdeRho_pos j.1))
  exact Real.rpow_pos_of_pos (mul_pos (div_pos hfac (pow_pos hlog _)) hprod) _

/-- `pdeGamma s` satisfies `IsPositiveWeights`. -/
lemma isPositiveWeights_pdeGamma (s : ℕ) : IsPositiveWeights (pdeGamma s) :=
  ⟨pdeGamma_pos s⟩

/-- For every `s : ℕ` and evaluation point `x₀ ∈ [0, 1]`, `y ↦ u^s(x₀, y)` belongs to
`WeightedSobolevSpace stdGaussianDensity (pdeWeight s) (pdeGamma s)` with exact Sobolev norm. -/
theorem pdeSolution_mem_weightedSobolevSpace {s : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    let _ := isPositiveWeight_pdeWeight s
    let _ := isPositiveWeights_pdeGamma s
    let _ := strongerCondition_pdeWeight s
    ∃ F : WeightedSobolevSpace stdGaussianDensity (pdeWeight s) (pdeGamma s),
      (∀ y : Fin s → ℝ, F y = pdeSolution s x₀ y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity (pdeWeight s) (pdeGamma s)
        (pdeSolution s x₀) := by
  let _ := isPositiveWeights_pdeGamma s
  obtain ⟨K, hK⟩ := exists_exp_bound_mixedPartialDeriv_pdeSolution (s := s) hx₀
  exact exists_weightedSobolevSpace_of_exp_bound
    (c := fun _ : Fin s ↦ 1) (α := fun j : Fin s ↦ pdeAlpha j.1)
    (fun _ ↦ zero_lt_one) (fun j ↦ pdeAlpha_pos j.1) (pdeGamma s)
    (isMixedSmoothReal_pdeSolution s x₀) (b := fun j : Fin s ↦ pdeCoeffCoord j.1)
    (fun j ↦ pdeCoeffCoord_lt_pdeAlpha j.1) K hK

end GrahamParameters

/-! ### Part 4: Median QMC Convergence and Section 4.3 Benchmark (`s = 30`, `k = 11`) -/

section MedianQMCConvergence

/-- Explicit worst-case error threshold `ε(δ, λ)` instantiated for the Section 4.3 PDE weights. -/
@[expose, nolint defsWithUnderscore]
def pdeCor1Eps (s N : ℕ) (δ : ℝ) : ℝ :=
  ((δ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    (pdeGamma s u) ^ pdeLambda * ∏ j ∈ u, pdeRho j.1) ^ (1 / (2 * pdeLambda))

/-- Definitional equation for `pdeCor1Eps`. -/
lemma pdeCor1Eps_def (s N : ℕ) (δ : ℝ) :
    pdeCor1Eps s N δ =
      ((δ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (pdeGamma s u) ^ pdeLambda * ∏ j ∈ u, pdeRho j.1) ^ (1 / (2 * pdeLambda)) := rfl

/-- Identification of `pdeCor1Eps s N δ` with `WorstCaseMoments.cor1Eps`. -/
lemma pdeCor1Eps_eq_cor1Eps (s N : ℕ) (δ : ℝ) :
    pdeCor1Eps s N δ =
      cor1Eps s N (pdeGamma s) (fun j ↦ gaussianExpFourierConst 1 (pdeAlpha j.1) pdeEta)
        (fun _ ↦ 1 - pdeEta) δ pdeLambda := by
  rw [pdeCor1Eps_def, cor1Eps_def]
  congr 2
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa using (two_mul_fourierConst_rpow_mul_riemannZeta_eq_pdeRho j.1).symm

private lemma pde_r_gt_half : (1 / 2 : ℝ) < 1 - pdeEta := by
  rw [pdeEta_eq]; norm_num

private lemma pdeLambda_mem_Ioc : pdeLambda ∈ Ioc (1 / (2 * (1 - pdeEta))) 1 := by
  rw [pdeEta_eq, pdeLambda_def]; exact ⟨by norm_num, by norm_num⟩

private lemma medianQMC_congr_fun {s N k : ℕ} (hk : 0 < k) (φ : ℝ → ℝ)
    (Z : Fin k → Fin s → ℕ) (Δ : Fin k → Fin s → ℝ) {f g : (Fin s → ℝ) → ℝ}
    (hfg : ∀ y, f y = g y) :
    medianQMC N φ Z Δ f = medianQMC N φ Z Δ g := by
  simp only [medianQMC_def hk]; congr 1; ext l
  rw [shiftedLatticeQMC_def, shiftedLatticeQMC_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ hfg _

/-- Median QMC probabilistic error bound (strict-inequality form) for `y ↦ pdeSolution s x₀ y`
with arbitrary `s : ℕ`, `x₀ ∈ [0, 1]`, odd `k`, and `N ≠ 0`. -/
theorem pdeSolution_prob_abs_medianQMC_sub_gt_le {s N k : ℕ} (hk : Odd k) [NeZero N]
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let _ := isPositiveWeight_pdeWeight s
    let _ := isPositiveWeights_pdeGamma s
    let _ := strongerCondition_pdeWeight s
    P.real {ω | pdeCor1Eps s N δ₂ *
        √(sobolevDerivNormSq stdGaussianDensity (pdeWeight s) (pdeGamma s) (pdeSolution s x₀)) /
          Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution s x₀) -
          ∫ y : Fin s → ℝ, pdeSolution s x₀ y ∂(prodDensityMeasure s stdGaussianDensity)|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) := by
  let _ := isPositiveWeight_pdeWeight s
  let _ := isPositiveWeights_pdeGamma s
  let _ := strongerCondition_pdeWeight s
  obtain ⟨F, hF_eq, hF_norm⟩ := pdeSolution_mem_weightedSobolevSpace (s := s) hx₀
  have hbound := prob_abs_medianQMC_sub_gt_le (s := s) (N := N) (k := k) hk
    (φ := stdGaussianDensity) (ψ := pdeWeight s) (γ := pdeGamma s)
    (r := 1 - pdeEta) pde_r_gt_half
    (C := fun j : Fin s ↦ gaussianExpFourierConst 1 (pdeAlpha j.1) pdeEta)
    (rVec := fun _ : Fin s ↦ 1 - pdeEta)
    (fun j ↦ gaussianExpFourierConst_pde_pos j.1) (fun _ ↦ le_rfl)
    (fun j {h} hh ↦ thetaFourierCoeff_pdeWeight_le j hh)
    pdeLambda_mem_Ioc hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach F
  have hnorm_eq : ‖F‖ =
      √(sobolevDerivNormSq stdGaussianDensity (pdeWeight s) (pdeGamma s) (pdeSolution s x₀)) := by
    rw [← hF_norm, Real.sqrt_sq (norm_nonneg F)]
  have hint_eq : sobolevIntegralCLM stdGaussianDensity (pdeWeight s) (pdeGamma s) F =
      ∫ y : Fin s → ℝ, pdeSolution s x₀ y ∂(prodDensityMeasure s stdGaussianDensity) := by
    rw [sobolevIntegralCLM_apply]
    exact integral_congr_ae (ae_of_all _ hF_eq)
  have hmed_eq : ∀ ω, medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) F =
      medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution s x₀) :=
    fun ω ↦ medianQMC_congr_fun hk.pos _ _ _ hF_eq
  simpa only [← pdeCor1Eps_eq_cor1Eps, hnorm_eq, hint_eq, hmed_eq] using hbound

/-- Median QMC probabilistic error bound (weak-inequality form) for `y ↦ pdeSolution s x₀ y`
with `1 ≤ s`, `x₀ ∈ (0, 1)`, odd `k`, and `N ≠ 0`. -/
theorem pdeSolution_prob_abs_medianQMC_sub_ge_le {s N k : ℕ} (hs : 1 ≤ s) (hk : Odd k) [NeZero N]
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let _ := isPositiveWeight_pdeWeight s
    let _ := isPositiveWeights_pdeGamma s
    let _ := strongerCondition_pdeWeight s
    P.real {ω | pdeCor1Eps s N δ₂ *
        √(sobolevDerivNormSq stdGaussianDensity (pdeWeight s) (pdeGamma s) (pdeSolution s x₀)) /
          Real.sqrt δ₁ ≤
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution s x₀) -
          ∫ y : Fin s → ℝ, pdeSolution s x₀ y ∂(prodDensityMeasure s stdGaussianDensity)|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) := by
  let _ := isPositiveWeight_pdeWeight s
  let _ := isPositiveWeights_pdeGamma s
  let _ := strongerCondition_pdeWeight s
  obtain ⟨F, hF_eq, hF_norm⟩ := pdeSolution_mem_weightedSobolevSpace (s := s) ⟨hx₀.1.le, hx₀.2.le⟩
  have hF_ne : F ≠ 0 := by
    intro hF0
    have h0 : pdeSolution s x₀ 0 = 0 := by rw [← hF_eq 0, hF0]; simp
    exact pdeSolution_ne_zero_of_mem_Ioo s hx₀ (by
      have hpos : 0 < x₀ * (1 - x₀) / 2 := div_pos (mul_pos hx₀.1 (sub_pos.mpr hx₀.2)) zero_lt_two
      rw [pdeSolution_zero_y] at h0; linarith)
  have hbound := prob_abs_medianQMC_sub_ge_le (s := s) (N := N) (k := k) hs hk
    (φ := stdGaussianDensity) (ψ := pdeWeight s) (γ := pdeGamma s)
    (r := 1 - pdeEta) pde_r_gt_half
    (C := fun j : Fin s ↦ gaussianExpFourierConst 1 (pdeAlpha j.1) pdeEta)
    (rVec := fun _ : Fin s ↦ 1 - pdeEta)
    (fun j ↦ gaussianExpFourierConst_pde_pos j.1) (fun _ ↦ le_rfl)
    (fun j {h} hh ↦ thetaFourierCoeff_pdeWeight_le j hh)
    pdeLambda_mem_Ioc hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach hF_ne
  have hnorm_eq : ‖F‖ =
      √(sobolevDerivNormSq stdGaussianDensity (pdeWeight s) (pdeGamma s) (pdeSolution s x₀)) := by
    rw [← hF_norm, Real.sqrt_sq (norm_nonneg F)]
  have hint_eq : sobolevIntegralCLM stdGaussianDensity (pdeWeight s) (pdeGamma s) F =
      ∫ y : Fin s → ℝ, pdeSolution s x₀ y ∂(prodDensityMeasure s stdGaussianDensity) := by
    rw [sobolevIntegralCLM_apply]
    exact integral_congr_ae (ae_of_all _ hF_eq)
  have hmed_eq : ∀ ω, medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) F =
      medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution s x₀) :=
    fun ω ↦ medianQMC_congr_fun hk.pos _ _ _ hF_eq
  simpa only [← pdeCor1Eps_eq_cor1Eps, hnorm_eq, hint_eq, hmed_eq] using hbound

/-- Section 4.3 benchmark Sobolev membership at `s = 30` and `x₀ ∈ {1/3, 2/3}`. -/
theorem pdeBenchmark_mem_weightedSobolevSpace {x₀ : ℝ}
    (hx₀ : x₀ ∈ ({(1 / 3 : ℝ), 2 / 3} : Set ℝ)) :
    let _ := isPositiveWeight_pdeWeight 30
    let _ := isPositiveWeights_pdeGamma 30
    let _ := strongerCondition_pdeWeight 30
    ∃ F : WeightedSobolevSpace stdGaussianDensity (pdeWeight 30) (pdeGamma 30),
      (∀ y : Fin 30 → ℝ, F y = pdeSolution 30 x₀ y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity (pdeWeight 30) (pdeGamma 30)
        (pdeSolution 30 x₀) := by
  have hx₀_Icc : x₀ ∈ Icc (0 : ℝ) 1 := by
    rcases hx₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  exact pdeSolution_mem_weightedSobolevSpace hx₀_Icc

/-- Section 4.3 benchmark median QMC probabilistic error bound (strict-inequality form) at
`s = 30`, `k = 11`, `N ∈ {2^4, ..., 2^15}`, and `x₀ ∈ {1/3, 2/3}`. -/
theorem pdeBenchmark_medianQMC_prob_gt_le {N : ℕ}
    (hN : N ∈ (Finset.Icc 4 15).image (2 ^ ·)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ ({(1 / 3 : ℝ), 2 / 3} : Set ℝ))
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let _ := isPositiveWeight_pdeWeight 30
    let _ := isPositiveWeights_pdeGamma 30
    let _ := strongerCondition_pdeWeight 30
    P.real {ω | pdeCor1Eps 30 N δ₂ *
        √(sobolevDerivNormSq stdGaussianDensity (pdeWeight 30) (pdeGamma 30) (pdeSolution 30 x₀)) /
          Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution 30 x₀) -
          ∫ y : Fin 30 → ℝ, pdeSolution 30 x₀ y ∂(prodDensityMeasure 30 stdGaussianDensity)|} ≤
      (2 : ℝ) ^ 10 * (δ₁ + δ₂) ^ 6 := by
  rcases Finset.mem_image.mp hN with ⟨m, _, rfl⟩
  let _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hx₀_Icc : x₀ ∈ Icc (0 : ℝ) 1 := by
    rcases hx₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  simpa using pdeSolution_prob_abs_medianQMC_sub_gt_le (s := 30) (N := 2 ^ m) (k := 11)
    (by decide) hx₀_Icc hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach

/-- Section 4.3 benchmark median QMC probabilistic error bound (weak-inequality form) at
`s = 30`, `k = 11`, `N ∈ {2^4, ..., 2^15}`, and `x₀ ∈ {1/3, 2/3}`. -/
theorem pdeBenchmark_medianQMC_prob_ge_le {N : ℕ}
    (hN : N ∈ (Finset.Icc 4 15).image (2 ^ ·)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ ({(1 / 3 : ℝ), 2 / 3} : Set ℝ))
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let _ := isPositiveWeight_pdeWeight 30
    let _ := isPositiveWeights_pdeGamma 30
    let _ := strongerCondition_pdeWeight 30
    P.real {ω | pdeCor1Eps 30 N δ₂ *
        √(sobolevDerivNormSq stdGaussianDensity (pdeWeight 30) (pdeGamma 30) (pdeSolution 30 x₀)) /
          Real.sqrt δ₁ ≤
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) (pdeSolution 30 x₀) -
          ∫ y : Fin 30 → ℝ, pdeSolution 30 x₀ y ∂(prodDensityMeasure 30 stdGaussianDensity)|} ≤
      (2 : ℝ) ^ 10 * (δ₁ + δ₂) ^ 6 := by
  rcases Finset.mem_image.mp hN with ⟨m, _, rfl⟩
  let _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases hx₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  simpa using pdeSolution_prob_abs_medianQMC_sub_ge_le (s := 30) (N := 2 ^ m) (k := 11)
    (by decide) (by decide) hx₀_Ioo hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach

end MedianQMCConvergence

end Papers.arxiv_2503_05334
