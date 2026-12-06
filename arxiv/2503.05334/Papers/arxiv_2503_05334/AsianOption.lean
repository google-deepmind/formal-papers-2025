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
public import Papers.arxiv_2503_05334.GaussianSobolev

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Density

/-!
# Arithmetic Asian Put Option Model, Pre-Integration, and Sobolev Weights

This module formalizes Parts 1--3 of the arithmetic Asian put option pricing example from
Section 4.2 of Ye, Dick, and Wang (arXiv:2503.05334):

1. The Principal Component Analysis (PCA) Brownian-motion average asset price model `h(y₀, ỹ)`
   (`pcaMatrix`, `asianOptionAvgPrice`) and its strict monotonicity, continuity, `ContDiff ℝ ⊤`
   regularity, and asymptotic limits.
2. Existence and uniqueness of the threshold `ξ(x, ỹ)` solving `h(ξ(x, ỹ), ỹ) = x`, together with
   the Fubini pre-integration identities reducing the `(d + 1)`-dimensional option value and
   average-price CDF to `d`-dimensional Gaussian integrals (`preIntegratedOptionPut`,
   `preIntegratedOptionCDF`).
3. Verification of `IsPositiveWeights`, `IsPositiveWeight`, `StrongerCondition`, and explicit
   Fourier decay bounds (`thetaFourierCoeff_asianOptionWeight_le`) for the Gilbert--Kuo--Sloan--
   Srikumar exponential weights and product weights.

Smoothness of the threshold (`ContDiff.isMixedSmoothReal`, `contDiff_asianOptionThreshold`) and the
closed-form put representation are proved in `Papers.«arxiv-2503.05334».AsianOptionThreshold`, and
Sobolev space membership and benchmark QMC bounds are proved in
`Papers.«arxiv-2503.05334».AsianOptionSobolev`.

## Main declarations

* `Papers.«arxiv-2503.05334».pcaMatrix`,
  `Papers.«arxiv-2503.05334».pcaMatrix_col_zero_pos`,
  `Papers.«arxiv-2503.05334».asianOptionAvgPrice`: PCA Brownian-motion matrix and average price.
* `Papers.«arxiv-2503.05334».asianOptionThreshold`,
  `Papers.«arxiv-2503.05334».preIntegratedOptionCDF`,
  `Papers.«arxiv-2503.05334».preIntegratedOptionPut`,
  `Papers.«arxiv-2503.05334».integral_asianPutPayoff_eq_preIntegrated`,
  `Papers.«arxiv-2503.05334».prob_asianAvgPrice_le_eq_preIntegrated`: threshold, pre-integrated
  integrands, and exact Fubini pre-integration identities.
* `Papers.«arxiv-2503.05334».asianOptionLambda₀`,
  `Papers.«arxiv-2503.05334».asianOptionLambda`,
  `Papers.«arxiv-2503.05334».asianOptionGamma`,
  `Papers.«arxiv-2503.05334».asianOptionWeight`,
  `Papers.«arxiv-2503.05334».thetaFourierCoeff_asianOptionWeight_le`: option-pricing Sobolev weights
  and Fourier decay estimate.

## References

* Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
* A. D. Gilbert, F. Y. Kuo, I. H. Sloan, A. Srikumar, *Theory and application of pre-integration
  for quasi-Monte Carlo*, 2024.
* P. Glasserman, *Monte Carlo Methods in Financial Engineering*, Springer, 2004.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ContDiff Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2503_05334

/-! ### Part 1: PCA Brownian-Motion Price Model -/

section PCAModel

/-- Principal Component Analysis (PCA) Brownian-motion matrix `A_{m, i}` on `(d + 1)` equidistant
time steps over `(0, T]`. -/
@[nolint defsWithUnderscore]
def pcaMatrix (d : ℕ) (T : ℝ) (m i : Fin (d + 1)) : ℝ :=
  √(T / (((d : ℝ) + 1) * (2 * (d : ℝ) + 3))) *
    Real.sin (((m : ℝ) + 1) * (2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ) + 3)) /
    Real.sin ((2 * (i : ℝ) + 1) * Real.pi / (2 * (2 * (d : ℝ) + 3)))

/-- Definitional equation for `pcaMatrix`. -/
lemma pcaMatrix_def (d : ℕ) (T : ℝ) :
    pcaMatrix d T = fun (m i : Fin (d + 1)) ↦
      √(T / (((d : ℝ) + 1) * (2 * (d : ℝ) + 3))) *
        Real.sin (((m : ℝ) + 1) * (2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ) + 3)) /
        Real.sin ((2 * (i : ℝ) + 1) * Real.pi / (2 * (2 * (d : ℝ) + 3))) := by rfl

/-- Pointwise evaluation of `pcaMatrix`. -/
lemma pcaMatrix_apply (d : ℕ) (T : ℝ) (m i : Fin (d + 1)) :
    pcaMatrix d T m i =
      √(T / (((d : ℝ) + 1) * (2 * (d : ℝ) + 3))) *
        Real.sin (((m : ℝ) + 1) * (2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ) + 3)) /
        Real.sin ((2 * (i : ℝ) + 1) * Real.pi / (2 * (2 * (d : ℝ) + 3))) := by rfl

/-- Every entry in column `0` of the PCA matrix is strictly positive when `0 < T`. -/
theorem pcaMatrix_col_zero_pos {d : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin (d + 1)) :
    0 < pcaMatrix d T m 0 := by
  rw [pcaMatrix_apply]
  have hd3 : (0 : ℝ) < 2 * (d : ℝ) + 3 := by positivity
  have hm_lt : (m : ℝ) + 1 ≤ (d : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp m.isLt) 1
  have hsqrt : 0 < √(T / (((d : ℝ) + 1) * (2 * (d : ℝ) + 3))) :=
    Real.sqrt_pos.mpr (by positivity)
  have h0 : ((0 : Fin (d + 1)) : ℝ) = 0 := by simp
  have hnum_pos : 0 < ((m : ℝ) + 1) * (2 * ((0 : Fin (d + 1)) : ℝ) + 1) * Real.pi /
      (2 * (d : ℝ) + 3) := by rw [h0]; positivity
  have hnum_lt : ((m : ℝ) + 1) * (2 * ((0 : Fin (d + 1)) : ℝ) + 1) * Real.pi /
      (2 * (d : ℝ) + 3) < Real.pi := by
    rw [h0, div_lt_iff₀ hd3]; nlinarith [Real.pi_pos]
  have hden_pos : 0 < (2 * ((0 : Fin (d + 1)) : ℝ) + 1) * Real.pi /
      (2 * (2 * (d : ℝ) + 3)) := by rw [h0]; positivity
  have hden_lt : (2 * ((0 : Fin (d + 1)) : ℝ) + 1) * Real.pi /
      (2 * (2 * (d : ℝ) + 3)) < Real.pi := by
    rw [h0, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact div_pos (mul_pos hsqrt (Real.sin_pos_of_pos_of_lt_pi hnum_pos hnum_lt))
    (Real.sin_pos_of_pos_of_lt_pi hden_pos hden_lt)

/-- Time-`t_m` asset price under the PCA Brownian-motion parameterization. -/
@[nolint defsWithUnderscore]
def asianOptionStepPrice {d : ℕ} (S₀ R σ T : ℝ) (m : Fin (d + 1)) (y₀ : ℝ)
    (ytilde : Fin d → ℝ) : ℝ :=
  S₀ * Real.exp ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
    σ * (pcaMatrix d T m 0 * y₀ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i))

/-- Definitional equation for `asianOptionStepPrice`. -/
lemma asianOptionStepPrice_def {d : ℕ} (S₀ R σ T : ℝ) (m : Fin (d + 1)) (y₀ : ℝ)
    (ytilde : Fin d → ℝ) :
    asianOptionStepPrice S₀ R σ T m y₀ ytilde =
      S₀ * Real.exp ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
        σ * (pcaMatrix d T m 0 * y₀ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i)) := by rfl

/-- Pointwise positivity of `asianOptionStepPrice` when `0 < S₀`. -/
lemma asianOptionStepPrice_pos {d : ℕ} {S₀ : ℝ} (hS₀ : 0 < S₀) (R σ T : ℝ)
    (m : Fin (d + 1)) (y₀ : ℝ) (ytilde : Fin d → ℝ) :
    0 < asianOptionStepPrice S₀ R σ T m y₀ ytilde := mul_pos hS₀ (Real.exp_pos _)

/-- Discrete arithmetic average asset price `h(y₀, ỹ)` over `(d + 1)` equidistant time steps
under the PCA Brownian-motion construction. -/
@[nolint defsWithUnderscore]
def asianOptionAvgPrice {d : ℕ} (S₀ R σ T : ℝ) (y₀ : ℝ) (ytilde : Fin d → ℝ) : ℝ :=
  ((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
    S₀ * Real.exp ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
      σ * (pcaMatrix d T m 0 * y₀ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i))

/-- Definitional equation for `asianOptionAvgPrice`. -/
lemma asianOptionAvgPrice_def {d : ℕ} (S₀ R σ T : ℝ) (y₀ : ℝ) (ytilde : Fin d → ℝ) :
    asianOptionAvgPrice S₀ R σ T y₀ ytilde =
      ((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
        S₀ * Real.exp ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
          σ * (pcaMatrix d T m 0 * y₀ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i)) := by rfl

/-- Expression of `asianOptionAvgPrice` as the arithmetic mean of `asianOptionStepPrice`. -/
lemma asianOptionAvgPrice_eq_mean_stepPrice {d : ℕ} (S₀ R σ T : ℝ) (y₀ : ℝ)
    (ytilde : Fin d → ℝ) :
    asianOptionAvgPrice S₀ R σ T y₀ ytilde =
      ((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1), asianOptionStepPrice S₀ R σ T m y₀ ytilde := by rfl

/-- The arithmetic average asset price is strictly positive whenever `0 < S₀`. -/
theorem asianOptionAvgPrice_pos {d : ℕ} {S₀ : ℝ} (hS₀ : 0 < S₀) (R σ T y₀ : ℝ)
    (ytilde : Fin d → ℝ) : 0 < asianOptionAvgPrice S₀ R σ T y₀ ytilde := by
  rw [asianOptionAvgPrice_eq_mean_stepPrice]
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun m _ ↦ asianOptionStepPrice_pos hS₀ R σ T m y₀ ytilde) Finset.univ_nonempty)

/-- Joint analytic (`ContDiff ℝ ⊤`) regularity of `(ytilde, y₀) ↦ h(y₀, ytilde)`. -/
theorem contDiff_asianOptionAvgPrice {d : ℕ} (S₀ R σ T : ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin d → ℝ) × ℝ ↦ asianOptionAvgPrice S₀ R σ T p.2 p.1) := by
  unfold asianOptionAvgPrice; fun_prop

/-- Continuity of `y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde` for fixed `ytilde`. -/
theorem continuous_asianOptionAvgPrice {d : ℕ} (S₀ R σ T : ℝ) (ytilde : Fin d → ℝ) :
    Continuous (fun y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde) :=
  (contDiff_asianOptionAvgPrice (d := d) S₀ R σ T).continuous.comp
    (continuous_const.prodMk continuous_id)

/-- Strict monotonicity of `y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde` when `0 < S₀, σ, T`. -/
theorem strictMono_asianOptionAvgPrice {d : ℕ} {S₀ R σ T : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (ytilde : Fin d → ℝ) :
    StrictMono (fun y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde) := by
  intro y₁ y₂ hy
  change asianOptionAvgPrice S₀ R σ T y₁ ytilde < asianOptionAvgPrice S₀ R σ T y₂ ytilde
  rw [asianOptionAvgPrice_eq_mean_stepPrice, asianOptionAvgPrice_eq_mean_stepPrice]
  refine mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ ?_) (by positivity)
  dsimp only [asianOptionStepPrice]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hS₀
  have hc : 0 < σ * pcaMatrix d T m 0 := mul_pos hσ (pcaMatrix_col_zero_pos hT m)
  nlinarith

/-- As `y₀ → -∞`, the average asset price tends to `0`. -/
theorem tendsto_asianOptionAvgPrice_atBot {d : ℕ} {S₀ R σ T : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (ytilde : Fin d → ℝ) :
    Tendsto (fun y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde) atBot (𝓝 0) := by
  have hterm : ∀ m : Fin (d + 1),
      Tendsto (fun y₀ ↦ asianOptionStepPrice S₀ R σ T m y₀ ytilde) atBot (𝓝 0) := fun m ↦ by
    have hc : 0 < σ * pcaMatrix d T m 0 := mul_pos hσ (pcaMatrix_col_zero_pos hT m)
    let c₀ := (R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
      σ * ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i
    have hlin : Tendsto (fun y₀ ↦ c₀ + (σ * pcaMatrix d T m 0) * y₀) atBot atBot :=
      (tendsto_const_nhds (x := c₀)).add_atBot (tendsto_id.const_mul_atBot hc)
    have hexp := (Real.tendsto_exp_atBot.comp hlin).const_mul S₀
    rw [mul_zero] at hexp
    exact hexp.congr fun y₀ ↦ by
      dsimp only [asianOptionStepPrice, c₀, Function.comp_apply]; congr 2; ring
  have hsum := tendsto_finsetSum Finset.univ fun m _ ↦ hterm m
  simp only [Finset.sum_const_zero] at hsum
  simpa only [asianOptionAvgPrice_eq_mean_stepPrice, mul_zero] using
    hsum.const_mul (((d : ℝ) + 1)⁻¹)

/-- As `y₀ → +∞`, the average asset price tends to `+∞`. -/
theorem tendsto_asianOptionAvgPrice_atTop {d : ℕ} {S₀ R σ T : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (ytilde : Fin d → ℝ) :
    Tendsto (fun y₀ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde) atTop atTop := by
  have hc : 0 < σ * pcaMatrix d T 0 0 := mul_pos hσ (pcaMatrix_col_zero_pos hT 0)
  let c₀ := (R - σ ^ 2 / 2) * (((0 : Fin (d + 1)) : ℝ) + 1) * T / ((d : ℝ) + 1) +
    σ * ∑ i : Fin d, pcaMatrix d T 0 i.succ * ytilde i
  have h0_top : Tendsto (fun y₀ ↦ ((d : ℝ) + 1)⁻¹ * asianOptionStepPrice S₀ R σ T 0 y₀ ytilde)
      atTop atTop := by
    have hlin : Tendsto (fun y₀ ↦ c₀ + (σ * pcaMatrix d T 0 0) * y₀) atTop atTop :=
      (tendsto_const_nhds (x := c₀)).add_atTop (tendsto_id.const_mul_atTop hc)
    have hmul := (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop
      (by positivity : 0 < ((d : ℝ) + 1)⁻¹ * S₀)
    refine hmul.congr fun y₀ ↦ ?_
    dsimp only [asianOptionStepPrice, c₀]; rw [Function.comp_def, mul_assoc]
    exact congrArg (fun u ↦ ((d : ℝ) + 1)⁻¹ * (S₀ * Real.exp u)) (by ring)
  refine tendsto_atTop_mono (fun y₀ ↦ ?_) h0_top
  rw [asianOptionAvgPrice_eq_mean_stepPrice]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun m _ ↦ (asianOptionStepPrice_pos hS₀ R σ T m y₀ ytilde).le) (Finset.mem_univ 0))
    (by positivity)

end PCAModel

/-! ### Part 2: Unique Threshold `ξ(x, ỹ)` and Pre-Integration Identities -/

section PreIntegration

/-- Existence of a solution `ξ` to `h(ξ, ỹ) = x` whenever `0 < S₀, σ, T, x`. -/
theorem exists_asianOptionThreshold {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) (ytilde : Fin d → ℝ) :
    ∃ ξ : ℝ, asianOptionAvgPrice S₀ R σ T ξ ytilde = x := by
  obtain ⟨a, ha⟩ := (tendsto_asianOptionAvgPrice_atBot (S₀ := S₀) (R := R) hσ hT ytilde
    |>.eventually (gt_mem_nhds hx)).exists
  obtain ⟨b, hb⟩ := (tendsto_asianOptionAvgPrice_atTop (R := R) hS₀ hσ hT ytilde
    |>.eventually (eventually_gt_atTop x)).exists
  have hmono := strictMono_asianOptionAvgPrice (R := R) hS₀ hσ hT ytilde
  have hab : a ≤ b := by by_contra hba; linarith [hmono (not_le.mp hba)]
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc hab
    (continuous_asianOptionAvgPrice S₀ R σ T ytilde).continuousOn ⟨ha.le, hb.le⟩
  exact ⟨ξ, hξ⟩

/-- Unique threshold `ξ(x, ỹ)` solving `h(ξ(x, ỹ), ỹ) = x` for `0 < S₀, σ, T, x` (and `0`
outside the positive parameter domain). -/
@[nolint defsWithUnderscore]
def asianOptionThreshold {d : ℕ} (S₀ R σ T x : ℝ) (ytilde : Fin d → ℝ) : ℝ :=
  if h : 0 < S₀ ∧ 0 < σ ∧ 0 < T ∧ 0 < x then
    Classical.choose (exists_asianOptionThreshold (R := R) h.1 h.2.1 h.2.2.1 h.2.2.2 ytilde)
  else 0

/-- Definitional equation for `asianOptionThreshold`. -/
lemma asianOptionThreshold_def {d : ℕ} (S₀ R σ T x : ℝ) (ytilde : Fin d → ℝ) :
    asianOptionThreshold S₀ R σ T x ytilde =
      if h : 0 < S₀ ∧ 0 < σ ∧ 0 < T ∧ 0 < x then
        Classical.choose (exists_asianOptionThreshold (R := R) h.1 h.2.1 h.2.2.1 h.2.2.2 ytilde)
      else 0 := by rfl

/-- The defining equation `h(ξ(x, ỹ), ỹ) = x`. -/
@[simp]
theorem asianOptionAvgPrice_threshold {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) (ytilde : Fin d → ℝ) :
    asianOptionAvgPrice S₀ R σ T (asianOptionThreshold S₀ R σ T x ytilde) ytilde = x := by
  have h : 0 < S₀ ∧ 0 < σ ∧ 0 < T ∧ 0 < x := ⟨hS₀, hσ, hT, hx⟩
  rw [asianOptionThreshold_def]; split_ifs
  exact Classical.choose_spec
    (exists_asianOptionThreshold (R := R) h.1 h.2.1 h.2.2.1 h.2.2.2 ytilde)

/-- Uniqueness characterization of `ξ(x, ỹ)`: `h(y₀, ỹ) = x ↔ y₀ = ξ(x, ỹ)`. -/
theorem asianOptionAvgPrice_eq_iff_threshold {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) (y₀ : ℝ) (ytilde : Fin d → ℝ) :
    asianOptionAvgPrice S₀ R σ T y₀ ytilde = x ↔
      y₀ = asianOptionThreshold S₀ R σ T x ytilde := by
  have hmono := strictMono_asianOptionAvgPrice (R := R) hS₀ hσ hT ytilde
  constructor
  · intro hy
    apply hmono.injective
    change asianOptionAvgPrice S₀ R σ T y₀ ytilde =
      asianOptionAvgPrice S₀ R σ T (asianOptionThreshold S₀ R σ T x ytilde) ytilde
    rw [hy, asianOptionAvgPrice_threshold hS₀ hσ hT hx ytilde]
  · intro hy; rw [hy, asianOptionAvgPrice_threshold hS₀ hσ hT hx ytilde]

/-- Monotone threshold characterization: `h(y₀, ỹ) ≤ x ↔ y₀ ≤ ξ(x, ỹ)`. -/
theorem asianOptionAvgPrice_le_iff_le_threshold {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) (y₀ : ℝ) (ytilde : Fin d → ℝ) :
    asianOptionAvgPrice S₀ R σ T y₀ ytilde ≤ x ↔
      y₀ ≤ asianOptionThreshold S₀ R σ T x ytilde := by
  have hmono := strictMono_asianOptionAvgPrice (R := R) hS₀ hσ hT ytilde
  conv_lhs => rw [← asianOptionAvgPrice_threshold (R := R) hS₀ hσ hT hx ytilde]
  exact hmono.le_iff_le

/-- Pre-integrated CDF integrand `P₀ g(ỹ) = Φ(ξ(x, ỹ))`. -/
@[nolint defsWithUnderscore]
def preIntegratedOptionCDF {d : ℕ} (S₀ R σ T x : ℝ) (ytilde : Fin d → ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T x ytilde)

/-- Definitional equation for `preIntegratedOptionCDF`. -/
lemma preIntegratedOptionCDF_def {d : ℕ} (S₀ R σ T x : ℝ) (ytilde : Fin d → ℝ) :
    preIntegratedOptionCDF S₀ R σ T x ytilde =
      cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T x ytilde) := by rfl

/-- Pointwise evaluation of `preIntegratedOptionCDF`. -/
@[simp]
lemma preIntegratedOptionCDF_apply {d : ℕ} (S₀ R σ T x : ℝ) (ytilde : Fin d → ℝ) :
    preIntegratedOptionCDF S₀ R σ T x ytilde =
      cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T x ytilde) := by rfl

/-- Pre-integrated arithmetic Asian put option integrand
`P₀ g(ỹ) = exp(-R T) ∫_{-∞}^{ξ(K, ỹ)} (K - h(y₀, ỹ)) φ(y₀) dy₀`. -/
@[nolint defsWithUnderscore]
def preIntegratedOptionPut {d : ℕ} (S₀ R σ T K : ℝ) (ytilde : Fin d → ℝ) : ℝ :=
  Real.exp (-R * T) * ∫ y₀ in Set.Iic (asianOptionThreshold S₀ R σ T K ytilde),
    (K - asianOptionAvgPrice S₀ R σ T y₀ ytilde) * gaussianPDFReal 0 1 y₀

/-- Definitional equation for `preIntegratedOptionPut`. -/
lemma preIntegratedOptionPut_def {d : ℕ} (S₀ R σ T K : ℝ) (ytilde : Fin d → ℝ) :
    preIntegratedOptionPut S₀ R σ T K ytilde =
      Real.exp (-R * T) * ∫ y₀ in Set.Iic (asianOptionThreshold S₀ R σ T K ytilde),
        (K - asianOptionAvgPrice S₀ R σ T y₀ ytilde) * gaussianPDFReal 0 1 y₀ := by rfl

private lemma measurePreserving_piFinSuccAbove_stdGaussian (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
      (prodDensityMeasure (d + 1) stdGaussianDensity)
      ((densityMeasure stdGaussianDensity).prod (prodDensityMeasure d stdGaussianDensity)) := by
  rw [prodDensityMeasure_def, prodDensityMeasure_def]
  exact measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ densityMeasure stdGaussianDensity) 0

/-- Exact Fubini pre-integration identity for the arithmetic Asian put option value:
`exp(-R T) ∫ max(K - h(y₀, ỹ), 0) φ_{d+1}(y) dy = ∫ preIntegratedOptionPut(ỹ) φ_d(ỹ) dỹ`. -/
theorem integral_asianPutPayoff_eq_preIntegrated {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Real.exp (-R * T) *
      ∫ y : Fin (d + 1) → ℝ,
        max (K - asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y)) 0
        ∂(prodDensityMeasure (d + 1) stdGaussianDensity) =
    ∫ ytilde : Fin d → ℝ, preIntegratedOptionPut S₀ R σ T K ytilde
      ∂(prodDensityMeasure d stdGaussianDensity) := by
  let μ₀ := densityMeasure stdGaussianDensity
  let μd := prodDensityMeasure d stdGaussianDensity
  let f : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ max (K - asianOptionAvgPrice S₀ R σ T p.1 p.2) 0
  have hf_cont : Continuous f :=
    (continuous_const.sub ((contDiff_asianOptionAvgPrice (d := d) S₀ R σ T).continuous.comp
      (continuous_snd.prodMk continuous_fst))).max continuous_const
  have hf_int : Integrable f (μ₀.prod μd) :=
    Integrable.of_bound hf_cont.aestronglyMeasurable K (ae_of_all _ fun p ↦ by
      have hpos := asianOptionAvgPrice_pos hS₀ R σ T p.1 p.2
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) hK.le)
  have hcomp : ∫ y : Fin (d + 1) → ℝ,
        max (K - asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y)) 0
        ∂(prodDensityMeasure (d + 1) stdGaussianDensity) =
      ∫ p : ℝ × (Fin d → ℝ), f p ∂(μ₀.prod μd) := by
    rw [← (measurePreserving_piFinSuccAbove_stdGaussian d).integral_comp']; rfl
  rw [hcomp, integral_prod_symm _ hf_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ytilde ↦ ?_)
  dsimp only [preIntegratedOptionPut]; congr 1
  change ∫ y₀ : ℝ, f (y₀, ytilde) ∂(densityMeasure stdGaussianDensity) = _
  rw [densityMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (IsProbDensity.measurable (φ := stdGaussianDensity)).aemeasurable
    (ae_of_all _ (IsProbDensity.nonneg (φ := stdGaussianDensity))),
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
  change stdGaussianDensity y₀ * f (y₀, ytilde) = _
  rw [stdGaussianDensity_def]
  by_cases hy : y₀ ≤ asianOptionThreshold S₀ R σ T K ytilde
  · have hle := (asianOptionAvgPrice_le_iff_le_threshold hS₀ hσ hT hK y₀ ytilde).mpr hy
    simp only [f, max_eq_left (sub_nonneg.mpr hle), indicator_of_mem (mem_Iic.mpr hy)]; ring
  · have hlt := not_le.mp
      ((asianOptionAvgPrice_le_iff_le_threshold hS₀ hσ hT hK y₀ ytilde).not.mpr hy)
    simp only [f, max_eq_right (sub_nonpos.mpr hlt.le), mul_zero,
      indicator_of_notMem (mem_Iic.not.mpr hy)]

/-- Exact Fubini pre-integration identity for the average-price CDF:
`P(h(y₀, ỹ) ≤ x) = ∫ Φ(ξ(x, ỹ)) φ_d(ỹ) dỹ`. -/
theorem prob_asianAvgPrice_le_eq_preIntegrated {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) :
    (prodDensityMeasure (d + 1) stdGaussianDensity).real
      {y : Fin (d + 1) → ℝ | asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y) ≤ x} =
    ∫ ytilde : Fin d → ℝ, preIntegratedOptionCDF S₀ R σ T x ytilde
      ∂(prodDensityMeasure d stdGaussianDensity) := by
  let S : Set (Fin (d + 1) → ℝ) :=
    {y : Fin (d + 1) → ℝ | asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y) ≤ x}
  have hcont_full : Continuous (fun y : Fin (d + 1) → ℝ ↦
      asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y)) :=
    (contDiff_asianOptionAvgPrice (d := d) S₀ R σ T).continuous.comp
      ((continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0))
  rw [← integral_indicator_one (measurableSet_le hcont_full.measurable measurable_const)]
  let μ₀ := densityMeasure stdGaussianDensity
  let μd := prodDensityMeasure d stdGaussianDensity
  let g : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
    if asianOptionAvgPrice S₀ R σ T p.1 p.2 ≤ x then 1 else 0
  have hS_prod : MeasurableSet {p : ℝ × (Fin d → ℝ) | asianOptionAvgPrice S₀ R σ T p.1 p.2 ≤ x} :=
    measurableSet_le ((contDiff_asianOptionAvgPrice (d := d) S₀ R σ T).continuous.comp
      (continuous_snd.prodMk continuous_fst)).measurable measurable_const
  have hg_int : Integrable g (μ₀.prod μd) :=
    Integrable.of_bound (measurable_const.ite hS_prod measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by dsimp only [g]; split_ifs <;> simp)
  have hcomp : ∫ y : Fin (d + 1) → ℝ, S.indicator 1 y
        ∂(prodDensityMeasure (d + 1) stdGaussianDensity) =
      ∫ p : ℝ × (Fin d → ℝ), g p ∂(μ₀.prod μd) := by
    rw [← (measurePreserving_piFinSuccAbove_stdGaussian d).integral_comp']
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hy : y ∈ S ↔ asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y) ≤ x := Iff.rfl
    by_cases hmem : y ∈ S
    · simp only [indicator_of_mem hmem, Pi.one_apply]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (hy.mp hmem) h).symm
    · simp only [indicator_of_notMem hmem]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (hy.mpr h) hmem).symm
  rw [hcomp, integral_prod_symm _ hg_int]
  refine integral_congr_ae (ae_of_all _ fun ytilde ↦ ?_)
  have hind : ∀ y₀ : ℝ, g (y₀, ytilde) =
      (Iic (asianOptionThreshold S₀ R σ T x ytilde)).indicator 1 y₀ := fun y₀ ↦ by
    simp only [g, asianOptionAvgPrice_le_iff_le_threshold hS₀ hσ hT hx y₀ ytilde]
    by_cases hy : y₀ ≤ asianOptionThreshold S₀ R σ T x ytilde <;> simp [hy]
  change ∫ y₀ : ℝ, g (y₀, ytilde) ∂μ₀ = _
  simp_rw [hind]
  rw [integral_indicator_one measurableSet_Iic,
    show μ₀ = gaussianReal 0 1 from densityMeasure_stdGaussianDensity,
    ← cdf_eq_real, preIntegratedOptionCDF_apply]

end PreIntegration

/-! ### Part 3: Gilbert--Kuo--Sloan--Srikumar Weights and Fourier Decay -/

section OptionWeights

/-- Weight parameter `Λ₀ = σ √(T (2d + 3) / (d + 1))`. -/
@[nolint defsWithUnderscore]
def asianOptionLambda₀ (d : ℕ) (σ T : ℝ) : ℝ :=
  σ * √(T * (2 * (d : ℝ) + 3) / ((d : ℝ) + 1))

/-- Definitional equation for `asianOptionLambda₀`. -/
lemma asianOptionLambda₀_def (d : ℕ) (σ T : ℝ) :
    asianOptionLambda₀ d σ T = σ * √(T * (2 * (d : ℝ) + 3) / ((d : ℝ) + 1)) := by rfl

/-- Coordinatewise weight parameter `Λ_i = Λ₀ / (2(i + 1) + 1)` for `i : Fin d`. -/
@[nolint defsWithUnderscore]
def asianOptionLambda (d : ℕ) (σ T : ℝ) (j : Fin d) : ℝ :=
  asianOptionLambda₀ d σ T / (2 * ((j : ℝ) + 1) + 1)

/-- Definitional equation for `asianOptionLambda`. -/
lemma asianOptionLambda_def (d : ℕ) (σ T : ℝ) (j : Fin d) :
    asianOptionLambda d σ T j = asianOptionLambda₀ d σ T / (2 * ((j : ℝ) + 1) + 1) := by rfl

/-- Gilbert--Kuo--Sloan--Srikumar product weight `γ_u = ∏_{j ∈ u} Λ_{j+1}^{4/3}`. -/
@[nolint defsWithUnderscore]
def asianOptionGamma {d : ℕ} (σ T : ℝ) (u : Finset (Fin d)) : ℝ :=
  ∏ j ∈ u, (asianOptionLambda d σ T j) ^ ((4 : ℝ) / 3)

/-- Definitional equation for `asianOptionGamma`. -/
lemma asianOptionGamma_def {d : ℕ} (σ T : ℝ) (u : Finset (Fin d)) :
    asianOptionGamma σ T u = ∏ j ∈ u, (asianOptionLambda d σ T j) ^ ((4 : ℝ) / 3) := by rfl

/-- Exponential coordinate weight `ψ_j(t) = √Λ₀ exp(-Λ₀ |t|)` with
`ψ_j^2(t) = Λ₀ e^{-2Λ₀|t|}`. -/
@[expose, nolint defsWithUnderscore]
def asianOptionWeight {d : ℕ} (σ T : ℝ) (_ : Fin d) (t : ℝ) : ℝ :=
  expWeight (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) t

/-- Definitional equation for `asianOptionWeight`. -/
lemma asianOptionWeight_def {d : ℕ} (σ T : ℝ) (j : Fin d) (t : ℝ) :
    asianOptionWeight (d := d) σ T j t =
      expWeight (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) t := by rfl

/-- Pointwise evaluation of `asianOptionWeight`. -/
@[simp]
lemma asianOptionWeight_apply {d : ℕ} (σ T : ℝ) (j : Fin d) (t : ℝ) :
    asianOptionWeight (d := d) σ T j t =
      √(asianOptionLambda₀ d σ T) * Real.exp (-asianOptionLambda₀ d σ T * |t|) := by
  rw [asianOptionWeight_def, expWeight_apply]

/-- Strict positivity of `asianOptionLambda₀` for `0 < σ, T`. -/
lemma asianOptionLambda₀_pos {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    0 < asianOptionLambda₀ d σ T := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))

/-- Strict positivity of `asianOptionLambda` for `0 < σ, T`. -/
lemma asianOptionLambda_pos {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (j : Fin d) :
    0 < asianOptionLambda d σ T j := div_pos (asianOptionLambda₀_pos hσ hT) (by positivity)

/-- Squared weight identity `ψ_j^2(t) = Λ₀ exp(-2 Λ₀ |t|)`. -/
theorem asianOptionWeight_sq {d : ℕ} {σ T : ℝ} (hσ : 0 ≤ σ) (j : Fin d) (t : ℝ) :
    (asianOptionWeight (d := d) σ T j t) ^ 2 =
      asianOptionLambda₀ d σ T * Real.exp (-2 * asianOptionLambda₀ d σ T * |t|) := by
  have hΛ : 0 ≤ asianOptionLambda₀ d σ T := mul_nonneg hσ (Real.sqrt_nonneg _)
  rw [asianOptionWeight_apply, mul_pow, Real.sq_sqrt hΛ, ← Real.exp_nat_mul]; congr 2; ring

/-- `asianOptionGamma σ T` satisfies `IsPositiveWeights` whenever `0 < σ, T`. -/
lemma isPositiveWeights_asianOptionGamma {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    IsPositiveWeights (asianOptionGamma (d := d) σ T) where
  pos _ := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (asianOptionLambda_pos hσ hT j) _

/-- `asianOptionWeight σ T` satisfies `IsPositiveWeight` whenever `0 < σ, T`. -/
lemma isPositiveWeight_asianOptionWeight {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    IsPositiveWeight (asianOptionWeight (d := d) σ T) :=
  isPositiveWeight_expWeight (c := fun _ ↦ √(asianOptionLambda₀ d σ T))
    (α := fun _ ↦ asianOptionLambda₀ d σ T)
    (fun _ ↦ Real.sqrt_pos.mpr (asianOptionLambda₀_pos hσ hT))

/-- `asianOptionWeight σ T` satisfies `StrongerCondition stdGaussianDensity` for `0 < σ, T`. -/
lemma strongerCondition_asianOptionWeight {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    StrongerCondition stdGaussianDensity (asianOptionWeight (d := d) σ T) :=
  strongerCondition_stdGaussian_exp (c := fun _ ↦ √(asianOptionLambda₀ d σ T))
    (α := fun _ ↦ asianOptionLambda₀ d σ T)
    (fun _ ↦ (Real.sqrt_pos.mpr (asianOptionLambda₀_pos hσ hT)).ne')

/-- Explicit Fourier coefficient decay bound for `asianOptionWeight σ T`. -/
theorem thetaFourierCoeff_asianOptionWeight_le {d : ℕ} {σ T η : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {h : ℤ} (hh : h ≠ 0) (j : Fin d) :
    thetaFourierCoeff stdGaussianDensity (asianOptionWeight (d := d) σ T j) h ≤
      gaussianExpFourierConst (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) η /
        |(h : ℝ)| ^ (2 * (1 - η)) := by
  have hc : 0 < √(asianOptionLambda₀ d σ T) := Real.sqrt_pos.mpr (asianOptionLambda₀_pos hσ hT)
  have hα : 0 ≤ asianOptionLambda₀ d σ T := (asianOptionLambda₀_pos hσ hT).le
  change thetaFourierCoeff stdGaussianDensity
      (expWeight (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T)) h ≤ _
  exact thetaFourierCoeff_stdGaussian_exp_le hc hα hη0 hη1 hh

end OptionWeights

end Papers.arxiv_2503_05334
