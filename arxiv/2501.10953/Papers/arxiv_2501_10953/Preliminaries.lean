/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BasicExt
public import PaperLib.InformationTheory.ChannelCoding.Gaussian
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import PaperLib.InformationTheory.ChannelCoding.MetaConverse
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# AWGN Preliminaries: Cost Functions, Capacity–Cost, Spherical Symmetry, and M.V. Codes

Lean 4 formalization under standard Lean axioms of Section II (`Preliminaries`) and Appendix A of
`main.tex` (`arXiv:2501.10953`, with $\mathcal{K}$ in
`Papers.«arxiv-2501.10953».KFunction`): quadratic/block cost functions, capacity–cost variational
formula (`(\ref{defcc})`), Definition 1, Lemma 1 (`\label{oftusedlemma}`), Lemma 2
(`\label{sphericalsymm}`), Corollary 1 (`\label{lem2cor}`), Berry–Esseen moment bounds and
`infinitePi` bridge, and Definitions 2–3 (`\label{defwocostwofeedback}`,
`\label{defwcostwofeedback2}`) for M.V.-constrained codes (`msgCount`, `IsMVCostInputDist`,
`IsMVCostCode`, `infAvgErrorProb`, `maxCodeSize`).

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `quadCost`, `blockCost`, `blockCost_eq_sum`, `blockCost_smul_sphere`.
* `awgnCapacityCost`, `awgnCapacityCostDeriv`, `awgnCapOptInput`, `awgnCapOptOutput`,
  `awgnInfoDensityOne`, `awgnInfoDensity`, `awgnInfoVarianceAt`, `awgnDispersion`,
  `awgnDispersion_eq_integral_pdf`, `awgnCapacityCost_eq_sSup`,
  `awgnKernelOne_comp_awgnCapOptInput`, `integral_sq_awgnCapOptInput`, `awgnInfoDensityOne_eq`,
  `awgnChannelPDF`, `awgnVectorKernel_eq_withDensity_awgnChannelPDF`,
  `hasDerivAt_awgnCapacityCost`, `integral_awgnInfoDensityOne`, `awgnInfoVarianceAt_eq`,
  `awgnDispersion_eq`, `awgnDispersion_pos`, `centeredInfoDensityOne`,
  `integrable_abs_cube_centeredInfoDensityOne`, `exists_abs_cube_centeredInfoDensityOne_le`.
* `centeredInfoSum`, `map_centeredInfoSum_awgnVectorKernel`,
  `map_centeredInfoSum_awgnVectorKernel_eq_map_pi`,
  `map_centeredInfoSum_awgnVectorKernel_eq_map_infinitePi`,
  `infinitePi_centeredInfoDensityOne_props`,
  `sSup_abs_measureReal_centeredInfoSum_awgnVectorKernel_sub_cdf_le`,
  `variance_centeredInfoSum_awgnVectorKernel`.
* `msgCount`, `IsMVCostInputDist`, `isMVCostInputDist_iff_sum`, `IsMVCostCode`,
  `infAvgErrorProb`, `maxCodeSize`, `bddAbove_maxCodeSizeSet`, `one_mem_maxCodeSizeSet`,
  `one_le_maxCodeSize`, `maxCodeSize_mem`, `msgCount_le_maxCodeSize`,
  `exists_randomCode_of_maxCodeSize`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Single-letter and block cost: `quadCost`, `blockCost`.
* Capacity–cost (`(\ref{defcc})`) and Definition 1: `awgnCapacityCost_eq_sSup`, `awgnCapOptInput`,
  `awgnCapOptOutput`, `awgnInfoVarianceAt`, `awgnDispersion`.
* Lemma 1 (`\label{oftusedlemma}`), `(\ref{equsentimes})`, `(\ref{VGammadef})`:
  `awgnCapacityCost_eq_mutualInfo`, `hasDerivAt_awgnCapacityCost`, `integral_awgnInfoDensityOne`,
  `awgnInfoVarianceAt_eq`, `awgnDispersion_eq`.
* Lemma 2 (`\label{sphericalsymm}`), Appendix A (`\label{sphericalsymmproof}`),
  `(\ref{redefTis})`–`(\ref{v3})`, Corollary 1 (`\label{lem2cor}`):
  `map_centeredInfoSum_awgnVectorKernel`, `map_centeredInfoSum_awgnVectorKernel_eq_map_pi`,
  `variance_centeredInfoSum_awgnVectorKernel`.
* Definitions 2–3 (`\label{defwocostwofeedback}`, `\label{defwcostwofeedback2}`),
  $\bar{P}_{\mathrm{e}}$, $M^*$: `msgCount`, `IsMVCostInputDist`, `IsMVCostCode`,
  `infAvgErrorProb`, `maxCodeSize`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### 1. Cost functions -/

section CostFunctions

/-- Single-letter quadratic input cost `c(x) = x ^ 2`. -/
def quadCost (x : ℝ) : ℝ := x ^ 2

lemma quadCost_def (x : ℝ) : quadCost x = x ^ 2 := rfl

@[simp] lemma quadCost_zero : quadCost 0 = 0 := by simp [quadCost_def]
@[simp] lemma quadCost_neg (x : ℝ) : quadCost (-x) = quadCost x := by simp [quadCost_def]

/-- Nonnegativity of `quadCost x`. -/
lemma quadCost_nonneg (x : ℝ) : 0 ≤ quadCost x := sq_nonneg x

/-- Borel measurability of `quadCost`. -/
lemma measurable_quadCost : Measurable quadCost := (continuous_pow 2).measurable

/-- Block-average quadratic input cost `c(x) = ‖x‖ ^ 2 / n` on `EuclideanSpace ℝ (Fin n)`. -/
def blockCost (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x‖ ^ 2 / (n : ℝ)

lemma blockCost_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    blockCost n x = ‖x‖ ^ 2 / (n : ℝ) := rfl

@[simp] lemma blockCost_zero (n : ℕ) : blockCost n 0 = 0 := by simp [blockCost_def]

/-- Nonnegativity of `blockCost n x`. -/
lemma blockCost_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ blockCost n x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Coordinate-sum representation `blockCost n x = (∑ i : Fin n, quadCost (x i)) / n`. -/
theorem blockCost_eq_sum (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    blockCost n x = (∑ i : Fin n, quadCost (x i)) / (n : ℝ) := by
  rw [blockCost_def, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Borel measurability of `blockCost n`. -/
lemma measurable_blockCost (n : ℕ) : Measurable (blockCost n) :=
  ((continuous_norm.pow 2).div_const _).measurable

/-- Quadratic scaling `blockCost n (c • x) = c ^ 2 * blockCost n x`. -/
lemma blockCost_smul (n : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    blockCost n (c • x) = c ^ 2 * blockCost n x := by
  rw [blockCost_def, blockCost_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]

/-- Block cost of any point on the sphere of radius `R`. -/
lemma blockCost_mem_sphere {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :
    blockCost n x = R ^ 2 / (n : ℝ) := by
  rw [blockCost_def, mem_sphere_zero_iff_norm.mp hx]

/-- Evaluation of `blockCost` on scaled points `r • u` of the unit sphere. -/
theorem blockCost_smul_sphere {n : ℕ} (r : ℝ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    blockCost n (r • u) = r ^ 2 / (n : ℝ) := by
  rw [blockCost_smul, blockCost_mem_sphere hu, one_pow, mul_one_div]

/-- For `1 ≤ n` and `0 ≤ Γ`, scaling a unit-sphere point by `√(n * Γ)` yields block cost `Γ`. -/
theorem blockCost_sqrt_mul_smul_sphere {n : ℕ} (hn : 1 ≤ n) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    blockCost n (√((n : ℝ) * Γ) • u) = Γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [blockCost_smul_sphere _ hu, Real.sq_sqrt (mul_nonneg hn_pos.le hΓ),
    mul_div_cancel_left₀ _ hn_pos.ne']

end CostFunctions

/-! ### 2. Capacity–cost, optimal distributions, information density, and dispersion -/

section CapacityCostAndDispersion

private lemma measurable_sum_euclideanSpace {n : ℕ} (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, f (p.1 i) (p.2 i)) := by
  have hc : ∀ i : Fin n, Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (p.1 i, p.2 i)) :=
    fun i ↦ (show Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1 i, p.2 i)) by fun_prop).measurable
  exact Finset.measurable_sum Finset.univ
    (f := fun (i : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f (p.1 i) (p.2 i)) fun i _ ↦ hf.comp (hc i)

private lemma measurable_sum_euclideanSpace_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (g : ℝ → ℝ → ℝ) (hg : ∀ u : ℝ, Measurable (g u)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, g (x i) (y i)) :=
  Finset.measurable_sum Finset.univ
    (f := fun (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) ↦ g (x i) (y i))
    fun i _ ↦ (hg (x i)).comp
      (show Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) by fun_prop).measurable

/-- Capacity–cost function `C(Γ) = (1 / 2) * log (1 + Γ / N)` of the AWGN channel. -/
def awgnCapacityCost (N Γ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + Γ / N)

lemma awgnCapacityCost_def (N Γ : ℝ) :
    awgnCapacityCost N Γ = (1 / 2 : ℝ) * Real.log (1 + Γ / N) := rfl

@[simp] lemma awgnCapacityCost_zero_right (N : ℝ) : awgnCapacityCost N 0 = 0 := by
  simp [awgnCapacityCost_def]

/-- Nonnegativity of `awgnCapacityCost N Γ` for `0 ≤ N` and `0 ≤ Γ`. -/
lemma awgnCapacityCost_nonneg {N Γ : ℝ} (hN : 0 ≤ N) (hΓ : 0 ≤ Γ) : 0 ≤ awgnCapacityCost N Γ :=
  mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hΓ hN)))

/-- Strict positivity of `awgnCapacityCost N Γ` for `0 < N` and `0 < Γ`. -/
lemma awgnCapacityCost_pos {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) : 0 < awgnCapacityCost N Γ :=
  mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right 1 (div_pos hΓ hN)))

/-- Derivative `C'(Γ) = 1 / (2 * (Γ + N))` of the AWGN capacity–cost function. -/
def awgnCapacityCostDeriv (N Γ : ℝ) : ℝ := 1 / (2 * (Γ + N))

lemma awgnCapacityCostDeriv_def (N Γ : ℝ) : awgnCapacityCostDeriv N Γ = 1 / (2 * (Γ + N)) := rfl

/-- Strict positivity of `awgnCapacityCostDeriv N Γ` when `0 < Γ + N`. -/
lemma awgnCapacityCostDeriv_pos {N Γ : ℝ} (hGN : 0 < Γ + N) : 0 < awgnCapacityCostDeriv N Γ := by
  rw [awgnCapacityCostDeriv_def]; positivity

/-- Capacity–cost-achieving input distribution `P* = N(0, Γ)`. -/
def awgnCapOptInput (Γ : ℝ) : Measure ℝ := gaussianReal 0 Γ.toNNReal

lemma awgnCapOptInput_def (Γ : ℝ) : awgnCapOptInput Γ = gaussianReal 0 Γ.toNNReal := rfl

@[simp] lemma awgnCapOptInput_zero : awgnCapOptInput 0 = Measure.dirac 0 := by
  simp [awgnCapOptInput_def]

/-- `awgnCapOptInput Γ` is a probability measure for all `Γ : ℝ`. -/
instance instIsProbabilityMeasureAwgnCapOptInput (Γ : ℝ) :
    IsProbabilityMeasure (awgnCapOptInput Γ) := by rw [awgnCapOptInput_def]; infer_instance

/-- Induced capacity-achieving output distribution `Q* = N(0, Γ + N)`. -/
def awgnCapOptOutput (N Γ : ℝ) : Measure ℝ := gaussianReal 0 (Γ + N).toNNReal

lemma awgnCapOptOutput_def (N Γ : ℝ) : awgnCapOptOutput N Γ = gaussianReal 0 (Γ + N).toNNReal := rfl
@[simp] lemma awgnCapOptOutput_zero_zero : awgnCapOptOutput 0 0 = Measure.dirac 0 := by
  simp [awgnCapOptOutput_def]

/-- `awgnCapOptOutput N Γ` is a probability measure for all `N, Γ : ℝ`. -/
instance instIsProbabilityMeasureAwgnCapOptOutput (N Γ : ℝ) :
    IsProbabilityMeasure (awgnCapOptOutput N Γ) := by rw [awgnCapOptOutput_def]; infer_instance

/-- Single-letter information density `log (W(y|x) / Q*(y))` for the AWGN channel. -/
def awgnInfoDensityOne (N Γ x y : ℝ) : ℝ :=
  Real.log (gaussianPDFReal x N.toNNReal y / gaussianPDFReal 0 (Γ + N).toNNReal y)

lemma awgnInfoDensityOne_def (N Γ x y : ℝ) :
    awgnInfoDensityOne N Γ x y =
      Real.log (gaussianPDFReal x N.toNNReal y / gaussianPDFReal 0 (Γ + N).toNNReal y) := rfl

/-- Joint Borel measurability of `Function.uncurry (awgnInfoDensityOne N Γ)`. -/
lemma measurable_awgnInfoDensityOne (N Γ : ℝ) :
    Measurable (Function.uncurry (awgnInfoDensityOne N Γ)) := by
  change Measurable (fun p : ℝ × ℝ ↦
    Real.log (gaussianPDFReal p.1 N.toNNReal p.2 / gaussianPDFReal 0 (Γ + N).toNNReal p.2))
  exact ((measurable_uncurry_gaussianPDFReal.comp (measurable_fst.prodMk
    (measurable_const.prodMk measurable_snd))).div
    ((measurable_gaussianPDFReal 0 (Γ + N).toNNReal).comp measurable_snd)).log

/-- Right-section Borel measurability of `awgnInfoDensityOne N Γ x`. -/
lemma measurable_awgnInfoDensityOne_right (N Γ x : ℝ) :
    Measurable (awgnInfoDensityOne N Γ x) := by
  change Measurable (fun y : ℝ ↦
    Real.log (gaussianPDFReal x N.toNNReal y / gaussianPDFReal 0 (Γ + N).toNNReal y))
  exact ((measurable_gaussianPDFReal x N.toNNReal).div
    (measurable_gaussianPDFReal 0 (Γ + N).toNNReal)).log

/-- Block information density `∑ i, awgnInfoDensityOne N Γ (x i) (y i)`. -/
def awgnInfoDensity (n : ℕ) (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, awgnInfoDensityOne N Γ (x i) (y i)

lemma awgnInfoDensity_def (n : ℕ) (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    awgnInfoDensity n N Γ x y = ∑ i : Fin n, awgnInfoDensityOne N Γ (x i) (y i) := rfl

@[simp] lemma awgnInfoDensity_zero (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin 0)) :
    awgnInfoDensity 0 N Γ x y = 0 := by simp [awgnInfoDensity_def]

/-- Joint Borel measurability of `Function.uncurry (awgnInfoDensity n N Γ)`. -/
lemma measurable_awgnInfoDensity (n : ℕ) (N Γ : ℝ) :
    Measurable (Function.uncurry (awgnInfoDensity n N Γ)) :=
  measurable_sum_euclideanSpace (awgnInfoDensityOne N Γ) (measurable_awgnInfoDensityOne N Γ)

/-- Right-section Borel measurability of `awgnInfoDensity n N Γ x`. -/
lemma measurable_awgnInfoDensity_right (n : ℕ) (N Γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (awgnInfoDensity n N Γ x) :=
  measurable_sum_euclideanSpace_right x (awgnInfoDensityOne N Γ)
    (measurable_awgnInfoDensityOne_right N Γ)

/-- Conditional information variance `ν_x = Var(log (W(Y|x) / Q*(Y)))` for `Y ~ W(·|x)`. -/
def awgnInfoVarianceAt (N Γ x : ℝ) : ℝ :=
  Var[fun y ↦ awgnInfoDensityOne N Γ x y; awgnKernelOne N x]

lemma awgnInfoVarianceAt_def (N Γ x : ℝ) :
    awgnInfoVarianceAt N Γ x = Var[fun y ↦ awgnInfoDensityOne N Γ x y; awgnKernelOne N x] := rfl

/-- Nonnegativity of `awgnInfoVarianceAt N Γ x`. -/
lemma awgnInfoVarianceAt_nonneg (N Γ x : ℝ) : 0 ≤ awgnInfoVarianceAt N Γ x := variance_nonneg _ _

/-- AWGN channel dispersion `V(Γ) = ∫ ν_x ∂P*(x)`. -/
def awgnDispersion (N Γ : ℝ) : ℝ := ∫ x, awgnInfoVarianceAt N Γ x ∂awgnCapOptInput Γ

lemma awgnDispersion_def (N Γ : ℝ) :
    awgnDispersion N Γ = ∫ x, awgnInfoVarianceAt N Γ x ∂awgnCapOptInput Γ := rfl

/-- For `0 < Γ`, `awgnDispersion N Γ` equals the Lebesgue integral of `ν_x * P*(x)`. -/
theorem awgnDispersion_eq_integral_pdf (N : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    awgnDispersion N Γ = ∫ x, awgnInfoVarianceAt N Γ x * gaussianPDFReal 0 Γ.toNNReal x := by
  have hne : Γ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hΓ).ne'
  rw [awgnDispersion_def, awgnCapOptInput_def, integral_gaussianReal_eq_integral_smul hne]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

end CapacityCostAndDispersion

/-! ### 3. Lemma 1, variational capacity–cost identity, and centered third-moment bounds -/

section LemmaOne

private lemma awgnKernelOne_eq_map_stdGaussian {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    (gaussianReal 0 1).map (fun s ↦ x + √N * s) = awgnKernelOne N x := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one,
    awgnKernelOne_apply]
  congr 1; apply NNReal.eq; simp [Real.sq_sqrt hN, Real.coe_toNNReal N hN]

/-- Pushing `P* = awgnCapOptInput Γ` through `awgnKernelOne N` yields `Q* = awgnCapOptOutput N Γ`.
-/
@[simp] theorem awgnKernelOne_comp_awgnCapOptInput {N Γ : ℝ} (hN : 0 ≤ N) (hΓ : 0 ≤ Γ) :
    awgnKernelOne N ∘ₘ awgnCapOptInput Γ = awgnCapOptOutput N Γ := by
  rw [awgnCapOptInput_def, awgnCapOptOutput_def, awgnKernelOne_comp_gaussianReal]
  congr 1; apply NNReal.eq
  rw [NNReal.coe_add, Real.coe_toNNReal (Γ + N) (add_nonneg hΓ hN), Real.coe_toNNReal Γ hΓ,
    Real.coe_toNNReal N hN, add_comm]

/-- Second moment of `awgnCapOptInput Γ` equals `Γ` for `0 ≤ Γ`. -/
@[simp] theorem integral_sq_awgnCapOptInput {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ∫ x, x ^ 2 ∂awgnCapOptInput Γ = Γ := by
  rw [awgnCapOptInput_def, TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal Γ hΓ]
  ring

/-- `awgnCapacityCost N Γ` equals `(mutualInfo (P* ⊗ₘ W)).toReal` for `0 < N` and `0 ≤ Γ`. -/
theorem awgnCapacityCost_eq_mutualInfo {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) :
    awgnCapacityCost N Γ = (mutualInfo (awgnCapOptInput Γ ⊗ₘ awgnKernelOne N)).toReal := by
  rcases hΓ.eq_or_lt with rfl | hΓ_pos
  · have hcomp : awgnCapOptInput 0 ⊗ₘ awgnKernelOne N =
        (Measure.dirac (0 : ℝ)).prod (gaussianReal 0 N.toNNReal) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.prod_apply hs, awgnCapOptInput_zero,
        lintegral_dirac, lintegral_dirac, awgnKernelOne_apply]
    rw [awgnCapacityCost_zero_right, hcomp, mutualInfo_prod, ENNReal.toReal_zero]
  · rw [awgnCapOptInput_def, mutualInfo_awgnKernelOne_gaussianReal hN hΓ_pos,
      ← awgnCapacityCost_def, ENNReal.toReal_ofReal (awgnCapacityCost_nonneg hN.le hΓ)]

/-- **Variational capacity–cost formula**: for `0 < N` and `0 < Γ`, `C(Γ)` is the
supremum of `(mutualInfo (P ⊗ₘ awgnKernelOne N)).toReal` over all square-integrable input
probability measures `P` satisfying `∫ x, x ^ 2 ∂P ≤ Γ`. -/
theorem awgnCapacityCost_eq_sSup {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) :
    awgnCapacityCost N Γ =
      sSup { (mutualInfo (P ⊗ₘ awgnKernelOne N)).toReal |
        (P : Measure ℝ) (_ : IsProbabilityMeasure P)
        (_ : Integrable (fun x : ℝ ↦ x ^ 2) P) (_ : ∫ x, x ^ 2 ∂P ≤ Γ) } := by
  let S : Set ℝ := { (mutualInfo (P ⊗ₘ awgnKernelOne N)).toReal |
    (P : Measure ℝ) (_ : IsProbabilityMeasure P)
    (_ : Integrable (fun x : ℝ ↦ x ^ 2) P) (_ : ∫ x, x ^ 2 ∂P ≤ Γ) }
  have hmem : awgnCapacityCost N Γ ∈ S :=
    ⟨awgnCapOptInput Γ, inferInstance,
      by rw [awgnCapOptInput_def]; exact (memLp_id_gaussianReal 2).integrable_sq,
      (integral_sq_awgnCapOptInput hΓ.le).le, (awgnCapacityCost_eq_mutualInfo hN hΓ.le).symm⟩
  have hle_cap : ∀ t ∈ S, t ≤ awgnCapacityCost N Γ := by
    rintro t ⟨P, hP, hP_int, hP_pow, rfl⟩
    have hle := mutualInfo_awgnKernelOne_le hN hΓ P hP_int hP_pow
    rw [← awgnCapacityCost_def] at hle
    exact ENNReal.toReal_le_of_le_ofReal (awgnCapacityCost_nonneg hN.le hΓ.le) hle
  exact le_antisymm (le_csSup ⟨awgnCapacityCost N Γ, hle_cap⟩ hmem) (csSup_le ⟨_, hmem⟩ hle_cap)

private lemma log_two_pi_mul_sub {N Γ : ℝ} (hN : 0 < N) (hGN : 0 < Γ + N) :
    Real.log (2 * π * (Γ + N)) - Real.log (2 * π * N) = Real.log (1 + Γ / N) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp [hN.ne']; ring

/-- Explicit quadratic-polynomial formula for `awgnInfoDensityOne N Γ x y`. -/
theorem awgnInfoDensityOne_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x y : ℝ) :
    awgnInfoDensityOne N Γ x y =
      awgnCapacityCost N Γ - (y - x) ^ 2 / (2 * N) + y ^ 2 / (2 * (Γ + N)) := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  have hp1 := gaussianPDFReal_pos x N.toNNReal y (Real.toNNReal_pos.mpr hN).ne'
  have hp2 := gaussianPDFReal_pos 0 (Γ + N).toNNReal y (Real.toNNReal_pos.mpr hGN).ne'
  rw [awgnInfoDensityOne_def, Real.log_div hp1.ne' hp2.ne']
  simp only [gaussianPDFReal_def, Real.coe_toNNReal N hN.le, Real.coe_toNNReal (Γ + N) hGN.le,
    sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_exp, Real.log_exp, awgnCapacityCost_def, ← log_two_pi_mul_sub hN hGN]
  ring

/-- Explicit Lebesgue transition density `W(y|x) = (2πN)^(-n/2) exp(-‖y - x‖² / (2N))` of the
`n`-dimensional AWGN channel `awgnVectorKernel n N` on `EuclideanSpace ℝ (Fin n)`. -/
def awgnChannelPDF (n : ℕ) (N : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N))

/-- Definitional unfolding of `awgnChannelPDF`. -/
theorem awgnChannelPDF_def (n : ℕ) (N : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    awgnChannelPDF n N x y =
      (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N)) :=
  rfl

/-- For positive noise variance `0 < N`, `awgnChannelPDF n N x y` is strictly positive everywhere.
-/
theorem awgnChannelPDF_pos {n : ℕ} {N : ℝ} (hN : 0 < N) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < awgnChannelPDF n N x y := by
  rw [awgnChannelPDF_def]; positivity

/-- Joint continuity of `Function.uncurry (awgnChannelPDF n N)`. -/
theorem continuous_awgnChannelPDF (n : ℕ) (N : ℝ) :
    Continuous (Function.uncurry (awgnChannelPDF n N)) := by
  change Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖p.2 - p.1‖ ^ 2 / (2 * N))
  fun_prop

/-- Joint Borel measurability of `Function.uncurry (awgnChannelPDF n N)`. -/
@[fun_prop]
theorem measurable_awgnChannelPDF (n : ℕ) (N : ℝ) :
    Measurable (Function.uncurry (awgnChannelPDF n N)) :=
  (continuous_awgnChannelPDF n N).measurable

/-- For `0 < N`, `awgnVectorKernel n N x` has Lebesgue density `awgnChannelPDF n N x`. -/
theorem awgnVectorKernel_eq_withDensity_awgnChannelPDF (n : ℕ) {N : ℝ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n)) :
    awgnVectorKernel n N x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (awgnChannelPDF n N x y)) :=
  awgnVectorKernel_eq_withDensity n hN x

/-- Block information density `awgnInfoDensity n N Γ x y` equals `log (w x y / q_pdf y)` for the
AWGN kernel density `w` and the capacity-achieving product Gaussian density `q_pdf`. -/
theorem awgnInfoDensity_eq_log_div {n : ℕ} {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    awgnInfoDensity n N Γ x y =
      Real.log (((2 * π * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N))) /
        ((2 * π * (Γ + N)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N))))) := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [awgnInfoDensity_def]
  simp_rw [awgnInfoDensityOne_eq hN hΓ]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq y,
    show ∑ i : Fin n, (y i - x i) ^ 2 = ‖y - x‖ ^ 2
      from (EuclideanSpace.real_norm_sq_eq (y - x)).symm,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_exp, Real.log_exp,
    awgnCapacityCost_def, ← log_two_pi_mul_sub hN hGN]
  ring

/-- Derivative of `Γ ↦ awgnCapacityCost N Γ` for `0 < N` and `0 < Γ + N`. -/
theorem hasDerivAt_awgnCapacityCost {N Γ : ℝ} (hN : 0 < N) (hGN : 0 < Γ + N) :
    HasDerivAt (awgnCapacityCost N) (awgnCapacityCostDeriv N Γ) Γ := by
  have hpos : 0 < 1 + Γ / N := by
    rw [show 1 + Γ / N = (Γ + N) / N by field_simp [hN.ne']; ring]
    exact div_pos hGN hN
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t / N) (1 / N) Γ := by
    simpa only [id_eq] using ((hasDerivAt_id Γ).div_const N).const_add (1 : ℝ)
  refine ((hinner.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [awgnCapacityCostDeriv_def]; field_simp [hN.ne', hGN.ne']
  exact (div_eq_one_iff_eq (by linarith)).mpr (add_comm Γ N)

private lemma awgnInfoDensityOne_shift_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x s : ℝ) :
    awgnInfoDensityOne N Γ x (x + √N * s) =
      (awgnCapacityCost N Γ + x ^ 2 / (2 * (Γ + N))) +
        (x * √N / (Γ + N)) * s + (N / (2 * (Γ + N)) - 1 / 2) * s ^ 2 := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [awgnInfoDensityOne_eq hN hΓ]
  have hsub : (x + √N * s - x) ^ 2 / (2 * N) = s ^ 2 / 2 := by
    rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hN.le]; field_simp [hN.ne']
  rw [hsub, add_sq, mul_pow, Real.sq_sqrt hN.le]; field_simp [hGN.ne']; ring

private lemma memLp_two_awgnInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    MemLp (awgnInfoDensityOne N Γ x) 2 (awgnKernelOne N x) := by
  rw [← awgnKernelOne_eq_map_stdGaussian hN.le x,
    memLp_map_measure_iff (measurable_awgnInfoDensityOne_right N Γ x).aestronglyMeasurable
      (by fun_prop)]
  rw [show (awgnInfoDensityOne N Γ x ∘ fun s : ℝ ↦ x + √N * s) =
      fun s ↦ (awgnCapacityCost N Γ + x ^ 2 / (2 * (Γ + N))) +
        (x * √N / (Γ + N)) * s + (N / (2 * (Γ + N)) - 1 / 2) * s ^ 2
      from funext (awgnInfoDensityOne_shift_eq hN hΓ x)]
  have hid : MemLp (fun s : ℝ ↦ s) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : MemLp (fun s : ℝ ↦ s ^ 2) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simpa only [← pow_mul] using TauCeti.integrable_pow_gaussianReal 0 1 4
  exact ((memLp_const _).add (hid.const_mul _)).add (hsq.const_mul _)

/-- Single-letter information density is integrable against `awgnKernelOne N x`. -/
theorem integrable_awgnInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    Integrable (awgnInfoDensityOne N Γ x) (awgnKernelOne N x) :=
  (memLp_two_awgnInfoDensityOne hN hΓ x).integrable one_le_two

/-- **Mean information density identity**: for `0 < N`, `0 ≤ Γ`, and any
`x : ℝ`, `∫ y, awgnInfoDensityOne N Γ x y ∂awgnKernelOne N x = C(Γ) - C'(Γ) * (Γ - x ^ 2)`. -/
theorem integral_awgnInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    ∫ y, awgnInfoDensityOne N Γ x y ∂awgnKernelOne N x =
      awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - x ^ 2) := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [← awgnKernelOne_eq_map_stdGaussian hN.le x,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (measurable_awgnInfoDensityOne_right N Γ x).aestronglyMeasurable]
  simp_rw [awgnInfoDensityOne_shift_eq hN hΓ x]
  have hi1 : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h1 : Integrable (fun s : ℝ ↦
      (awgnCapacityCost N Γ + x ^ 2 / (2 * (Γ + N))) + (x * √N / (Γ + N)) * s)
      (gaussianReal 0 1) := (integrable_const _).add (hi1.const_mul _)
  have h2 : Integrable (fun s : ℝ ↦ (N / (2 * (Γ + N)) - 1 / 2) * s ^ 2)
      (gaussianReal 0 1) := (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _
  rw [integral_add h1 h2, integral_add (integrable_const _) (hi1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
    mul_zero, add_zero, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal,
    awgnCapacityCostDeriv_def]
  simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one]
  field_simp [hGN.ne']; ring

/-- Centered single-letter information density
`T(x, y) = log (W(y|x) / Q*(y)) - (C(Γ) - C'(Γ) * (Γ - x ^ 2))`. -/
def centeredInfoDensityOne (N Γ x y : ℝ) : ℝ :=
  awgnInfoDensityOne N Γ x y - (awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - x ^ 2))

lemma centeredInfoDensityOne_def (N Γ x y : ℝ) :
    centeredInfoDensityOne N Γ x y =
      awgnInfoDensityOne N Γ x y -
        (awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - x ^ 2)) := rfl

/-- Joint Borel measurability of `Function.uncurry (centeredInfoDensityOne N Γ)`. -/
lemma measurable_centeredInfoDensityOne (N Γ : ℝ) :
    Measurable (Function.uncurry (centeredInfoDensityOne N Γ)) := by
  change Measurable (fun p : ℝ × ℝ ↦ awgnInfoDensityOne N Γ p.1 p.2 -
    (awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - p.1 ^ 2)))
  exact (measurable_awgnInfoDensityOne N Γ).sub
    ((measurable_const.sub (measurable_const.mul (measurable_const.sub
      (measurable_id.pow_const 2)))).comp measurable_fst)

/-- Right-section Borel measurability of `centeredInfoDensityOne N Γ x`. -/
lemma measurable_centeredInfoDensityOne_right (N Γ x : ℝ) :
    Measurable (centeredInfoDensityOne N Γ x) := by
  change Measurable (fun y : ℝ ↦ awgnInfoDensityOne N Γ x y -
    (awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - x ^ 2)))
  exact (measurable_awgnInfoDensityOne_right N Γ x).sub measurable_const

private lemma centeredInfoDensityOne_shift_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x s : ℝ) :
    centeredInfoDensityOne N Γ x (x + √N * s) =
      Γ / (2 * (Γ + N)) * (1 - s ^ 2) + x * √N / (Γ + N) * s := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [centeredInfoDensityOne_def, awgnInfoDensityOne_shift_eq hN hΓ x s, awgnCapacityCostDeriv_def]
  field_simp [hGN.ne']; ring

private lemma centeredInfoDensityOne_shift_sq_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (x s : ℝ) :
    centeredInfoDensityOne N Γ x (x + √N * s) =
      -(Γ / (2 * (Γ + N))) * (s - x * √N / Γ) ^ 2 +
        N * x ^ 2 / (2 * Γ * (Γ + N)) + Γ / (2 * (Γ + N)) := by
  have hGN : 0 < Γ + N := add_pos hΓ hN
  rw [centeredInfoDensityOne_shift_eq hN hΓ.le x s]
  field_simp [hΓ.ne', hGN.ne']; ring_nf; rw [Real.sq_sqrt hN.le]; ring

/-- `centeredInfoDensityOne N Γ x` has mean zero under `awgnKernelOne N x`. -/
theorem integral_centeredInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    ∫ y, centeredInfoDensityOne N Γ x y ∂awgnKernelOne N x = 0 := by
  simp_rw [centeredInfoDensityOne_def]
  rw [integral_sub (integrable_awgnInfoDensityOne hN hΓ x) (integrable_const _),
    integral_awgnInfoDensityOne hN hΓ x, integral_const, probReal_univ, one_smul, sub_self]

/-- Variance invariance of centering `awgnInfoDensityOne` under `awgnKernelOne N x`. -/
lemma variance_centeredInfoDensityOne (N Γ x : ℝ) :
    Var[centeredInfoDensityOne N Γ x; awgnKernelOne N x] = awgnInfoVarianceAt N Γ x := by
  rw [awgnInfoVarianceAt_def,
    show centeredInfoDensityOne N Γ x = fun y ↦ awgnInfoDensityOne N Γ x y -
      (awgnCapacityCost N Γ - awgnCapacityCostDeriv N Γ * (Γ - x ^ 2)) from rfl]
  exact variance_sub_const (measurable_awgnInfoDensityOne_right N Γ x).aestronglyMeasurable _

/-- Closed-form formula for the conditional information variance `ν_x`:
`awgnInfoVarianceAt N Γ x = (Γ ^ 2 + 2 * x ^ 2 * N) / (2 * (N + Γ) ^ 2)`. -/
theorem awgnInfoVarianceAt_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    awgnInfoVarianceAt N Γ x = (Γ ^ 2 + 2 * x ^ 2 * N) / (2 * (N + Γ) ^ 2) := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [← variance_centeredInfoDensityOne, ← awgnKernelOne_eq_map_stdGaussian hN.le x,
    variance_map (measurable_centeredInfoDensityOne_right N Γ x).aemeasurable
      (Measurable.aemeasurable (by fun_prop))]
  have hmean0 : ∫ s, centeredInfoDensityOne N Γ x (x + √N * s) ∂gaussianReal 0 1 = 0 := by
    rw [← integral_map (φ := fun s ↦ x + √N * s) (Measurable.aemeasurable (by fun_prop))
      (measurable_centeredInfoDensityOne_right N Γ x).aestronglyMeasurable,
      awgnKernelOne_eq_map_stdGaussian hN.le x, integral_centeredInfoDensityOne hN hΓ x]
  rw [variance_of_integral_eq_zero ((measurable_centeredInfoDensityOne_right N Γ x).comp
    (by fun_prop)).aemeasurable hmean0]
  let f1 : ℝ → ℝ := fun s ↦ Γ ^ 2 / (4 * (Γ + N) ^ 2) * (1 - 2 * s ^ 2 + s ^ 4)
  let f2 : ℝ → ℝ := fun s ↦ x * √N * Γ / (Γ + N) ^ 2 * (s - s ^ 3)
  let f3 : ℝ → ℝ := fun s ↦ x ^ 2 * N / (Γ + N) ^ 2 * s ^ 2
  have hsq : ∀ s : ℝ, (centeredInfoDensityOne N Γ x (x + √N * s)) ^ 2 = f1 s + f2 s + f3 s :=
    fun s ↦ by
      dsimp only [f1, f2, f3]; rw [centeredInfoDensityOne_shift_eq hN hΓ x s]
      field_simp [hGN.ne']; ring_nf; rw [Real.sq_sqrt hN.le]
  simp only [Function.comp_apply, hsq]
  have hi_c : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hi1 : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hi2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hi3 := TauCeti.integrable_pow_gaussianReal 0 1 3
  have hi4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have ht1 : Integrable f1 (gaussianReal 0 1) := by
    simpa only [f1, Pi.add_apply, Pi.sub_apply] using
      ((hi_c.sub (hi2.const_mul 2)).add hi4).const_mul (Γ ^ 2 / (4 * (Γ + N) ^ 2))
  have ht2 : Integrable f2 (gaussianReal 0 1) := by
    simpa only [f2, Pi.sub_apply] using (hi1.sub hi3).const_mul (x * √N * Γ / (Γ + N) ^ 2)
  have ht3 : Integrable f3 (gaussianReal 0 1) := hi2.const_mul _
  rw [integral_add (f := fun s ↦ f1 s + f2 s) (g := f3) (ht1.add ht2) ht3,
    integral_add ht1 ht2]
  have hm2 : ∫ s : ℝ, s ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal]; simp
  have hm3 : ∫ s : ℝ, s ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hm4 : ∫ s : ℝ, s ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [show ∫ s, f1 s ∂gaussianReal 0 1 = Γ ^ 2 / (2 * (Γ + N) ^ 2) from by
      simp only [f1, integral_const_mul]
      rw [integral_add (f := fun s ↦ 1 - 2 * s ^ 2) (g := fun s ↦ s ^ 4)
          (hi_c.sub (hi2.const_mul 2)) hi4, integral_sub hi_c (hi2.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, hm2, hm4]
      field_simp [hGN.ne']; ring,
    show ∫ s, f2 s ∂gaussianReal 0 1 = 0 from by
      simp only [f2, integral_const_mul]
      rw [integral_sub hi1 hi3, integral_id_gaussianReal, hm3]; ring,
    show ∫ s, f3 s ∂gaussianReal 0 1 = x ^ 2 * N / (Γ + N) ^ 2 from by
      simp only [f3, integral_const_mul, hm2, mul_one], add_zero]
  field_simp [hGN.ne']; ring

/-- Strict positivity of `awgnInfoVarianceAt N Γ x` when `0 < N` and `0 < Γ`. -/
lemma awgnInfoVarianceAt_pos {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (x : ℝ) :
    0 < awgnInfoVarianceAt N Γ x := by
  rw [awgnInfoVarianceAt_eq hN hΓ.le x]
  exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hΓ) (by positivity))
    (mul_pos two_pos (sq_pos_of_pos (add_pos hN hΓ)))

/-- **Closed-form AWGN dispersion**: for `0 < N` and `0 ≤ Γ`,
`awgnDispersion N Γ = (Γ ^ 2 + 2 * Γ * N) / (2 * (N + Γ) ^ 2)`. -/
theorem awgnDispersion_eq {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) :
    awgnDispersion N Γ = (Γ ^ 2 + 2 * Γ * N) / (2 * (N + Γ) ^ 2) := by
  have hGN : 0 < N + Γ := add_pos_of_pos_of_nonneg hN hΓ
  rw [awgnDispersion_def]
  simp_rw [awgnInfoVarianceAt_eq hN hΓ,
    show ∀ x : ℝ, (Γ ^ 2 + 2 * x ^ 2 * N) / (2 * (N + Γ) ^ 2) =
      Γ ^ 2 / (2 * (N + Γ) ^ 2) + (2 * N / (2 * (N + Γ) ^ 2)) * x ^ 2 from fun x ↦ by ring]
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (awgnCapOptInput Γ) := by
    rw [awgnCapOptInput_def]; exact (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_add (integrable_const _) (hsq_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_sq_awgnCapOptInput hΓ]
  field_simp [hGN.ne']

/-- Positivity of `awgnDispersion N Γ` for `0 < N` and `0 < Γ`. -/
theorem awgnDispersion_pos {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) : 0 < awgnDispersion N Γ := by
  rw [awgnDispersion_eq hN hΓ.le]
  exact div_pos (add_pos (sq_pos_of_pos hΓ) (mul_pos (mul_pos two_pos hΓ) hN))
    (mul_pos two_pos (sq_pos_of_pos (add_pos hN hΓ)))

private lemma abs_centeredInfoDensityOne_shift_le {N Γ M : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ)
    (hM : 0 ≤ M) {x : ℝ} (hx : x ^ 2 ≤ M) (s : ℝ) :
    |centeredInfoDensityOne N Γ x (x + √N * s)| ^ 3 ≤
      ((1 + √(M / N)) / 2) ^ 3 * (1 + s ^ 2) ^ 3 := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  have h_abs : |centeredInfoDensityOne N Γ x (x + √N * s)| ≤
      ((1 + √(M / N)) / 2) * (1 + s ^ 2) := by
    rw [centeredInfoDensityOne_shift_eq hN hΓ x s]
    have h1 : |Γ / (2 * (Γ + N)) * (1 - s ^ 2)| ≤ (1 / 2 : ℝ) * (1 + s ^ 2) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hΓ (by positivity))]
      exact mul_le_mul ((div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith))
        ((abs_sub _ _).trans_eq (by rw [abs_one, abs_of_nonneg (sq_nonneg s)]))
        (abs_nonneg _) (by positivity)
    have h2 : |x * √N / (Γ + N) * s| ≤ (√(M / N) / 2) * (1 + s ^ 2) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hGN, abs_of_nonneg (Real.sqrt_nonneg N)]
      have hcoef : |x| * √N / (Γ + N) ≤ √(M / N) := by
        calc |x| * √N / (Γ + N)
            ≤ √M * √N / (Γ + N) := by
              gcongr; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx
          _ ≤ √M * √N / N := div_le_div_of_nonneg_left (by positivity) hN (by linarith)
          _ = √(M / N) := by
            rw [Real.sqrt_div hM]
            field_simp [(Real.sqrt_pos.mpr hN).ne']; rw [Real.sq_sqrt hN.le]
      have hs_le : |s| ≤ (1 + s ^ 2) / 2 := by
        have hsq : 0 ≤ (1 - |s|) ^ 2 := sq_nonneg _
        rw [sub_sq, one_pow, sq_abs] at hsq; linarith
      calc (|x| * √N / (Γ + N)) * |s| ≤ √(M / N) * ((1 + s ^ 2) / 2) :=
            mul_le_mul hcoef hs_le (abs_nonneg s) (Real.sqrt_nonneg _)
        _ = (√(M / N) / 2) * (1 + s ^ 2) := by ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (pow_le_pow_left₀ (abs_nonneg _) h_abs 3).trans_eq (mul_pow _ _ 3)

private lemma integrable_one_add_sq_cube_stdGaussian :
    Integrable (fun s : ℝ ↦ (1 + s ^ 2) ^ 3) (gaussianReal 0 1) := by
  rw [show (fun s : ℝ ↦ (1 + s ^ 2) ^ 3) = fun s ↦ 1 + 3 * s ^ 2 + 3 * s ^ 4 + s ^ 6
    from funext fun s ↦ by ring]
  exact (((integrable_const 1).add ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 3)).add
    ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 3)).add
    (TauCeti.integrable_pow_gaussianReal 0 1 6)

private lemma integrable_abs_cube_centeredInfoDensityOne_shift {N Γ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (x : ℝ) :
    Integrable (fun s : ℝ ↦ |centeredInfoDensityOne N Γ x (x + √N * s)| ^ 3)
      (gaussianReal 0 1) := by
  refine (integrable_one_add_sq_cube_stdGaussian.const_mul (((1 + √(x ^ 2 / N)) / 2) ^ 3)).mono'
    ((continuous_abs.pow 3).measurable.comp
      ((measurable_centeredInfoDensityOne_right N Γ x).comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  exact abs_centeredInfoDensityOne_shift_le hN hΓ (sq_nonneg x) le_rfl s

/-- Integrability of `|centeredInfoDensityOne N Γ x y| ^ 3` against `awgnKernelOne N x`. -/
theorem integrable_abs_cube_centeredInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (x : ℝ) :
    Integrable (fun y ↦ |centeredInfoDensityOne N Γ x y| ^ 3) (awgnKernelOne N x) := by
  rw [← awgnKernelOne_eq_map_stdGaussian hN.le x,
    integrable_map_measure (g := fun y : ℝ ↦ |centeredInfoDensityOne N Γ x y| ^ 3)
      ((continuous_abs.pow 3).measurable.comp
        (measurable_centeredInfoDensityOne_right N Γ x)).aestronglyMeasurable
      (Measurable.aemeasurable (by fun_prop))]
  exact integrable_abs_cube_centeredInfoDensityOne_shift hN hΓ x

/-- **Uniform third-absolute-moment bound** (uniform in both `Γ ≥ 0` and `x` with `x ^ 2 ≤ M`). -/
theorem exists_abs_cube_centeredInfoDensityOne_le_uniform {N M : ℝ} (hN : 0 < N) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Γ x : ℝ, 0 ≤ Γ → x ^ 2 ≤ M →
      ∫ y, |centeredInfoDensityOne N Γ x y| ^ 3 ∂awgnKernelOne N x ≤ C := by
  refine ⟨((1 + √(M / N)) / 2) ^ 3 * ∫ s : ℝ, (1 + s ^ 2) ^ 3 ∂gaussianReal 0 1,
    mul_nonneg (pow_nonneg (by positivity) 3)
      (integral_nonneg fun s ↦ pow_nonneg (by positivity) 3), fun Γ x hΓ hx ↦ ?_⟩
  rw [← awgnKernelOne_eq_map_stdGaussian hN.le x,
    integral_map (f := fun y : ℝ ↦ |centeredInfoDensityOne N Γ x y| ^ 3)
      (Measurable.aemeasurable (by fun_prop))
      ((continuous_abs.pow 3).measurable.comp
        (measurable_centeredInfoDensityOne_right N Γ x)).aestronglyMeasurable]
  calc ∫ s : ℝ, |centeredInfoDensityOne N Γ x (x + √N * s)| ^ 3 ∂gaussianReal 0 1
      ≤ ∫ s : ℝ, ((1 + √(M / N)) / 2) ^ 3 * (1 + s ^ 2) ^ 3 ∂gaussianReal 0 1 :=
        integral_mono (integrable_abs_cube_centeredInfoDensityOne_shift hN hΓ x)
          (integrable_one_add_sq_cube_stdGaussian.const_mul _)
          fun s ↦ abs_centeredInfoDensityOne_shift_le hN hΓ hM hx s
    _ = ((1 + √(M / N)) / 2) ^ 3 * ∫ s : ℝ, (1 + s ^ 2) ^ 3 ∂gaussianReal 0 1 :=
        integral_const_mul _ _

/-- **Uniform third-absolute-moment bound** for fixed `0 < N`, `0 < Γ`, and `x ^ 2 ≤ M`. -/
theorem exists_abs_cube_centeredInfoDensityOne_le {N Γ M : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ^ 2 ≤ M →
      ∫ y, |centeredInfoDensityOne N Γ x y| ^ 3 ∂awgnKernelOne N x ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_abs_cube_centeredInfoDensityOne_le_uniform hN hM
  exact ⟨C, hC_nn, fun x hx ↦ hC Γ x hΓ.le hx⟩

end LemmaOne

/-! ### 4. Lemma 2 (Spherical Symmetry) and Corollary 1 -/

section SphericalSymmetry

/-- Centered block information density sum `∑ i, centeredInfoDensityOne N Γ (x i) (y i)`. -/
def centeredInfoSum (n : ℕ) (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, centeredInfoDensityOne N Γ (x i) (y i)

lemma centeredInfoSum_def (n : ℕ) (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    centeredInfoSum n N Γ x y = ∑ i : Fin n, centeredInfoDensityOne N Γ (x i) (y i) := rfl

@[simp] lemma centeredInfoSum_zero (N Γ : ℝ) (x y : EuclideanSpace ℝ (Fin 0)) :
    centeredInfoSum 0 N Γ x y = 0 := by simp [centeredInfoSum_def]

/-- Joint Borel measurability of `Function.uncurry (centeredInfoSum n N Γ)`. -/
lemma measurable_centeredInfoSum (n : ℕ) (N Γ : ℝ) :
    Measurable (Function.uncurry (centeredInfoSum n N Γ)) :=
  measurable_sum_euclideanSpace (centeredInfoDensityOne N Γ)
    (measurable_centeredInfoDensityOne N Γ)

/-- Right-section Borel measurability of `centeredInfoSum n N Γ x`. -/
lemma measurable_centeredInfoSum_right (n : ℕ) (N Γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (centeredInfoSum n N Γ x) :=
  measurable_sum_euclideanSpace_right x (centeredInfoDensityOne N Γ)
    (measurable_centeredInfoDensityOne_right N Γ)

/-- Relation between `centeredInfoSum n N Γ x y` and `awgnInfoDensity n N Γ x y` for `1 ≤ n`. -/
theorem centeredInfoSum_eq_sub {n : ℕ} (hn : 1 ≤ n) (N Γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    centeredInfoSum n N Γ x y =
      awgnInfoDensity n N Γ x y -
        ((n : ℝ) * awgnCapacityCost N Γ -
          (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x)) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [centeredInfoSum_def, awgnInfoDensity_def]
  simp_rw [centeredInfoDensityOne_def]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, blockCost_eq_sum]
  simp_rw [quadCost_def]; field_simp [hn_ne]

/-- **Spherical symmetry in terms of noncentral chi-squared law**:
for `1 ≤ n`, `0 < N`, and `0 < Γ`, `(awgnVectorKernel n N x).map (centeredInfoSum n N Γ x)` is the
affine image of `noncentralChiSquaredMeasure n ((N * n * blockCost n x / Γ ^ 2).toNNReal)`. -/
theorem map_centeredInfoSum_awgnVectorKernel {n : ℕ} (hn : 1 ≤ n) {N Γ : ℝ} (hN : 0 < N)
    (hΓ : 0 < Γ) (x : EuclideanSpace ℝ (Fin n)) :
    (awgnVectorKernel n N x).map (centeredInfoSum n N Γ x) =
      (TauCeti.Probability.noncentralChiSquaredMeasure n
          ((N * (n : ℝ) * blockCost n x / Γ ^ 2).toNNReal)).map
        (fun l ↦ -(Γ / (2 * (Γ + N))) * l + N * (n : ℝ) * blockCost n x / (2 * Γ * (Γ + N)) +
          (n : ℝ) * Γ / (2 * (Γ + N))) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsum_x : ∑ i : Fin n, (x i) ^ 2 = (n : ℝ) * blockCost n x := by
    rw [blockCost_eq_sum]; simp_rw [quadCost_def]; rw [mul_div_cancel₀ _ hn_ne]
  let μS : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hawgn : awgnVectorKernel n N x =
      μS.map (fun s : Fin n → ℝ ↦
        MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun i ↦ x i + √N * s i)) := by
    rw [awgnVectorKernel_eq_map_pi,
      show (fun i : Fin n ↦ awgnKernelOne N (x i)) =
        fun i ↦ (gaussianReal 0 1).map (fun s ↦ x i + √N * s)
        from funext fun i ↦ (awgnKernelOne_eq_map_stdGaussian hN.le (x i)).symm,
      ← Measure.pi_map_pi (f := fun i s ↦ x i + √N * s)
        (fun _ ↦ Measurable.aemeasurable (by fun_prop)),
      Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable (by fun_prop)]
    rfl
  let g : ℝ → ℝ := fun l ↦ -(Γ / (2 * (Γ + N))) * l +
    N * (n : ℝ) * blockCost n x / (2 * Γ * (Γ + N)) + (n : ℝ) * Γ / (2 * (Γ + N))
  have hsum_eq : (fun s : Fin n → ℝ ↦
        centeredInfoSum n N Γ x (MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun i ↦ x i + √N * s i))) =
      fun s : Fin n → ℝ ↦ g (∑ i : Fin n, (s i - x i * √N / Γ) ^ 2) := by
    funext s; rw [centeredInfoSum_def]
    have hcoord : ∀ i : Fin n, centeredInfoDensityOne N Γ (x i)
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun j ↦ x j + √N * s j)) i) =
        -(Γ / (2 * (Γ + N))) * (s i - x i * √N / Γ) ^ 2 +
          N * (x i) ^ 2 / (2 * Γ * (Γ + N)) + Γ / (2 * (Γ + N)) := fun i ↦ by
      simpa only [MeasurableEquiv.coe_toLp] using
        centeredInfoDensityOne_shift_sq_eq hN hΓ (x i) (s i)
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show ∑ i : Fin n, N * (x i) ^ 2 = N * (n : ℝ) * blockCost n x by
      rw [← Finset.mul_sum, hsum_x]; ring]
  rw [hawgn, Measure.map_map (measurable_centeredInfoSum_right n N Γ x) (by fun_prop)]
  change μS.map (fun s ↦
      centeredInfoSum n N Γ x (MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun i ↦ x i + √N * s i))) = _
  rw [hsum_eq, show (fun s : Fin n → ℝ ↦ g (∑ i : Fin n, (s i - x i * √N / Γ) ^ 2)) =
      g ∘ (fun u : Fin n → ℝ ↦ ∑ i : Fin n, u i ^ 2) ∘ (fun s i ↦ s i - x i * √N / Γ) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (f := fun i t ↦ t - x i * √N / Γ)
      (fun _ ↦ Measurable.aemeasurable (by fun_prop))]
  simp_rw [gaussianReal_map_sub_const, zero_sub]
  rw [TauCeti.Probability.map_sum_sq_pi_gaussianReal_noncentral, Fintype.card_fin]
  congr 2; apply NNReal.eq
  rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg (mul_nonneg hN.le (Nat.cast_nonneg n))
    (blockCost_nonneg n x)) (sq_nonneg Γ))]
  simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, neg_sq]
  simp_rw [show ∀ i : Fin n, (x i * √N / Γ) ^ 2 = (N / Γ ^ 2) * (x i) ^ 2 from fun i ↦ by
    rw [div_pow, mul_pow, Real.sq_sqrt hN.le]; ring, ← Finset.mul_sum, hsum_x]
  ring

/-- **Spherical symmetry (i.i.d. product law reduction)**: for `1 ≤ n`, `0 < N`, and `0 < Γ`,
`(awgnVectorKernel n N x).map (centeredInfoSum n N Γ x)` equals the sum of `n` i.i.d. copies of
`centeredInfoDensityOne N Γ (√(blockCost n x))` under `awgnKernelOne N (√(blockCost n x))`. -/
theorem map_centeredInfoSum_awgnVectorKernel_eq_map_pi {n : ℕ} (hn : 1 ≤ n) {N Γ : ℝ}
    (hN : 0 < N) (hΓ : 0 < Γ) (x : EuclideanSpace ℝ (Fin n)) :
    (awgnVectorKernel n N x).map (centeredInfoSum n N Γ x) =
      (Measure.pi fun _ : Fin n ↦
          (awgnKernelOne N (√(blockCost n x))).map
            (centeredInfoDensityOne N Γ (√(blockCost n x)))).map
        (fun t ↦ ∑ i, t i) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let a : ℝ := √(blockCost n x)
  let x₀ : EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun _ ↦ a)
  have hx₀_cost : blockCost n x₀ = blockCost n x := by
    rw [blockCost_eq_sum]; simp_rw [quadCost_def]
    have hcoord : ∀ i : Fin n, (x₀ i) ^ 2 = blockCost n x := fun i ↦ by
      simpa only [x₀, MeasurableEquiv.coe_toLp] using Real.sq_sqrt (blockCost_nonneg n x)
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_ne]
  have heq : (awgnVectorKernel n N x).map (centeredInfoSum n N Γ x) =
      (awgnVectorKernel n N x₀).map (centeredInfoSum n N Γ x₀) := by
    rw [map_centeredInfoSum_awgnVectorKernel hn hN hΓ x,
      map_centeredInfoSum_awgnVectorKernel hn hN hΓ x₀, hx₀_cost]
  have hpi : (Measure.pi fun i : Fin n ↦ awgnKernelOne N (x₀ i)) =
      Measure.pi fun _ : Fin n ↦ awgnKernelOne N a := rfl
  have hm_f : Measurable (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ centeredInfoDensityOne N Γ a (y i)) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_centeredInfoDensityOne_right N Γ a).comp (measurable_pi_apply i)
  rw [heq, awgnVectorKernel_eq_map_pi,
    Measure.map_map (measurable_centeredInfoSum_right n N Γ x₀)
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, hpi,
    ← Measure.pi_map_pi (f := fun _ ↦ centeredInfoDensityOne N Γ a)
      (fun _ ↦ (measurable_centeredInfoDensityOne_right N Γ a).aemeasurable),
    Measure.map_map (by fun_prop) hm_f]
  rfl

/-- All `sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le` hypotheses for the `infinitePi`
extension of `centeredInfoDensityOne N Γ a` under `awgnKernelOne N a`. -/
theorem infinitePi_centeredInfoDensityOne_props {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (a : ℝ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦
      (awgnKernelOne N a).map (centeredInfoDensityOne N Γ a)
    iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) P ∧
      (∀ j : ℕ, IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) P P) ∧
      Integrable (fun ω : ℕ → ℝ ↦ |ω 0| ^ 3) P ∧
      (∫ ω : ℕ → ℝ, ω 0 ∂P = 0) ∧
      Var[fun ω : ℕ → ℝ ↦ ω 0; P] = awgnInfoVarianceAt N Γ a ∧
      0 < Var[fun ω : ℕ → ℝ ↦ ω 0; P] ∧
      ∫ ω : ℕ → ℝ, |ω 0 - P[fun ω' : ℕ → ℝ ↦ ω' 0]| ^ 3 ∂P =
        ∫ y, |centeredInfoDensityOne N Γ a y| ^ 3 ∂awgnKernelOne N a := by
  let μ : Measure ℝ := (awgnKernelOne N a).map (centeredInfoDensityOne N Γ a)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_centeredInfoDensityOne_right N Γ a).aemeasurable).mpr inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmp : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω j) P μ :=
    fun j ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j
  have hm_c : AEMeasurable (centeredInfoDensityOne N Γ a) (awgnKernelOne N a) :=
    (measurable_centeredInfoDensityOne_right N Γ a).aemeasurable
  have hind : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (u : ℝ) ↦ u) fun _ ↦ measurable_id
  have hident : ∀ j : ℕ, IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) P P :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω : ℕ → ℝ ↦ |ω 0| ^ 3) P := by
    have hμ3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ := by
      rw [integrable_map_measure (g := fun u : ℝ ↦ |u| ^ 3)
        (continuous_abs.pow 3).measurable.aestronglyMeasurable hm_c]
      exact integrable_abs_cube_centeredInfoDensityOne hN hΓ.le a
    exact (integrable_map_measure (g := fun u : ℝ ↦ |u| ^ 3)
      (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ((hmp 0).map_eq ▸ hμ3)
  have hmean : ∫ ω : ℕ → ℝ, ω 0 ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ u)
      (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm
    rw [← hm, integral_map (f := fun u : ℝ ↦ u) hm_c measurable_id.aestronglyMeasurable]
    exact integral_centeredInfoDensityOne hN hΓ.le a
  have hvar_eq : Var[fun ω : ℕ → ℝ ↦ ω 0; P] = awgnInfoVarianceAt N Γ a := by
    rw [← variance_id_map (measurable_pi_apply 0).aemeasurable, (hmp 0).map_eq,
      variance_id_map hm_c, variance_centeredInfoDensityOne]
  have hcube : ∫ ω : ℕ → ℝ, |ω 0 - P[fun ω' : ℕ → ℝ ↦ ω' 0]| ^ 3 ∂P =
      ∫ y, |centeredInfoDensityOne N Γ a y| ^ 3 ∂awgnKernelOne N a := by
    have hmean' : P[fun ω' : ℕ → ℝ ↦ ω' 0] = 0 := hmean
    rw [hmean']; simp_rw [sub_zero]
    have hi := integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ |u| ^ 3)
      (measurable_pi_apply 0).aemeasurable (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hi
    rw [← hi, integral_map (f := fun u : ℝ ↦ |u| ^ 3) hm_c
      (continuous_abs.pow 3).measurable.aestronglyMeasurable]
  exact ⟨hind, hident, hint3, hmean, hvar_eq, hvar_eq ▸ awgnInfoVarianceAt_pos hN hΓ a, hcube⟩

/-- **`infinitePi` bridge for spherical symmetry**: identifies `(awgnVectorKernel n N x).map
(centeredInfoSum n N Γ x)` with `∑ j ∈ Finset.range n, ω j` under `infinitePi`. -/
theorem map_centeredInfoSum_awgnVectorKernel_eq_map_infinitePi {n : ℕ} (hn : 1 ≤ n) {N Γ : ℝ}
    (hN : 0 < N) (hΓ : 0 < Γ) (x : EuclideanSpace ℝ (Fin n)) :
    (awgnVectorKernel n N x).map (centeredInfoSum n N Γ x) =
      (Measure.infinitePi fun _ : ℕ ↦
          (awgnKernelOne N (√(blockCost n x))).map
            (centeredInfoDensityOne N Γ (√(blockCost n x)))).map
        (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j) := by
  let μ : Measure ℝ := (awgnKernelOne N (√(blockCost n x))).map
    (centeredInfoDensityOne N Γ (√(blockCost n x)))
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_centeredInfoDensityOne_right N Γ _).aemeasurable).mpr inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hm_proj : Measurable (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hproj : P.map (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) = Measure.pi fun _ : Fin n ↦ μ := by
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply hm_proj (MeasurableSet.univ_pi hS)]
    have hpre : (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) ⁻¹' (Set.univ.pi S) =
        (Finset.range n : Set ℕ).pi (fun k ↦ if hk : k ∈ Finset.range n then
          S ⟨k, Finset.mem_range.mp hk⟩ else Set.univ) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
        Finset.mem_range]
      exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact h ⟨k, hk⟩,
        fun h i ↦ by have hi := h i.1 i.2; rwa [dite_eq_left i.2] at hi⟩
    rw [hpre, Measure.infinitePi_pi _ (fun k hk ↦ by rw [dite_eq_left hk]; exact hS _)]
    exact (Finset.prod_nbij' (fun i : Fin n ↦ (i : ℕ))
      (fun k ↦ if hk : k < n then ⟨k, hk⟩ else ⟨0, hn⟩)
      (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun i _ ↦ by simp [i.2])
      (fun k hk ↦ by simp [Finset.mem_range.mp (Finset.mem_coe.mp hk)])
      (fun i _ ↦ by simp [i.2])).symm
  have hsum_eq : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j) =
      (fun t : Fin n → ℝ ↦ ∑ i : Fin n, t i) ∘ (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) :=
    funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ ω j) n).symm
  rw [map_centeredInfoSum_awgnVectorKernel_eq_map_pi hn hN hΓ x, ← hproj,
    Measure.map_map (by fun_prop) hm_proj, ← hsum_eq]

/-- **Berry–Esseen Kolmogorov bound for `centeredInfoSum n N Γ x`**: direct application of
`ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`. -/
theorem sSup_abs_measureReal_centeredInfoSum_awgnVectorKernel_sub_cdf_le
    {n : ℕ} (hn : 1 ≤ n) {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range fun t : ℝ ↦
        |(awgnVectorKernel n N x).real {y |
          (√(awgnInfoVarianceAt N Γ (√(blockCost n x))) * √(n : ℝ))⁻¹ *
            centeredInfoSum n N Γ x y ≤ t} - cdf (gaussianReal 0 1) t|) ≤
      27 * (∫ y, |centeredInfoDensityOne N Γ (√(blockCost n x)) y| ^ 3
          ∂awgnKernelOne N (√(blockCost n x))) /
        ((√(awgnInfoVarianceAt N Γ (√(blockCost n x)))) ^ 3 * √(n : ℝ)) := by
  let a : ℝ := √(blockCost n x)
  let μ : Measure ℝ := (awgnKernelOne N a).map (centeredInfoDensityOne N Γ a)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_centeredInfoDensityOne_right N Γ a).aemeasurable).mpr inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  obtain ⟨hind, hident, hint3, hmean, hvar_eq, hvar_pos, hcube⟩ :=
    infinitePi_centeredInfoDensityOne_props hN hΓ a
  have hbe := ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
    (P := P) (X := fun j ω ↦ ω j) hind hident hint3 hvar_pos hn
  have hev_eq : ∀ t : ℝ,
      (awgnVectorKernel n N x).real {y |
        (√(awgnInfoVarianceAt N Γ a) * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t} =
      P.real {ω | (√Var[fun ω' : ℕ → ℝ ↦ ω' 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (ω j - P[fun ω' : ℕ → ℝ ↦ ω' 0]) ≤ t} := fun t ↦ by
    have hmean' : P[fun ω' : ℕ → ℝ ↦ ω' 0] = 0 := hmean
    have hvar' : Var[fun ω' : ℕ → ℝ ↦ ω' 0; P] = awgnInfoVarianceAt N Γ a := hvar_eq
    rw [hvar', hmean']; simp_rw [sub_zero]
    let c : ℝ := (√(awgnInfoVarianceAt N Γ a) * √(n : ℝ))⁻¹
    have hs1 : MeasurableSet {u : ℝ | c * u ≤ t} :=
      measurableSet_le (measurable_const.mul measurable_id) measurable_const
    rw [show (awgnVectorKernel n N x).real {y | c * centeredInfoSum n N Γ x y ≤ t} =
        ((awgnVectorKernel n N x).map (centeredInfoSum n N Γ x)).real {u | c * u ≤ t} from by
        rw [map_measureReal_apply (measurable_centeredInfoSum_right n N Γ x) hs1]; rfl,
      show P.real {ω | c * ∑ j ∈ Finset.range n, ω j ≤ t} =
        (P.map (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j)).real {u | c * u ≤ t} from by
        rw [map_measureReal_apply (by fun_prop) hs1]; rfl,
      map_centeredInfoSum_awgnVectorKernel_eq_map_infinitePi hn hN hΓ x]
  change sSup (Set.range fun t : ℝ ↦ |(awgnVectorKernel n N x).real {y |
    (√(awgnInfoVarianceAt N Γ a) * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t} -
      cdf (gaussianReal 0 1) t|) ≤ _
  simp_rw [hev_eq]; refine hbe.trans_eq ?_; rw [hvar_eq, hcube]

/-- **Variance of centered block information density sum**: variance of `centeredInfoSum n N Γ x`
under `awgnVectorKernel n N x` equals
`(n * Γ ^ 2 + 2 * N * n * blockCost n x) / (2 * (Γ + N) ^ 2)`. -/
theorem variance_centeredInfoSum_awgnVectorKernel {n : ℕ} {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Var[centeredInfoSum n N Γ x; awgnVectorKernel n N x] =
      ((n : ℝ) * Γ ^ 2 + 2 * N * (n : ℝ) * blockCost n x) / (2 * (Γ + N) ^ 2) := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  rw [awgnVectorKernel_eq_map_pi,
    variance_map (measurable_centeredInfoSum_right n N Γ x).aemeasurable
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable]
  have hcomp : centeredInfoSum n N Γ x ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ) =
      ∑ i : Fin n, fun y : Fin n → ℝ ↦ centeredInfoDensityOne N Γ (x i) (y i) := by
    funext y; simp [centeredInfoSum_def]
  have hmem : ∀ i : Fin n, MemLp (centeredInfoDensityOne N Γ (x i)) 2 (awgnKernelOne N (x i)) :=
    fun i ↦ (memLp_two_awgnInfoDensityOne hN hΓ (x i)).sub (memLp_const _)
  rw [hcomp, variance_sum_pi hmem]
  simp_rw [variance_centeredInfoDensityOne, awgnInfoVarianceAt_eq hN hΓ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [blockCost_def]
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hsum_x : ∑ i : Fin n, (x i) ^ 2 = (n : ℝ) * blockCost n x := by
      rw [blockCost_eq_sum]; simp_rw [quadCost_def]; rw [mul_div_cancel₀ _ hn_ne]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_term : ∑ i : Fin n, 2 * (x i) ^ 2 * N = 2 * N * (n : ℝ) * blockCost n x := by
      rw [show (fun i : Fin n ↦ 2 * (x i) ^ 2 * N) = fun i ↦ (2 * N) * (x i) ^ 2
        from funext fun _ ↦ by ring, ← Finset.mul_sum, hsum_x]; ring
    rw [hsum_term]; field_simp [hGN.ne']; ring

end SphericalSymmetry

/-! ### 5. M.V.-constrained codes, infimum error probability, and maximum code size -/

section MVConstrainedCodes

/-- Message count `⌈exp (n * R)⌉` for blocklength `n` and rate `R`. -/
def msgCount (n : ℕ) (R : ℝ) : ℕ := Nat.ceil (Real.exp ((n : ℝ) * R))

lemma msgCount_def (n : ℕ) (R : ℝ) : msgCount n R = Nat.ceil (Real.exp ((n : ℝ) * R)) := rfl

@[simp] lemma msgCount_zero_rate (n : ℕ) : msgCount n 0 = 1 := by simp [msgCount_def]

/-- Lower bound `1 ≤ msgCount n R`. -/
lemma one_le_msgCount (n : ℕ) (R : ℝ) : 1 ≤ msgCount n R := Nat.ceil_pos.mpr (Real.exp_pos _)

/-- Positivity `0 < msgCount n R`. -/
lemma msgCount_pos (n : ℕ) (R : ℝ) : 0 < msgCount n R := one_le_msgCount n R

/-- Lower bound `n * R ≤ log (msgCount n R)`. -/
theorem log_msgCount_ge (n : ℕ) (R : ℝ) : (n : ℝ) * R ≤ Real.log (msgCount n R) := by
  calc (n : ℝ) * R = Real.log (Real.exp ((n : ℝ) * R)) := (Real.log_exp _).symm
    _ ≤ Real.log (msgCount n R) := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

/-- Strict upper bound `((msgCount n R - 1 : ℕ) : ℝ) < exp (n * R)` for Feinstein bounds. -/
theorem msgCount_sub_one_lt_exp (n : ℕ) (R : ℝ) :
    ((msgCount n R - 1 : ℕ) : ℝ) < Real.exp ((n : ℝ) * R) := by
  have hceil : (msgCount n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  rw [Nat.cast_sub (one_le_msgCount n R), Nat.cast_one]; linarith

/-- Input distribution `P` on `EuclideanSpace ℝ (Fin n)` satisfies the `(Γ, V)` mean-and-variance
cost constraint: `P` is a probability measure, `blockCost n ∈ L²(P)`, `𝔼[blockCost n] ≤ Γ`, and
`Var(blockCost n) ≤ V / n`. -/
def IsMVCostInputDist (n : ℕ) (Γ V : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure P ∧ MemLp (blockCost n) 2 P ∧
    ∫ x, blockCost n x ∂P ≤ Γ ∧ Var[blockCost n; P] ≤ V / (n : ℝ)

lemma isMVCostInputDist_iff (n : ℕ) (Γ V : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMVCostInputDist n Γ V P ↔
      IsProbabilityMeasure P ∧ MemLp (blockCost n) 2 P ∧
        ∫ x, blockCost n x ∂P ≤ Γ ∧ Var[blockCost n; P] ≤ V / (n : ℝ) := Iff.rfl

/-- Any distribution satisfying `IsMVCostInputDist n Γ V P` has integrable `blockCost n`. -/
lemma IsMVCostInputDist.integrable_blockCost {n : ℕ} {Γ V : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsMVCostInputDist n Γ V P) :
    Integrable (blockCost n) P := by
  have _ : IsProbabilityMeasure P := hP.1; exact hP.2.1.integrable one_le_two

/-- Equivalence between `IsMVCostInputDist n Γ V P` and the unnormalized sum-of-squares form for
`1 ≤ n`. -/
theorem isMVCostInputDist_iff_sum {n : ℕ} (hn : 1 ≤ n) (Γ V : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMVCostInputDist n Γ V P ↔
      IsProbabilityMeasure P ∧
        MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2) 2 P ∧
        ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (x i) ^ 2 ∂P ≤ (n : ℝ) * Γ ∧
          Var[fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2; P] ≤ (n : ℝ) * V := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2) =
      fun x ↦ (n : ℝ) * blockCost n x := funext fun x ↦ by
    rw [blockCost_eq_sum]; simp_rw [quadCost_def]; rw [mul_div_cancel₀ _ hn_pos.ne']
  have hblock_eq : blockCost n =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2 := funext fun x ↦ by
    rw [blockCost_eq_sum]; simp_rw [quadCost_def, div_eq_inv_mul]
  rw [isMVCostInputDist_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [show (MemLp (blockCost n) 2 P ↔
        MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2) 2 P) from
      ⟨fun h ↦ hsum_eq ▸ h.const_mul (n : ℝ), fun h ↦ hblock_eq ▸ h.const_mul (n : ℝ)⁻¹⟩,
    show (∫ x, blockCost n x ∂P ≤ Γ ↔
        ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (x i) ^ 2 ∂P ≤ (n : ℝ) * Γ) from by
      rw [hsum_eq, integral_const_mul]; exact (mul_le_mul_iff_right₀ hn_pos).symm,
    show (Var[blockCost n; P] ≤ V / (n : ℝ) ↔
        Var[fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i) ^ 2; P] ≤ (n : ℝ) * V) from by
      rw [hsum_eq, variance_const_mul, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hn_pos),
        show (n : ℝ) ^ 2 * (V / (n : ℝ)) = (n : ℝ) * V by field_simp [hn_pos.ne']]]

/-- The point mass `Measure.dirac 0` satisfies `IsMVCostInputDist n Γ V` whenever `0 ≤ Γ` and
`0 ≤ V`. -/
lemma isMVCostInputDist_dirac_zero {n : ℕ} {Γ V : ℝ} (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) :
    IsMVCostInputDist n Γ V (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) := by
  refine ⟨inferInstance, memLp_dirac (by simp), ?_, ?_⟩
  · rw [integral_dirac, blockCost_zero]; exact hΓ
  · rw [variance_dirac]; exact div_nonneg hV (Nat.cast_nonneg n)

/-- Predicate asserting that `c` is a Markovian random code whose marginal input law satisfies the
`(Γ, V)` mean-and-variance quadratic cost constraint. -/
def IsMVCostCode {Ω : Type*} [MeasurableSpace Ω] {n M₀ : ℕ} (Γ V : ℝ)
    (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω M₀) : Prop :=
  IsProbabilityMeasure c.seedMeasure ∧ IsMarkovKernel c.enc ∧ IsMarkovKernel c.dec ∧
    IsMVCostInputDist n Γ V c.inputDist

lemma isMVCostCode_iff {Ω : Type*} [MeasurableSpace Ω] {n M₀ : ℕ} (Γ V : ℝ)
    (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω M₀) :
    IsMVCostCode Γ V c ↔
      IsProbabilityMeasure c.seedMeasure ∧ IsMarkovKernel c.enc ∧ IsMarkovKernel c.dec ∧
        IsMVCostInputDist n Γ V c.inputDist := Iff.rfl

/-- An i.i.d. random codebook drawn from an `IsMVCostInputDist n Γ V P` distribution satisfies
`IsMVCostCode Γ V`. -/
lemma isMVCostCode_randomCodebook {n M₀ : ℕ} {Γ V : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsMVCostInputDist n Γ V P)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : Measurable (Function.uncurry w)) (hM : 0 < M₀) :
    IsMVCostCode Γ V (randomCodebook P w hw hM) := by
  have _ : IsProbabilityMeasure P := hP.1
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rwa [inputDist_randomCodebook P w hw hM]

/-- Minimum average error probability `P̄_e(n, R, Γ, V)` over all `(n, R, Γ, V)` random codes. -/
def infAvgErrorProb (n : ℕ) (R Γ V N : ℝ) : ℝ :=
  sInf { c.avgErrorProb (awgnVectorKernel n N) |
    (Ω : Type) (_ : MeasurableSpace Ω)
    (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R))
    (_ : IsMVCostCode Γ V c) }

lemma infAvgErrorProb_def (n : ℕ) (R Γ V N : ℝ) :
    infAvgErrorProb n R Γ V N =
      sInf { c.avgErrorProb (awgnVectorKernel n N) |
        (Ω : Type) (_ : MeasurableSpace Ω)
        (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R))
        (_ : IsMVCostCode Γ V c) } := rfl

/-- When `0 ≤ Γ` and `0 ≤ V`, the set of feasible `(n, R, Γ, V)` random codes is nonempty. -/
theorem nonempty_mvCostCodeSet (n : ℕ) (R : ℝ) {Γ V N : ℝ} (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) :
    { c.avgErrorProb (awgnVectorKernel n N) |
      (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R))
      (_ : IsMVCostCode Γ V c) }.Nonempty := by
  let w0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun _ _ ↦ 0
  let c0 := randomCodebook (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) w0
    measurable_const (msgCount_pos n R)
  exact ⟨c0.avgErrorProb (awgnVectorKernel n N), Fin (msgCount n R) → EuclideanSpace ℝ (Fin n),
    inferInstance, c0, isMVCostCode_randomCodebook (isMVCostInputDist_dirac_zero hΓ hV) w0
      measurable_const (msgCount_pos n R), rfl⟩

/-- Nonnegativity of `infAvgErrorProb n R Γ V N`. -/
theorem infAvgErrorProb_nonneg (n : ℕ) (R Γ V N : ℝ) : 0 ≤ infAvgErrorProb n R Γ V N := by
  rw [infAvgErrorProb_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, c, _, h⟩ ↦ h ▸ c.avgErrorProb_nonneg _

/-- Upper bound `infAvgErrorProb n R Γ V N ≤ 1`. -/
theorem infAvgErrorProb_le_one (n : ℕ) (R Γ V N : ℝ) : infAvgErrorProb n R Γ V N ≤ 1 := by
  rw [infAvgErrorProb_def]
  by_cases hne : { c.avgErrorProb (awgnVectorKernel n N) |
      (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R))
      (_ : IsMVCostCode Γ V c) }.Nonempty
  · rcases hne with ⟨_, Ω, _, c, hc, rfl⟩
    have _ := hc.1; have _ := hc.2.1; have _ := hc.2.2.1
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨Ω, _, c, hc, rfl⟩) (c.avgErrorProb_le_one _)
    rintro _ ⟨_, _, c', _, h⟩; exact h ▸ c'.avgErrorProb_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; exact zero_le_one

/-- Any feasible `(n, R, Γ, V)` random code bounds `infAvgErrorProb n R Γ V N` from above. -/
theorem infAvgErrorProb_le_avgErrorProb {n : ℕ} {R Γ V N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R))
    (hc : IsMVCostCode Γ V c) :
    infAvgErrorProb n R Γ V N ≤ c.avgErrorProb (awgnVectorKernel n N) := by
  rw [infAvgErrorProb_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, c', _, h⟩ ↦ h ▸ c'.avgErrorProb_nonneg _⟩ ⟨Ω, _, c, hc, rfl⟩

/-- Universal lower bound on feasible `(n, R, Γ, V)` codes implies a lower bound on
`infAvgErrorProb n R Γ V N` when `0 ≤ Γ` and `0 ≤ V`. -/
theorem le_infAvgErrorProb {n : ℕ} {R Γ V N b : ℝ} (hΓ : 0 ≤ Γ) (hV : 0 ≤ V)
    (hb : ∀ (Ω : Type) [MeasurableSpace Ω]
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R)),
      IsMVCostCode Γ V c → b ≤ c.avgErrorProb (awgnVectorKernel n N)) :
    b ≤ infAvgErrorProb n R Γ V N := by
  rw [infAvgErrorProb_def]
  exact le_csInf (nonempty_mvCostCodeSet n R hΓ hV) fun _ ⟨Ω, _, c, hc, h⟩ ↦ h ▸ hb Ω c hc

/-- Existence of a feasible `(n, R, Γ, V)` random code achieving error probability `< ε'` for any
`ε' > infAvgErrorProb n R Γ V N` when `0 ≤ Γ` and `0 ≤ V`. -/
theorem exists_randomCode_of_infAvgErrorProb_lt {n : ℕ} {R Γ V N ε' : ℝ}
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hlt : infAvgErrorProb n R Γ V N < ε') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω (msgCount n R)),
      IsMVCostCode Γ V c ∧ c.avgErrorProb (awgnVectorKernel n N) < ε' := by
  rw [infAvgErrorProb_def] at hlt
  obtain ⟨_, ⟨Ω, _, c, hc, rfl⟩, hc_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_mvCostCodeSet n R hΓ hV) hlt
  exact ⟨Ω, _, c, hc, hc_lt⟩

/-- Maximum code size `M*(n, ε, Γ, V) = max { ⌈exp(nR)⌉ : P̄_e(n, R, Γ, V) ≤ ε }`. -/
def maxCodeSize (n : ℕ) (ε Γ V N : ℝ) : ℕ :=
  sSup { M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb n R Γ V N ≤ ε }

lemma maxCodeSize_def (n : ℕ) (ε Γ V N : ℝ) :
    maxCodeSize n ε Γ V N =
      sSup { M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb n R Γ V N ≤ ε } := rfl

private lemma integrable_and_integral_norm_sub_sq_awgnVectorKernel {n : ℕ} {N : ℝ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖y - x‖ ^ 2) (awgnVectorKernel n N x) ∧
      ∫ y, ‖y - x‖ ^ 2 ∂awgnVectorKernel n N x = (n : ℝ) * N := by
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ awgnKernelOne N (x i)
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun z : Fin n → ℝ ↦ (z i - x i) ^ 2) μπ := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i
    have hi : Integrable (fun u : ℝ ↦ (u - x i) ^ 2) (awgnKernelOne N (x i)) := by
      rw [awgnKernelOne_apply]; exact ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
    exact (hmp.integrable_comp (by fun_prop :
      AEStronglyMeasurable (fun u : ℝ ↦ (u - x i) ^ 2) (awgnKernelOne N (x i)))).mpr hi
  have hnorm : (fun z : Fin n → ℝ ↦ ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) z - x‖ ^ 2) =
      fun z ↦ ∑ i : Fin n, (z i - x i) ^ 2 := funext fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  refine ⟨?_, ?_⟩
  · rw [awgnVectorKernel_eq_map_pi, integrable_map_measure (by fun_prop)
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable,
      show ((fun y ↦ ‖y - x‖ ^ 2) ∘ ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ))) =
        fun z ↦ ∑ i : Fin n, (z i - x i) ^ 2 from hnorm]
    exact integrable_finsetSum _ hterm_int
  · rw [awgnVectorKernel_eq_map_pi,
      integral_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable (by fun_prop),
      hnorm, integral_finsetSum _ hterm_int]
    have hterm_eq : ∀ i : Fin n, ∫ z : Fin n → ℝ, (z i - x i) ^ 2 ∂μπ = N := fun i ↦ by
      have hmp := measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i
      have hi := (integral_map (μ := μπ) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable (f := fun u : ℝ ↦ (u - x i) ^ 2)
        (by fun_prop)).symm
      rw [hi, hmp.map_eq, awgnKernelOne_apply]
      simpa [Real.coe_toNNReal N hN.le] using
        TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (x i) N.toNNReal 1
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Upper boundedness of the achievable code-size set**: for `1 ≤ n`, `0 < N`, `0 ≤ Γ`,
`0 ≤ V`, and `ε < 1`, `{ M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb ≤ ε }` is
bounded above (by the PPV meta-converse with `q = multivariateGaussian 0 1` and Markov). -/
theorem bddAbove_maxCodeSizeSet {n : ℕ} (hn : 1 ≤ n) {ε Γ V N : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hε : ε < 1) :
    BddAbove { M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb n R Γ V N ≤ ε } := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let η : ℝ := (1 - ε) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let A : ℝ := (4 * (n : ℝ) * (Γ + N) + 2) / η
  have hA : 0 < A := by positivity
  let ρ : ℝ := N ^ (-(n : ℝ) / 2) * Real.exp A
  have hρ : 0 < ρ := by positivity
  refine ⟨Nat.ceil (ρ / η), ?_⟩
  rintro M₀ ⟨R, rfl, hinf⟩
  have hM_pos : 0 < msgCount n R := msgCount_pos n R
  obtain ⟨Ω, _, c, hc, hc_err⟩ := exists_randomCode_of_infAvgErrorProb_lt hΓ hV
    (hinf.trans_lt (lt_add_of_pos_right ε (half_pos hη)))
  have _ := hc.1; have _ := hc.2.1; have _ := hc.2.2.1
  have _ : IsProbabilityMeasure c.inputDist := hc.2.2.2.1
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ (2 * π * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N))
  let q_pdf : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)
  have hq_prob : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))) := by
    rw [show (volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))) =
        stdGaussian (EuclideanSpace ℝ (Fin n)) by
      simpa only [q_pdf, Fintype.card_fin] using
        (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n)).symm]
    infer_instance
  have hw_meas : Measurable (Function.uncurry w) :=
    (show Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w p.1 p.2) from by dsimp only [w]; fun_prop).measurable
  have hmeta := c.one_sub_avgErrorProb_le_of_withDensity hM_pos hw_meas
    (fun x ↦ awgnVectorKernel_eq_withDensity n hN x)
    (show Continuous q_pdf from by dsimp only [q_pdf]; fun_prop).measurable
    (fun y ↦ by dsimp only [q_pdf]; positivity) hρ
  let E_bad : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | ρ < w p.1 p.2 / q_pdf p.2}
  let E₁ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | A / 2 ≤ ‖p.1‖ ^ 2}
  let E₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | A / 2 ≤ ‖p.2 - p.1‖ ^ 2}
  have hsub : E_bad ⊆ E₁ ∪ E₂ := by
    rintro ⟨x, y⟩ hxy
    have hratio : w x y / q_pdf y =
        N ^ (-(n : ℝ) / 2) * Real.exp (‖y‖ ^ 2 / 2 - ‖y - x‖ ^ 2 / (2 * N)) := by
      dsimp only [w, q_pdf]; rw [Real.mul_rpow (by positivity) hN.le]
      field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) _).ne']
      rw [← Real.exp_add]; congr 1; field_simp [hN.ne']; ring
    have hxy' : ρ < N ^ (-(n : ℝ) / 2) * Real.exp (‖y‖ ^ 2 / 2) := by
      calc ρ < w x y / q_pdf y := hxy
        _ = N ^ (-(n : ℝ) / 2) * Real.exp (‖y‖ ^ 2 / 2 - ‖y - x‖ ^ 2 / (2 * N)) := hratio
        _ ≤ N ^ (-(n : ℝ) / 2) * Real.exp (‖y‖ ^ 2 / 2) := by
          gcongr; linarith [div_nonneg (sq_nonneg ‖y - x‖) (by positivity : 0 ≤ 2 * N)]
    have hA_lt : A < ‖y‖ ^ 2 / 2 :=
      Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hxy' (Real.rpow_pos_of_pos hN _).le)
    have hy_tri : ‖y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y - x‖ ^ 2) := by
      have hn1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x (y - x)
      nlinarith [sq_nonneg (‖x‖ - ‖y - x‖), pow_le_pow_left₀ (norm_nonneg y) hn1 2]
    rcases le_or_gt (A / 2) (‖x‖ ^ 2) with hx_ge | hx_lt
    · exact Or.inl hx_ge
    · right; change A / 2 ≤ ‖y - x‖ ^ 2; linarith
  have hE1_le : (c.inputDist ⊗ₘ awgnVectorKernel n N).real E₁ ≤ 2 * (n : ℝ) * Γ / A := by
    have hm_fst : MeasurableSet ({x : EuclideanSpace ℝ (Fin n) | A / 2 ≤ ‖x‖ ^ 2}) :=
      measurableSet_le measurable_const (continuous_norm.pow 2).measurable
    have hfst : (c.inputDist ⊗ₘ awgnVectorKernel n N).real E₁ =
        c.inputDist.real {x | A / 2 ≤ ‖x‖ ^ 2} := by
      change (c.inputDist ⊗ₘ awgnVectorKernel n N).real (Prod.fst ⁻¹' {x | A / 2 ≤ ‖x‖ ^ 2}) = _
      rw [← map_measureReal_apply measurable_fst hm_fst]
      change ((c.inputDist ⊗ₘ awgnVectorKernel n N).fst).real _ = _; rw [Measure.fst_compProd]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) = fun x ↦ (n : ℝ) * blockCost n x :=
      funext fun x ↦ by rw [blockCost_def, mul_div_cancel₀ _ hn_pos.ne']
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all c.inputDist fun x ↦ sq_nonneg ‖x‖)
      (heq ▸ hc.2.2.2.integrable_blockCost.const_mul (n : ℝ)) (A / 2)
    have hint_le : ∫ x, ‖x‖ ^ 2 ∂c.inputDist ≤ (n : ℝ) * Γ := by
      rw [heq, integral_const_mul]; exact mul_le_mul_of_nonneg_left hc.2.2.2.2.2.1 hn_pos.le
    rw [hfst, le_div_iff₀ hA]; linarith [hmark.trans hint_le]
  have hE2_le : (c.inputDist ⊗ₘ awgnVectorKernel n N).real E₂ ≤ 2 * (n : ℝ) * N / A := by
    have hE2_meas : MeasurableSet E₂ := measurableSet_le measurable_const
      ((continuous_norm.comp (continuous_snd.sub continuous_fst)).pow 2).measurable
    have hfiber : ∀ x : EuclideanSpace ℝ (Fin n),
        (awgnVectorKernel n N x) (Prod.mk x ⁻¹' E₂) ≤
          ENNReal.ofReal (2 * (n : ℝ) * N / A) := fun x ↦ by
      obtain ⟨hint, heq⟩ := integrable_and_integral_norm_sub_sq_awgnVectorKernel hN x
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (awgnVectorKernel n N x) fun y ↦ sq_nonneg ‖y - x‖) hint (A / 2)
      rw [heq] at hmark
      have hreal_le : (awgnVectorKernel n N x).real (Prod.mk x ⁻¹' E₂) ≤ 2 * (n : ℝ) * N / A := by
        rw [le_div_iff₀ hA]
        change (awgnVectorKernel n N x).real {y | A / 2 ≤ ‖y - x‖ ^ 2} * A ≤ _; linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hreal_le
    rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [Measure.compProd_apply hE2_meas]
    calc ∫⁻ x, (awgnVectorKernel n N x) (Prod.mk x ⁻¹' E₂) ∂c.inputDist
        ≤ ∫⁻ _x, ENNReal.ofReal (2 * (n : ℝ) * N / A) ∂c.inputDist := lintegral_mono hfiber
      _ = ENNReal.ofReal (2 * (n : ℝ) * N / A) := by rw [lintegral_const, measure_univ, mul_one]
  have hbad_le : (c.inputDist ⊗ₘ awgnVectorKernel n N).real E_bad ≤ η / 2 := by
    refine le_of_lt ?_
    calc (c.inputDist ⊗ₘ awgnVectorKernel n N).real E_bad
        ≤ (c.inputDist ⊗ₘ awgnVectorKernel n N).real (E₁ ∪ E₂) := measureReal_mono hsub
      _ ≤ (c.inputDist ⊗ₘ awgnVectorKernel n N).real E₁ +
            (c.inputDist ⊗ₘ awgnVectorKernel n N).real E₂ := measureReal_union_le E₁ E₂
      _ ≤ 2 * (n : ℝ) * Γ / A + 2 * (n : ℝ) * N / A := add_le_add hE1_le hE2_le
      _ = 2 * (n : ℝ) * (Γ + N) / A := by ring
      _ < η / 2 := by
        dsimp only [A]; rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [mul_nonneg hn_pos.le (add_nonneg hΓ hN.le)]
  have hdiv_le : η ≤ ρ / (msgCount n R : ℝ) :=
    (by dsimp only [η] at hc_err hbad_le ⊢; linarith :
      η ≤ 1 - c.avgErrorProb (awgnVectorKernel n N) -
        (c.inputDist ⊗ₘ awgnVectorKernel n N).real E_bad).trans
      ((le_max_right 0 _).trans hmeta)
  have hM_le : (msgCount n R : ℝ) ≤ ρ / η := by
    rw [le_div_iff₀ hη, mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mp hdiv_le
  exact Nat.cast_le.mp (hM_le.trans (Nat.le_ceil _))

/-- `1` belongs to the achievable code-size set whenever `0 ≤ ε`, `0 ≤ Γ`, and `0 ≤ V`. -/
theorem one_mem_maxCodeSizeSet {n : ℕ} {ε Γ V N : ℝ} (hε : 0 ≤ ε) (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) :
    1 ∈ { M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb n R Γ V N ≤ ε } := by
  refine ⟨0, (msgCount_zero_rate n).symm, ?_⟩
  let w0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun _ _ ↦ 0
  let c0 := randomCodebook (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) w0
    measurable_const (msgCount_pos n 0)
  have hc0 : IsMVCostCode Γ V c0 :=
    isMVCostCode_randomCodebook (isMVCostInputDist_dirac_zero hΓ hV) w0 measurable_const
      (msgCount_pos n 0)
  have hzero : c0.avgErrorProb (awgnVectorKernel n N) = 0 := by
    rw [RandomCode.avgErrorProb_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p ↦ ?_)
    have hcompl : ({p.1.1.2}ᶜ : Set (Fin (msgCount n 0))) = ∅ := by
      ext m
      simp only [mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_not]
      have hm1 : p.1.1.2.val < 1 := (msgCount_zero_rate n) ▸ p.1.1.2.isLt
      have hm2 : m.val < 1 := (msgCount_zero_rate n) ▸ m.isLt
      exact Fin.ext (by omega)
    simp [hcompl]
  exact (infAvgErrorProb_le_avgErrorProb c0 hc0).trans (hzero.le.trans hε)

/-- For `1 ≤ n`, `0 < N`, `0 ≤ Γ`, `0 ≤ V`, `0 ≤ ε`, and `ε < 1`, `1 ≤ maxCodeSize n ε Γ V N`. -/
theorem one_le_maxCodeSize {n : ℕ} (hn : 1 ≤ n) {ε Γ V N : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 ≤ maxCodeSize n ε Γ V N :=
  le_csSup (bddAbove_maxCodeSizeSet hn hN hΓ hV hε1) (one_mem_maxCodeSizeSet hε0 hΓ hV)

/-- `maxCodeSize n ε Γ V N` is attained in the achievable code-size set. -/
theorem maxCodeSize_mem {n : ℕ} (hn : 1 ≤ n) {ε Γ V N : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    maxCodeSize n ε Γ V N ∈
      { M₀ : ℕ | ∃ R : ℝ, M₀ = msgCount n R ∧ infAvgErrorProb n R Γ V N ≤ ε } :=
  Nat.sSup_mem ⟨1, one_mem_maxCodeSizeSet hε0 hΓ hV⟩ (bddAbove_maxCodeSizeSet hn hN hΓ hV hε1)

/-- Any rate `R` with `infAvgErrorProb n R Γ V N ≤ ε` satisfies
`msgCount n R ≤ maxCodeSize n ε Γ V N`. -/
theorem msgCount_le_maxCodeSize {n : ℕ} (hn : 1 ≤ n) {ε Γ V N R : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hε : ε < 1) (hinf : infAvgErrorProb n R Γ V N ≤ ε) :
    msgCount n R ≤ maxCodeSize n ε Γ V N :=
  le_csSup (bddAbove_maxCodeSizeSet hn hN hΓ hV hε) ⟨R, rfl, hinf⟩

private lemma exists_randomCode_congr {n : ℕ} {Γ V N ε' : ℝ} {M₁ M₂ : ℕ} (h : M₁ = M₂) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω M₁),
        IsMVCostCode Γ V c ∧ c.avgErrorProb (awgnVectorKernel n N) < ε') →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω M₂),
        IsMVCostCode Γ V c ∧ c.avgErrorProb (awgnVectorKernel n N) < ε' := by
  subst h; exact id

/-- For any `δ > 0`, there exists a valid `(n, R, Γ, V)` random code of size
`maxCodeSize n ε Γ V N` achieving average error probability strictly below `ε + δ`. -/
theorem exists_randomCode_of_maxCodeSize {n : ℕ} (hn : 1 ≤ n) {ε Γ V N δ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω
        (maxCodeSize n ε Γ V N)),
      IsMVCostCode Γ V c ∧ c.avgErrorProb (awgnVectorKernel n N) < ε + δ := by
  obtain ⟨R, hM_eq, hinf⟩ := maxCodeSize_mem hn hN hΓ hV hε0 hε1
  exact exists_randomCode_congr hM_eq.symm
    (exists_randomCode_of_infAvgErrorProb_lt hΓ hV (hinf.trans_lt (lt_add_of_pos_right ε hδ)))

end MVConstrainedCodes

end Papers.arxiv_2501_10953
