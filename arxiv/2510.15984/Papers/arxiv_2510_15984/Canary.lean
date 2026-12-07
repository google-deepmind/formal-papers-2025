module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. E. Feldman, "Berms without Calibration",
   arXiv:2510.15984 (v2), https://arxiv.org/abs/2510.15984, DOI:
   https://doi.org/10.21314/JOR.2025.015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_15984.Basic
public import Papers.arxiv_2510_15984.Midcurve
public import Papers.arxiv_2510_15984.RelativeStrike
public import TauCeti.Probability.Independence.CondExp

import PaperLib.Probability.Distributions.BivariateGaussian.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Canary Swaptions, Conditional Bachelier Reduction, and Perfect-Correlation Collapse

This module formalizes Section 3 of K. E. Feldman, *Berms without Calibration*
(`arXiv:2510.15984v2`) under standard Lean axioms:

1. **Canary payoff & coordinates (Eq. (22), lines 288–295)**: `canaryCondPayoff`,
   nonnegativity, deterministic-ratio reduction, and `midcurveCoordMap` coordinates.
2. **Conditional Bachelier reduction (Eq. (23), lines 298–304)**: Reduces the inner
   conditional expectation to `bachelierPrice 0 (K - Z) σ_res ω` via an independent Gaussian
   residual `X_2 - Z` of variance `σ_{X_2}^2 - σ_Z^2`.
3. **Gaussian Canary pricing (Theorem 5, Eq. (24), lines 311–324)**:
   Evaluates `∫ canaryCondPayoff ∂P` against `bivariateGaussianPDF`.
4. **Midcurve correlation (Theorem 6, Eqs. (25)–(29), lines 328–351)**: Derives `Var[Z]`,
   `cov[X_1, Z]`, and `pearsonCorr X_1 Z` from `Z = (a_{1e}/a_{2e}) X_1 - (a_{12}/a_{2e}) Y`.
5. **Perfect correlation & standard-deviation repair (Corollary 1, Eqs. (30)–(31),
   lines 353–364)**: Simplifies `pearsonCorr X_1 Z`, proves collapse to `max (max U V) 0`,
   proves repaired variance `σ_{2e}^2`, refutes `σ_{12}`, and gives a Gaussian witness.

## Source correspondence

- `Konstantin_Feldman_Berms_without_Calibration_Very_Final.tex`, Section 3: Eq. (22)
  (lines 288–295), Eq. (23) (lines 298–304), Theorem 5 (Eq. (24), lines 311–324), Theorem 6
  (Eqs. (25)–(29), lines 328–351), and Corollary 1 (Eqs. (30)–(31), lines 353–364).

## Formalization Notes

- **Standard-deviation discrepancy (Corollary 1, Eq. (31), line 361)**: Eq. (31) prints `σ_{12}`
  instead of `σ_{2e}` (`√Var[Z]`) for the second branch `ω(Z - K)`. Both the repaired marginal
  variance identity and an explicit Gaussian counterexample are proved below.
-/

namespace Papers.arxiv_2510_15984

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

public section

/-! ### 1. Canary Payoff and Linearisation Coordinate Representation -/

/-- Inner conditional payoff of a two-exercise Canary swaption normalized by the second annuity
numeraire: `max (ratio₁ y * swaptionPayoff ω K (X₁ y)) (P[swaptionPayoff ω K ∘ X₂ | m₁] y)`. -/
@[nolint defsWithUnderscore]
noncomputable def canaryCondPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (ratio₁ : Ω → ℝ)
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X₁ X₂ : Ω → ℝ) (ω K : ℝ) : Ω → ℝ :=
  fun y ↦ max (ratio₁ y * swaptionPayoff ω K (X₁ y))
    (P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y)

/-- Definitional unfolding of `canaryCondPayoff`. -/
theorem canaryCondPayoff_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ratio₁ : Ω → ℝ)
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X₁ X₂ : Ω → ℝ) (ω K : ℝ) :
    canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K = fun y ↦
      max (ratio₁ y * swaptionPayoff ω K (X₁ y))
        (P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y) := by with_unfolding_all rfl

/-- Evaluation of `canaryCondPayoff`. -/
@[simp, grind =]
theorem canaryCondPayoff_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ratio₁ : Ω → ℝ)
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X₁ X₂ : Ω → ℝ) (ω K : ℝ) (y : Ω) :
    canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y =
      max (ratio₁ y * swaptionPayoff ω K (X₁ y))
        (P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y) := by with_unfolding_all rfl

/-- Pointwise nonnegativity of `canaryCondPayoff` whenever `ratio₁ y ≥ 0`. -/
theorem canaryCondPayoff_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (ratio₁ : Ω → ℝ)
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X₁ X₂ : Ω → ℝ) (ω K : ℝ) {y : Ω}
    (hratio : 0 ≤ ratio₁ y) : 0 ≤ canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y := by
  rw [canaryCondPayoff_apply]
  exact le_max_of_le_left (mul_nonneg hratio (swaptionPayoff_nonneg ω K (X₁ y)))

/-- Almost-everywhere nonnegativity of `canaryCondPayoff` without sign restriction on `ratio₁`. -/
theorem canaryCondPayoff_ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (ratio₁ : Ω → ℝ)
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X₁ X₂ : Ω → ℝ) (ω K : ℝ) :
    0 ≤ᵐ[P] canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K := by
  filter_upwards [condExp_nonneg (ae_of_all P fun z ↦ swaptionPayoff_nonneg ω K (X₂ z))]
    with y hy
  rw [canaryCondPayoff_apply]; exact le_max_of_le_right hy

/-- Nonnegative scaling absorbs into the shifted coordinate of `swaptionPayoff`. -/
theorem mul_swaptionPayoff_eq_swaptionPayoff_zero {r : ℝ} (hr : 0 ≤ r) (ω K x : ℝ) :
    r * swaptionPayoff ω K x = swaptionPayoff ω 0 (r * (x - K)) := by
  rw [swaptionPayoff_apply, swaptionPayoff_apply, mul_max_of_nonneg _ _ hr, mul_zero, sub_zero,
    show r * (ω * (x - K)) = ω * (r * (x - K)) by ring]

/-- Coordinate representation of `canaryCondPayoff` when continuation is `φ (Z y)` and
`Z y - K = ratio₁ y * (X₁ y - K) - ratio_s y * (Y y - K)`. -/
theorem canaryCondPayoff_linearisation_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ratio₁ ratio_s X₁ X₂ Y Z : Ω → ℝ} {m₁ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {φ : ℝ → ℝ} {ω K : ℝ} {y : Ω} (hratio : 0 ≤ ratio₁ y)
    (hZ : Z y - K = ratio₁ y * (X₁ y - K) - ratio_s y * (Y y - K))
    (hce : P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y = φ (Z y)) :
    canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y =
      max (swaptionPayoff ω 0 (ratio₁ y * (X₁ y - K)))
        (φ (K + (ratio₁ y * (X₁ y - K) - ratio_s y * (Y y - K)))) := by
  rw [canaryCondPayoff_apply, mul_swaptionPayoff_eq_swaptionPayoff_zero hratio, hce,
    show Z y = K + (ratio₁ y * (X₁ y - K) - ratio_s y * (Y y - K)) by linarith]

/-- Representation of `canaryCondPayoff` via `midcurveCoordMap K f g (X₁ y, Y y)`. -/
theorem canaryCondPayoff_eq_comp_midcurveCoordMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f g : ℝ → ℝ → ℝ} {X₁ X₂ Y Z : Ω → ℝ} {m₁ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {φ : ℝ → ℝ} {ω K : ℝ} {y : Ω} (hf : 0 ≤ f (X₁ y) (Y y))
    (hZ : Z y - K =
      (midcurveCoordMap K f g (X₁ y, Y y)).1 - (midcurveCoordMap K f g (X₁ y, Y y)).2)
    (hce : P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y = φ (Z y)) :
    canaryCondPayoff (fun z ↦ f (X₁ z) (Y z)) m₁ P X₁ X₂ ω K y =
      (fun q : ℝ × ℝ ↦ max (swaptionPayoff ω 0 q.1) (φ (K + q.1 - q.2)))
        (midcurveCoordMap K f g (X₁ y, Y y)) := by
  rw [canaryCondPayoff_apply, mul_swaptionPayoff_eq_swaptionPayoff_zero hf, hce,
    show Z y = K + (midcurveCoordMap K f g (X₁ y, Y y)).1 -
      (midcurveCoordMap K f g (X₁ y, Y y)).2 by linarith]
  simp [midcurveCoordMap_apply, mul_comm (f _ _)]

/-- Under a deterministic annuity ratio `ratio₁ =ᵐ[P] a₁ₑ / a₂ₑ`, `canaryCondPayoff` simplifies
almost everywhere. -/
theorem canaryCondPayoff_ae_eq_of_det_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ratio₁ X₁ X₂ : Ω → ℝ} {m₁ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {a₁ₑ a₂ₑ ω K : ℝ}
    (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ) :
    canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K =ᵐ[P]
      fun y ↦ max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K (X₁ y))
        (P[fun z ↦ swaptionPayoff ω K (X₂ z) | m₁] y) := by
  filter_upwards [hratio] with y hy; simp [canaryCondPayoff_apply, hy]

/-! ### 2. Conditional Bachelier Reduction -/

private lemma continuous_swaptionPayoff (ω K : ℝ) : Continuous (swaptionPayoff ω K) := by
  rw [show swaptionPayoff ω K = fun x ↦ max (ω * (x - K)) 0 from funext (swaptionPayoff_def ω K)]
  fun_prop

/-- Conditional Bachelier reduction for the second exercise swaption given `m₁`: when `Z` is
`m₁`-measurable and `X₂ - Z` is independent of `m₁` with centered Gaussian law of variance
`σ_res ^ 2` (`0 < σ_res`), the conditional expectation equals `bachelierPrice 0 (K - Z) σ_res ω`
almost everywhere. -/
theorem condExp_swaptionPayoff_eq_bachelierPrice {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X₂ Z : Ω → ℝ}
    {σ_res K ω : ℝ} (hσ_res : 0 < σ_res) (hω : ω = 1 ∨ ω = -1)
    (hZ_meas : Measurable[m₁] Z) (hX₂_meas : Measurable X₂)
    (hind : Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) inferInstance) m₁ P)
    (hlaw_res : HasLaw (fun y ↦ X₂ y - Z y) (gaussianReal 0 ⟨σ_res ^ 2, sq_nonneg σ_res⟩) P)
    (hX₂_int : Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P) :
    P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P]
      fun y ↦ bachelierPrice 0 (K - Z y) σ_res ω := by
  let R_res : Ω → ℝ := fun y ↦ X₂ y - Z y
  have hR_meas : Measurable R_res := hX₂_meas.sub (hZ_meas.mono hm₁ le_rfl)
  let f : ℝ × ℝ → ℝ := fun p ↦ swaptionPayoff ω K (p.1 + p.2)
  have hf_cont : Continuous f :=
    (continuous_swaptionPayoff ω K).comp (continuous_fst.add continuous_snd)
  have hcomp_eq : (fun y ↦ f (Z y, R_res y)) = fun y ↦ swaptionPayoff ω K (X₂ y) := by
    ext y; simp [f, R_res]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm₁ hZ_meas hR_meas hind hf_cont.stronglyMeasurable (by simpa only [hcomp_eq] using hX₂_int)
  rw [hcomp_eq, hlaw_res.map_eq] at hcond
  refine hcond.trans (ae_of_all P fun y ↦ ?_)
  dsimp only [f]
  have hshift : (fun r : ℝ ↦ swaptionPayoff ω K (Z y + r)) =
      fun r : ℝ ↦ swaptionPayoff ω (K - Z y) r := by
    ext r; simp only [swaptionPayoff_apply]; congr 2; ring
  rw [hshift]
  exact integral_swaptionPayoff_gaussianReal 0 (K - Z y) hσ_res hω

/-- Volatility-difference form of `condExp_swaptionPayoff_eq_bachelierPrice` with standard
deviation `√(σ_X2 ^ 2 - σ_Z ^ 2)` (`0 ≤ σ_Z < σ_X2`). -/
theorem condExp_swaptionPayoff_eq_bachelierPrice_of_vols {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X₂ Z : Ω → ℝ}
    {σ_Z σ_X2 K ω : ℝ} (hσ_Z : 0 ≤ σ_Z) (hσ_ZX2 : σ_Z < σ_X2) (hω : ω = 1 ∨ ω = -1)
    (hZ_meas : Measurable[m₁] Z) (hX₂_meas : Measurable X₂)
    (hind : Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) inferInstance) m₁ P)
    (hlaw_res : HasLaw (fun y ↦ X₂ y - Z y)
      (gaussianReal 0 ⟨σ_X2 ^ 2 - σ_Z ^ 2, by nlinarith⟩) P)
    (hX₂_int : Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P) :
    P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P]
      fun y ↦ bachelierPrice 0 (K - Z y) √(σ_X2 ^ 2 - σ_Z ^ 2) ω := by
  have hdiff_pos : 0 < σ_X2 ^ 2 - σ_Z ^ 2 := by nlinarith
  have hvar_eq :
      (⟨(√(σ_X2 ^ 2 - σ_Z ^ 2)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
        ⟨σ_X2 ^ 2 - σ_Z ^ 2, by nlinarith⟩ := by ext; exact Real.sq_sqrt hdiff_pos.le
  rw [← hvar_eq] at hlaw_res
  exact condExp_swaptionPayoff_eq_bachelierPrice hm₁ P (Real.sqrt_pos.mpr hdiff_pos) hω hZ_meas
    hX₂_meas hind hlaw_res hX₂_int

/-- Residual variance identity when `Z =ᵐ[P] P[X₂ | m₁]`: `Var[X₂ - Z; P] = σ_X2 ^ 2 - σ_Z ^ 2`
and `∫ (X₂ - Z) ^ 2 ∂P = σ_X2 ^ 2 - σ_Z ^ 2`. -/
theorem variance_residual_eq_of_ae_eq_condExp {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X₂ Z : Ω → ℝ} {σ_Z σ_X2 : ℝ}
    (hX₂ : MemLp X₂ 2 P) (h_mart : Z =ᵐ[P] P[X₂ | m₁])
    (hvar_X₂ : Var[X₂; P] = σ_X2 ^ 2) (hvar_Z : Var[Z; P] = σ_Z ^ 2) :
    Var[fun y ↦ X₂ y - Z y; P] = σ_X2 ^ 2 - σ_Z ^ 2 ∧
      ∫ y, (X₂ y - Z y) ^ 2 ∂P = σ_X2 ^ 2 - σ_Z ^ 2 := by
  have hsub_ae : (fun y ↦ X₂ y - Z y) =ᵐ[P] X₂ - P[X₂ | m₁] := by
    filter_upwards [h_mart] with y hy; simp [hy]
  have hsq_ae : (fun y ↦ (X₂ y - Z y) ^ 2) =ᵐ[P] fun y ↦ (X₂ y - P[X₂ | m₁] y) ^ 2 := by
    filter_upwards [h_mart] with y hy; rw [hy]
  obtain ⟨hvar, hmom⟩ := variance_sub_condExp_eq hm₁ P hX₂
  rw [← variance_congr h_mart, hvar_X₂, hvar_Z] at hvar hmom
  exact ⟨(variance_congr hsub_ae).trans hvar, (integral_congr_ae hsq_ae).trans hmom⟩

/-! ### 3. Gaussian Canary Swaption Pricing -/

private lemma continuous_bachelierPrice_zero_strike (K σ ω : ℝ) :
    Continuous (fun z : ℝ ↦ bachelierPrice 0 (K - z) σ ω) := by
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  simp only [bachelierPrice_def, stdNormalCDF_def, stdNormalPDF_def, gaussianPDFReal_def]
  fun_prop

/-- Bivariate Gaussian Canary pricing formula expressing `∫ canaryCondPayoff ∂P` as the 2D
integral against `bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ`. -/
theorem canarySwaption_gaussian_price_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ μ₁ μ₂ σ₁ₑ σ_Z σ_X2 ρ K ω : ℝ}
    (hσ₁ₑ : 0 ≤ σ₁ₑ) (hσ_Z : 0 ≤ σ_Z) (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hce : P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P]
      fun y ↦ bachelierPrice 0 (K - Z y) √(σ_X2 ^ 2 - σ_Z ^ 2) ω)
    (hlaw : HasLaw (fun y ↦ (X₁ y, Z y)) (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2)) P) :
    ∫ y, canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y ∂P = ∫ p : ℝ × ℝ,
      max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K p.1)
        (bachelierPrice 0 (K - p.2) √(σ_X2 ^ 2 - σ_Z ^ 2) ω) *
        bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K p.1)
    (bachelierPrice 0 (K - p.2) √(σ_X2 ^ 2 - σ_Z ^ 2) ω)
  have hpayoff : canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K =ᵐ[P] fun y ↦ g (X₁ y, Z y) := by
    filter_upwards [hratio, hce] with y hy₁ hy₂; simp only [canaryCondPayoff_apply, g, hy₁, hy₂]
  have hg_cont : Continuous g :=
    (((continuous_swaptionPayoff ω K).comp continuous_fst).const_mul (a₁ₑ / a₂ₑ)).max
      ((continuous_bachelierPrice_zero_strike K √(σ_X2 ^ 2 - σ_Z ^ 2) ω).comp continuous_snd)
  have hdens_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2)) := by
    simp only [bivariateGaussianPDF_def]; fun_prop
  rw [integral_congr_ae hpayoff]
  change ∫ y, (g ∘ fun z ↦ (X₁ z, Z z)) y ∂P = _
  rw [hlaw.integral_comp hg_cont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure (ℝ × ℝ))) hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only [g]
    rw [smul_eq_mul, ENNReal.toReal_ofReal
      (bivariateGaussianPDF_nonneg μ₁ μ₂ hσ₁ₑ hσ_Z ρ p.1 p.2), mul_comm])

/-- Full Gaussian Canary pricing formula deriving the conditional Bachelier reduction from
`m₁`-measurability of `Z` and independence of the centered Gaussian residual `X₂ - Z`. -/
theorem canarySwaption_gaussian_price_eq_of_indep {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ μ₁ μ₂ σ₁ₑ σ_Z σ_X2 ρ K ω : ℝ} (hσ₁ₑ : 0 < σ₁ₑ) (hσ_Z : 0 < σ_Z)
    (hσ_ZX2 : σ_Z < σ_X2) (hω : ω = 1 ∨ ω = -1) (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hZ_meas : Measurable[m₁] Z) (hX₂_meas : Measurable X₂)
    (hind : Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) inferInstance) m₁ P)
    (hlaw_res : HasLaw (fun y ↦ X₂ y - Z y)
      (gaussianReal 0 ⟨σ_X2 ^ 2 - σ_Z ^ 2, by nlinarith⟩) P)
    (hX₂_int : Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P)
    (hlaw : HasLaw (fun y ↦ (X₁ y, Z y)) (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2)) P) :
    ∫ y, canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y ∂P = ∫ p : ℝ × ℝ,
      max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K p.1)
        (bachelierPrice 0 (K - p.2) √(σ_X2 ^ 2 - σ_Z ^ 2) ω) *
        bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2 :=
  canarySwaption_gaussian_price_eq m₁ P hσ₁ₑ.le hσ_Z.le hratio
    (condExp_swaptionPayoff_eq_bachelierPrice_of_vols hm₁ P hσ_Z.le hσ_ZX2 hω
      hZ_meas hX₂_meas hind hlaw_res hX₂_int)
    hlaw

/-- Valuation-time (`⊥`-conditional) form of the Gaussian Canary swaption price scaled by
`a₂ₑ`. -/
theorem canarySwaption_gaussian_price_condExp_bot {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ μ₁ μ₂ σ₁ₑ σ_Z σ_X2 ρ K ω : ℝ} (hσ₁ₑ : 0 < σ₁ₑ) (hσ_Z : 0 < σ_Z)
    (hσ_ZX2 : σ_Z < σ_X2) (hω : ω = 1 ∨ ω = -1) (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hZ_meas : Measurable[m₁] Z) (hX₂_meas : Measurable X₂)
    (hind : Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) inferInstance) m₁ P)
    (hlaw_res : HasLaw (fun y ↦ X₂ y - Z y)
      (gaussianReal 0 ⟨σ_X2 ^ 2 - σ_Z ^ 2, by nlinarith⟩) P)
    (hX₂_int : Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P)
    (hlaw : HasLaw (fun y ↦ (X₁ y, Z y)) (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2)) P) :
    (fun x ↦ a₂ₑ * P[canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K | ⊥] x) =ᵐ[P]
      fun _ ↦ a₂ₑ * ∫ p : ℝ × ℝ, max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K p.1)
        (bachelierPrice 0 (K - p.2) √(σ_X2 ^ 2 - σ_Z ^ 2) ω) *
        bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2 := by
  have hint := canarySwaption_gaussian_price_eq_of_indep hm₁ P hσ₁ₑ hσ_Z hσ_ZX2 hω
    hratio hZ_meas hX₂_meas hind hlaw_res hX₂_int hlaw
  exact ae_of_all P fun _ ↦ by rw [condExp_bot, hint]

/-- Explicit exponential density expansion of the Gaussian Canary swaption integral for
`0 < σ₁ₑ`, `0 < σ_Z`, and `|ρ| < 1`. -/
theorem canarySwaption_gaussian_explicit_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (m₁ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ μ₁ μ₂ σ₁ₑ σ_Z σ_X2 ρ K ω : ℝ}
    (hσ₁ₑ : 0 < σ₁ₑ) (hσ_Z : 0 < σ_Z) (hρ : |ρ| < 1)
    (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hce : P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P]
      fun y ↦ bachelierPrice 0 (K - Z y) √(σ_X2 ^ 2 - σ_Z ^ 2) ω)
    (hlaw : HasLaw (fun y ↦ (X₁ y, Z y)) (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ p.1 p.2)) P) :
    ∫ y, canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K y ∂P = ∫ p : ℝ × ℝ,
      max ((a₁ₑ / a₂ₑ) * swaptionPayoff ω K p.1)
        (bachelierPrice 0 (K - p.2) √(σ_X2 ^ 2 - σ_Z ^ 2) ω) *
        ((2 * Real.pi * σ₁ₑ * σ_Z * √(1 - ρ ^ 2))⁻¹ *
          Real.exp (-((p.1 - μ₁) ^ 2 - 2 * ρ * (σ₁ₑ / σ_Z) * (p.1 - μ₁) * (p.2 - μ₂) +
            (σ₁ₑ ^ 2 / σ_Z ^ 2) * (p.2 - μ₂) ^ 2) / (2 * (1 - ρ ^ 2) * σ₁ₑ ^ 2))) := by
  rw [canarySwaption_gaussian_price_eq m₁ P hσ₁ₑ.le hσ_Z.le hratio hce hlaw]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only; rw [bivariateGaussianPDF_of_abs_lt_one μ₁ μ₂ hσ₁ₑ hσ_Z hρ p.1 p.2])

/-! ### 4. Midcurve Correlation Between Long Swap Rate and Midcurve Forward Rate -/

private lemma covariance_congr_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y Y' : Ω → ℝ} (hY : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X, Y'; P] := by
  simp only [covariance]
  rw [integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hY] with ω hω; rw [hω])

private lemma covariance_eq_pearsonCorr_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = pearsonCorr X Y P * (√Var[X; P] * √Var[Y; P]) := by
  by_cases hzero : √Var[X; P] * √Var[Y; P] = 0
  · have hle := abs_covariance_le_sqrt_variance_mul hX hY
    rw [hzero] at hle; rw [abs_nonpos_iff.mp hle, hzero, mul_zero]
  · rw [pearsonCorr_def, div_mul_cancel₀ _ hzero]

/-- Variance of the midcurve swap rate `Z =ᵐ[P] (a₁ₑ / a₂ₑ) * X₁ - (a₁₂ / a₂ₑ) * Y`. -/
theorem canaryMidcurve_variance_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X₁ Y Z : Ω → ℝ} {a₁ₑ a₁₂ a₂ₑ σ₁ₑ σ₁₂ : ℝ}
    (ha₂ₑ : a₂ₑ ≠ 0) (hσ₁ₑ : 0 ≤ σ₁ₑ) (hσ₁₂ : 0 ≤ σ₁₂)
    (hX₁ : MemLp X₁ 2 P) (hY : MemLp Y 2 P)
    (hvar_X₁ : Var[X₁; P] = σ₁ₑ ^ 2) (hvar_Y : Var[Y; P] = σ₁₂ ^ 2)
    (hZ : Z =ᵐ[P] fun y ↦ (a₁ₑ / a₂ₑ) * X₁ y - (a₁₂ / a₂ₑ) * Y y) :
    Var[Z; P] = (a₁ₑ / a₂ₑ) ^ 2 * σ₁ₑ ^ 2 -
      2 * (a₁ₑ / a₂ₑ) * (a₁₂ / a₂ₑ) * pearsonCorr X₁ Y P * σ₁ₑ * σ₁₂ +
      (a₁₂ / a₂ₑ) ^ 2 * σ₁₂ ^ 2 := by
  have hswap : ∀ᵐ y ∂P, a₂ₑ * Z y = a₁ₑ * X₁ y - a₁₂ * Y y := by
    filter_upwards [hZ] with y hy; rw [hy]; field_simp
  have hvar := variance_forwardSwapRate_eq P ha₂ₑ hswap hX₁ hY
  rwa [hvar_X₁, hvar_Y, Real.sqrt_sq hσ₁ₑ, Real.sqrt_sq hσ₁₂] at hvar

/-- Covariance between `X₁` and `Z =ᵐ[P] (a₁ₑ / a₂ₑ) * X₁ - (a₁₂ / a₂ₑ) * Y`. -/
theorem canaryMidcurve_cov_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X₁ Y Z : Ω → ℝ} {a₁ₑ a₁₂ a₂ₑ σ₁ₑ σ₁₂ : ℝ}
    (hσ₁ₑ : 0 ≤ σ₁ₑ) (hσ₁₂ : 0 ≤ σ₁₂) (hX₁ : MemLp X₁ 2 P) (hY : MemLp Y 2 P)
    (hvar_X₁ : Var[X₁; P] = σ₁ₑ ^ 2) (hvar_Y : Var[Y; P] = σ₁₂ ^ 2)
    (hZ : Z =ᵐ[P] fun y ↦ (a₁ₑ / a₂ₑ) * X₁ y - (a₁₂ / a₂ₑ) * Y y) :
    cov[X₁, Z; P] =
      (a₁ₑ / a₂ₑ) * σ₁ₑ ^ 2 - (a₁₂ / a₂ₑ) * pearsonCorr X₁ Y P * σ₁₂ * σ₁ₑ := by
  have hcov := covariance_eq_pearsonCorr_mul_sqrt P hX₁ hY
  rw [hvar_X₁, hvar_Y, Real.sqrt_sq hσ₁ₑ, Real.sqrt_sq hσ₁₂] at hcov
  rw [covariance_congr_right P hZ,
    covariance_fun_sub_right hX₁ (hX₁.const_mul (a₁ₑ / a₂ₑ)) (hY.const_mul (a₁₂ / a₂ₑ)),
    covariance_const_mul_right, covariance_const_mul_right,
    covariance_self hX₁.aemeasurable, hvar_X₁, hcov]
  ring

/-- Correlation between `X₁` and `Z =ᵐ[P] (a₁ₑ / a₂ₑ) * X₁ - (a₁₂ / a₂ₑ) * Y`. -/
theorem canaryMidcurve_corr_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X₁ Y Z : Ω → ℝ} {a₁ₑ a₁₂ a₂ₑ σ₁ₑ σ₁₂ : ℝ}
    (ha₂ₑ : 0 < a₂ₑ) (hσ₁ₑ : 0 < σ₁ₑ) (hσ₁₂ : 0 ≤ σ₁₂)
    (hX₁ : MemLp X₁ 2 P) (hY : MemLp Y 2 P)
    (hvar_X₁ : Var[X₁; P] = σ₁ₑ ^ 2) (hvar_Y : Var[Y; P] = σ₁₂ ^ 2)
    (hZ : Z =ᵐ[P] fun y ↦ (a₁ₑ / a₂ₑ) * X₁ y - (a₁₂ / a₂ₑ) * Y y)
    (hden : 0 < a₁ₑ ^ 2 * σ₁ₑ ^ 2 -
      2 * a₁ₑ * a₁₂ * pearsonCorr X₁ Y P * σ₁ₑ * σ₁₂ + a₁₂ ^ 2 * σ₁₂ ^ 2) :
    pearsonCorr X₁ Z P = (a₁ₑ * σ₁ₑ - a₁₂ * pearsonCorr X₁ Y P * σ₁₂) /
      √(a₁ₑ ^ 2 * σ₁ₑ ^ 2 -
        2 * a₁ₑ * a₁₂ * pearsonCorr X₁ Y P * σ₁ₑ * σ₁₂ + a₁₂ ^ 2 * σ₁₂ ^ 2) := by
  set D : ℝ := a₁ₑ ^ 2 * σ₁ₑ ^ 2 -
    2 * a₁ₑ * a₁₂ * pearsonCorr X₁ Y P * σ₁ₑ * σ₁₂ + a₁₂ ^ 2 * σ₁₂ ^ 2
  have hvar_Z : Var[Z; P] = D / a₂ₑ ^ 2 := by
    rw [canaryMidcurve_variance_eq P ha₂ₑ.ne' hσ₁ₑ.le hσ₁₂ hX₁ hY hvar_X₁ hvar_Y hZ]
    dsimp [D]; field_simp
  have hsqrt_Z : √Var[Z; P] = √D / a₂ₑ := by
    rw [hvar_Z, Real.sqrt_div hden.le, Real.sqrt_sq ha₂ₑ.le]
  have hcov := canaryMidcurve_cov_eq P hσ₁ₑ.le hσ₁₂ hX₁ hY hvar_X₁ hvar_Y hZ
  have hD_pos : 0 < √D := Real.sqrt_pos.mpr hden
  rw [pearsonCorr_def, hvar_X₁, Real.sqrt_sq hσ₁ₑ.le, hsqrt_Z, hcov]; field_simp

/-! ### 5. Perfect Forward-Rate Correlation, Standard-Deviation Repair, and Gaussian Witness -/

/-- Simplified correlation `pearsonCorr X₁ Z P` when `Var[Z; P] = σ₂ₑ ^ 2`. -/
theorem canaryPerfectCorr_rho_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X₁ Y Z : Ω → ℝ} {a₁ₑ a₁₂ a₂ₑ σ₁ₑ σ₁₂ σ₂ₑ : ℝ}
    (ha₁ₑ : a₁ₑ ≠ 0) (ha₂ₑ : 0 < a₂ₑ) (hσ₁ₑ : 0 < σ₁ₑ) (hσ₁₂ : 0 ≤ σ₁₂) (hσ₂ₑ : 0 < σ₂ₑ)
    (hX₁ : MemLp X₁ 2 P) (hY : MemLp Y 2 P) (hvar_X₁ : Var[X₁; P] = σ₁ₑ ^ 2)
    (hvar_Y : Var[Y; P] = σ₁₂ ^ 2) (hvar_Z : Var[Z; P] = σ₂ₑ ^ 2)
    (hZ : Z =ᵐ[P] fun y ↦ (a₁ₑ / a₂ₑ) * X₁ y - (a₁₂ / a₂ₑ) * Y y) :
    pearsonCorr X₁ Z P = (a₁ₑ ^ 2 * σ₁ₑ ^ 2 + a₂ₑ ^ 2 * σ₂ₑ ^ 2 - a₁₂ ^ 2 * σ₁₂ ^ 2) /
      (2 * a₁ₑ * a₂ₑ * σ₂ₑ * σ₁ₑ) := by
  have hvar := canaryMidcurve_variance_eq P ha₂ₑ.ne' hσ₁ₑ.le hσ₁₂ hX₁ hY hvar_X₁ hvar_Y hZ
  rw [hvar_Z] at hvar
  have hclear := midcurve_implied_variance_clear_denom ha₂ₑ.ne' hvar
  have hcov := canaryMidcurve_cov_eq P hσ₁ₑ.le hσ₁₂ hX₁ hY hvar_X₁ hvar_Y hZ
  rw [pearsonCorr_def, hvar_X₁, hvar_Z, Real.sqrt_sq hσ₁ₑ.le, Real.sqrt_sq hσ₂ₑ.le, hcov]
  field_simp; linarith

/-- Perfect martingale correlation (`pearsonCorr X₂ Z P = 1` with `Z =ᵐ[P] P[X₂ | m₁]`) forces
`Var[X₂; P] = Var[Z; P]` and `X₂ =ᵐ[P] Z`. -/
theorem ae_eq_of_pearsonCorr_eq_one_of_ae_eq_condExp {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X₂ Z : Ω → ℝ}
    (hX₂ : MemLp X₂ 2 P) (h_mart : Z =ᵐ[P] P[X₂ | m₁])
    (hvar_X₂ : 0 < Var[X₂; P]) (hvar_Z : 0 < Var[Z; P]) (hcorr : pearsonCorr X₂ Z P = 1) :
    Var[X₂; P] = Var[Z; P] ∧ X₂ =ᵐ[P] Z := by
  have hm := (martingaleCorrelation_eq hm₁ P hX₂ h_mart hvar_X₂ hvar_Z).1
  rw [← pearsonCorr_def, hcorr] at hm
  have hsqrt : √Var[X₂; P] = √Var[Z; P] := by
    have hpos : √Var[X₂; P] ≠ 0 := (Real.sqrt_pos.mpr hvar_X₂).ne'
    field_simp at hm; exact hm
  have hvar_eq : Var[X₂; P] = Var[Z; P] := by
    rw [← Real.sq_sqrt hvar_X₂.le, ← Real.sq_sqrt hvar_Z.le, hsqrt]
  exact ⟨hvar_eq, ae_eq_of_variance_eq_condExp hm₁ P hX₂ h_mart hvar_eq⟩

private lemma integrable_swaptionPayoff_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) (ω K : ℝ) :
    Integrable (fun y ↦ swaptionPayoff ω K (f y)) P := by
  have hdom : Integrable (fun y ↦ |ω| * (‖f y‖ + |K|)) P :=
    ((hf.integrable one_le_two).norm.add (integrable_const |K|)).const_mul |ω|
  have hmeas := (continuous_swaptionPayoff ω K).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all P fun y ↦ ?_)
  rw [Real.norm_of_nonneg (swaptionPayoff_nonneg ω K (f y)), swaptionPayoff_apply]
  refine max_le ?_ (by positivity)
  calc ω * (f y - K) ≤ |ω * (f y - K)| := le_abs_self _
    _ = |ω| * |f y - K| := abs_mul ω (f y - K)
    _ ≤ |ω| * (‖f y‖ + |K|) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using abs_sub (f y) K)
          (abs_nonneg ω)

/-- Collapse of the Canary payoff under equal variance `Var[X₂; P] = Var[Z; P]` for
`Z =ᵐ[P] P[X₂ | m₁]`. -/
theorem canaryPerfectCorr_payoff_collapse_of_variance_eq {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ ω K : ℝ} (ha : 0 ≤ a₁ₑ / a₂ₑ) (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hX₂ : MemLp X₂ 2 P) (h_mart : Z =ᵐ[P] P[X₂ | m₁]) (hvar_eq : Var[X₂; P] = Var[Z; P]) :
    P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P] (fun y ↦ swaptionPayoff ω K (Z y)) ∧
      canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K =ᵐ[P]
        fun y ↦ max (max ((a₁ₑ / a₂ₑ) * (ω * (X₁ y - K))) (ω * (Z y - K))) 0 := by
  have hX₂_Z : X₂ =ᵐ[P] Z := ae_eq_of_variance_eq_condExp hm₁ P hX₂ h_mart hvar_eq
  have hP_sm : StronglyMeasurable[m₁] (fun y ↦ swaptionPayoff ω K (P[X₂ | m₁] y)) :=
    (continuous_swaptionPayoff ω K).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hP_int : Integrable (fun y ↦ swaptionPayoff ω K (P[X₂ | m₁] y)) P :=
    integrable_swaptionPayoff_of_memLp_two P (memLp_two_condExp P hX₂) ω K
  have hce_eq : P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P]
      fun y ↦ swaptionPayoff ω K (Z y) := by
    refine (condExp_congr_ae (by
      filter_upwards [hX₂_Z, h_mart] with y hy₁ hy₂; rw [hy₁, hy₂])).trans ?_
    rw [condExp_of_stronglyMeasurable hm₁ hP_sm hP_int]
    filter_upwards [h_mart] with y hy; rw [hy]
  refine ⟨hce_eq, ?_⟩
  filter_upwards [hratio, hce_eq] with y hy₁ hy₂
  rw [canaryCondPayoff_apply, hy₁, hy₂, swaptionPayoff_apply, swaptionPayoff_apply,
    mul_max_of_nonneg _ _ ha, mul_zero]
  exact (sup_sup_sup_comm _ 0 _ 0).trans (by rw [sup_idem])

/-- Under perfect forward-rate correlation `pearsonCorr X₂ Z P = 1`, `canaryCondPayoff`
collapses almost everywhere to `max (max U V) 0`. -/
theorem canaryPerfectCorr_payoff_collapse {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {ratio₁ X₁ X₂ Z : Ω → ℝ}
    {a₁ₑ a₂ₑ ω K : ℝ} (ha : 0 ≤ a₁ₑ / a₂ₑ) (hratio : ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ)
    (hX₂ : MemLp X₂ 2 P) (h_mart : Z =ᵐ[P] P[X₂ | m₁])
    (hvar_X₂ : 0 < Var[X₂; P]) (hvar_Z : 0 < Var[Z; P]) (hcorr : pearsonCorr X₂ Z P = 1) :
    P[fun y ↦ swaptionPayoff ω K (X₂ y) | m₁] =ᵐ[P] (fun y ↦ swaptionPayoff ω K (Z y)) ∧
      canaryCondPayoff ratio₁ m₁ P X₁ X₂ ω K =ᵐ[P]
        fun y ↦ max (max ((a₁ₑ / a₂ₑ) * (ω * (X₁ y - K))) (ω * (Z y - K))) 0 :=
  canaryPerfectCorr_payoff_collapse_of_variance_eq hm₁ P ha hratio hX₂ h_mart
    (ae_eq_of_pearsonCorr_eq_one_of_ae_eq_condExp hm₁ P hX₂ h_mart hvar_X₂ hvar_Z hcorr).1

/-- Repaired marginal moments and correlation for `U = (a₁ₑ / a₂ₑ) * (ω * (X₁ - K))` and
`V = ω * (Z - K)`: in particular, `Var[V; P] = σ₂ₑ ^ 2` rather than `σ₁₂ ^ 2`. -/
theorem canaryPerfectCorr_marginals_repaired {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ Z : Ω → ℝ} {a₁ₑ a₂ₑ σ₁ₑ σ₂ₑ K ω : ℝ}
    (hω : ω = 1 ∨ ω = -1) (ha : 0 < a₁ₑ / a₂ₑ) (hX₁ : MemLp X₁ 2 P) (hZ : MemLp Z 2 P)
    (hvar_X₁ : Var[X₁; P] = σ₁ₑ ^ 2) (hvar_Z : Var[Z; P] = σ₂ₑ ^ 2) :
    let U := fun y ↦ (a₁ₑ / a₂ₑ) * (ω * (X₁ y - K))
    let V := fun y ↦ ω * (Z y - K)
    (∫ y, U y ∂P = (a₁ₑ / a₂ₑ) * (ω * (∫ y, X₁ y ∂P - K))) ∧
      Var[U; P] = ((a₁ₑ / a₂ₑ) * σ₁ₑ) ^ 2 ∧
      (∫ y, V y ∂P = ω * (∫ y, Z y ∂P - K)) ∧ Var[V; P] = σ₂ₑ ^ 2 ∧
      pearsonCorr U V P = pearsonCorr X₁ Z P := by
  intro U V
  have hω_sq : ω ^ 2 = 1 := by rcases hω with rfl | rfl <;> ring
  have hω_ne : ω ≠ 0 := by rcases hω with rfl | rfl <;> norm_num
  have hU_eq : U = fun y ↦ ((a₁ₑ / a₂ₑ) * ω) * X₁ y + (-(a₁ₑ / a₂ₑ) * ω * K) := by
    ext y; dsimp [U]; ring
  have hV_eq : V = fun y ↦ ω * Z y + (-ω * K) := by ext y; dsimp [V]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [U, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_sub (hX₁.integrable one_le_two) (integrable_const K)]
  · rw [hU_eq, variance_add_const (hX₁.aestronglyMeasurable.const_mul _) _, variance_const_mul,
      hvar_X₁, show ((a₁ₑ / a₂ₑ) * ω) ^ 2 * σ₁ₑ ^ 2 = ((a₁ₑ / a₂ₑ) * σ₁ₑ) ^ 2 * ω ^ 2 by ring,
      hω_sq, mul_one]
  · simp only [V, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_sub (hZ.integrable one_le_two) (integrable_const K)]
  · rw [hV_eq, variance_add_const (hZ.aestronglyMeasurable.const_mul _) _, variance_const_mul,
      hvar_Z, hω_sq, one_mul]
  · rw [hU_eq, hV_eq, pearsonCorr_affine hX₁ hZ (mul_ne_zero ha.ne' hω_ne) hω_ne,
      show ((a₁ₑ / a₂ₑ) * ω) * ω = a₁ₑ / a₂ₑ from by linear_combination (a₁ₑ / a₂ₑ) * hω_sq,
      Real.sign_of_pos ha, one_mul]

/-- Counterexample refuting the literal `σ₁₂` standard-deviation formula in Corollary 1 (Eq. (31),
line 361) on a standard bivariate Gaussian space satisfying all standing hypotheses. -/
theorem canaryPerfectCorr_literal_sigma12_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (m₁ : MeasurableSpace (ℝ × ℝ)) (_ : m₁ ≤ Prod.instMeasurableSpace)
      (X₁ Y Z X₂ : ℝ × ℝ → ℝ) (a₁ₑ a₁₂ a₂ₑ σ₁ₑ σ₁₂ σ₂ₑ K ω : ℝ),
      0 < a₂ₑ ∧ 0 < σ₁ₑ ∧ 0 < σ₁₂ ∧ 0 < σ₂ₑ ∧ 0 < a₁ₑ / a₂ₑ ∧ (ω = 1 ∨ ω = -1) ∧
      MemLp X₁ 2 P ∧ MemLp Y 2 P ∧ MemLp X₂ 2 P ∧
      Var[X₁; P] = σ₁ₑ ^ 2 ∧ Var[Y; P] = σ₁₂ ^ 2 ∧ Var[Z; P] = σ₂ₑ ^ 2 ∧
      (Z =ᵐ[P] fun p ↦ (a₁ₑ / a₂ₑ) * X₁ p - (a₁₂ / a₂ₑ) * Y p) ∧
      (Z =ᵐ[P] P[X₂ | m₁]) ∧ 0 < Var[X₂; P] ∧ 0 < Var[Z; P] ∧ pearsonCorr X₂ Z P = 1 ∧
      Var[fun p ↦ ω * (Z p - K); P] = 5 ∧ σ₁₂ ^ 2 = 1 ∧
      Var[fun p ↦ ω * (Z p - K); P] ≠ σ₁₂ ^ 2 := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let X₁ : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let Z : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 - p.2
  have hX₁_mem : MemLp X₁ 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
  have hY_mem : MemLp Y 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
  have hZ_mem : MemLp Z 2 P := (hX₁_mem.const_mul 2).sub hY_mem
  have hvar_X₁ : Var[X₁; P] = 1 ^ 2 := by
    rw [measurePreserving_fst.hasLaw.variance_eq, variance_id_gaussianReal]; norm_num
  have hvar_Y : Var[Y; P] = 1 ^ 2 := by
    rw [measurePreserving_snd.hasLaw.variance_eq, variance_id_gaussianReal]; norm_num
  have hcorr_XY : pearsonCorr X₁ Y P = 0 :=
    (indepFun_prod measurable_id measurable_id).pearsonCorr_eq_zero hX₁_mem hY_mem
  have hZ_eq : Z =ᵐ[P] fun p ↦ (2 / 1) * X₁ p - (1 / 1) * Y p :=
    ae_of_all P fun p ↦ by simp [Z, X₁, Y]
  have hvar_Z_num : Var[Z; P] = 5 := by
    rw [canaryMidcurve_variance_eq P one_ne_zero zero_le_one zero_le_one hX₁_mem hY_mem
      hvar_X₁ hvar_Y hZ_eq, hcorr_XY]; norm_num
  have hvar_Z_sq : Var[Z; P] = (√5) ^ 2 := by rw [hvar_Z_num, Real.sq_sqrt (by norm_num)]
  have hmart : Z =ᵐ[P] P[Z | Prod.instMeasurableSpace] := EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable le_rfl (by dsimp [Z]; fun_prop : StronglyMeasurable Z)
      (hZ_mem.integrable one_le_two)).symm
  have hvar_Z_pos : 0 < Var[Z; P] := by linarith
  have hvar_V : Var[fun p ↦ (1 : ℝ) * (Z p - 0); P] = 5 := by simpa using hvar_Z_num
  refine ⟨P, inferInstance, Prod.instMeasurableSpace, le_rfl, X₁, Y, Z, Z, 2, 1, 1, 1, 1, √5, 0,
    1, one_pos, one_pos, one_pos, Real.sqrt_pos.mpr (by norm_num), by norm_num, Or.inl rfl,
    hX₁_mem, hY_mem, hZ_mem, hvar_X₁, hvar_Y, hvar_Z_sq, hZ_eq, hmart, hvar_Z_pos, hvar_Z_pos,
    pearsonCorr_self hZ_mem hvar_Z_pos, hvar_V, by norm_num, by linarith⟩

private lemma map_add_const_mul_volume (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (volume : Measure ℝ).map (fun x : ℝ ↦ μ + σ * x) = ENNReal.ofReal σ⁻¹ • volume := by
  have hmul : (volume : Measure ℝ).map (fun x : ℝ ↦ σ * x) =
      ENNReal.ofReal σ⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hσ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hσ.ne'
  rw [show (fun x : ℝ ↦ μ + σ * x) = (fun t : ℝ ↦ μ + t) ∘ (fun x : ℝ ↦ σ * x) from rfl,
    ← Measure.map_map (measurable_const_add μ) (measurable_const_mul σ), hmul,
    Measure.map_smul _ (measurable_const_add μ).aemeasurable, map_add_left_eq_self]

private lemma bivariateStdNormal_map_affine (μ₁ μ₂ : ℝ) {σ₁ σ₂ ρ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (bivariateStdNormal ρ).map (fun p : ℝ × ℝ ↦ (μ₁ + σ₁ * p.1, μ₂ + σ₂ * p.2)) =
      volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ q.1 q.2) := by
  rw [bivariateStdGaussian_eq_withDensity hρ]
  let T : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x ↦ μ₁ + σ₁ * x) (fun y ↦ μ₂ + σ₂ * y)
  let Tinv : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x ↦ (x - μ₁) / σ₁) (fun y ↦ (y - μ₂) / σ₂)
  have hT_meas : Measurable T := by dsimp [T]; fun_prop
  have hTinv_meas : Measurable Tinv := by dsimp [Tinv]; fun_prop
  have hT_map : (volume : Measure (ℝ × ℝ)).map T = ENNReal.ofReal (σ₁ * σ₂)⁻¹ • volume := by
    dsimp only [T]
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop),
      map_add_const_mul_volume μ₁ hσ₁, map_add_const_mul_volume μ₂ hσ₂,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_pos.mpr hσ₁).le, ← mul_inv]
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (bivariateStdGaussianPDF p.1 p.2 ρ)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_bivariateStdGaussianPDF ρ)
  have hT_inv : ∀ p : ℝ × ℝ, Tinv (T p) = p := fun p ↦ by
    ext <;> simp [T, Tinv, hσ₁.ne', hσ₂.ne']
  refine Measure.ext fun S hS ↦ ?_
  change ((volume.withDensity f).map T) S = _
  rw [Measure.map_apply hT_meas hS, withDensity_apply _ (hT_meas hS), withDensity_apply _ hS]
  have hstep1 : ∫⁻ p in T ⁻¹' S, f p = ∫⁻ q in S, (f ∘ Tinv) q ∂(volume.map T) := by
    rw [setLIntegral_map hS (hf_meas.comp hTinv_meas) hT_meas]
    exact setLIntegral_congr_fun (hT_meas hS) fun p _ ↦ by simp [hT_inv p]
  rw [hstep1, hT_map, setLIntegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (hf_meas.comp hTinv_meas)]
  exact setLIntegral_congr_fun hS fun q _ ↦ by
    dsimp only [f, Function.comp_apply, Tinv]
    rw [bivariateGaussianPDF_def, div_eq_mul_inv,
      ENNReal.ofReal_mul (bivariateStdGaussianPDF_nonneg _ _ ρ), mul_comm]; rfl

/-- Joint continuous Gaussian non-vacuity witness showing that all standing hypotheses of
the conditional Bachelier reduction, Theorem 5, and Theorem 6 hold simultaneously. -/
theorem canary_gaussian_nonvacuity :
    ∃ (P : Measure (ℝ × ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (m₁ : MeasurableSpace (ℝ × ℝ × ℝ)) (_ : m₁ ≤ Prod.instMeasurableSpace)
      (X₁ Y Z X₂ ratio₁ : ℝ × ℝ × ℝ → ℝ) (a₁ₑ a₁₂ a₂ₑ μ₁ μ₂ σ₁ₑ σ₁₂ σ_Z σ_X2 ρ : ℝ)
      (hσ_Z : 0 < σ_Z) (hσ_ZX2 : σ_Z < σ_X2),
      0 < a₂ₑ ∧ 0 < σ₁ₑ ∧ 0 ≤ σ₁₂ ∧ |ρ| < 1 ∧ (ratio₁ =ᵐ[P] fun _ ↦ a₁ₑ / a₂ₑ) ∧
      Measurable[m₁] Z ∧ Measurable[Prod.instMeasurableSpace] X₂ ∧
      Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) inferInstance) m₁ P ∧
      HasLaw (fun y ↦ X₂ y - Z y) (gaussianReal 0 ⟨σ_X2 ^ 2 - σ_Z ^ 2, by nlinarith⟩) P ∧
      MemLp X₁ 2 P ∧ MemLp Y 2 P ∧ MemLp X₂ 2 P ∧ (Z =ᵐ[P] P[X₂ | m₁]) ∧
      (Z =ᵐ[P] fun y ↦ (a₁ₑ / a₂ₑ) * X₁ y - (a₁₂ / a₂ₑ) * Y y) ∧
      Var[X₁; P] = σ₁ₑ ^ 2 ∧ Var[Y; P] = σ₁₂ ^ 2 ∧
      Var[Z; P] = σ_Z ^ 2 ∧ Var[X₂; P] = σ_X2 ^ 2 ∧ pearsonCorr X₁ Z P = ρ ∧
      HasLaw (fun y ↦ (X₁ y, Z y)) (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ₁ μ₂ σ₁ₑ σ_Z ρ q.1 q.2)) P ∧
      (∀ ω K : ℝ, Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P) := by
  let N01 : Measure ℝ := gaussianReal 0 1
  let P₂ : Measure (ℝ × ℝ) := N01.prod N01
  let P : Measure (ℝ × ℝ × ℝ) := N01.prod P₂
  let X₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1
  let Y : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
  let R_res : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
  let Z : ℝ × ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 - p.2.1
  let X₂ : ℝ × ℝ × ℝ → ℝ := fun p ↦ Z p + R_res p
  have hY_mp : MeasurePreserving Y P N01 := measurePreserving_fst.comp measurePreserving_snd
  have hR_mp : MeasurePreserving R_res P N01 := measurePreserving_snd.comp measurePreserving_snd
  have hm₁₂ : MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) P P₂ :=
    (measurePreserving_fst : MeasurePreserving Prod.fst (P₂.prod N01) P₂).comp
      (measurePreserving_prodAssoc N01 N01 N01).symm
  have hX₁_mem : MemLp X₁ 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
  have hY_mem : MemLp Y 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hY_mp
  have hR_mem : MemLp R_res 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hR_mp
  have hZ_mem : MemLp Z 2 P := (hX₁_mem.const_mul 2).sub hY_mem
  have hX₂_mem : MemLp X₂ 2 P := hZ_mem.add hR_mem
  have hX₂_meas : Measurable X₂ := by dsimp [X₂, Z, R_res]; fun_prop
  have hR_meas : Measurable R_res := measurable_snd.comp measurable_snd
  have hX₂_sw_int : ∀ ω K : ℝ, Integrable (fun y ↦ swaptionPayoff ω K (X₂ y)) P :=
    fun ω K ↦ integrable_swaptionPayoff_of_memLp_two P hX₂_mem ω K
  have hind_fun : IndepFun R_res (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hR_mp.map_eq,
      hm₁₂.map_eq, ← Measure.prod_swap, ← (measurePreserving_prodAssoc N01 N01 N01).symm.map_eq,
      Measure.map_map measurable_swap MeasurableEquiv.prodAssoc.symm.measurable]
    rfl
  have hres_eq : (fun y ↦ X₂ y - Z y) = R_res := by ext p; simp [X₂]
  have hsq5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlaw_res : HasLaw (fun y ↦ X₂ y - Z y)
      (gaussianReal 0 ⟨(√6) ^ 2 - (√5) ^ 2, by norm_num [hsq5, hsq6]⟩) P := by
    rw [hres_eq, show (⟨(√6) ^ 2 - (√5) ^ 2, by norm_num [hsq5, hsq6]⟩ : ℝ≥0) = 1 from by
      ext; norm_num [hsq5, hsq6]]
    exact hR_mp.hasLaw
  have hvar_N01 : ∀ {U : ℝ × ℝ × ℝ → ℝ}, MeasurePreserving U P N01 → Var[U; P] = 1 := fun hU ↦ by
    rw [hU.hasLaw.variance_eq, variance_id_gaussianReal]; norm_num
  have hvar_X₁ : Var[X₁; P] = 1 ^ 2 := by simpa using hvar_N01 measurePreserving_fst
  have hvar_Y : Var[Y; P] = 1 ^ 2 := by simpa using hvar_N01 hY_mp
  have hvar_R : Var[R_res; P] = 1 := hvar_N01 hR_mp
  have hcorr_XY : pearsonCorr X₁ Y P = 0 :=
    (indepFun_prod measurable_id measurable_fst).pearsonCorr_eq_zero hX₁_mem hY_mem
  have hZ_eq : Z =ᵐ[P] fun p ↦ (2 / 1) * X₁ p - (1 / 1) * Y p :=
    ae_of_all P fun p ↦ by simp [Z, X₁, Y]
  have hvar_Z : Var[Z; P] = (√5) ^ 2 := by
    rw [canaryMidcurve_variance_eq P one_ne_zero zero_le_one zero_le_one hX₁_mem hY_mem
      hvar_X₁ hvar_Y hZ_eq, hcorr_XY, hsq5]; norm_num
  have hZR_indep : Z ⟂ᵢ[P] R_res := by
    simpa [Function.comp_def, Z, R_res] using (hind_fun.symm).comp
      ((measurable_const_mul 2).comp measurable_fst |>.sub measurable_snd) measurable_id
  have hvar_X₂ : Var[X₂; P] = (√6) ^ 2 := by
    rw [show X₂ = Z + R_res from rfl, variance_add hZ_mem hR_mem, hvar_Z, hvar_R,
      hZR_indep.covariance_eq_zero hZ_mem hR_mem, hsq5, hsq6]; norm_num
  have hρ_lt : |2 / √5| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcorr_XZ : pearsonCorr X₁ Z P = 2 / √5 := by
    have hden_pos : 0 < (2 : ℝ) ^ 2 * 1 ^ 2 -
        2 * 2 * 1 * pearsonCorr X₁ Y P * 1 * 1 + 1 ^ 2 * 1 ^ 2 := by rw [hcorr_XY]; norm_num
    rw [canaryMidcurve_corr_eq P one_pos one_pos zero_le_one hX₁_mem hY_mem
      hvar_X₁ hvar_Y hZ_eq hden_pos, hcorr_XY]; norm_num
  have hlaw_XZ : HasLaw (fun p ↦ (X₁ p, Z p))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF 0 0 1 (√5) (2 / √5) q.1 q.2)) P := by
    have hP₂_neg : P₂.map (fun q : ℝ × ℝ ↦ (q.1, -q.2)) = P₂ := by
      rw [show (fun q : ℝ × ℝ ↦ (q.1, -q.2)) = Prod.map id (-·) from rfl,
        ← Measure.map_prod_map N01 N01 measurable_id measurable_neg, Measure.map_id]
      simp [N01, gaussianReal_map_neg]; rfl
    have hsqrt_1m : √(1 - (2 / √5) ^ 2) = 1 / √5 := by
      rw [show (1 - (2 / √5) ^ 2 : ℝ) = 1 / 5 from by field_simp [hsq5]; nlinarith,
        Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hcomp_eq : (fun p : ℝ × ℝ × ℝ ↦ (X₁ p, Z p)) =
        (fun r : ℝ × ℝ ↦ (0 + 1 * r.1, 0 + √5 * r.2)) ∘
          (fun q : ℝ × ℝ ↦ (q.1, (2 / √5) * q.1 + √(1 - (2 / √5) ^ 2) * q.2)) ∘
          (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ∘ (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) := by
      ext p
      · simp [X₁]
      · simp only [Function.comp_apply, Z, zero_add, hsqrt_1m]
        have h5ne : √5 ≠ 0 := by positivity
        field_simp; ring
    have hXZ_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ (X₁ p, Z p)) := by dsimp [X₁, Z]; fun_prop
    refine ⟨hXZ_m.aemeasurable, ?_⟩
    rw [hcomp_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      hm₁₂.map_eq, hP₂_neg, ← bivariateStdGaussian_eq_map_prod_gaussianReal hρ_lt.le,
      bivariateStdNormal_map_affine 0 0 one_pos (Real.sqrt_pos.mpr (by norm_num)) hρ_lt]
  let m₁ : MeasurableSpace (ℝ × ℝ × ℝ) :=
    MeasurableSpace.comap (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) Prod.instMeasurableSpace
  have hm₁ : m₁ ≤ Prod.instMeasurableSpace :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le
  have hZ_meas : Measurable[m₁] Z :=
    (by fun_prop : Measurable (fun q : ℝ × ℝ ↦ 2 * q.1 - q.2)).comp
      (Measurable.of_comap_le le_rfl)
  have hind_R : Indep (MeasurableSpace.comap R_res Real.measurableSpace) m₁ P :=
    (IndepFun_iff_Indep _ _ P).mp hind_fun
  have hind : Indep (MeasurableSpace.comap (fun y ↦ X₂ y - Z y) Real.measurableSpace) m₁ P :=
    hres_eq ▸ hind_R
  have hmart : Z =ᵐ[P] @condExp (ℝ × ℝ × ℝ) ℝ m₁ Prod.instMeasurableSpace _ _ P X₂ := by
    have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hm₁ hZ_meas hR_meas hind_R
      (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ q.1 + q.2)).stronglyMeasurable
      (hX₂_mem.integrable one_le_two)
    rw [hR_mp.hasLaw.map_eq] at hcond
    refine (hcond.trans (ae_of_all P fun p ↦ ?_)).symm
    have hint_id : Integrable (fun y ↦ y) N01 := (memLp_id_gaussianReal 1).integrable le_rfl
    dsimp only; rw [integral_add (integrable_const (Z p)) hint_id, integral_const,
      probReal_univ, one_smul, show (∫ y : ℝ, y ∂N01) = 0 from integral_id_gaussianReal, add_zero]
  refine ⟨P, inferInstance, m₁, hm₁, X₁, Y, Z, X₂, fun _ ↦ 2 / 1, 2, 1, 1, 0, 0, 1, 1, √5, √6,
    2 / √5, Real.sqrt_pos.mpr (by norm_num), Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    one_pos, one_pos, zero_le_one, hρ_lt, EventuallyEq.rfl, hZ_meas, hX₂_meas, hind, hlaw_res,
    hX₁_mem, hY_mem, hX₂_mem, hmart, hZ_eq, hvar_X₁, hvar_Y, hvar_Z, hvar_X₂, hcorr_XZ, hlaw_XZ,
    hX₂_sw_int⟩

end

end Papers.arxiv_2510_15984
