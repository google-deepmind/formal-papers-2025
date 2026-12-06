module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_14605.Defs
public import Papers.arxiv_2504_14605.EntropyModulated
public import Papers.arxiv_2504_14605.SpectralCharFun
public import Papers.arxiv_2504_14605.TypeIII
public import Papers.arxiv_2504_14605.UniformODEs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Counterexamples for Source Discrepancies

This file formalizes explicit counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`InformationTheory.IsProbabilityDensity`, `TauCeti.Probability.laplacePDFReal`,
`TauCeti.Probability.uniformPDFReal`, `TauCeti.Probability.uniformMeasure`,
`MeasureTheory.charFun`, `ProbabilityTheory.variance`, and `Real.binEntropy`) documenting the
smoothness, derivative, recursion, unnormalized spectral operator, Taylor expansion, and
exponential variance-rate discrepancies in Masoud Ataei and Xiaogang Wang, *Generalized
Derangetropy Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy*
27(6), 2025, 608). Every result is proved under standard Lean axioms.

## Main declarations

- **Smoothness counterexamples**: `isProbabilityDensity_laplacePDFReal_zero_one`,
  `memLp_laplacePDFReal_zero_one`, `not_differentiableAt_typeIDerangetropy_laplacePDFReal_zero`,
  `not_differentiableAt_typeIIDerangetropy_laplacePDFReal_zero`,
  `not_differentiableAt_typeIIIDerangetropy_laplacePDFReal_zero`,
  `not_contDiff_typeI_II_III_laplacePDFReal`,
  `not_differentiableAt_typeIDerangetropy_uniformPDFReal_zero`,
  `not_differentiableAt_typeIIDerangetropy_uniformPDFReal_zero`,
  `not_differentiableAt_deriv_typeIIIDerangetropy_uniformPDFReal_zero`, and
  `not_contDiff_two_typeIIIDerangetropy_uniformPDFReal`.
- **Derivative and recursion counterexamples**: `deriv_log_odds_eq_neg_inv`,
  `deriv_binEntropy_eq_log_odds`, `log_odds_and_binEntropy_deriv_ne_printed_at_half`,
  `deriv_typeIIDerangetropy_ne_printed_eq17_uniform_zero_one`,
  `isProbabilityDensity_uniformPDFReal_zero_two`, `realCdf_uniformPDFReal_zero_two_half`,
  `deriv_typeIIDerangetropy_ne_omitted_pdf_factor_uniform_zero_two`,
  `rightDeriv_typeIDerangetropy_uniformPDFReal_zero_ne_exp_one`, and
  `typeIIIDerangetropyIter_two_uniformPDFReal_ne_printed_at_half`.
- **Spectral hierarchy, Taylor expansion, variance rate, and Appendix B counterexamples**:
  `spectralShiftOp_sq_charFun_uniformMeasure_zero`,
  `not_exists_probMeasure_charFun_eq_spectralShiftOp_sq_uniformMeasure`,
  `unnormalized_spectral_hierarchy_stationary`, `symmetricQuarterThreeQuarterMeasure`,
  `stationary_symmetric_two_point_witness`,
  `not_exists_probMeasure_spectralShiftOp_sq_of_isProbabilityDensity`,
  `taylor_second_order_spectralShiftOp_discrepancy`,
  `integral_id_normalizedSpectralPDF_uniformPDFReal`,
  `inv_mul_cube_le_variance_normalizedSpectralPDF_uniform`,
  `not_variance_normalizedSpectralPDF_uniform_isBigO_exp`, and
  `appendixB_extra_half_cos_integral_uniform_ne_charFun`.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Sections 2.2 (line 190), 3.3 (line 331), and 4.2 (line 453) ($C^\infty(\mathbb{R})$
    regularity claims): `not_contDiff_typeI_II_III_laplacePDFReal`,
    `not_differentiableAt_typeIDerangetropy_uniformPDFReal_zero`,
    `not_differentiableAt_typeIIDerangetropy_uniformPDFReal_zero`,
    `not_contDiff_two_typeIIIDerangetropy_uniformPDFReal`.
  - Section 2.2, equation (14) (lines 267–269) (log-odds and binary entropy derivatives):
    `deriv_log_odds_eq_neg_inv`, `deriv_binEntropy_eq_log_odds`,
    `log_odds_and_binEntropy_deriv_ne_printed_at_half`.
  - Section 3.3, equation (17) (lines 332–335) (Type-II first derivative):
    `deriv_typeIIDerangetropy_ne_printed_eq17_uniform_zero_one`,
    `deriv_typeIIDerangetropy_ne_omitted_pdf_factor_uniform_zero_two`.
  - Section 3.3, Theorem 4 (line 388) (initial derivative symbol at $F(x) = 0$):
    `rightDeriv_typeIDerangetropy_uniformPDFReal_zero_ne_exp_one`.
  - Section 4.2 (line 474) (Type-III recursive iterate formula):
    `typeIIIDerangetropyIter_two_uniformPDFReal_ne_printed_at_half`.
  - Section 4.3, Theorem 8 and proof (lines 592–660) (unnormalized $\mathcal{T}$, Taylor
    coefficient, and exponential variance rate):
    `spectralShiftOp_sq_charFun_uniformMeasure_zero`,
    `not_exists_probMeasure_charFun_eq_spectralShiftOp_sq_uniformMeasure`,
    `unnormalized_spectral_hierarchy_stationary`, `stationary_symmetric_two_point_witness`,
    `not_exists_probMeasure_spectralShiftOp_sq_of_isProbabilityDensity`,
    `taylor_second_order_spectralShiftOp_discrepancy`,
    `inv_mul_cube_le_variance_normalizedSpectralPDF_uniform`,
    `not_variance_normalizedSpectralPDF_uniform_isBigO_exp`.
  - Appendix B (line 766) (intermediate cosine-modulated Fourier integral factor):
    `appendixB_extra_half_cos_integral_uniform_ne_charFun`.

## Formalization notes

- Sections 2.2 (line 190), 3.3 (line 331), and 4.2 (line 453) state that $\rho_f$, $\tau_f$,
  and $\nu_f$ lie in $C^\infty(\mathbb{R})$ for any absolutely continuous $L^2$ PDF $f$; on
  the everywhere-positive continuous $L^2$ Laplace $(0, 1)$ density all three fail to be
  differentiable at $0$, and on $\mathrm{Uniform}(0, 1)$ $\rho_f$ and $\tau_f$ fail to be
  differentiable at $0$ while $\nu_f \notin C^2(\mathbb{R})$.
- Section 2.2, equation (14) (lines 267–269) writes
  $(d/dz)\log((1-z)/z) = (d/dz)H_B(z) = 1/(z(1-z))$; the true derivatives are
  $-(z(1-z))^{-1}$ and $\log((1-z)/z)$.
- Section 3.3, equation (17) (lines 332–335) writes $\log(F/(1-F))$ for $\log((1-F)/F)$ and
  omits the factor $f(x)$ from the first two bracketed terms.
- Section 3.3, Theorem 4 (line 388) prints $(d\rho_f/dF)|_{F=0} = e$, whereas
  $(d\rho_f/dF)(0^+) = 24/e \ne e$ on $\mathrm{Uniform}(0, 1)$.
- Section 4.2 (line 474) prints $\tau_f^{(n-1)}(x)$ in place of $\nu_f^{(n-1)}(x)$.
- Section 4.3, Theorem 8 (lines 592–660) applies unnormalized $\mathcal{T}$ (which fails to
  preserve unit mass for any absolutely continuous initial PDF and forces stationarity on any
  probability-measure sequence), prints $\varphi(t) - \pi^2 \varphi''(t)$ for the second-order
  Taylor expansion $-2\pi^2 \varphi''(t)$, and claims $O(e^{-2\pi^2 n})$ variance decay
  whereas the normalized $\mathrm{Uniform}(0, 1)$ spectral densities satisfy
  $\mathrm{Var}(X_n) \ge 1/(8192 (n + 1)^3)$.
- Appendix B (line 766) prints an extra factor of $1/2$ before
  $\int e^{itx} \cos(2\pi F(x)) f(x)\,dx$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped Real ContDiff

namespace Papers.arxiv_2504_14605

/-! ### Smoothness Counterexamples on Laplace(0, 1) and Uniform(0, 1) -/

private lemma not_differentiableAt_of_derivWithin_ne {g : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (h1 : HasDerivWithinAt g d₁ (Set.Ici x) x)
    (h2 : HasDerivWithinAt g d₂ (Set.Iic x) x) (hne : d₁ ≠ d₂) :
    ¬ DifferentiableAt ℝ g x := by
  intro hd
  have e1 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)
  have e2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)
  exact hne ((h1.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
    (e1.trans (e2.symm.trans (h2.derivWithin (uniqueDiffWithinAt_Iic x)))))

private lemma not_differentiableAt_of_mul_differentiableAt {m f : ℝ → ℝ} {x₀ : ℝ}
    (hm : DifferentiableAt ℝ m x₀) (hm0 : m x₀ ≠ 0) (hf : ¬ DifferentiableAt ℝ f x₀) :
    ¬ DifferentiableAt ℝ (fun x ↦ m x * f x) x₀ := by
  intro hmf
  have hquot : DifferentiableAt ℝ (fun x ↦ (m x)⁻¹ * (m x * f x)) x₀ := (hm.inv hm0).mul hmf
  have hev : f =ᶠ[𝓝 x₀] fun x ↦ (m x)⁻¹ * (m x * f x) := by
    filter_upwards [hm.continuousAt.eventually_ne hm0] with x hx
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  exact hf (hquot.congr_of_eventuallyEq hev)

/-- The standard Laplace `(0, 1)` density `laplacePDFReal 0 1` is a valid probability density. -/
theorem isProbabilityDensity_laplacePDFReal_zero_one :
    IsProbabilityDensity (laplacePDFReal 0 1) :=
  isProbabilityDensity_iff.mpr ⟨laplacePDFReal_nonneg 0 1, integrable_laplacePDFReal 0 (b := 1),
    integral_laplacePDFReal zero_lt_one 0⟩

private lemma memLp_two_of_isProbabilityDensity_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    {M : ℝ} (hle : ∀ x, f x ≤ M) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.integrable.aestronglyMeasurable).mpr ?_
  refine (hf.integrable.const_mul M).mono' (hf.integrable.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hle x) (hf.nonneg x)

/-- The standard Laplace `(0, 1)` density `laplacePDFReal 0 1` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_laplacePDFReal_zero_one :
    MemLp (laplacePDFReal 0 1) 2 volume := by
  refine memLp_two_of_isProbabilityDensity_le isProbabilityDensity_laplacePDFReal_zero_one
    (M := 1 / 2) fun x ↦ ?_
  rw [laplacePDFReal_of_pos zero_lt_one 0 x]
  have hexp : Real.exp (-|x - 0| / 1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := abs_nonneg (x - 0); linarith)
  linarith

/-- The standard Laplace `(0, 1)` density `laplacePDFReal 0 1` is continuous on `ℝ`. -/
theorem continuous_laplacePDFReal_zero_one :
    Continuous (laplacePDFReal 0 1) := by
  have heq : laplacePDFReal 0 1 = fun x : ℝ ↦ (2 * (1 : ℝ))⁻¹ * Real.exp (-|x - 0| / 1) :=
    funext (laplacePDFReal_of_pos zero_lt_one 0)
  rw [heq]; fun_prop

/-- At `0`, the cumulative distribution function of `laplacePDFReal 0 1` equals `1 / 2`. -/
theorem realCdf_laplacePDFReal_zero_one_zero :
    realCdf (laplacePDFReal 0 1) 0 = 1 / 2 := by
  rw [realCdf_def, integral_laplacePDFReal_Iic zero_lt_one le_rfl]; norm_num

/-- The standard Laplace `(0, 1)` density is not differentiable at `0`. -/
theorem not_differentiableAt_laplacePDFReal_zero_one_zero :
    ¬ DifferentiableAt ℝ (laplacePDFReal 0 1) 0 := by
  have hright : HasDerivWithinAt (laplacePDFReal 0 1) (-(1 / 2 : ℝ)) (Set.Ici 0) 0 := by
    have h0 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x)) (-(1 / 2 : ℝ)) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).neg.exp).const_mul (1 / 2 : ℝ) using 1; norm_num
    refine h0.hasDerivWithinAt.congr (fun x hx ↦ ?_)
      (by rw [laplacePDFReal_of_pos zero_lt_one 0 0]; norm_num)
    rw [laplacePDFReal_of_pos zero_lt_one 0 x, sub_zero, abs_of_nonneg hx, div_one]; norm_num
  have hleft : HasDerivWithinAt (laplacePDFReal 0 1) (1 / 2 : ℝ) (Set.Iic 0) 0 := by
    have h0 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp x) (1 / 2 : ℝ) 0 := by
      convert (Real.hasDerivAt_exp (0 : ℝ)).const_mul (1 / 2 : ℝ) using 1; norm_num
    refine h0.hasDerivWithinAt.congr (fun x hx ↦ ?_)
      (by rw [laplacePDFReal_of_pos zero_lt_one 0 0]; norm_num)
    rw [laplacePDFReal_of_pos zero_lt_one 0 x, sub_zero, abs_of_nonpos hx, div_one, neg_neg]
    norm_num
  exact not_differentiableAt_of_derivWithin_ne hright hleft (by norm_num)

private lemma hasDerivAt_realCdf_laplace_zero :
    HasDerivAt (realCdf (laplacePDFReal 0 1)) (1 / 2 : ℝ) 0 := by
  have h0 : laplacePDFReal 0 1 0 = 1 / 2 := by
    rw [laplacePDFReal_of_pos zero_lt_one 0 0]; norm_num
  have hd := hasDerivAt_realCdf (integrable_laplacePDFReal 0 (b := 1))
    (continuous_laplacePDFReal_zero_one.continuousAt (x := 0))
  rwa [h0] at hd

private lemma sin_pi_mul_half : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
  have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]

private lemma not_differentiableAt_laplace_mul_realCdf {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (1 / 2)) (hg0 : g (1 / 2) ≠ 0) :
    ¬ DifferentiableAt ℝ
      (fun x ↦ g (realCdf (laplacePDFReal 0 1) x) * laplacePDFReal 0 1 x) 0 := by
  have hF : DifferentiableAt ℝ (realCdf (laplacePDFReal 0 1)) 0 :=
    hasDerivAt_realCdf_laplace_zero.differentiableAt
  have hcomp : DifferentiableAt ℝ (fun x ↦ g (realCdf (laplacePDFReal 0 1) x)) 0 := by
    rw [← realCdf_laplacePDFReal_zero_one_zero] at hg
    exact hg.comp 0 hF
  have hne : g (realCdf (laplacePDFReal 0 1) 0) ≠ 0 := by
    rwa [realCdf_laplacePDFReal_zero_one_zero]
  exact not_differentiableAt_of_mul_differentiableAt hcomp hne
    not_differentiableAt_laplacePDFReal_zero_one_zero

/-- Type-I derangetropy of the everywhere-positive continuous $L^2(\mathbb{R})$ density
`laplacePDFReal 0 1` is not differentiable at `0`. -/
theorem not_differentiableAt_typeIDerangetropy_laplacePDFReal_zero :
    ¬ DifferentiableAt ℝ (typeIDerangetropy (laplacePDFReal 0 1)) 0 := by
  let g : ℝ → ℝ := fun z ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * z) *
    integratingFactorTypeI z
  have hcongr : typeIDerangetropy (laplacePDFReal 0 1) =
      fun x ↦ g (realCdf (laplacePDFReal 0 1) x) * laplacePDFReal 0 1 x := by
    ext x; dsimp only [g]; rw [typeIDerangetropy_def, integratingFactorTypeI_def]; ring
  rw [hcongr]
  have hmu : DifferentiableAt ℝ integratingFactorTypeI (1 / 2) :=
    (contDiffOn_integratingFactorTypeI.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hg : DifferentiableAt ℝ g (1 / 2) :=
    ((differentiableAt_const _).mul ((Real.differentiable_sin.differentiableAt).comp (1 / 2)
      ((differentiableAt_const _).mul (differentiableAt_id)))).mul hmu
  have hg0 : g (1 / 2) ≠ 0 := by
    dsimp only [g]
    have hmu_pos : 0 < integratingFactorTypeI (1 / 2 : ℝ) :=
      integratingFactorTypeI_pos_on_Ioo (by norm_num) (by norm_num)
    rw [sin_pi_mul_half]; positivity
  exact not_differentiableAt_laplace_mul_realCdf hg hg0

/-- Type-II derangetropy of the everywhere-positive continuous $L^2(\mathbb{R})$ density
`laplacePDFReal 0 1` is not differentiable at `0`. -/
theorem not_differentiableAt_typeIIDerangetropy_laplacePDFReal_zero :
    ¬ DifferentiableAt ℝ (typeIIDerangetropy (laplacePDFReal 0 1)) 0 := by
  let g : ℝ → ℝ := fun z ↦ (Real.exp 1 / Real.pi) * Real.sin (Real.pi * z) *
    integratingFactorTypeII z
  have hcongr : typeIIDerangetropy (laplacePDFReal 0 1) =
      fun x ↦ g (realCdf (laplacePDFReal 0 1) x) * laplacePDFReal 0 1 x := by
    ext x; dsimp only [g]
    rw [typeIIDerangetropy_def, integratingFactorTypeII_def, div_eq_mul_inv]; ring
  rw [hcongr]
  have hmu : DifferentiableAt ℝ integratingFactorTypeII (1 / 2) :=
    (contDiffOn_integratingFactorTypeII.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hg : DifferentiableAt ℝ g (1 / 2) :=
    ((differentiableAt_const _).mul ((Real.differentiable_sin.differentiableAt).comp (1 / 2)
      ((differentiableAt_const _).mul (differentiableAt_id)))).mul hmu
  have hg0 : g (1 / 2) ≠ 0 := by
    dsimp only [g]
    have hmu_pos : 0 < integratingFactorTypeII (1 / 2 : ℝ) :=
      integratingFactorTypeII_pos_on_Ioo (by norm_num) (by norm_num)
    rw [sin_pi_mul_half]; positivity
  exact not_differentiableAt_laplace_mul_realCdf hg hg0

/-- Type-III derangetropy of the everywhere-positive continuous $L^2(\mathbb{R})$ density
`laplacePDFReal 0 1` is not differentiable at `0`. -/
theorem not_differentiableAt_typeIIIDerangetropy_laplacePDFReal_zero :
    ¬ DifferentiableAt ℝ (typeIIIDerangetropy (laplacePDFReal 0 1)) 0 := by
  let g : ℝ → ℝ := fun z ↦ 2 * Real.sin (Real.pi * z) ^ 2
  have hcongr : typeIIIDerangetropy (laplacePDFReal 0 1) =
      fun x ↦ g (realCdf (laplacePDFReal 0 1) x) * laplacePDFReal 0 1 x := by
    ext x; rw [typeIIIDerangetropy_def]
  rw [hcongr]
  have hg : DifferentiableAt ℝ g (1 / 2) :=
    (differentiableAt_const _).mul (((Real.differentiable_sin.differentiableAt).comp (1 / 2)
      ((differentiableAt_const _).mul differentiableAt_id)).pow 2)
  have hg0 : g (1 / 2) ≠ 0 := by
    dsimp only [g]; rw [sin_pi_mul_half]; norm_num
  exact not_differentiableAt_laplace_mul_realCdf hg hg0

/-- None of the three derangetropy functionals applied to `laplacePDFReal 0 1` belongs to
$C^\infty(\mathbb{R})$. -/
theorem not_contDiff_typeI_II_III_laplacePDFReal :
    ¬ ContDiff ℝ ∞ (typeIDerangetropy (laplacePDFReal 0 1)) ∧
      ¬ ContDiff ℝ ∞ (typeIIDerangetropy (laplacePDFReal 0 1)) ∧
      ¬ ContDiff ℝ ∞ (typeIIIDerangetropy (laplacePDFReal 0 1)) :=
  ⟨fun h ↦ not_differentiableAt_typeIDerangetropy_laplacePDFReal_zero
    ((h.differentiable (by simp)) 0),
   fun h ↦ not_differentiableAt_typeIIDerangetropy_laplacePDFReal_zero
    ((h.differentiable (by simp)) 0),
   fun h ↦ not_differentiableAt_typeIIIDerangetropy_laplacePDFReal_zero
    ((h.differentiable (by simp)) 0)⟩

/-- Type-I derangetropy of `uniformPDFReal 0 1` is not differentiable at the boundary `0`. -/
theorem not_differentiableAt_typeIDerangetropy_uniformPDFReal_zero :
    ¬ DifferentiableAt ℝ (typeIDerangetropy (uniformPDFReal 0 1)) 0 := by
  have hleft : HasDerivWithinAt (typeIDerangetropy (uniformPDFReal 0 1)) 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr (fun x hx ↦ ?_)
      typeIDerangetropy_uniformPDFReal_initial_values.1
    have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx h.1
    rw [typeIDerangetropy_def, uniformPDFReal_zero_one_of_notMem_Ioc hnot, mul_zero]
  exact not_differentiableAt_of_derivWithin_ne
    typeIDerangetropy_uniformPDFReal_initial_values.2.2.1 hleft (by positivity)

/-- Type-II derangetropy of `uniformPDFReal 0 1` is not differentiable at the boundary `0`. -/
theorem not_differentiableAt_typeIIDerangetropy_uniformPDFReal_zero :
    ¬ DifferentiableAt ℝ (typeIIDerangetropy (uniformPDFReal 0 1)) 0 := by
  have hleft : HasDerivWithinAt (typeIIDerangetropy (uniformPDFReal 0 1)) 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr (fun x hx ↦ ?_)
      typeIIDerangetropy_uniformPDFReal_initial_values.1
    have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx h.1
    rw [typeIIDerangetropy_def, uniformPDFReal_zero_one_of_notMem_Ioc hnot, mul_zero]
  exact not_differentiableAt_of_derivWithin_ne
    typeIIDerangetropy_uniformPDFReal_initial_values.2.2.1 hleft (Real.exp_ne_zero 1)

/-- The first derivative of Type-III derangetropy of `uniformPDFReal 0 1` is not differentiable
at the boundary `0`. -/
theorem not_differentiableAt_deriv_typeIIIDerangetropy_uniformPDFReal_zero :
    ¬ DifferentiableAt ℝ (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) 0 := by
  let ν := typeIIIDerangetropy (uniformPDFReal 0 1)
  have h0 : deriv ν 0 = 0 := typeIIIDerangetropy_uniformPDFReal_initial_values.2.2.1.deriv
  have hleft : HasDerivWithinAt (deriv ν) 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr (fun x hx ↦ ?_) h0
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact h0
    · have hev : ν =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact typeIIIDerangetropy_uniformPDFReal_of_nonpos ht.le
      rw [hev.deriv_eq, deriv_const]
  exact not_differentiableAt_of_derivWithin_ne
    typeIIIDerangetropy_uniformPDFReal_initial_values.2.2.2.2.1 hleft (by positivity)

/-- Type-III derangetropy of `uniformPDFReal 0 1` does not belong to $C^2(\mathbb{R})$. -/
theorem not_contDiff_two_typeIIIDerangetropy_uniformPDFReal :
    ¬ ContDiff ℝ 2 (typeIIIDerangetropy (uniformPDFReal 0 1)) := by
  intro h2
  have h1 : ContDiff ℝ 1 (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) :=
    (contDiff_succ_iff_deriv.mp h2).2.2
  exact not_differentiableAt_deriv_typeIIIDerangetropy_uniformPDFReal_zero
    ((h1.differentiable one_ne_zero) 0)

/-! ### Log-Odds, Binary Entropy, Type-II Derivative, and Initial/Recursive Formulas -/

/-- On `(0, 1)`, the derivative of the log-odds function $z \mapsto \log((1 - z) / z)$ equals
$-(z(1 - z))^{-1}$. -/
theorem deriv_log_odds_eq_neg_inv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    deriv (fun p : ℝ ↦ Real.log ((1 - p) / p)) z = -(1 / (z * (1 - z))) := by
  rw [(hasDerivAt_log_one_sub_div hz0 hz1).deriv, one_div]

/-- On `(0, 1)`, the derivative of binary Shannon entropy `Real.binEntropy` equals the log-odds
$\log((1 - z) / z)$. -/
theorem deriv_binEntropy_eq_log_odds {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    deriv Real.binEntropy z = Real.log ((1 - z) / z) := by
  have hcongr : Real.binEntropy = fun p : ℝ ↦ Real.negMulLog p + Real.negMulLog (1 - p) :=
    funext Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub
  rw [hcongr]
  have h1 : HasDerivAt Real.negMulLog (-Real.log z - 1) z := Real.hasDerivAt_negMulLog hz0.ne'
  have hsub : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
  have h2 : HasDerivAt (fun p : ℝ ↦ Real.negMulLog (1 - p))
      ((-Real.log (1 - z) - 1) * (-1)) z :=
    (Real.hasDerivAt_negMulLog (sub_pos.mpr hz1).ne').comp z hsub
  rw [(h1.fun_add h2).deriv, Real.log_div (sub_pos.mpr hz1).ne' hz0.ne']
  ring

/-- At `z = 1 / 2`, the derivatives of `p ↦ Real.log ((1 - p) / p)` (`-4`) and `Real.binEntropy`
(`0`) both differ from `1 / (z * (1 - z))` (`4`). -/
theorem log_odds_and_binEntropy_deriv_ne_printed_at_half :
    deriv (fun p : ℝ ↦ Real.log ((1 - p) / p)) (1 / 2) ≠
        1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) ∧
      deriv Real.binEntropy (1 / 2) ≠ 1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
  rw [deriv_log_odds_eq_neg_inv (by norm_num) (by norm_num),
    deriv_binEntropy_eq_log_odds (by norm_num) (by norm_num)]
  norm_num

/-- For `uniformPDFReal 0 1` at `x = 1 / 4`, the true derivative of Type-II derangetropy differs
from the printed expression with `log (F / (1 - F))`. -/
theorem deriv_typeIIDerangetropy_ne_printed_eq17_uniform_zero_one :
    deriv (typeIIDerangetropy (uniformPDFReal 0 1)) (1 / 4) ≠
      typeIIDerangetropy (uniformPDFReal 0 1) (1 / 4) *
        (Real.pi * Real.cot (Real.pi * realCdf (uniformPDFReal 0 1) (1 / 4)) +
          Real.log (realCdf (uniformPDFReal 0 1) (1 / 4) /
            (1 - realCdf (uniformPDFReal 0 1) (1 / 4))) +
          deriv (uniformPDFReal 0 1) (1 / 4) / uniformPDFReal 0 1 (1 / 4)) := by
  have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF_ev : realCdf (uniformPDFReal 0 1) =ᶠ[𝓝 (1 / 4)] id := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact realCdf_uniformPDFReal_of_mem_Icc ht.1.le ht.2.le
  have hf_ev : uniformPDFReal 0 1 =ᶠ[𝓝 (1 / 4)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact uniformPDFReal_zero_one_of_mem_Ioo ht
  have hf_val : uniformPDFReal 0 1 (1 / 4) = 1 := uniformPDFReal_zero_one_of_mem_Ioo hx
  have hF_val : realCdf (uniformPDFReal 0 1) (1 / 4) = 1 / 4 :=
    realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le
  have hdF : HasDerivAt (realCdf (uniformPDFReal 0 1)) (uniformPDFReal 0 1 (1 / 4)) (1 / 4) := by
    rw [hf_val]; exact (hasDerivAt_id (1 / 4 : ℝ)).congr_of_eventuallyEq hF_ev
  have hdf : HasDerivAt (uniformPDFReal 0 1) 0 (1 / 4) :=
    (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hf_ev
  have hd_tau := hasDerivAt_typeIIDerangetropy hdF hdf
    (by rw [hF_val]; norm_num) (by rw [hF_val]; norm_num) (by rw [hf_val]; norm_num)
  rw [hd_tau.deriv, hdf.deriv, hF_val, hf_val]
  have htau_pos : 0 < typeIIDerangetropy (uniformPDFReal 0 1) (1 / 4) := by
    rw [typeIIDerangetropy_def, hF_val, hf_val]
    have hsin : 0 < Real.sin (Real.pi * (1 / 4 : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hrpow : 0 < (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 - (1 / 4 : ℝ)) ^ (1 - (1 / 4 : ℝ)) :=
      rpow_self_mul_one_sub_pos (by norm_num) (by norm_num)
    positivity
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog1 : Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = Real.log 3 := by norm_num
  have hlog2 : Real.log ((1 / 4 : ℝ) / (1 - (1 / 4 : ℝ))) = -Real.log 3 := by
    have : (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) = 3⁻¹ := by norm_num
    rw [this, Real.log_inv]
  rw [hlog1, hlog2]
  intro heq
  have hcancel := mul_left_cancel₀ htau_pos.ne' heq
  linarith

/-- The uniform density `uniformPDFReal 0 2` on `(0, 2]` is a valid probability density. -/
theorem isProbabilityDensity_uniformPDFReal_zero_two :
    IsProbabilityDensity (uniformPDFReal 0 2) := by
  have hprob : IsProbabilityMeasure (uniformMeasure 0 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)
  have hmeas : pdfMeasure (uniformPDFReal 0 2) = uniformMeasure 0 2 := by
    rw [pdfMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; ext x; exact (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x).symm
  have hnn : ∀ x, 0 ≤ uniformPDFReal 0 2 x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
    · rw [uniformPDFReal_of_mem hx]; norm_num
    · rw [uniformPDFReal_of_notMem hx]
  have hwith : uniformMeasure 0 2 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformPDFReal 0 2 x)) := by
    rw [← hmeas, pdfMeasure_def]
  have hint : Integrable (uniformPDFReal 0 2) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hwith
      TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (ae_of_all _ hnn)
  have h1 : ∫ x, (1 : ℝ) ∂(uniformMeasure 0 2) = 1 := by simp
  rw [← hmeas, pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (ae_of_all _ hnn)] at h1
  exact isProbabilityDensity_iff.mpr ⟨hnn, hint, by simpa only [smul_eq_mul, mul_one] using h1⟩

/-- For `uniformPDFReal 0 2`, the cumulative distribution function at `1 / 2` equals `1 / 4`. -/
theorem realCdf_uniformPDFReal_zero_two_half :
    realCdf (uniformPDFReal 0 2) (1 / 2) = 1 / 4 := by
  have hmeas : pdfMeasure (uniformPDFReal 0 2) = uniformMeasure 0 2 := by
    rw [pdfMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; ext x; exact (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x).symm
  rw [← cdf_pdfMeasure_eq_realCdf isProbabilityDensity_uniformPDFReal_zero_two, hmeas,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- On `uniformPDFReal 0 2` at `x = 1 / 2` (where `f(1 / 2) = 1 / 2 ≠ 1`), omitting the chain-rule
factor `f(x)` yields a strictly different derivative even with corrected log-odds. -/
theorem deriv_typeIIDerangetropy_ne_omitted_pdf_factor_uniform_zero_two :
    deriv (typeIIDerangetropy (uniformPDFReal 0 2)) (1 / 2) ≠
      typeIIDerangetropy (uniformPDFReal 0 2) (1 / 2) *
        (Real.pi * Real.cot (Real.pi * realCdf (uniformPDFReal 0 2) (1 / 2)) +
          Real.log ((1 - realCdf (uniformPDFReal 0 2) (1 / 2)) /
            realCdf (uniformPDFReal 0 2) (1 / 2)) +
          deriv (uniformPDFReal 0 2) (1 / 2) / uniformPDFReal 0 2 (1 / 2)) := by
  have hf_half : uniformPDFReal 0 2 (1 / 2) = 1 / 2 := by
    rw [uniformPDFReal_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
  have hf_ev : uniformPDFReal 0 2 =ᶠ[𝓝 (1 / 2)] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2)] with t ht
    rw [uniformPDFReal_of_mem ⟨ht.1, ht.2.le⟩]; norm_num
  have hdf : HasDerivAt (uniformPDFReal 0 2) 0 (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq hf_ev
  have hdF : HasDerivAt (realCdf (uniformPDFReal 0 2)) (uniformPDFReal 0 2 (1 / 2)) (1 / 2) :=
    hasDerivAt_realCdf isProbabilityDensity_uniformPDFReal_zero_two.integrable
      (continuousAt_const.congr hf_ev.symm)
  have hF_val := realCdf_uniformPDFReal_zero_two_half
  have hd_tau := hasDerivAt_typeIIDerangetropy hdF hdf
    (by rw [hF_val]; norm_num) (by rw [hF_val]; norm_num) (by rw [hf_half]; norm_num)
  rw [hd_tau.deriv, hdf.deriv, hF_val, hf_half]
  have htau_pos : 0 < typeIIDerangetropy (uniformPDFReal 0 2) (1 / 2) := by
    rw [typeIIDerangetropy_def, hF_val, hf_half]
    have hsin : 0 < Real.sin (Real.pi * (1 / 4 : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hrpow : 0 < (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 - (1 / 4 : ℝ)) ^ (1 - (1 / 4 : ℝ)) :=
      rpow_self_mul_one_sub_pos (by norm_num) (by norm_num)
    positivity
  have hcot : Real.cot (Real.pi * (1 / 4 : ℝ)) = 1 := by
    have : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [this, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hlog : Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = Real.log 3 := by norm_num
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [hcot, hlog]
  intro heq
  have hcancel := mul_left_cancel₀ htau_pos.ne' heq
  linarith [Real.pi_pos]

/-- On `uniformPDFReal 0 1`, the right-hand derivative of Type-I derangetropy at `0` equals
`24 / Real.exp 1`, which is distinct from `Real.exp 1`. -/
theorem rightDeriv_typeIDerangetropy_uniformPDFReal_zero_ne_exp_one :
    HasDerivWithinAt (typeIDerangetropy (uniformPDFReal 0 1)) (24 / Real.exp 1) (Set.Ici 0) 0 ∧
      24 / Real.exp 1 ≠ Real.exp 1 := by
  refine ⟨typeIDerangetropy_uniformPDFReal_initial_values.2.2.1, fun heq ↦ ?_⟩
  have hmul : (24 : ℝ) = Real.exp 1 * Real.exp 1 := (div_eq_iff (Real.exp_pos 1).ne').mp heq
  nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]

/-- For `uniformPDFReal 0 1` at `n = 2` and `x = 1 / 2`, the second Type-III iterate equals `4`
whereas replacing `ν_f^{(1)}` by `τ_f^{(1)}` produces `4 * Real.exp 1 / Real.pi ≠ 4`. -/
theorem typeIIIDerangetropyIter_two_uniformPDFReal_ne_printed_at_half :
    typeIIIDerangetropyIter (uniformPDFReal 0 1) 2 (1 / 2) = 4 ∧
      2 * Real.sin (Real.pi *
          realCdf (typeIIIDerangetropyIter (uniformPDFReal 0 1) 1) (1 / 2)) ^ 2 *
          typeIIDerangetropyIter (uniformPDFReal 0 1) 1 (1 / 2) =
        4 * Real.exp 1 / Real.pi ∧
      typeIIIDerangetropyIter (uniformPDFReal 0 1) 2 (1 / 2) ≠
        2 * Real.sin (Real.pi *
            realCdf (typeIIIDerangetropyIter (uniformPDFReal 0 1) 1) (1 / 2)) ^ 2 *
          typeIIDerangetropyIter (uniformPDFReal 0 1) 1 (1 / 2) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsin_half : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  have hnu1 : typeIIIDerangetropyIter (uniformPDFReal 0 1) 1 (1 / 2) = 2 := by
    rw [typeIIIDerangetropyIter_succ, typeIIIDerangetropyIter_zero,
      typeIIIDerangetropy_uniformPDFReal_of_mem_Ioo hx, hsin_half]; norm_num
  have hG1 : realCdf (typeIIIDerangetropyIter (uniformPDFReal 0 1) 1) (1 / 2) = 1 / 2 := by
    rw [typeIIIDerangetropyIter_succ, typeIIIDerangetropyIter_zero,
      realCdf_typeIIIDerangetropy isProbabilityDensity_uniformPDFReal_zero_one,
      realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le]
    have h2pi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [h2pi, Real.sin_pi]; ring
  have hnu2 : typeIIIDerangetropyIter (uniformPDFReal 0 1) 2 (1 / 2) = 4 := by
    rw [typeIIIDerangetropyIter_succ_apply, hG1, hnu1, hsin_half]; norm_num
  have htau1 : typeIIDerangetropyIter (uniformPDFReal 0 1) 1 (1 / 2) =
      2 * Real.exp 1 / Real.pi := by
    rw [typeIIDerangetropyIter_succ, typeIIDerangetropyIter_zero, typeIIDerangetropy_def,
      realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le,
      uniformPDFReal_zero_one_of_mem_Ioo hx, hsin_half]
    have hrpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ)) = 1 / 2 := by
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
    rw [hrpow]; ring
  have hprinted :
      2 * Real.sin (Real.pi *
          realCdf (typeIIIDerangetropyIter (uniformPDFReal 0 1) 1) (1 / 2)) ^ 2 *
          typeIIDerangetropyIter (uniformPDFReal 0 1) 1 (1 / 2) =
        4 * Real.exp 1 / Real.pi := by
    rw [hG1, htau1, hsin_half]; ring
  refine ⟨hnu2, hprinted, ?_⟩
  rw [hnu2, hprinted]
  intro heq
  have hmul : 4 * Real.pi = 4 * Real.exp 1 := (eq_div_iff Real.pi_ne_zero).mp heq
  linarith [Real.exp_one_lt_three, Real.pi_gt_three]

/-! ### Spectral Operator Mass, Stationarity, Taylor Expansion, and Variance Rate -/

private lemma two_mul_sin_sq_eq_one_sub_cos (z : ℝ) :
    2 * Real.sin (Real.pi * z) ^ 2 = 1 - Real.cos (2 * Real.pi * z) := by
  rw [show 2 * Real.pi * z = 2 * (Real.pi * z) by ring, Real.cos_two_mul,
    ← Real.sin_sq_add_cos_sq (Real.pi * z)]; ring

private lemma hasDerivAt_spectral_sq_antideriv (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x - Real.sin (2 * Real.pi * x) / Real.pi +
        Real.sin (4 * Real.pi * x) / (8 * Real.pi))
      ((2 * Real.sin (Real.pi * t) ^ 2) ^ 2) t := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x) (3 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id' t).const_mul (3 / 2 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / Real.pi)
      (2 * Real.cos (2 * Real.pi * t)) t := by
    convert (((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).div_const Real.pi using 1
    field_simp [Real.pi_ne_zero]
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.sin (4 * Real.pi * x) / (8 * Real.pi))
      ((1 / 2 : ℝ) * Real.cos (4 * Real.pi * t)) t := by
    convert (((hasDerivAt_id' t).const_mul (4 * Real.pi)).sin).div_const (8 * Real.pi) using 1
    field_simp [Real.pi_ne_zero]; ring
  convert (hd1.fun_sub hd2).fun_add hd3 using 1
  have hcos4 : Real.cos (4 * Real.pi * t) = 2 * Real.cos (2 * Real.pi * t) ^ 2 - 1 := by
    have : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
    rw [this, Real.cos_two_mul]
  rw [two_mul_sin_sq_eq_one_sub_cos, hcos4]; ring

/-- Applying `spectralShiftOp` twice to `charFun (uniformMeasure 0 1)` evaluates to `3 / 2` at
`t = 0`. -/
theorem spectralShiftOp_sq_charFun_uniformMeasure_zero :
    (spectralShiftOp^[2] (charFun (uniformMeasure 0 1))) 0 = (3 / 2 : ℂ) := by
  rw [spectralShiftOp_iterate_charFun_zero (uniformMeasure 0 1) 2,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  have hcont : Continuous (fun x : ℝ ↦ (2 * Real.sin (Real.pi * x) ^ 2) ^ 2) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_spectral_sq_antideriv x) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  have hsin2 : Real.sin (2 * Real.pi * 1) = 0 := by
    have : (2 : ℝ) * Real.pi * 1 = (2 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  have hsin4 : Real.sin (4 * Real.pi * 1) = 0 := by
    have : (4 : ℝ) * Real.pi * 1 = (4 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hsin2, hsin4]; norm_num

/-- No probability measure on `ℝ` has characteristic function equal to
`spectralShiftOp^[2] (charFun (uniformMeasure 0 1))`. -/
theorem not_exists_probMeasure_charFun_eq_spectralShiftOp_sq_uniformMeasure :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      charFun μ = spectralShiftOp^[2] (charFun (uniformMeasure 0 1)) := by
  rintro ⟨μ, hprob, hcf⟩
  have h0 : charFun μ 0 = (spectralShiftOp^[2] (charFun (uniformMeasure 0 1))) 0 :=
    congr_fun hcf 0
  rw [charFun_zero, spectralShiftOp_sq_charFun_uniformMeasure_zero] at h0
  norm_num at h0

private lemma ae_two_mul_sin_sq_eq_one_of_prob_two_steps {μ₀ μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : charFun μ₁ = spectralShiftOp (charFun μ₀))
    (h2 : charFun μ₂ = spectralShiftOp (charFun μ₁)) :
    ∀ᵐ x ∂μ₀, 2 * Real.sin (Real.pi * x) ^ 2 = 1 := by
  have hm1 : ∫ x : ℝ, 2 * Real.sin (Real.pi * x) ^ 2 ∂μ₀ = 1 := by
    have h1' : (spectralShiftOp^[1] (charFun μ₀)) 0 = 1 := by
      simpa [charFun_zero] using (congr_fun h1 0).symm
    rw [spectralShiftOp_iterate_charFun_zero μ₀ 1] at h1'
    simpa only [pow_one, Complex.ofReal_eq_one] using h1'
  have hm2 : ∫ x : ℝ, (2 * Real.sin (Real.pi * x) ^ 2) ^ 2 ∂μ₀ = 1 := by
    have h2' : (spectralShiftOp^[2] (charFun μ₀)) 0 = 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, ← h1]
      simpa [charFun_zero] using (congr_fun h2 0).symm
    rw [spectralShiftOp_iterate_charFun_zero μ₀ 2] at h2'
    exact Complex.ofReal_eq_one.mp h2'
  let g : ℝ → ℝ := fun x ↦ 2 * Real.sin (Real.pi * x) ^ 2
  have hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ 2 := fun x ↦
    ⟨mul_nonneg (by norm_num) (sq_nonneg _),
     by dsimp only [g]; linarith [Real.sin_sq_le_one (Real.pi * x)]⟩
  have hg_int : Integrable g μ₀ :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop : Continuous g).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_bd x).1]; exact (hg_bd x).2)
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μ₀ :=
    (integrable_const (4 : ℝ)).mono'
      (by fun_prop : Continuous fun x ↦ g x ^ 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(hg_bd x).1, (hg_bd x).2])
  have hsq_int : Integrable (fun x ↦ (g x - 1) ^ 2) μ₀ := by
    have heq : (fun x ↦ (g x - 1) ^ 2) = fun x ↦ g x ^ 2 - 2 * g x + 1 := by ext x; ring
    rw [heq]; exact (hg2_int.sub (hg_int.const_mul 2)).add (integrable_const 1)
  have hsq_zero : ∫ x : ℝ, (g x - 1) ^ 2 ∂μ₀ = 0 := by
    calc ∫ x : ℝ, (g x - 1) ^ 2 ∂μ₀
        = ∫ x : ℝ, (g x ^ 2 - 2 * g x + 1) ∂μ₀ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      _ = (∫ x : ℝ, (g x ^ 2 - 2 * g x) ∂μ₀) + ∫ _ : ℝ, (1 : ℝ) ∂μ₀ :=
          integral_add (hg2_int.sub (hg_int.const_mul 2)) (integrable_const 1)
      _ = (∫ x : ℝ, g x ^ 2 ∂μ₀) - 2 * (∫ x : ℝ, g x ∂μ₀) + 1 := by
          rw [integral_sub hg2_int (hg_int.const_mul 2), integral_const_mul]; simp
      _ = 0 := by linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (g x - 1))
    hsq_int).mp hsq_zero
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Any sequence of probability measures on `ℝ` satisfying `charFun (μ (n + 1)) =
spectralShiftOp (charFun (μ n))` for all `n` is constant (`μ n = μ 0`). -/
theorem unnormalized_spectral_hierarchy_stationary {μ : ℕ → Measure ℝ}
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hstep : ∀ n, charFun (μ (n + 1)) = spectralShiftOp (charFun (μ n))) :
    (∀ n, charFun (μ n) = charFun (μ 0)) ∧ (∀ n, μ n = μ 0) := by
  have hae : ∀ᵐ x ∂(μ 0), 2 * Real.sin (Real.pi * x) ^ 2 = 1 :=
    ae_two_mul_sin_sq_eq_one_of_prob_two_steps (hstep 0) (hstep 1)
  have hcf : ∀ n, charFun (μ n) = charFun (μ 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep n, ih]
      ext t
      have hiter : spectralShiftOp (charFun (μ 0)) t =
          (spectralShiftOp^[1] (charFun (μ 0))) t := rfl
      rw [hiter, spectralShiftOp_iterate_charFun (μ 0) 1 t, charFun_apply_real]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [pow_one, hx]; simp [mul_comm]
  exact ⟨hcf, fun n ↦ Measure.ext_of_charFun (hcf n)⟩

/-- Symmetric two-point probability measure `(1 / 2) δ_{1/4} + (1 / 2) δ_{3/4}` on `ℝ`. -/
def symmetricQuarterThreeQuarterMeasure : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (1 / 4 : ℝ) +
    (1 / 2 : ENNReal) • Measure.dirac (3 / 4 : ℝ)

private lemma integral_symmetricQuarterThreeQuarterMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
    ∫ x : ℝ, g x ∂symmetricQuarterThreeQuarterMeasure =
      (1 / 2 : ℝ) • g (1 / 4) + (1 / 2 : ℝ) • g (3 / 4) := by
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac (1 / 4 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac (3 / 4 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [symmetricQuarterThreeQuarterMeasure, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

/-- The symmetric two-point measure `symmetricQuarterThreeQuarterMeasure` is a probability
measure fixed by `spectralShiftOp` on characteristic functions with nonzero variance `1 / 16`. -/
theorem stationary_symmetric_two_point_witness :
    IsProbabilityMeasure symmetricQuarterThreeQuarterMeasure ∧
      charFun symmetricQuarterThreeQuarterMeasure =
        spectralShiftOp (charFun symmetricQuarterThreeQuarterMeasure) ∧
      variance id symmetricQuarterThreeQuarterMeasure = 1 / 16 := by
  have hprob : IsProbabilityMeasure symmetricQuarterThreeQuarterMeasure := by
    refine ⟨?_⟩
    simp only [symmetricQuarterThreeQuarterMeasure, FunLike.coe_add, Pi.add_apply,
      smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hsin1 : 2 * Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 = 1 := by
    have : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin3 : 2 * Real.sin (Real.pi * (3 / 4 : ℝ)) ^ 2 = 1 := by
    have : Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfix : charFun symmetricQuarterThreeQuarterMeasure =
      spectralShiftOp (charFun symmetricQuarterThreeQuarterMeasure) := by
    ext t
    rw [spectralShiftOp_charFun symmetricQuarterThreeQuarterMeasure t, charFun_apply_real,
      integral_symmetricQuarterThreeQuarterMeasure, integral_symmetricQuarterThreeQuarterMeasure,
      hsin1, hsin3]
    simp [mul_comm]
  have hmean : ∫ x : ℝ, x ∂symmetricQuarterThreeQuarterMeasure = 1 / 2 := by
    rw [integral_symmetricQuarterThreeQuarterMeasure]; norm_num
  have hvar : variance id symmetricQuarterThreeQuarterMeasure = 1 / 16 := by
    rw [variance_eq_integral aemeasurable_id]
    dsimp only [id_eq]
    rw [hmean, integral_symmetricQuarterThreeQuarterMeasure]; norm_num
  exact ⟨hprob, hfix, hvar⟩

/-- No valid probability density `f₀` admits two consecutive probability measures whose
characteristic functions evolve via the unnormalized operator `spectralShiftOp`. -/
theorem not_exists_probMeasure_spectralShiftOp_sq_of_isProbabilityDensity {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) :
    ¬ ∃ (μ₁ μ₂ : Measure ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      charFun μ₁ = spectralShiftOp (charFun (pdfMeasure f₀)) ∧
      charFun μ₂ = spectralShiftOp (charFun μ₁) := by
  rintro ⟨μ₁, μ₂, hprob1, hprob2, h1, h2⟩
  have hprob0 : IsProbabilityMeasure (pdfMeasure f₀) := isProbabilityMeasure_pdfMeasure hf₀
  have hae := ae_two_mul_sin_sq_eq_one_of_prob_two_steps h1 h2
  let S : Set ℝ := {x : ℝ | 2 * Real.sin (Real.pi * x) ^ 2 = 1}
  have hsub : S ⊆ Set.range (fun k : ℤ ↦ (2 * (k : ℝ) + 1) / 4) := by
    intro x hx
    have hx' : 2 * Real.sin (Real.pi * x) ^ 2 = 1 := hx
    have hcos : Real.cos (2 * Real.pi * x) = 0 := by
      have h2 := two_mul_sin_sq_eq_one_sub_cos x
      linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    refine ⟨k, ?_⟩
    have hmul : 2 * Real.pi * x = ((2 * (k : ℝ) + 1) / 4) * (2 * Real.pi) := by
      calc 2 * Real.pi * x = (2 * (k : ℝ) + 1) * Real.pi / 2 := hk
        _ = ((2 * (k : ℝ) + 1) / 4) * (2 * Real.pi) := by ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
  have hS_vol : volume S = 0 := ((Set.countable_range _).mono hsub).measure_zero volume
  have hS_pdf : pdfMeasure f₀ S = 0 := by
    rw [pdfMeasure_def, withDensity_apply' _ S]
    exact setLIntegral_measure_zero S (fun x ↦ ENNReal.ofReal (f₀ x)) hS_vol
  have hSc_pdf : pdfMeasure f₀ Sᶜ = 0 := ae_iff.mp hae
  have huniv : pdfMeasure f₀ Set.univ = 0 := by
    rw [← Set.union_compl_self S]
    exact le_antisymm ((measure_union_le S Sᶜ).trans (by rw [hS_pdf, hSc_pdf]; simp))
      (by positivity)
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- Second-order Taylor expansion of `φ(t) - (1 / 2) [φ(t + 2π) + φ(t - 2π)]` yields
`-2π^2 φ''(t)` rather than `φ(t) - π^2 φ''(t)`, as witnessed on `φ(t) = exp(-t^2 / 2)` at
`t = 0`. -/
theorem taylor_second_order_spectralShiftOp_discrepancy :
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
    φ 0 - (1 / 2 : ℝ) * (2 * φ 0 + (2 * Real.pi) ^ 2 * deriv (deriv φ) 0) = 2 * Real.pi ^ 2 ∧
      φ 0 - Real.pi ^ 2 * deriv (deriv φ) 0 = 1 + Real.pi ^ 2 ∧
      φ 0 - (1 / 2 : ℝ) * (2 * φ 0 + (2 * Real.pi) ^ 2 * deriv (deriv φ) 0) ≠
        φ 0 - Real.pi ^ 2 * deriv (deriv φ) 0 := by
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hd1 : ∀ t : ℝ, HasDerivAt φ (-t * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      convert (((hasDerivAt_id' t).pow 2).neg.div_const 2) using 1; ring
    convert harg.exp using 1; ring
  have hd1_eq : deriv φ = fun t : ℝ ↦ -t * Real.exp (-t ^ 2 / 2) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv φ) (-1) 0 := by
    rw [hd1_eq]
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    convert hneg.fun_mul (hd1 0) using 1
    dsimp only [φ]; norm_num
  have hφ0 : φ 0 = 1 := by dsimp only [φ]; norm_num
  have hd2_0 : deriv (deriv φ) 0 = -1 := hd2.deriv
  change φ 0 - (1 / 2 : ℝ) * (2 * φ 0 + (2 * Real.pi) ^ 2 * deriv (deriv φ) 0) =
      2 * Real.pi ^ 2 ∧
    φ 0 - Real.pi ^ 2 * deriv (deriv φ) 0 = 1 + Real.pi ^ 2 ∧
    φ 0 - (1 / 2 : ℝ) * (2 * φ 0 + (2 * Real.pi) ^ 2 * deriv (deriv φ) 0) ≠
      φ 0 - Real.pi ^ 2 * deriv (deriv φ) 0
  rw [hφ0, hd2_0]
  refine ⟨by ring, by ring, fun heq ↦ ?_⟩
  nlinarith [Real.pi_gt_three]

/-- For every `n : ℕ`, the mass-normalized `n`-th spectral density of `uniformPDFReal 0 1` has
mean `1 / 2`. -/
theorem integral_id_normalizedSpectralPDF_uniformPDFReal (n : ℕ) :
    ∫ x : ℝ, x ∂(pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 1) n)) = 1 / 2 := by
  let f₀ := uniformPDFReal 0 1
  let Z := spectralMass f₀ n
  have hpos : 0 < Z := spectralMass_uniformPDFReal_pos n
  have hf_n : IsProbabilityDensity (normalizedSpectralPDF f₀ n) :=
    isProbabilityDensity_normalizedSpectralPDF isProbabilityDensity_uniformPDFReal_zero_one hpos
  rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    hf_n.integrable.aemeasurable (ae_of_all _ hf_n.nonneg)]
  have hcongr : (fun x : ℝ ↦ normalizedSpectralPDF f₀ n x • x) =
      fun x : ℝ ↦ (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x * x) / Z := by
    ext x; rw [normalizedSpectralPDF_def, smul_eq_mul, div_mul_eq_mul_div]
  rw [hcongr, integral_div]
  have hnum : (∫ x : ℝ, Real.sin (Real.pi * x) ^ (2 * n) * f₀ x * x) =
      ∫ x in (0 : ℝ)..1, x * Real.sin (Real.pi * x) ^ (2 * n) := by
    have h1 : (∫ x : ℝ, Real.sin (Real.pi * x) ^ (2 * n) * f₀ x * x) =
        ∫ x : ℝ, Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun x ↦ x * Real.sin (Real.pi * x) ^ (2 * n)) x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · dsimp only [f₀]
        rw [Set.indicator_of_mem hx, uniformPDFReal_zero_one_of_mem_Ioc hx]; ring
      · dsimp only [f₀]
        rw [Set.indicator_of_notMem hx, uniformPDFReal_zero_one_of_notMem_Ioc hx]; ring
    rw [h1, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hden : Z = ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ (2 * n) := by
    dsimp only [Z]
    have h1 : spectralMass f₀ n =
        ∫ x : ℝ, Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun x ↦ Real.sin (Real.pi * x) ^ (2 * n)) x := by
      rw [spectralMass_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · dsimp only [f₀]
        rw [Set.indicator_of_mem hx, uniformPDFReal_zero_one_of_mem_Ioc hx, mul_one]
      · dsimp only [f₀]
        rw [Set.indicator_of_notMem hx, uniformPDFReal_zero_one_of_notMem_Ioc hx, mul_zero]
    rw [h1, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hsymm :
      (∫ x in (0 : ℝ)..1, (1 - x) * Real.sin (Real.pi * x) ^ (2 * n)) =
        ∫ x in (0 : ℝ)..1, x * Real.sin (Real.pi * x) ^ (2 * n) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun x : ℝ ↦ x * Real.sin (Real.pi * x) ^ (2 * n)) (1 : ℝ)
    simp only [sub_zero, sub_self] at hcomp
    refine Eq.trans ?_ hcomp
    congr 1; ext x
    have hpi : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
    rw [hpi, Real.sin_pi_sub]
  have hadd := intervalIntegral.integral_add (μ := volume)
    ((by fun_prop :
      Continuous fun x : ℝ ↦ (1 - x) * Real.sin (Real.pi * x) ^ (2 * n)).intervalIntegrable 0 1)
    ((by fun_prop :
      Continuous fun x : ℝ ↦ x * Real.sin (Real.pi * x) ^ (2 * n)).intervalIntegrable 0 1)
  have hsum_fn : (fun x : ℝ ↦ (1 - x) * Real.sin (Real.pi * x) ^ (2 * n) +
      x * Real.sin (Real.pi * x) ^ (2 * n)) =
      fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n) := by ext x; ring
  rw [hsum_fn, hsymm, ← hden] at hadd
  rw [hnum]
  have hhalf : ∫ x in (0 : ℝ)..1, x * Real.sin (Real.pi * x) ^ (2 * n) = Z / 2 := by linarith
  rw [hhalf]; field_simp [hpos.ne']

private lemma one_sub_sq_div_two_le_sin_pi (x : ℝ) :
    1 - (Real.pi * (x - 1 / 2)) ^ 2 / 2 ≤ Real.sin (Real.pi * x) := by
  have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi * (x - 1 / 2)) := by
    rw [show Real.pi * x = Real.pi * (x - 1 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have h2 := Real.cos_two_mul' (Real.pi * (x - 1 / 2) / 2)
  rw [show 2 * (Real.pi * (x - 1 / 2) / 2) = Real.pi * (x - 1 / 2) by ring] at h2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * (x - 1 / 2) / 2)
  have habs : |Real.sin (Real.pi * (x - 1 / 2) / 2)| ≤ |Real.pi * (x - 1 / 2) / 2| :=
    Real.abs_sin_le_abs
  linarith [sq_abs (Real.sin (Real.pi * (x - 1 / 2) / 2)),
    sq_abs (Real.pi * (x - 1 / 2) / 2), mul_self_le_mul_self (abs_nonneg _) habs]

/-- Explicit polynomial lower bound `1 / (8192 * (n + 1)^3)` on the variance of the `n`-th
mass-normalized spectral density of `uniformPDFReal 0 1` for every `n : ℕ`. -/
theorem inv_mul_cube_le_variance_normalizedSpectralPDF_uniform (n : ℕ) :
    1 / (8192 * ((n : ℝ) + 1) ^ 3) ≤
      variance id (pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 1) n)) := by
  let f₀ := uniformPDFReal 0 1
  let Z := spectralMass f₀ n
  let fn := normalizedSpectralPDF f₀ n
  have hpos : 0 < Z := spectralMass_uniformPDFReal_pos n
  have hZ_le : Z ≤ 1 :=
    (spectralMass_anti isProbabilityDensity_uniformPDFReal_zero_one.nonneg
      isProbabilityDensity_uniformPDFReal_zero_one.integrable (Nat.zero_le n)).trans_eq
      (spectralMass_zero isProbabilityDensity_uniformPDFReal_zero_one)
  have hfn : IsProbabilityDensity fn :=
    isProbabilityDensity_normalizedSpectralPDF isProbabilityDensity_uniformPDFReal_zero_one hpos
  rw [variance_eq_integral aemeasurable_id]
  dsimp only [id_eq]
  rw [integral_id_normalizedSpectralPDF_uniformPDFReal n, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      hfn.integrable.aemeasurable (ae_of_all _ hfn.nonneg)]
  let g : ℝ → ℝ := fun x ↦ (x - 1 / 2) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n) * f₀ x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    have hsin : 0 ≤ Real.sin (Real.pi * x) ^ (2 * n) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hsin)
      (isProbabilityDensity_uniformPDFReal_zero_one.nonneg x)
  have hg_int : Integrable g volume := by
    have hcont : Continuous (fun x : ℝ ↦ (x - 1 / 2) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n)) := by
      fun_prop
    refine isProbabilityDensity_uniformPDFReal_zero_one.integrable.mono'
      (hcont.aestronglyMeasurable.mul
        isProbabilityDensity_uniformPDFReal_zero_one.integrable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn x)]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · dsimp only [g, f₀]
      rw [uniformPDFReal_zero_one_of_mem_Ioc hx, mul_one]
      have hsq : (x - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hsin : Real.sin (Real.pi * x) ^ (2 * n) ≤ 1 := by
        rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one _)
      nlinarith [sq_nonneg (x - 1 / 2)]
    · dsimp only [g, f₀]; rw [uniformPDFReal_zero_one_of_notMem_Ioc hx, mul_zero]
  have hge_g : ∫ x : ℝ, g x ≤ ∫ x : ℝ, fn x • (x - 1 / 2) ^ 2 := by
    have heq : (fun x : ℝ ↦ fn x • (x - 1 / 2) ^ 2) = fun x ↦ Z⁻¹ * g x := by
      ext x; dsimp only [fn, g]; rw [normalizedSpectralPDF_def, smul_eq_mul]; ring
    rw [heq]
    refine integral_mono hg_int (hg_int.const_mul Z⁻¹) fun x ↦ ?_
    have h1_le : 1 ≤ Z⁻¹ := (one_le_inv₀ hpos).mpr hZ_le
    nlinarith [hg_nn x]
  let δ : ℝ := 1 / (8 * ((n : ℝ) + 1))
  let S : Set ℝ := Set.Icc (1 / 2 + δ / 2) (1 / 2 + δ)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hS_bound : ∀ x ∈ S, (δ / 2) ^ 2 * (1 / 2 : ℝ) ≤ g x := by
    intro x hx
    dsimp only [S, Set.mem_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2]
    have hf_one : f₀ x = 1 := uniformPDFReal_zero_one_of_mem_Ioo ⟨hx0, hx1⟩
    have hdx_nn : 0 ≤ x - 1 / 2 := by linarith [hx.1]
    have hdx_le : x - 1 / 2 ≤ δ := by linarith [hx.2]
    have hsq : (δ / 2) ^ 2 ≤ (x - 1 / 2) ^ 2 := by nlinarith [hx.1]
    have hsin_lb := one_sub_sq_div_two_le_sin_pi x
    have hquad : (Real.pi * (x - 1 / 2)) ^ 2 / 2 ≤ δ := by
      have hlin : Real.pi * (x - 1 / 2) ≤ 4 * δ := by
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h1 : (Real.pi * (x - 1 / 2)) ^ 2 ≤ 16 * δ ^ 2 := by
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hdx_nn]
      have h2 : 8 * δ ^ 2 ≤ δ := by
        dsimp only [δ]
        have hpos8 : 0 < 8 * ((n : ℝ) + 1) := by positivity
        have hle8 : 8 ≤ 8 * ((n : ℝ) + 1) := by linarith
        calc 8 * (1 / (8 * ((n : ℝ) + 1))) ^ 2
            = 8 / ((8 * ((n : ℝ) + 1)) * (8 * ((n : ℝ) + 1))) := by
              rw [one_div, inv_pow, div_eq_mul_inv]; ring
          _ ≤ (8 * ((n : ℝ) + 1)) / ((8 * ((n : ℝ) + 1)) * (8 * ((n : ℝ) + 1))) :=
              div_le_div_of_nonneg_right hle8 (by positivity)
          _ = 1 / (8 * ((n : ℝ) + 1)) := by field_simp [hpos8.ne']
      linarith
    have hsin_ge : 1 + (-δ) ≤ Real.sin (Real.pi * x) := by linarith
    have hpow1 : (1 + (-δ)) ^ (2 * n) ≤ Real.sin (Real.pi * x) ^ (2 * n) :=
      pow_le_pow_left₀ (by linarith) hsin_ge (2 * n)
    have hbern : 1 + ((2 * n : ℕ) : ℝ) * (-δ) ≤ (1 + (-δ)) ^ (2 * n) :=
      one_add_mul_le_pow (by linarith) (2 * n)
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 + ((2 * n : ℕ) : ℝ) * (-δ) := by
      push_cast; dsimp only [δ]
      rw [mul_neg, ← sub_eq_add_neg]
      have hpos8 : 0 < 8 * ((n : ℝ) + 1) := by positivity
      have hnum_le : 2 * (n : ℝ) ≤ (1 / 2 : ℝ) * (8 * ((n : ℝ) + 1)) := by linarith
      have hdiv : 2 * (n : ℝ) * (1 / (8 * ((n : ℝ) + 1))) ≤ 1 / 2 := by
        rw [mul_one_div]; exact (div_le_iff₀ hpos8).mpr hnum_le
      linarith
    dsimp only [g]; rw [hf_one, mul_one]; nlinarith [sq_nonneg (δ / 2)]
  have hmono1 : ∫ _ in S, ((δ / 2) ^ 2 * (1 / 2 : ℝ)) ≤ ∫ x in S, g x :=
    setIntegral_mono_on (integrableOn_const (hs := by simp [S])) hg_int.integrableOn
      measurableSet_Icc hS_bound
  have hmono2 : ∫ x in S, g x ≤ ∫ x : ℝ, g x := setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
  have hconst_val : ∫ _ in S, ((δ / 2) ^ 2 * (1 / 2 : ℝ)) = 1 / (8192 * ((n : ℝ) + 1) ^ 3) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : volume S = ENNReal.ofReal (δ / 2) := by
      simp only [S, Real.volume_Icc]; congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (half_pos hδ_pos).le]
    dsimp only [δ]
    have hpos1 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hpos1]
    ring
  linarith [hconst_val, hmono1, hmono2, hge_g]

/-- The variance of the mass-normalized `n`-th spectral density of `uniformPDFReal 0 1` is not
`O(exp(-2π^2 n))` as `n → ∞`. -/
theorem not_variance_normalizedSpectralPDF_uniform_isBigO_exp :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      variance id (pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 1) n)) ≤
        C * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ)) := by
  rintro ⟨C, hC⟩
  let r : ℝ := 2 * Real.pi ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hlim_nat : Tendsto (fun n : ℕ ↦ (r * ((n : ℝ) + 1)) ^ 3 *
      Real.exp (-(r * ((n : ℝ) + 1)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hr)
  have hscaled : Tendsto (fun n : ℕ ↦ (8192 * max C 0 * Real.exp r / r ^ 3) *
      ((r * ((n : ℝ) + 1)) ^ 3 * Real.exp (-(r * ((n : ℝ) + 1))))) atTop (𝓝 0) := by
    simpa using hlim_nat.const_mul (8192 * max C 0 * Real.exp r / r ^ 3)
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      8192 * ((n : ℝ) + 1) ^ 3 * (C * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ))) < 1 := by
    filter_upwards [(tendsto_order.mp hscaled).2 1 zero_lt_one] with n hn
    have hnonneg_n : 0 ≤ 8192 * ((n : ℝ) + 1) ^ 3 := by positivity
    have hexp_eq : Real.exp (-2 * Real.pi ^ 2 * (n : ℝ)) =
        Real.exp r * Real.exp (-(r * ((n : ℝ) + 1))) := by
      have harg : -2 * Real.pi ^ 2 * (n : ℝ) = r + -(r * ((n : ℝ) + 1)) := by
        dsimp only [r]; ring
      rw [harg, Real.exp_add]
    have halg : (8192 * max C 0 * Real.exp r / r ^ 3) *
        ((r * ((n : ℝ) + 1)) ^ 3 * Real.exp (-(r * ((n : ℝ) + 1)))) =
        8192 * ((n : ℝ) + 1) ^ 3 *
          (max C 0 * (Real.exp r * Real.exp (-(r * ((n : ℝ) + 1))))) := by
      field_simp [hr.ne']
    have hbound : 8192 * ((n : ℝ) + 1) ^ 3 * (C * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ))) ≤
        (8192 * max C 0 * Real.exp r / r ^ 3) *
          ((r * ((n : ℝ) + 1)) ^ 3 * Real.exp (-(r * ((n : ℝ) + 1)))) := by
      rw [hexp_eq, halg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) hnonneg_n
    linarith
  obtain ⟨n, hn_le, hn_lt⟩ := (hC.and hev_lt).exists
  have hlb := inv_mul_cube_le_variance_normalizedSpectralPDF_uniform n
  have hden_pos : 0 < 8192 * ((n : ℝ) + 1) ^ 3 := by positivity
  have h1 : 1 ≤ 8192 * ((n : ℝ) + 1) ^ 3 * (C * Real.exp (-2 * Real.pi ^ 2 * (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left (hlb.trans hn_le) hden_pos.le
    rwa [mul_one_div_cancel hden_pos.ne'] at hmul
  linarith


/-! ### Cosine-Modulated Fourier Integral Factor Counterexample -/

/-- For `uniformPDFReal 0 1` at `t = 2π`, the cosine-modulated Fourier integral equals `1 / 2`,
so `charFun (pdfMeasure (typeIIIDerangetropy f)) (2π)` differs from the expression with an extra
factor of `1 / 2` before the cosine integral. -/
theorem appendixB_extra_half_cos_integral_uniform_ne_charFun :
    let f := uniformPDFReal 0 1
    let t := 2 * Real.pi
    (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ)) = (1 / 2 : ℂ) ∧
      charFun (pdfMeasure (typeIIIDerangetropy f)) t ≠
        (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ)) -
          (1 / 2 : ℂ) * ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ) := by
  let f := uniformPDFReal 0 1
  let t := 2 * Real.pi
  have hcos :
      (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ)) = (1 / 2 : ℂ) := by
    rw [integral_exp_mul_cos_realCdf_eq isProbabilityDensity_uniformPDFReal_zero_one.integrable t]
    dsimp only [f, t]
    rw [modulatedCharFunPos_uniformPDFReal, modulatedCharFunNeg_uniformPDFReal]
    have hsub : 2 * Real.pi - 2 * Real.pi = 0 := by ring
    have hadd : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
    rw [hsub, hadd, charFun_zero, charFun_uniformMeasure_zero_one
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    have hexp4 : Complex.exp (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * ((4 * Real.pi : ℝ) : ℂ) = (2 : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hexp4]; norm_num
  have hcf :
      charFun (pdfMeasure (typeIIIDerangetropy f)) t =
        (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ)) - (1 / 2 : ℂ) := by
    rw [charFun_pdfMeasure_eq_integral'
        (isProbabilityDensity_typeIIIDerangetropy isProbabilityDensity_uniformPDFReal_zero_one) t,
      integral_exp_mul_typeIIIDerangetropy_eq_sub_cos
        isProbabilityDensity_uniformPDFReal_zero_one.integrable t, hcos]
  dsimp only
  refine ⟨hcos, ?_⟩
  rw [hcf, hcos]
  intro heq
  have hdiff : (1 / 2 : ℂ) = (1 / 2 : ℂ) * (1 / 2 : ℂ) := sub_right_inj.mp heq
  norm_num at hdiff

end Papers.arxiv_2504_14605
