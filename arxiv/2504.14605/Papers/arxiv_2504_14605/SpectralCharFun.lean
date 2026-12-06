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
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2504_14605.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Density

/-!
# Spectral Representation and Characteristic Function Hierarchy for Type-III Derangetropy

This file formalizes the characteristic-function representation of Type-III derangetropy, its
specialization to the standard uniform distribution on $(0, 1)$, the recursive spectral shift
operator $\mathcal{T}$, and the mass-normalized spectral hierarchy from Masoud Ataei and Xiaogang
Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow*
(`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608). Every result is proved completely under
standard Lean axioms on Mathlib's `MeasureTheory.charFun` and TauCeti's
`TauCeti.Probability.uniformMeasure` and `TauCeti.Probability.uniformPDFReal`.

## Main declarations

- `Papers.«arxiv-2504.14605».charFun_pdfMeasure_eq_integral`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_eq_integral'`: integral representation of
  `MeasureTheory.charFun (pdfMeasure f)`.
- `Papers.«arxiv-2504.14605».modulatedCharFunPos`,
  `Papers.«arxiv-2504.14605».modulatedCharFunNeg`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_typeIIIDerangetropy`: phase-modulated
  characteristic functions $\varphi_F^{\pm}(t)$ and the characteristic-function decomposition
  $\varphi_{\nu}(t) = \varphi_0(t) - \tfrac{1}{2}[\varphi_F^+(t) + \varphi_F^-(t)]$.
- `Papers.«arxiv-2504.14605».spectralShiftOp`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal_closed_form`:
  spectral shift operator $\mathcal{T}[\varphi](t) = \varphi(t) - \tfrac{1}{2}[\varphi(t + 2\pi) +
  \varphi(t - 2\pi)]$ and uniform $(0, 1)$ closed forms.
- `Papers.«arxiv-2504.14605».spectralShiftOp_charFun`,
  `Papers.«arxiv-2504.14605».spectralShiftOp_iterate_charFun`,
  `Papers.«arxiv-2504.14605».spectralShiftOp_iterate_charFun_zero`: integral formula
  $\mathcal{T}^n[\varphi_\mu](t) = \int e^{itx} (2 \sin^2(\pi x))^n\,d\mu(x)$ on arbitrary finite
  Borel measures on $\mathbb{R}$.
- `Papers.«arxiv-2504.14605».normalizedSpectralOp`,
  `Papers.«arxiv-2504.14605».spectralMass`,
  `Papers.«arxiv-2504.14605».normalizedSpectralPDF`,
  `Papers.«arxiv-2504.14605».isProbabilityDensity_normalizedSpectralPDF`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_normalizedSpectralPDF`,
  `Papers.«arxiv-2504.14605».charFun_pdfMeasure_normalizedSpectralPDF_succ`,
  `Papers.«arxiv-2504.14605».spectralMass_pos_of_continuousAt_half`,
  `Papers.«arxiv-2504.14605».spectralMass_uniformPDFReal_pos`: mass-normalized spectral shift
  operator $\widehat{\mathcal{T}}[\varphi](t) = \mathcal{T}[\varphi](t) / \mathcal{T}[\varphi](0)$
  and normalized spectral densities $f_n(x) = \sin^{2n}(\pi x) f_0(x) / Z_n$.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 4.3, Theorem 7 (lines 555–573) and Appendix B, equations (57)–(66) (lines 748–792):
    `modulatedCharFunPos`, `modulatedCharFunNeg`,
    `integral_exp_mul_typeIIIDerangetropy_eq_sub_cos`, `integral_exp_mul_cos_realCdf_eq`,
    `charFun_pdfMeasure_typeIIIDerangetropy`.
  - Section 4.3, Uniform $(0, 1)$ specialization, equations (34)–(36) (lines 577–589):
    `modulatedCharFunPos_uniformPDFReal`, `modulatedCharFunNeg_uniformPDFReal`,
    `charFun_uniformMeasure_zero_one`, `charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal`,
    `charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal_closed_form`.
  - Section 4.3, spectral operator $\mathcal{T}$ and normalized recurrence (lines 590–596):
    `spectralShiftOp`, `spectralShiftOp_iterate_charFun`, `normalizedSpectralOp`,
    `spectralMass`, `normalizedSpectralPDF`, `charFun_pdfMeasure_normalizedSpectralPDF`,
    `charFun_pdfMeasure_normalizedSpectralPDF_succ`.

## Formalization notes

- In Appendix B (`main.tex`, line 766), substituting $2 \sin^2(\pi F(x)) = 1 - \cos(2\pi F(x))$
  into $2 \int e^{itx} \sin^2(\pi F(x)) f(x)\,dx$ prints an extraneous factor of $\tfrac{1}{2}$ in
  front of $\int e^{itx} \cos(2\pi F(x)) f(x)\,dx$, which is then not multiplied by the factor of
  $\tfrac{1}{2}$ from line 778, leaving the final Theorem 7 identity (lines 558 and 790) exact;
  `integral_exp_mul_typeIIIDerangetropy_eq_sub_cos` records the exact intermediate identity.
- In Section 4.3, Theorem 8 (`main.tex`, lines 593–596), the unnormalized operator $\mathcal{T}$
  does not preserve unit mass at $t = 0$ for $n \ge 2$; `normalizedSpectralOp` and
  `normalizedSpectralPDF` provide the mass-normalized spectral hierarchy.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped Real

namespace Papers.arxiv_2504_14605

/-! ### Characteristic Function Bridge for Real Densities -/

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma integrable_complex_bounded_mul {g : ℝ → ℂ} {f : ℝ → ℝ} (C : ℝ)
    (hg : Measurable g) (hbd : ∀ x, ‖g x‖ ≤ C) (hf : Integrable f volume) :
    Integrable (fun x ↦ g x * (f x : ℂ)) volume := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hbd 0)
  refine (hf.const_mul C).mono
    (hg.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hC, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg (f x))

/-- Integral representation of `charFun (pdfMeasure f)` for nonnegative integrable `f : ℝ → ℝ`. -/
theorem charFun_pdfMeasure_eq_integral_of_nonneg {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (t : ℝ) :
    charFun (pdfMeasure f) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) := by
  rw [charFun_apply_real, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hf_int.aemeasurable (ae_of_all _ hf_nn)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_comm]

/-- Integral representation of `charFun (pdfMeasure f)` with `Complex.I` written on the left, for
any nonnegative integrable `f : ℝ → ℝ`. -/
theorem charFun_pdfMeasure_eq_integral_of_nonneg' {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (t : ℝ) :
    charFun (pdfMeasure f) t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ) := by
  rw [charFun_pdfMeasure_eq_integral_of_nonneg hf_nn hf_int t]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hexp : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by ring
  rw [hexp]

/-- The characteristic function of `pdfMeasure f` for a valid real PDF `f` equals
`∫ x, exp (t * x * I) * f x`. -/
theorem charFun_pdfMeasure_eq_integral {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (t : ℝ) :
    charFun (pdfMeasure f) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) :=
  charFun_pdfMeasure_eq_integral_of_nonneg hf.nonneg hf.integrable t

/-- The characteristic function of `pdfMeasure f` for a valid real PDF `f`, written with exponent
`I * t * x`. -/
theorem charFun_pdfMeasure_eq_integral' {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (t : ℝ) :
    charFun (pdfMeasure f) t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ) :=
  charFun_pdfMeasure_eq_integral_of_nonneg' hf.nonneg hf.integrable t

/-! ### Phase-Modulated Characteristic Functions and Type-III Spectral Decomposition -/

/-- Positively phase-modulated characteristic function
$\varphi_F^+(t) = \int_{\mathbb{R}} e^{i t x} e^{i 2\pi F(x)} f(x)\,dx$. -/
def modulatedCharFunPos (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
    Complex.exp (Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)

theorem modulatedCharFunPos_def (f : ℝ → ℝ) (t : ℝ) :
    modulatedCharFunPos f t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ) := by
  rfl

/-- Negatively phase-modulated characteristic function
$\varphi_F^-(t) = \int_{\mathbb{R}} e^{i t x} e^{-i 2\pi F(x)} f(x)\,dx$. -/
def modulatedCharFunNeg (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
    Complex.exp (-Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)

theorem modulatedCharFunNeg_def (f : ℝ → ℝ) (t : ℝ) :
    modulatedCharFunNeg f t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ) := by
  rfl

private lemma two_mul_sin_sq_eq_one_sub_cos (z : ℝ) :
    2 * Real.sin (Real.pi * z) ^ 2 = 1 - Real.cos (2 * Real.pi * z) := by
  have hz : 2 * Real.pi * z = 2 * (Real.pi * z) := by ring
  rw [hz, Real.cos_two_mul, Real.sin_sq]
  ring

private lemma cos_two_pi_eq_exp_add_exp (z : ℝ) :
    (Real.cos (2 * Real.pi * z) : ℂ) =
      (Complex.exp (Complex.I * (2 * Real.pi : ℂ) * (z : ℂ)) +
        Complex.exp (-Complex.I * (2 * Real.pi : ℂ) * (z : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : ↑(2 * Real.pi * z) * Complex.I = Complex.I * (2 * Real.pi : ℂ) * (z : ℂ) := by
    push_cast; ring
  have h2 : -↑(2 * Real.pi * z) * Complex.I = -Complex.I * (2 * Real.pi : ℂ) * (z : ℂ) := by
    push_cast; ring
  rw [h1, h2]

private lemma integrable_exp_mul_ofReal {f : ℝ → ℝ} (hf : Integrable f volume) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ)) volume := by
  refine integrable_complex_bounded_mul 1 (by fun_prop) (fun x ↦ ?_) hf
  have hx : Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) := by push_cast; ring
  rw [hx, norm_exp_I_mul_ofReal]

private lemma integrable_exp_mul_cos_realCdf {f : ℝ → ℝ} (hf : Integrable f volume) (t : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ)) volume := by
  have hcontF : Continuous (realCdf f) :=
    continuous_realCdf_of_forall_integrableOn fun _ ↦ hf.integrableOn
  have hm : Measurable fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Real.cos (2 * Real.pi * realCdf f x) : ℂ) :=
    (by fun_prop : Measurable fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_cos.comp (measurable_const.mul hcontF.measurable)))
  refine integrable_complex_bounded_mul 1 hm (fun x ↦ ?_) hf
  have hx : Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hx, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma integrable_modulated_integrand {f : ℝ → ℝ} (hf : Integrable f volume) (t s : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)) volume := by
  have hcontF : Continuous (realCdf f) :=
    continuous_realCdf_of_forall_integrableOn fun _ ↦ hf.integrableOn
  have hm : Measurable fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * (realCdf f x : ℂ)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hcontF.measurable)))
  refine integrable_complex_bounded_mul 1 hm (fun x ↦ ?_) hf
  have hx1 : Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) := by push_cast; ring
  have hx2 : Complex.I * (s : ℂ) * (realCdf f x : ℂ) =
      Complex.I * ((s * realCdf f x : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hx1, hx2, norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one]

/-- Cosine decomposition of the Fourier integral of `typeIIIDerangetropy f`:
$\int e^{itx} \nu_f(x)\,dx = \int e^{itx} f(x)\,dx - \int e^{itx} \cos(2\pi F(x)) f(x)\,dx$. -/
theorem integral_exp_mul_typeIIIDerangetropy_eq_sub_cos {f : ℝ → ℝ}
    (hf : Integrable f volume) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (typeIIIDerangetropy f x : ℂ) =
      (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ)) -
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ) := by
  have hcongr :
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (typeIIIDerangetropy f x : ℂ)) =
        fun x : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f x : ℂ) -
            Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
              (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ) := by
    ext x
    rw [typeIIIDerangetropy_def, two_mul_sin_sq_eq_one_sub_cos]
    push_cast
    ring
  rw [hcongr, integral_sub (integrable_exp_mul_ofReal hf t) (integrable_exp_mul_cos_realCdf hf t)]

/-- Euler decomposition of the cosine-modulated Fourier integral into the average of
`modulatedCharFunPos` and `modulatedCharFunNeg`. -/
theorem integral_exp_mul_cos_realCdf_eq {f : ℝ → ℝ} (hf : Integrable f volume) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ) =
      (1 / 2 : ℂ) * (modulatedCharFunPos f t + modulatedCharFunNeg f t) := by
  have hint_pos : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)) volume := by
    simpa [Complex.ofReal_mul] using integrable_modulated_integrand hf t (2 * Real.pi)
  have hint_neg : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)) volume := by
    refine (integrable_modulated_integrand hf t (-(2 * Real.pi))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hexp : Complex.I * ((-(2 * Real.pi) : ℝ) : ℂ) * (realCdf f x : ℂ) =
        -Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ) := by push_cast; ring
    rw [hexp]
  have hcongr :
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          (Real.cos (2 * Real.pi * realCdf f x) : ℂ) * (f x : ℂ)) =
        fun x : ℝ ↦ (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ) +
            Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
              Complex.exp (-Complex.I * (2 * Real.pi : ℂ) * (realCdf f x : ℂ)) * (f x : ℂ)) := by
    ext x
    rw [cos_two_pi_eq_exp_add_exp]
    ring
  rw [hcongr, integral_const_mul, integral_add hint_pos hint_neg,
    ← modulatedCharFunPos_def, ← modulatedCharFunNeg_def]

/-- Characteristic function decomposition for the Type-III derangetropy transformation:
$\varphi_{\nu}(t) = \varphi_0(t) - \tfrac{1}{2}[\varphi_F^+(t) + \varphi_F^-(t)]$. -/
theorem charFun_pdfMeasure_typeIIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (t : ℝ) :
    charFun (pdfMeasure (typeIIIDerangetropy f)) t =
      charFun (pdfMeasure f) t -
        (1 / 2 : ℂ) * (modulatedCharFunPos f t + modulatedCharFunNeg f t) := by
  rw [charFun_pdfMeasure_eq_integral_of_nonneg'
      (typeIIIDerangetropy_nonneg hf.nonneg) (integrable_typeIIIDerangetropy hf.integrable) t,
    charFun_pdfMeasure_eq_integral' hf t,
    integral_exp_mul_typeIIIDerangetropy_eq_sub_cos hf.integrable t,
    integral_exp_mul_cos_realCdf_eq hf.integrable t]

/-! ### Uniform(0, 1) Specialization and the Spectral Shift Operator -/

/-- For the standard uniform density on `(0, 1)`, `modulatedCharFunPos` equals the uniform
characteristic function shifted by `+ 2π`. -/
theorem modulatedCharFunPos_uniformPDFReal (t : ℝ) :
    modulatedCharFunPos (uniformPDFReal 0 1) t =
      charFun (uniformMeasure 0 1) (t + 2 * Real.pi) := by
  rw [modulatedCharFunPos_def, ← pdfMeasure_uniformPDFReal_zero_one,
    charFun_pdfMeasure_eq_integral' isProbabilityDensity_uniformPDFReal_zero_one (t + 2 * Real.pi)]
  congr 1; ext x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [uniformPDFReal_zero_one_of_notMem_Ioc hx]; simp

/-- For the standard uniform density on `(0, 1)`, `modulatedCharFunNeg` equals the uniform
characteristic function shifted by `- 2π`. -/
theorem modulatedCharFunNeg_uniformPDFReal (t : ℝ) :
    modulatedCharFunNeg (uniformPDFReal 0 1) t =
      charFun (uniformMeasure 0 1) (t - 2 * Real.pi) := by
  rw [modulatedCharFunNeg_def, ← pdfMeasure_uniformPDFReal_zero_one,
    charFun_pdfMeasure_eq_integral' isProbabilityDensity_uniformPDFReal_zero_one (t - 2 * Real.pi)]
  congr 1; ext x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [uniformPDFReal_zero_one_of_notMem_Ioc hx]; simp

/-- The linear spectral shift operator
$\mathcal{T}[\varphi](t) = \varphi(t) - \tfrac{1}{2}[\varphi(t + 2\pi) + \varphi(t - 2\pi)]$. -/
def spectralShiftOp (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  φ t - (1 / 2 : ℂ) * (φ (t + 2 * Real.pi) + φ (t - 2 * Real.pi))

theorem spectralShiftOp_def (φ : ℝ → ℂ) (t : ℝ) :
    spectralShiftOp φ t = φ t - (1 / 2 : ℂ) * (φ (t + 2 * Real.pi) + φ (t - 2 * Real.pi)) := by
  rfl

@[simp]
theorem spectralShiftOp_apply (φ : ℝ → ℂ) (t : ℝ) :
    spectralShiftOp φ t = φ t - (1 / 2 : ℂ) * (φ (t + 2 * Real.pi) + φ (t - 2 * Real.pi)) := by
  rfl

/-- For `Uniform(0, 1)`, the characteristic function of its Type-III derangetropy equals
`spectralShiftOp (charFun (uniformMeasure 0 1))`. -/
theorem charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal (t : ℝ) :
    charFun (pdfMeasure (typeIIIDerangetropy (uniformPDFReal 0 1))) t =
      spectralShiftOp (charFun (uniformMeasure 0 1)) t := by
  rw [charFun_pdfMeasure_typeIIIDerangetropy isProbabilityDensity_uniformPDFReal_zero_one t,
    pdfMeasure_uniformPDFReal_zero_one, modulatedCharFunPos_uniformPDFReal,
    modulatedCharFunNeg_uniformPDFReal, spectralShiftOp_apply]

/-- Closed-form characteristic function `(e^{it} - 1) / (it)` of `uniformMeasure 0 1` when
`t ≠ 0`. -/
theorem charFun_uniformMeasure_zero_one {t : ℝ} (ht : t ≠ 0) :
    charFun (uniformMeasure 0 1) t = (Complex.exp (Complex.I * t) - 1) / (Complex.I * t) := by
  rw [TauCeti.Probability.charFun_uniformMeasure zero_lt_one ht]
  simp

/-- Closed-form spectral representation of the Type-III derangetropy of `Uniform(0, 1)` away from
the removable singularities `t = 0` and `t = ∓ 2π`. -/
theorem charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal_closed_form {t : ℝ}
    (ht : t ≠ 0) (ht_add : t + 2 * Real.pi ≠ 0) (ht_sub : t - 2 * Real.pi ≠ 0) :
    charFun (pdfMeasure (typeIIIDerangetropy (uniformPDFReal 0 1))) t =
      (Complex.exp (Complex.I * t) - 1) / (Complex.I * t) -
        (1 / 2 : ℂ) *
          ((Complex.exp (Complex.I * (t + 2 * Real.pi)) - 1) / (Complex.I * (t + 2 * Real.pi)) +
            (Complex.exp (Complex.I * (t - 2 * Real.pi)) - 1) /
              (Complex.I * (t - 2 * Real.pi))) := by
  rw [charFun_pdfMeasure_typeIIIDerangetropy_uniformPDFReal, spectralShiftOp_apply,
    charFun_uniformMeasure_zero_one ht, charFun_uniformMeasure_zero_one ht_add,
    charFun_uniformMeasure_zero_one ht_sub]
  push_cast
  rfl

/-! ### Iterated Spectral Shift Operator on Finite Measures -/

private lemma integrable_exp_mul_measure {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable g μ) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) * g x) μ := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) μ :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
  refine hg.norm.mono' (hm.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hx : (s : ℂ) * (x : ℂ) * Complex.I = ((s * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hx, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma spectralShiftOp_integral_exp_mul {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable g μ) (t : ℝ) :
    spectralShiftOp
        (fun s : ℝ ↦ ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) * g x ∂μ) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
        (g x * ((2 * Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ)) ∂μ := by
  have hcongr :
      (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
          (g x * ((2 * Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ))) =
        fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x -
          (1 / 2 : ℂ) *
            (Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) * g x +
              Complex.exp (((t - 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) * g x) := by
    ext x
    have hpos : ((t + 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I =
        (t : ℂ) * (x : ℂ) * Complex.I + Complex.I * (2 * Real.pi : ℂ) * (x : ℂ) := by
      push_cast; ring
    have hneg : ((t - 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I =
        (t : ℂ) * (x : ℂ) * Complex.I + (-Complex.I * (2 * Real.pi : ℂ) * (x : ℂ)) := by
      push_cast; ring
    rw [hpos, hneg, Complex.exp_add, Complex.exp_add, two_mul_sin_sq_eq_one_sub_cos,
      Complex.ofReal_sub, Complex.ofReal_one, cos_two_pi_eq_exp_add_exp]
    ring
  have hint_sum : Integrable (fun x : ℝ ↦
      Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) * g x +
        Complex.exp (((t - 2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) * g x) μ :=
    (integrable_exp_mul_measure hg (t + 2 * Real.pi)).add
      (integrable_exp_mul_measure hg (t - 2 * Real.pi))
  rw [hcongr, integral_sub (integrable_exp_mul_measure hg t) (hint_sum.const_mul (1 / 2 : ℂ)),
    integral_const_mul, integral_add (integrable_exp_mul_measure hg (t + 2 * Real.pi))
      (integrable_exp_mul_measure hg (t - 2 * Real.pi)),
    spectralShiftOp_apply]

/-- Single application of `spectralShiftOp` to `charFun μ` on any finite Borel measure `μ` on `ℝ`
multiplies the integrand by `2 sin²(π x)`. -/
theorem spectralShiftOp_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    spectralShiftOp (charFun μ) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
        ((2 * Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) ∂μ := by
  have hcf : charFun μ =
      fun s : ℝ ↦ ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) * (1 : ℂ) ∂μ := by
    ext s; simp [charFun_apply_real]
  rw [hcf, spectralShiftOp_integral_exp_mul (integrable_const (1 : ℂ)) t]
  simp only [one_mul]

/-- `n`-fold iterate of `spectralShiftOp` on `charFun μ` for any finite Borel measure `μ` on `ℝ`:
$\mathcal{T}^n[\varphi_\mu](t) = \int e^{itx} (2 \sin^2(\pi x))^n\,d\mu(x)$. -/
theorem spectralShiftOp_iterate_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) :
    (spectralShiftOp^[n] (charFun μ)) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
        (((2 * Real.sin (Real.pi * x) ^ 2) ^ n : ℝ) : ℂ) ∂μ := by
  induction n generalizing t with
  | zero => simp [charFun_apply_real]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hfun : spectralShiftOp^[n] (charFun μ) = fun s : ℝ ↦
        ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) *
          (((2 * Real.sin (Real.pi * x) ^ 2) ^ n : ℝ) : ℂ) ∂μ := funext ih
    have hg : Integrable (fun x : ℝ ↦ (((2 * Real.sin (Real.pi * x) ^ 2) ^ n : ℝ) : ℂ)) μ := by
      have hm : Continuous fun x : ℝ ↦ (((2 * Real.sin (Real.pi * x) ^ 2) ^ n : ℝ) : ℂ) := by
        fun_prop
      refine (integrable_const ((2 : ℝ) ^ n)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Complex.norm_real, norm_pow]
      have hnn : 0 ≤ 2 * Real.sin (Real.pi * x) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have hle : 2 * Real.sin (Real.pi * x) ^ 2 ≤ 2 := by
        linarith [Real.sin_sq_le_one (Real.pi * x)]
      rw [Real.norm_of_nonneg hnn]
      exact pow_le_pow_left₀ hnn hle n
    rw [hfun, spectralShiftOp_integral_exp_mul hg t]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; push_cast; ring

/-- Evaluation of `(spectralShiftOp^[n] (charFun μ))` at `t = 0` yields
`∫ x, (2 * sin²(π x))^n ∂μ`. -/
theorem spectralShiftOp_iterate_charFun_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (spectralShiftOp^[n] (charFun μ)) 0 =
      ((∫ x : ℝ, (2 * Real.sin (Real.pi * x) ^ 2) ^ n ∂μ : ℝ) : ℂ) := by
  rw [spectralShiftOp_iterate_charFun μ n 0]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  exact integral_ofReal

/-! ### Mass-Normalized Spectral Shift Operator and Normalized Spectral Densities -/

/-- The mass-normalized spectral shift operator
$\widehat{\mathcal{T}}[\varphi](t) = \mathcal{T}[\varphi](t) / \mathcal{T}[\varphi](0)$. -/
def normalizedSpectralOp (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  spectralShiftOp φ t / spectralShiftOp φ 0

theorem normalizedSpectralOp_def (φ : ℝ → ℂ) (t : ℝ) :
    normalizedSpectralOp φ t = spectralShiftOp φ t / spectralShiftOp φ 0 := by
  rfl

@[simp]
theorem normalizedSpectralOp_apply (φ : ℝ → ℂ) (t : ℝ) :
    normalizedSpectralOp φ t = spectralShiftOp φ t / spectralShiftOp φ 0 := by
  rfl

/-- Linearity of `spectralShiftOp` under division by a complex scalar constant. -/
theorem spectralShiftOp_div_const (φ : ℝ → ℂ) (c : ℂ) (t : ℝ) :
    spectralShiftOp (fun s ↦ φ s / c) t = spectralShiftOp φ t / c := by
  simp only [spectralShiftOp_apply]; ring

/-- Scale invariance of `normalizedSpectralOp` under division by any nonzero scalar `c ≠ 0`. -/
theorem normalizedSpectralOp_div_const {φ : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    normalizedSpectralOp (fun s ↦ φ s / c) t = normalizedSpectralOp φ t := by
  simp only [normalizedSpectralOp_apply, spectralShiftOp_div_const]
  exact div_div_div_cancel_right₀ hc _ _

/-- Iterating `normalizedSpectralOp` `n` times starting from `t ↦ φ t / φ 0` equals
`(spectralShiftOp^[n] φ) t / (spectralShiftOp^[n] φ) 0` whenever `(spectralShiftOp^[k] φ) 0 ≠ 0`
for all `k ≤ n`. -/
theorem normalizedSpectralOp_iterate_div_zero {φ : ℝ → ℂ} {n : ℕ}
    (h0 : ∀ k ≤ n, (spectralShiftOp^[k] φ) 0 ≠ 0) (t : ℝ) :
    (normalizedSpectralOp^[n] (fun s ↦ φ s / φ 0)) t =
      (spectralShiftOp^[n] φ) t / (spectralShiftOp^[n] φ) 0 := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hprev : ∀ k ≤ n, (spectralShiftOp^[k] φ) 0 ≠ 0 :=
      fun k hk ↦ h0 k (hk.trans (Nat.le_succ n))
    have hfun : normalizedSpectralOp^[n] (fun s ↦ φ s / φ 0) =
        fun s ↦ (spectralShiftOp^[n] φ) s / (spectralShiftOp^[n] φ) 0 := funext (ih hprev)
    rw [Function.iterate_succ_apply', hfun,
      normalizedSpectralOp_div_const (h0 n (Nat.le_succ n)), normalizedSpectralOp_apply,
      Function.iterate_succ_apply']

/-- Iterating `normalizedSpectralOp` `n` times on `φ` with `φ 0 = 1` equals
`(spectralShiftOp^[n] φ) t / (spectralShiftOp^[n] φ) 0` whenever `(spectralShiftOp^[k] φ) 0 ≠ 0`
for all `k ≤ n`. -/
theorem normalizedSpectralOp_iterate_eq_div {φ : ℝ → ℂ} {n : ℕ} (hφ0 : φ 0 = 1)
    (h0 : ∀ k ≤ n, (spectralShiftOp^[k] φ) 0 ≠ 0) (t : ℝ) :
    (normalizedSpectralOp^[n] φ) t =
      (spectralShiftOp^[n] φ) t / (spectralShiftOp^[n] φ) 0 := by
  simpa [hφ0] using normalizedSpectralOp_iterate_div_zero h0 t

/-- The `n`-th spectral normalizing constant
$Z_n(f_0) = \int_{\mathbb{R}} \sin^{2n}(\pi x) f_0(x)\,dx$. -/
def spectralMass (f₀ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ, Real.sin (Real.pi * x) ^ (2 * n) * f₀ x

theorem spectralMass_def (f₀ : ℝ → ℝ) (n : ℕ) :
    spectralMass f₀ n = ∫ x : ℝ, Real.sin (Real.pi * x) ^ (2 * n) * f₀ x := by
  rfl

/-- The mass-normalized `n`-th spectral density
$f_n(x) = \sin^{2n}(\pi x) f_0(x) / Z_n(f_0)$. -/
def normalizedSpectralPDF (f₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) / spectralMass f₀ n

theorem normalizedSpectralPDF_def (f₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    normalizedSpectralPDF f₀ n x =
      (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) / spectralMass f₀ n := by
  rfl

/-- Integrability of `x ↦ sin(π x)^(2 * n) * f₀ x` for any Lebesgue-integrable `f₀ : ℝ → ℝ`. -/
theorem integrable_sin_pow_two_mul_mul {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume) (n : ℕ) :
    Integrable (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) volume := by
  have hm : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n) := by fun_prop
  refine hf₀.norm.mono' (hm.aestronglyMeasurable.mul hf₀.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hle : |Real.sin (Real.pi * x)| ^ (2 * n) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [norm_mul, Real.norm_eq_abs, abs_pow]
  simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg (f₀ x))

/-- Nonnegativity of `spectralMass f₀ n` for any nonnegative function `f₀`. -/
theorem spectralMass_nonneg {f₀ : ℝ → ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (n : ℕ) :
    0 ≤ spectralMass f₀ n := by
  rw [spectralMass_def]
  refine integral_nonneg fun x ↦ mul_nonneg ?_ (hf₀ x)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n

/-- At `n = 0`, `spectralMass f₀ 0 = 1` for every valid real PDF `f₀`. -/
theorem spectralMass_zero {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀) :
    spectralMass f₀ 0 = 1 := by
  simpa [spectralMass_def] using hf₀.integral_eq_one

/-- `spectralMass f₀` is antitone in `n` for every nonnegative integrable `f₀ : ℝ → ℝ`. -/
theorem spectralMass_anti {f₀ : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f₀ x)
    (hf_int : Integrable f₀ volume) {m n : ℕ} (hmn : m ≤ n) :
    spectralMass f₀ n ≤ spectralMass f₀ m := by
  rw [spectralMass_def, spectralMass_def]
  refine integral_mono (integrable_sin_pow_two_mul_mul hf_int n)
    (integrable_sin_pow_two_mul_mul hf_int m) fun x ↦ mul_le_mul_of_nonneg_right ?_ (hf_nn x)
  rw [pow_mul, pow_mul]
  exact pow_le_pow_of_le_one (sq_nonneg _) (Real.sin_sq_le_one _) hmn

/-- Positivity of `spectralMass f₀ n` propagates downward to all `m ≤ n`. -/
theorem spectralMass_pos_of_le {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀) {m n : ℕ}
    (hmn : m ≤ n) (hpos : 0 < spectralMass f₀ n) : 0 < spectralMass f₀ m :=
  lt_of_lt_of_le hpos (spectralMass_anti hf₀.nonneg hf₀.integrable hmn)

/-- Lebesgue integral representation of `(spectralShiftOp^[n] (charFun (pdfMeasure f₀))) t` for a
valid real PDF `f₀`. -/
theorem spectralShiftOp_iterate_charFun_pdfMeasure {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (n : ℕ) (t : ℝ) :
    (spectralShiftOp^[n] (charFun (pdfMeasure f₀))) t =
      (2 : ℂ) ^ n * ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.sin (Real.pi * x) ^ (2 * n) * f₀ x : ℝ) : ℂ) := by
  have hprob : IsProbabilityMeasure (pdfMeasure f₀) := isProbabilityMeasure_pdfMeasure hf₀
  rw [spectralShiftOp_iterate_charFun (pdfMeasure f₀) n t, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hf₀.integrable.aemeasurable
      (ae_of_all _ hf₀.nonneg),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_pow, ← pow_mul]
  push_cast; ring

/-- Evaluation of `(spectralShiftOp^[n] (charFun (pdfMeasure f₀)))` at `t = 0` equals
`2^n * spectralMass f₀ n`. -/
theorem spectralShiftOp_iterate_charFun_pdfMeasure_zero {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) (n : ℕ) :
    (spectralShiftOp^[n] (charFun (pdfMeasure f₀))) 0 =
      (2 : ℂ) ^ n * (spectralMass f₀ n : ℂ) := by
  rw [spectralShiftOp_iterate_charFun_pdfMeasure hf₀ n 0, spectralMass_def]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  congr 1
  exact integral_ofReal

/-- Whenever `0 < spectralMass f₀ n`, `normalizedSpectralPDF f₀ n` is a valid real PDF. -/
theorem isProbabilityDensity_normalizedSpectralPDF {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    {n : ℕ} (hpos : 0 < spectralMass f₀ n) :
    IsProbabilityDensity (normalizedSpectralPDF f₀ n) := by
  refine isProbabilityDensity_iff.mpr ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [normalizedSpectralPDF_def]
    refine div_nonneg (mul_nonneg ?_ (hf₀.nonneg x)) hpos.le
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  · rw [funext (normalizedSpectralPDF_def f₀ n)]
    exact (integrable_sin_pow_two_mul_mul hf₀.integrable n).div_const (spectralMass f₀ n)
  · rw [funext (normalizedSpectralPDF_def f₀ n), integral_div, ← spectralMass_def,
      div_self hpos.ne']

/-- The characteristic function of `pdfMeasure (normalizedSpectralPDF f₀ n)` equals
`(spectralShiftOp^[n] φ₀) t / (spectralShiftOp^[n] φ₀) 0`. -/
theorem charFun_pdfMeasure_normalizedSpectralPDF {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    {n : ℕ} (hpos : 0 < spectralMass f₀ n) (t : ℝ) :
    charFun (pdfMeasure (normalizedSpectralPDF f₀ n)) t =
      (spectralShiftOp^[n] (charFun (pdfMeasure f₀))) t /
        (spectralShiftOp^[n] (charFun (pdfMeasure f₀))) 0 := by
  rw [charFun_pdfMeasure_eq_integral (isProbabilityDensity_normalizedSpectralPDF hf₀ hpos) t,
    spectralShiftOp_iterate_charFun_pdfMeasure hf₀ n t,
    spectralShiftOp_iterate_charFun_pdfMeasure_zero hf₀ n]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [mul_div_mul_left _ _ h2, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [normalizedSpectralPDF_def, Complex.ofReal_div, mul_div_assoc]

/-- The characteristic function of `pdfMeasure (normalizedSpectralPDF f₀ n)` equals the `n`-fold
iterate of `normalizedSpectralOp` applied to `charFun (pdfMeasure f₀)`. -/
theorem charFun_pdfMeasure_normalizedSpectralPDF_eq_iterate {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) {n : ℕ} (hpos : 0 < spectralMass f₀ n) (t : ℝ) :
    charFun (pdfMeasure (normalizedSpectralPDF f₀ n)) t =
      (normalizedSpectralOp^[n] (charFun (pdfMeasure f₀))) t := by
  have hprob : IsProbabilityMeasure (pdfMeasure f₀) := isProbabilityMeasure_pdfMeasure hf₀
  have hφ0 : charFun (pdfMeasure f₀) 0 = 1 := by simp [charFun_zero]
  have h0 : ∀ k ≤ n, (spectralShiftOp^[k] (charFun (pdfMeasure f₀))) 0 ≠ 0 := fun k hk ↦ by
    rw [spectralShiftOp_iterate_charFun_pdfMeasure_zero hf₀ k]
    exact mul_ne_zero (pow_ne_zero k (by norm_num))
      (Complex.ofReal_ne_zero.mpr (spectralMass_pos_of_le hf₀ hk hpos).ne')
  rw [charFun_pdfMeasure_normalizedSpectralPDF hf₀ hpos t,
    normalizedSpectralOp_iterate_eq_div hφ0 h0 t]

/-- Step-by-step characteristic function recurrence: whenever `0 < spectralMass f₀ (n + 1)`,
`charFun (pdfMeasure (normalizedSpectralPDF f₀ (n + 1)))` equals `normalizedSpectralOp` applied to
`charFun (pdfMeasure (normalizedSpectralPDF f₀ n))`. -/
theorem charFun_pdfMeasure_normalizedSpectralPDF_succ {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) {n : ℕ} (hpos : 0 < spectralMass f₀ (n + 1)) :
    charFun (pdfMeasure (normalizedSpectralPDF f₀ (n + 1))) =
      normalizedSpectralOp (charFun (pdfMeasure (normalizedSpectralPDF f₀ n))) := by
  have hpos_n : 0 < spectralMass f₀ n := spectralMass_pos_of_le hf₀ (Nat.le_succ n) hpos
  ext t
  have hprev : charFun (pdfMeasure (normalizedSpectralPDF f₀ n)) =
      normalizedSpectralOp^[n] (charFun (pdfMeasure f₀)) :=
    funext (charFun_pdfMeasure_normalizedSpectralPDF_eq_iterate hf₀ hpos_n)
  rw [charFun_pdfMeasure_normalizedSpectralPDF_eq_iterate hf₀ hpos t,
    Function.iterate_succ_apply', hprev]

/-- If a real PDF `f₀` is continuous at `1 / 2` with `0 < f₀ (1 / 2)`, then all spectral masses
`spectralMass f₀ n` are strictly positive. -/
theorem spectralMass_pos_of_continuousAt_half {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) (n : ℕ) :
    0 < spectralMass f₀ n := by
  let g : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x) ^ (2 * n) * f₀ x
  have hg_cont : ContinuousAt g (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n)).continuousAt.mul hcont
  have hg_half : g (1 / 2) = f₀ (1 / 2) := by
    dsimp only [g]
    have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two, one_pow, one_mul]
  have hε : 0 < f₀ (1 / 2) / 2 := half_pos hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (f₀ (1 / 2) / 2) hε
  let S : Set ℝ := Set.Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)
  have hS_bound : ∀ x ∈ S, f₀ (1 / 2) / 2 ≤ g x := fun x hx ↦ by
    dsimp only [S] at hx
    have hdist : dist x (1 / 2) < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_pos]
    have hgx := abs_lt.mp (Real.dist_eq (g x) (g (1 / 2)) ▸ hδ hdist)
    linarith [hgx.1, hg_half]
  have hg_int : Integrable g volume := integrable_sin_pow_two_mul_mul hf₀.integrable n
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n) (hf₀.nonneg x)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f₀ (1 / 2) / 2) S volume :=
    integrableOn_const (hs := by simp [S])
  have hmono1 : ∫ _ in S, (f₀ (1 / 2) / 2) ≤ ∫ x in S, g x :=
    setIntegral_mono_on hconst_int hg_int.integrableOn measurableSet_Icc hS_bound
  have hmono2 : ∫ x in S, g x ≤ ∫ x, g x := setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
  have hconst_val : ∫ _ in S, (f₀ (1 / 2) / 2) = δ * (f₀ (1 / 2) / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : volume S = ENNReal.ofReal δ := by simp only [S, Real.volume_Icc]; congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal hδ_pos.le]
  rw [spectralMass_def]
  exact lt_of_lt_of_le (by rw [hconst_val]; exact mul_pos hδ_pos hε) (hmono1.trans hmono2)

/-- Every spectral normalizing mass `spectralMass (uniformPDFReal 0 1) n` of `Uniform(0, 1)` is
strictly positive. -/
theorem spectralMass_uniformPDFReal_pos (n : ℕ) :
    0 < spectralMass (uniformPDFReal 0 1) n := by
  have hev : uniformPDFReal 0 1 =ᶠ[𝓝 (1 / 2)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact uniformPDFReal_zero_one_of_mem_Ioo hx
  have hcont : ContinuousAt (uniformPDFReal 0 1) (1 / 2) := continuousAt_const.congr hev.symm
  have hpos : 0 < uniformPDFReal 0 1 (1 / 2) := by
    rw [uniformPDFReal_zero_one_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; norm_num
  exact spectralMass_pos_of_continuousAt_half isProbabilityDensity_uniformPDFReal_zero_one
    hcont hpos n

end Papers.arxiv_2504_14605
