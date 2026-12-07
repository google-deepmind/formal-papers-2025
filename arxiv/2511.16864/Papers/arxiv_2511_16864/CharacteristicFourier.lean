module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v2),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic-Function Derivatives, $L^2$ Fourier Synthesis, and Gaussian Uniqueness

Formalizes Lemma 2, Proposition 1, Proposition 2, and Remark 1 from `arxiv.tex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap

namespace Papers.arxiv_2511_16864

/-! ### 1. Characteristic Function Derivative, Modified Characteristic Function, and Lemma 2 -/

/-- Formal derivative of the characteristic function of a real Borel measure `μ` at `t`. -/
def charFunDeriv (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, (Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ

/-- Definitional unfolding of `charFunDeriv`. -/
theorem charFunDeriv_def (μ : Measure ℝ) : charFunDeriv μ = fun t : ℝ ↦
    ∫ x : ℝ, (Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ :=
  funext fun _ ↦ by rw [charFunDeriv]

/-- Evaluation of `charFunDeriv μ` at `t`. -/
@[simp, grind =]
theorem charFunDeriv_apply (μ : Measure ℝ) (t : ℝ) : charFunDeriv μ t =
    ∫ x : ℝ, (Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ := by
  rw [charFunDeriv]

/-- Modified characteristic function `ϕ̃_μ(t) = (1 + σSq)⁻¹ * (ϕ_μ'(t) + σSq * t * ϕ_μ(t))`. -/
def tildeCharFun (μ : Measure ℝ) (σSq : ℝ) (t : ℝ) : ℂ :=
  ((1 + σSq : ℝ) : ℂ)⁻¹ * (charFunDeriv μ t + (σSq : ℂ) * (t : ℂ) * charFun μ t)

/-- Definitional unfolding of `tildeCharFun`. -/
theorem tildeCharFun_def (μ : Measure ℝ) (σSq : ℝ) : tildeCharFun μ σSq = fun t : ℝ ↦
    ((1 + σSq : ℝ) : ℂ)⁻¹ * (charFunDeriv μ t + (σSq : ℂ) * (t : ℂ) * charFun μ t) :=
  funext fun _ ↦ by rw [tildeCharFun]

/-- Evaluation of `tildeCharFun μ σSq` at `t`. -/
@[simp, grind =]
theorem tildeCharFun_apply (μ : Measure ℝ) (σSq : ℝ) (t : ℝ) : tildeCharFun μ σSq t =
    ((1 + σSq : ℝ) : ℂ)⁻¹ * (charFunDeriv μ t + (σSq : ℂ) * (t : ℂ) * charFun μ t) := by
  rw [tildeCharFun]

private lemma norm_cexp_ofReal_mul_ofReal_mul_I (t x : ℝ) :
    ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
  rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t * x)

private lemma norm_charFunDeriv_integrand (t x : ℝ) :
    ‖(Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = |x| := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_cexp_ofReal_mul_ofReal_mul_I, mul_one]

private lemma hasDerivAt_cexp_ofReal_mul_I (x t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      ((Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (x : ℂ) * Complex.I)
      (((1 : ℂ) * (x : ℂ)) * Complex.I) t :=
    (Complex.ofRealCLM.hasDerivAt.mul_const (x : ℂ)).mul_const Complex.I
  convert hlin.cexp using 1; ring

/-- Bochner integrability of the `charFunDeriv` integrand under `Integrable id μ`. -/
theorem integrable_charFunDeriv_integrand {μ : Measure ℝ} (hid : Integrable id μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦
      (Complex.I * (x : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
  hid.norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
    rw [norm_charFunDeriv_integrand, id_eq, Real.norm_eq_abs])

/-- Under `Integrable id μ`, `charFun μ` has derivative `charFunDeriv μ t` at every `t : ℝ`. -/
theorem hasDerivAt_charFun_eq_charFunDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable id μ) (t : ℝ) : HasDerivAt (charFun μ) (charFunDeriv μ t) t := by
  rw [show charFun μ = fun u : ℝ ↦ ∫ x : ℝ, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂μ from
    funext fun u ↦ charFun_apply_real u, charFunDeriv_apply]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
    (F' := fun u x : ℝ ↦ (Complex.I * (x : ℂ)) * Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
    (s := Set.univ) (x₀ := t) (μ := μ) (bound := fun x : ℝ ↦ |x|) univ_mem
    (Eventually.of_forall fun u ↦ by fun_prop) ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ (norm_cexp_ofReal_mul_ofReal_mul_I t x).le)) (by fun_prop)
    (ae_of_all _ fun x u _ ↦ (norm_charFunDeriv_integrand u x).le) hid.norm
    (ae_of_all _ fun x u _ ↦ hasDerivAt_cexp_ofReal_mul_I x u)).2

/-- Under `Integrable id μ`, `deriv (charFun μ) = charFunDeriv μ`. -/
theorem deriv_charFun_eq_charFunDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable id μ) (t : ℝ) : deriv (charFun μ) t = charFunDeriv μ t :=
  (hasDerivAt_charFun_eq_charFunDeriv hid t).deriv

/-- Under `Integrable id μ`, `charFun μ` is differentiable on `ℝ`. -/
theorem differentiable_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] (hid : Integrable id μ) :
    Differentiable ℝ (charFun μ) :=
      fun t ↦ (hasDerivAt_charFun_eq_charFunDeriv hid t).differentiableAt

/-- Under `Integrable id μ`, `charFunDeriv μ` is continuous on `ℝ`. -/
theorem continuous_charFunDeriv {μ : Measure ℝ} (hid : Integrable id μ) :
    Continuous (charFunDeriv μ) := by
  rw [charFunDeriv_def]
  exact MeasureTheory.continuous_of_dominated (bound := fun x : ℝ ↦ |x|) (fun t ↦ by fun_prop)
    (fun t ↦ ae_of_all _ fun x ↦ (norm_charFunDeriv_integrand t x).le)
    hid.norm (ae_of_all _ fun x ↦ by fun_prop)

private lemma hasDerivAt_cexp_const_mul_sq_div_two (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((c : ℂ) * (t : ℂ) ^ 2 / 2))
      (Complex.exp ((c : ℂ) * (u : ℂ) ^ 2 / 2) * ((c : ℂ) * (u : ℂ))) u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) ((2 : ℂ) * (u : ℂ) ^ (2 - 1) * 1) u :=
    HasDerivAt.pow (n := 2) (Complex.ofRealCLM.hasDerivAt (x := u))
  exact (by convert (hsq.const_mul (c : ℂ)).div_const (2 : ℂ) using 1; ring :
    HasDerivAt (fun t : ℝ ↦ (c : ℂ) * (t : ℂ) ^ 2 / 2) ((c : ℂ) * (u : ℂ)) u).cexp

/-- FTC identity for `charFun μ` multiplied by the Gaussian integrating factor. -/
theorem integral_cexp_mul_charFunDeriv_add_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable id μ) (σSq τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
        (charFunDeriv μ t + (σSq : ℂ) * (t : ℂ) * charFun μ t) =
      charFun μ τ * Complex.exp ((σSq : ℂ) * (τ : ℂ) ^ 2 / 2) - 1 := by
  let H : ℝ → ℂ := fun u ↦ charFun μ u * Complex.exp ((σSq : ℂ) * (u : ℂ) ^ 2 / 2)
  let H' : ℝ → ℂ := fun u ↦ Complex.exp ((σSq : ℂ) * (u : ℂ) ^ 2 / 2) *
    (charFunDeriv μ u + (σSq : ℂ) * (u : ℂ) * charFun μ u)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt H (H' u) u := fun u _ ↦ by
    convert (hasDerivAt_charFun_eq_charFunDeriv hid u).mul
      (hasDerivAt_cexp_const_mul_sq_div_two σSq u) using 1; dsimp only [H']; ring
  have hcont : Continuous H' := by
    have := (differentiable_charFun hid).continuous; have := continuous_charFunDeriv hid
    dsimp only [H']; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)
  rw [show H 0 = 1 by simp [H, charFun_zero]] at hftc; exact hftc

/-- Characteristic-function difference identity for a real probability measure `μ`. -/
theorem norm_charFun_sub_exp_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable id μ) (σSq τ : ℝ) :
    ‖charFun μ τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ =
      Real.exp (-(σSq * τ ^ 2 / 2)) *
        ‖∫ t in (0 : ℝ)..τ, Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
          (charFunDeriv μ t + (σSq : ℂ) * (t : ℂ) * charFun μ t)‖ := by
  have hfac : charFun μ τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2)) =
      Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2)) *
        (charFun μ τ * Complex.exp ((σSq : ℂ) * (τ : ℂ) ^ 2 / 2) - 1) := by
    rw [mul_sub, mul_one, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      mul_one]
  have hexp : ‖Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ = Real.exp (-(σSq * τ ^ 2 / 2)) := by
    rw [show -((σSq : ℂ) * (τ : ℂ) ^ 2 / 2) = ((-(σSq * τ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [integral_cexp_mul_charFunDeriv_add_eq μ hid σSq τ, hfac, norm_mul, hexp]

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (Measure.map X P) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Random-variable formulation of `norm_charFun_sub_exp_eq` for `X : Ω → ℝ`. -/
theorem norm_charFun_map_sub_exp_eq {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (σSq τ : ℝ) :
    ‖charFun (Measure.map X P) τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ =
      Real.exp (-(σSq * τ ^ 2 / 2)) *
        ‖∫ t in (0 : ℝ)..τ, Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
          (charFunDeriv (Measure.map X P) t +
            (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t)‖ := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  exact norm_charFun_sub_exp_eq (Measure.map X P)
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX) σSq τ

/-! ### 2. Conditional Orthogonality, Fourier Synthesis (Proposition 2), and Gaussian Uniqueness -/

/-- Complex-valued $L^2$ conditional-mean orthogonality. -/
theorem integral_sub_condExpGiven_mul_comp_eq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X W : Ω → ℝ} (hW : Measurable W) (hX : MemLp X 2 P)
    {g : ℝ → ℂ} (hg : Measurable g) (hgW : MemLp (g ∘ W) 2 P) :
    ∫ ω, ((X ω - condExpGiven W X P ω : ℝ) : ℂ) * g (W ω) ∂P = 0 := by
  have hRm : Measurable (fun y ↦ (g y).re) := Complex.measurable_re.comp hg
  have hIm : Measurable (fun y ↦ (g y).im) := Complex.measurable_im.comp hg
  have hRl : MemLp ((fun y ↦ (g y).re) ∘ W) 2 P := hgW.norm.mono'
    (hRm.comp hW).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _))
  have hIl : MemLp ((fun y ↦ (g y).im) ∘ W) 2 P := hgW.norm.mono'
    (hIm.comp hW).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (Complex.abs_im_le_norm _))
  have hres : MemLp (fun ω ↦ X ω - condExpGiven W X P ω) 2 P :=
    hX.sub (by rw [condExpGiven_def]; exact hX.condExp one_le_two)
  let fR : Ω → ℝ := fun ω ↦ (g (W ω)).re * (X ω - condExpGiven W X P ω)
  let fI : Ω → ℝ := fun ω ↦ (g (W ω)).im * (X ω - condExpGiven W X P ω)
  have hfR : Integrable fR P := hRl.integrable_mul hres
  have hfI : Integrable fI P := hIl.integrable_mul hres
  have hdec : (fun ω ↦ ((X ω - condExpGiven W X P ω : ℝ) : ℂ) * g (W ω)) =
      fun ω ↦ (fR ω : ℂ) + (fI ω : ℂ) * Complex.I := by
    ext ω; dsimp only [fR, fI]; conv_lhs => rw [← Complex.re_add_im (g (W ω))]
    push_cast; ring
  have hC : ∀ (u : Ω → ℝ), Integrable u P → (∫ ω, u ω ∂P = 0) → (∫ ω, (u ω : ℂ) ∂P) = 0 :=
    fun u hu h0 ↦ by rw [show (∫ ω, (u ω : ℂ) ∂P) = ((∫ ω, u ω ∂P : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hu, h0, Complex.ofReal_zero]
  rw [hdec, integral_add hfR.ofReal (hfI.ofReal.mul_const _), integral_mul_const,
    hC fR hfR (integral_comp_mul_sub_condExpGiven_eq_zero hW hX hRm hRl),
    hC fI hfI (integral_comp_mul_sub_condExpGiven_eq_zero hW hX hIm hIl)]; simp

private lemma integral_cexp_comp_eq_charFun_map {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P) (t : ℝ) :
    ∫ ω, Complex.exp ((t : ℂ) * (W ω : ℂ) * Complex.I) ∂P = charFun (Measure.map W P) t := by
  rw [charFun_apply_real, integral_map hW (by fun_prop)]

private lemma integral_mul_cexp_comp_eq_neg_I_mul_charFunDeriv_map {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P) (t : ℝ) :
    ∫ ω, (W ω : ℂ) * Complex.exp ((t : ℂ) * (W ω : ℂ) * Complex.I) ∂P =
      (-Complex.I) * charFunDeriv (Measure.map W P) t := by
  rw [charFunDeriv_apply, ← integral_const_mul, integral_map hW (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  rw [← mul_assoc (-Complex.I), ← mul_assoc (-Complex.I), neg_mul,
    show Complex.I * Complex.I = -1 from Complex.I_mul_I]; ring

private lemma charFun_gaussianReal_zero (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = Complex.exp (-(((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp

/-- `charFunDeriv (gaussianReal 0 v) t = -v * t * charFun (gaussianReal 0 v) t`. -/
theorem charFunDeriv_gaussianReal_zero (v : ℝ≥0) (t : ℝ) :
    charFunDeriv (gaussianReal 0 v) t =
      -(((v : ℝ) : ℂ) * (t : ℂ) * charFun (gaussianReal 0 v) t) := by
  have hid : Integrable id (gaussianReal 0 v) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hfun : charFun (gaussianReal 0 v) =
      fun u : ℝ ↦ Complex.exp (((-(v : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) := by
    ext u; rw [charFun_gaussianReal_zero]; congr 1; push_cast; ring
  refine (hasDerivAt_charFun_eq_charFunDeriv hid t).unique ?_
  have h0 := hasDerivAt_cexp_const_mul_sq_div_two (-(v : ℝ)) t
  rw [← hfun] at h0; convert h0 using 1; rw [charFun_gaussianReal_zero]; push_cast; ring

private lemma integrable_of_map_eq_gaussianReal {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : Measure.map Z P = gaussianReal 0 1) :
    Integrable Z P := by
  have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [← hZ] at hid; exact (integrable_map_measure aestronglyMeasurable_id hZm.aemeasurable).mp hid

private lemma memLp_two_of_map_eq_gaussianReal {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : Measure.map Z P = gaussianReal 0 1) :
    MemLp Z 2 P := by
  have hid : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  rw [← hZ] at hid; exact (memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).mp hid

/-- Fourier kernel identity in the additive standard Gaussian observation model $Y = X + Z$. -/
theorem integral_sub_mul_cexp_add_gaussian_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : Integrable X P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq : ℝ} (hσ : 1 + σSq ≠ 0) (t : ℝ) :
    ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I) ∂P =
      (-Complex.I) * tildeCharFun (Measure.map X P) σSq t *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  set a : ℝ := σSq / (1 + σSq)
  let e : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  let xe : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have he_m : Measurable e := by dsimp only [e]; fun_prop
  have hxe_m : Measurable xe := by dsimp only [xe]; fun_prop
  have hi_e : ∀ {W : Ω → ℝ}, Measurable W → Integrable (fun ω ↦ e (W ω)) P := fun hW ↦
    (integrable_const (1 : ℝ)).mono' (he_m.comp hW).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (norm_cexp_ofReal_mul_ofReal_mul_I t _).le)
  have hi_xe : ∀ {W : Ω → ℝ}, Measurable W → Integrable W P →
      Integrable (fun ω ↦ xe (W ω)) P := fun hWm hWi ↦ hWi.norm.mono'
    (hxe_m.comp hWm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      dsimp only [xe]; rw [norm_mul, Complex.norm_real, norm_cexp_ofReal_mul_ofReal_mul_I, mul_one])
  have h1 : Integrable (fun ω ↦ xe (X ω) * e (Z ω)) P :=
    (hXZ.comp hxe_m he_m).integrable_mul (hi_xe hXm hX) (hi_e hZm)
  have h2 : Integrable (fun ω ↦ e (X ω) * xe (Z ω)) P :=
    (hXZ.comp he_m hxe_m).integrable_mul (hi_e hXm)
      (hi_xe hZm (integrable_of_map_eq_gaussianReal hZm hZ))
  have hsplit : (fun ω ↦ ((X ω - a * (X ω + Z ω) : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I)) =
      fun ω ↦ ((1 - a : ℝ) : ℂ) * (xe (X ω) * e (Z ω)) - (a : ℂ) * (e (X ω) * xe (Z ω)) := by
    ext ω; dsimp only [e, xe]
    rw [show Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; ring
  rw [hsplit, integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul, hXZ.integral_fun_comp_mul_comp hXm.aemeasurable hZm.aemeasurable
      hxe_m.aestronglyMeasurable he_m.aestronglyMeasurable,
    hXZ.integral_fun_comp_mul_comp hXm.aemeasurable hZm.aemeasurable
      he_m.aestronglyMeasurable hxe_m.aestronglyMeasurable]
  dsimp only [e, xe]
  rw [integral_mul_cexp_comp_eq_neg_I_mul_charFunDeriv_map hXm.aemeasurable t,
    integral_cexp_comp_eq_charFun_map hZm.aemeasurable t,
    integral_cexp_comp_eq_charFun_map hXm.aemeasurable t,
    integral_mul_cexp_comp_eq_neg_I_mul_charFunDeriv_map hZm.aemeasurable t,
    hZ, charFunDeriv_gaussianReal_zero 1 t, charFun_gaussianReal_zero 1 t]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, tildeCharFun_apply]
  rw [show ((1 - a : ℝ) : ℂ) = ((1 + σSq : ℝ) : ℂ)⁻¹ by
      exact_mod_cast (show 1 - a = (1 + σSq)⁻¹ by dsimp only [a]; field_simp [hσ]; ring),
    show (a : ℂ) = ((1 + σSq : ℝ) : ℂ)⁻¹ * (σSq : ℂ) by
      exact_mod_cast (show a = (1 + σSq)⁻¹ * σSq by dsimp only [a]; ring)]; ring

/-- **Proposition 2 (Fourier synthesis identity, $L^1$ Fourier transform case)**: for
$\hat{g} \in L^1(\mathbb{R})$, $\mathbb{E}[(X - a Y) g(Y)] =
(-i) \int_{\mathbb{R}} \hat{g}(t) \tilde{\phi}_X(t) e^{-t^2 / 2} \, dt$. -/
theorem integral_sub_mul_fourierSynthesis_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : Integrable X P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq : ℝ} (hσ : 1 + σSq ≠ 0)
    {gHat : ℝ → ℂ} (hgHat : Integrable gHat volume) :
    ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) *
        (∫ t : ℝ, gHat t * Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I)) ∂P =
      (-Complex.I) * ∫ t : ℝ,
        gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  set a : ℝ := σSq / (1 + σSq)
  have hWint : Integrable (fun ω ↦ X ω - a * (X ω + Z ω)) P :=
    hX.sub ((hX.add (integrable_of_map_eq_gaussianReal hZm hZ)).const_mul a)
  let Φ : Ω × ℝ → ℂ := fun p ↦ gHat p.2 * (((X p.1 - a * (X p.1 + Z p.1) : ℝ) : ℂ) *
    Complex.exp ((p.2 : ℂ) * ((X p.1 + Z p.1 : ℝ) : ℂ) * Complex.I))
  have hΦ_meas : AEStronglyMeasurable Φ (P.prod volume) := by
    have hX1 : Measurable (fun p : Ω × ℝ ↦ X p.1) := hXm.comp measurable_fst
    have hZ1 : Measurable (fun p : Ω × ℝ ↦ Z p.1) := hZm.comp measurable_fst
    exact hgHat.aestronglyMeasurable.comp_snd.mul (by fun_prop : Measurable fun p : Ω × ℝ ↦
      ((X p.1 - a * (X p.1 + Z p.1) : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) *
        ((X p.1 + Z p.1 : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
  have hΦ_int : Integrable Φ (P.prod volume) :=
    (hWint.norm.mul_prod hgHat.norm).mono' hΦ_meas (ae_of_all _ fun p ↦ by
      dsimp only [Φ]; rw [norm_mul, norm_mul, Complex.norm_real,
        norm_cexp_ofReal_mul_ofReal_mul_I, mul_one, mul_comm])
  have hlhs : (∫ ω, ((X ω - a * (X ω + Z ω) : ℝ) : ℂ) *
        (∫ t : ℝ, gHat t * Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I)) ∂P) =
      ∫ ω, (∫ t : ℝ, Φ (ω, t)) ∂P := integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only [Φ]; ring))
  rw [hlhs, MeasureTheory.integral_integral_swap hΦ_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only [Φ]
  rw [integral_const_mul, integral_sub_mul_cexp_add_gaussian_eq hXm hZm hX hXZ hZ hσ t]; ring

/-- **Remark 1 (ODE characterization)**: `charFunDeriv μ t + v * t * charFun μ t = 0` for all `t`
if and only if `μ = gaussianReal 0 v`. -/
theorem charFunDeriv_add_mul_charFun_eq_zero_iff_eq_gaussianReal (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hid : Integrable id μ) (v : ℝ≥0) :
    (∀ t : ℝ, charFunDeriv μ t + ((v : ℝ) : ℂ) * (t : ℂ) * charFun μ t = 0) ↔
      μ = gaussianReal 0 v := by
  refine ⟨fun hode ↦ Measure.ext_of_charFun (funext fun τ ↦ ?_),
    fun hμ t ↦ by rw [hμ, charFunDeriv_gaussianReal_zero v t, neg_add_cancel]⟩
  rw [charFun_gaussianReal_zero v τ, ← sub_eq_zero, ← norm_eq_zero,
    norm_charFun_sub_exp_eq μ hid (v : ℝ) τ, show (∫ t in (0 : ℝ)..τ, Complex.exp
      (((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) * (charFunDeriv μ t +
        ((v : ℝ) : ℂ) * (t : ℂ) * charFun μ t)) = 0 by
      simp_rw [hode, mul_zero, intervalIntegral.integral_zero], norm_zero, mul_zero]

private lemma lintegral_comp_add_gaussian_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hXZ : IndepFun X Z P) (hZ : Measure.map Z P = gaussianReal 0 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X ω + Z ω) ∂P ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ∫⁻ y, f y := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hZm.aemeasurable).mp hXZ
  have hfp : Measurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  have heq : ∫⁻ ω, f (X ω + Z ω) ∂P =
      ∫⁻ x, (∫⁻ z, f (x + z) ∂(gaussianReal 0 1)) ∂(Measure.map X P) := by
    change ∫⁻ ω, (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (X ω, Z ω) ∂P = _
    rw [← lintegral_map hfp (hXm.prodMk hZm), hprod, hZ, lintegral_prod _ hfp.aemeasurable]
  have : IsProbabilityMeasure (Measure.map X P) :=
    isProbabilityMeasure_map_of_aemeasurable hXm.aemeasurable
  rw [heq]; refine (lintegral_mono fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ,
    mul_one])
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_gaussianPDF 0 1).aemeasurable
    (hf.comp (measurable_const.add measurable_id)).aemeasurable (g := fun z ↦ f (x + z))]
  calc ∫⁻ z, gaussianPDF 0 1 z * f (x + z)
      ≤ ∫⁻ z, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * f (x + z) := lintegral_mono fun z ↦ by
        gcongr; rw [gaussianPDF_def, gaussianPDFReal_def]; refine ENNReal.ofReal_le_ofReal ?_
        simp only [NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two))
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ∫⁻ z, f (x + z) :=
        lintegral_const_mul _ (hf.comp (measurable_const.add measurable_id))
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ∫⁻ y, f y := by rw [lintegral_add_left_eq_self]

private lemma ae_eq_comp_add_gaussian {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hXZ : IndepFun X Z P) (hZ : Measure.map Z P = gaussianReal 0 1)
    {g₁ g₂ : ℝ → ℂ} (hg : g₁ =ᵐ[volume] g₂) :
    (fun ω ↦ g₁ (X ω + Z ω)) =ᵐ[P] fun ω ↦ g₂ (X ω + Z ω) := by
  have hac : Measure.map (fun ω ↦ X ω + Z ω) P ≪ volume :=
    Measure.AbsolutelyContinuous.mk fun s hs hs_vol ↦ by
      have hm : Measurable (fun ω ↦ X ω + Z ω) := hXm.add hZm
      rw [← @lintegral_indicator_one _ _ (Measure.map (fun ω ↦ X ω + Z ω) P) s hs,
        lintegral_map (measurable_one.indicator hs) hm]
      have hle := lintegral_comp_add_gaussian_le hXm hZm hXZ hZ (measurable_one.indicator hs)
      rw [lintegral_indicator_one hs, hs_vol, mul_zero] at hle; exact le_antisymm hle bot_le
  exact ae_of_ae_map (hXm.add hZm).aemeasurable (hac.ae_eq hg)

private lemma integral_norm_sq_eq_toReal_lintegral {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {u : α → ℂ} (hu : AEStronglyMeasurable u μ) :
    ∫ x, ‖u x‖ ^ 2 ∂μ = (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hu.norm.pow 2)]
  congr 1; exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast])

/-- **Proposition 2 ($L^2$ stability of composition with $Y = X + Z$)**: if $X \perp Z$ and
$Z \sim \mathcal{N}(0, 1)$, then every $g \in L^2(\mathbb{R})$ satisfies $g(X + Z) \in L^2(P)$
with $\mathbb{E}[\|g(X + Z)\|^2] \le (2\pi)^{-1/2} \|g\|_{L^2(\mathbb{R})}^2$. -/
theorem memLp_comp_add_gaussian_of_memLp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hXZ : IndepFun X Z P) (hZ : Measure.map Z P = gaussianReal 0 1)
    {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun ω ↦ g (X ω + Z ω)) 2 P ∧
      ∫ ω, ‖g (X ω + Z ω)‖ ^ 2 ∂P ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y, ‖g y‖ ^ 2 := by
  let g' : ℝ → ℂ := hg.aestronglyMeasurable.mk g
  have hg'_ae : g' =ᵐ[volume] g := hg.aestronglyMeasurable.ae_eq_mk.symm
  have hg'_sm := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hcomp_ae := ae_eq_comp_add_gaussian hXm hZm hXZ hZ hg'_ae
  have hcomp_sm : StronglyMeasurable (fun ω ↦ g' (X ω + Z ω)) :=
    hg'_sm.comp_measurable (hXm.add hZm)
  have hlin_le := lintegral_comp_add_gaussian_le hXm hZm hXZ hZ
    (f := fun y ↦ ‖g' y‖ₑ ^ (2 : ℝ)) (by fun_prop)
  have hrhs_lt : ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ∫⁻ y, ‖g' y‖ₑ ^ (2 : ℝ) < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hlt := (hg.ae_eq hg'_ae.symm).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg'_sm.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
  have h_elpn : eLpNorm (fun ω ↦ g' (X ω + Z ω)) 2 P < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hcomp_sm.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hlin_le.trans_lt hrhs_lt).ne
  refine ⟨(eLpNorm_congr_ae hcomp_ae.symm).trans_lt h_elpn, ?_⟩
  have hc1 : (fun ω ↦ ‖g (X ω + Z ω)‖ ^ 2) =ᵐ[P] fun ω ↦ ‖g' (X ω + Z ω)‖ ^ 2 :=
    hcomp_ae.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]
  have hc2 : (fun y ↦ ‖g y‖ ^ 2) =ᵐ[volume] fun y ↦ ‖g' y‖ ^ 2 :=
    hg'_ae.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]
  rw [integral_congr_ae hc1, integral_norm_sq_eq_toReal_lintegral hcomp_sm.aestronglyMeasurable,
    integral_congr_ae hc2, integral_norm_sq_eq_toReal_lintegral hg'_sm.aestronglyMeasurable]
  have h_toReal := ENNReal.toReal_mono hrhs_lt.ne hlin_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))] at h_toReal

private lemma integral_norm_sq_lp_eq_norm_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [integral_norm_sq_eq_toReal_lintegral (Lp.aestronglyMeasurable f), Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one]

private lemma norm_integral_mul_le_sqrt_mul_sqrt {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ x, u x * v x ∂μ‖ ≤ Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (⟨by norm_num, by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (by simpa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hu.norm)
    (by simpa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hv.norm)
  calc ‖∫ x, u x * v x ∂μ‖ ≤ ∫ x, ‖u x * v x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by simp_rw [norm_mul]
    _ ≤ _ := by simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using hcs

private lemma memLp_tildeCharFun_mul_cexp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (σSq : ℝ) :
    MemLp (fun t : ℝ ↦
      tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2))) 2 volume := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  have hid : Integrable id (Measure.map X P) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr (hX.integrable one_le_two)
  have hcont : Continuous (fun t : ℝ ↦
      tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2))) := by
    have := (differentiable_charFun hid).continuous; have := continuous_charFunDeriv hid
    simp_rw [tildeCharFun_apply]; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let A : ℝ := |1 + σSq|⁻¹ * ∫ x : ℝ, |x| ∂(Measure.map X P)
  let B : ℝ := |1 + σSq|⁻¹ * |σSq|
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hB : 0 ≤ B := by positivity
  refine (((integrable_exp_neg_mul_sq zero_lt_one).const_mul (2 * A ^ 2)).add
    ((integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := 2) (by norm_num)).const_mul
      (2 * B ^ 2))).mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have htilde : ‖tildeCharFun (Measure.map X P) σSq t‖ ≤ A + B * |t| := by
    rw [tildeCharFun_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hcfd : ‖charFunDeriv (Measure.map X P) t‖ ≤ ∫ x : ℝ, |x| ∂(Measure.map X P) := by
      rw [charFunDeriv_apply]; exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun x ↦ norm_charFunDeriv_integrand t x))
    have htri : ‖charFunDeriv (Measure.map X P) t +
        (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t‖ ≤
        (∫ x : ℝ, |x| ∂(Measure.map X P)) + |σSq| * |t| := (norm_add_le _ _).trans (add_le_add hcfd
      (by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]; exact mul_le_of_le_one_right (by positivity) (norm_charFun_le_one t)))
    simpa [A, B, mul_add, mul_assoc] using mul_le_mul_of_nonneg_left htri (by positivity)
  have hsq : ‖tildeCharFun (Measure.map X P) σSq t‖ ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * t ^ 2 :=
    (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact
      htilde) : ‖tildeCharFun (Measure.map X P) σSq t‖ ^ 2 ≤ (A + B * |t|) ^ 2).trans
      (by nlinarith [sq_nonneg (A - B * |t|), sq_abs t])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul,
    show ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) by
      rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)],
    mul_pow, show Real.exp (-(t ^ 2 / 2)) ^ 2 = Real.exp (-1 * t ^ 2) by
      rw [← Real.exp_nat_mul]; ring_nf]
  simpa [Real.rpow_two, add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)

private lemma quasiMeasurePreserving_div_two_pi :
    QuasiMeasurePreserving (fun t : ℝ ↦ t / (2 * Real.pi)) volume volume := by
  rw [show (fun t : ℝ ↦ t / (2 * Real.pi)) = fun t : ℝ ↦ (2 * Real.pi)⁻¹ • t by
    ext t; simp [div_eq_mul_inv, mul_comm, smul_eq_mul]]
  exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (by positivity))

private lemma memLp_fourier_div_two_pi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ ((2 * Real.pi)⁻¹ : ℂ) * (𝓕 f (t / (2 * Real.pi)))) 2 volume ∧
      ∫ t : ℝ, ‖((2 * Real.pi)⁻¹ : ℂ) * (𝓕 f (t / (2 * Real.pi)))‖ ^ 2 =
        (2 * Real.pi)⁻¹ * ‖f‖ ^ 2 := by
  let Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hf_lp := Lp.memLp Ff
  have hnorm : (fun t : ℝ ↦ ‖((2 * Real.pi)⁻¹ : ℂ) * (Ff (t / (2 * Real.pi)))‖ ^ 2) =
      fun t : ℝ ↦ (2 * Real.pi)⁻¹ ^ 2 * ‖(Ff : ℝ → ℂ) (t / (2 * Real.pi))‖ ^ 2 := by
    ext t; rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      mul_pow]
  have h_sq : Integrable (fun t : ℝ ↦ ‖((2 * Real.pi)⁻¹ : ℂ) * (Ff (t / (2 * Real.pi)))‖ ^ 2)
      volume := by
    rw [hnorm]; exact (((memLp_two_iff_integrable_sq_norm
      hf_lp.aestronglyMeasurable).mp hf_lp).comp_div (by positivity : 2 * Real.pi ≠ 0)).const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm ((hf_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
    quasiMeasurePreserving_div_two_pi).const_mul _)).mpr h_sq, ?_⟩
  rw [hnorm, integral_const_mul, Measure.integral_comp_div (fun u : ℝ ↦ ‖(Ff : ℝ → ℂ) u‖ ^ 2)
    (2 * Real.pi), smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    integral_norm_sq_lp_eq_norm_sq Ff,
      MeasureTheory.Lp.norm_fourier_eq]; field_simp [Real.pi_ne_zero]

private lemma integral_two_pi_inv_mul_comp_div_eq (f K : ℝ → ℂ) :
    ∫ t : ℝ, ((2 * Real.pi)⁻¹ : ℂ) * f (t / (2 * Real.pi)) * K t =
      ∫ u : ℝ, f u * K (2 * Real.pi * u) := by
  have h1 : (fun t : ℝ ↦ ((2 * Real.pi)⁻¹ : ℂ) * f (t / (2 * Real.pi)) * K t) =
      fun t : ℝ ↦ ((2 * Real.pi)⁻¹ : ℂ) *
        (f (t / (2 * Real.pi)) * K (2 * Real.pi * (t / (2 * Real.pi)))) := by
    ext t; rw [mul_assoc, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  rw [h1, integral_const_mul, Measure.integral_comp_div (fun u : ℝ ↦ f u * K (2 * Real.pi * u))
    (2 * Real.pi), abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul, ← mul_assoc,
    show ((2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 by
      exact_mod_cast inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]

private lemma integral_sub_mul_schwartz_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq : ℝ} (hσ : 1 + σSq ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) *
        (φ.toLp 2 volume) (X ω + Z ω) ∂P = (-Complex.I) * ∫ t : ℝ,
      (((2 * Real.pi)⁻¹ : ℂ) * (𝓕 (φ.toLp 2 volume) (t / (2 * Real.pi)))) *
        tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  let φHat : ℝ → ℂ := fun t ↦ ((2 * Real.pi)⁻¹ : ℂ) * (𝓕 (φ : ℝ → ℂ) (t / (2 * Real.pi)))
  have hφF_int : Integrable (𝓕 (φ : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable
  have hinv : ∀ x : ℝ, (φ : ℝ → ℂ) x =
      ∫ t : ℝ, φHat t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := fun x ↦ by
    have h0 := congrFun (Continuous.fourierInv_fourier_eq φ.continuous φ.integrable hφF_int) x
    rw [Real.fourierInv_eq'] at h0; dsimp only [φHat]
    rw [integral_two_pi_inv_mul_comp_div_eq (𝓕 (φ : ℝ → ℂ))
      (fun t ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)), ← h0]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [show inner ℝ u x = u * x from mul_comm x u, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring)
  have hf_ae : ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 (φ : ℝ → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]; exact ((𝓕 φ).coeFn_toLp 2 volume).trans
      (Eventually.of_forall fun _ ↦ SchwartzMap.fourier_coe φ ▸ rfl)
  have hlhs : ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) *
        (φ.toLp 2 volume) (X ω + Z ω) ∂P =
      ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) *
        (∫ t : ℝ, φHat t * Complex.exp ((t : ℂ) * ((X ω + Z ω : ℝ) : ℂ) * Complex.I)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_comp_add_gaussian hXm hZm hXZ hZ (φ.coeFn_toLp 2 volume)] with ω hω
    rw [hω, hinv]
  rw [hlhs, integral_sub_mul_fourierSynthesis_eq hXm hZm (hX.integrable one_le_two) hXZ hZ hσ
    ((hφF_int.comp_div (by positivity : 2 * Real.pi ≠ 0)).const_mul _)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [quasiMeasurePreserving_div_two_pi.tendsto_ae.eventually hf_ae] with t ht; rw [ht]

/-- **Proposition 2 ($L^2(\mathbb{R})$ Fourier synthesis)**: for `g ∈ L²(ℝ)`,
`gHat t = (2π)⁻¹ * 𝓕 g (t / (2π))`, `gHat t * ϕ̃_X(t) * e^(-t²/2) ∈ L¹(ℝ)` and
`𝔼[(X - σ²/(1+σ²) Y) g(Y)] = -i ∫ gHat(t) ϕ̃_X(t) e^(-t²/2) dt`. -/
theorem integral_sub_mul_comp_add_gaussian_eq_of_memLp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq : ℝ} (hσ : 1 + σSq ≠ 0)
    {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    let gHat : ℝ → ℂ := fun t ↦ ((2 * Real.pi)⁻¹ : ℂ) * (𝓕 (hg.toLp g) (t / (2 * Real.pi)))
    Integrable (fun t : ℝ ↦
      gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2)))
      volume ∧
    ∫ ω, ((X ω - (σSq / (1 + σSq)) * (X ω + Z ω) : ℝ) : ℂ) * g (X ω + Z ω) ∂P =
      (-Complex.I) * ∫ t : ℝ,
        gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  set a : ℝ := σSq / (1 + σSq)
  let W : Ω → ℂ := fun ω ↦ ((X ω - a * (X ω + Z ω) : ℝ) : ℂ)
  let w : ℝ → ℂ := fun t ↦
    tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2))
  let fHat : Lp ℂ 2 (volume : Measure ℝ) → ℝ → ℂ := fun f t ↦
    ((2 * Real.pi)⁻¹ : ℂ) * (𝓕 f (t / (2 * Real.pi)))
  have hW_lp : MemLp W 2 P := by
    have h1 : MemLp (fun ω ↦ X ω - a * (X ω + Z ω)) 2 P :=
      hX.sub ((hX.add (memLp_two_of_map_eq_gaussianReal hZm hZ)).const_mul a)
    exact h1.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable
      h1.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        dsimp only [W]; rw [Complex.norm_real, Real.norm_eq_abs])
  have hw_lp := memLp_tildeCharFun_mul_cexp hX σSq
  have hint_fn : ∀ f, Integrable (fun t ↦ fHat f t * w t) volume :=
    fun f ↦ (memLp_fourier_div_two_pi f).1.integrable_mul hw_lp
  have hi_comp : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Integrable (fun ω ↦ W ω * (f : ℝ → ℂ) (X ω + Z ω)) P :=
    fun f ↦ hW_lp.integrable_mul (memLp_comp_add_gaussian_of_memLp hXm hZm hXZ hZ (Lp.memLp f)).1
  refine ⟨(hint_fn (hg.toLp g)).congr (ae_of_all _ fun t ↦ by dsimp only [fHat, w]; ring), ?_⟩
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, W ω * (f : ℝ → ℂ) (X ω + Z ω) ∂P
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (hi_comp f₁) (hi_comp f₂)]; refine integral_congr_ae ?_
        filter_upwards [ae_eq_comp_add_gaussian hXm hZm hXZ hZ (Lp.coeFn_add f₁ f₂)] with ω hω
        dsimp only [Pi.add_apply] at hω; rw [hω, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [ae_eq_comp_add_gaussian hXm hZm hXZ hZ (Lp.coeFn_smul c f)] with ω hω
        dsimp only [Pi.smul_apply, smul_eq_mul] at hω; rw [hω]; ring }
    (Real.sqrt (∫ ω, ‖W ω‖ ^ 2 ∂P) * Real.sqrt (Real.sqrt (2 * Real.pi))⁻¹) fun f ↦ by
      have hf := memLp_comp_add_gaussian_of_memLp hXm hZm hXZ hZ (Lp.memLp f)
      have hrt : Real.sqrt (∫ ω, ‖(f : ℝ → ℂ) (X ω + Z ω)‖ ^ 2 ∂P) ≤
          Real.sqrt (Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖ :=
        (Real.sqrt_le_sqrt ((integral_norm_sq_lp_eq_norm_sq f) ▸ hf.2)).trans_eq (by
          rw [Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_sq (norm_nonneg _)])
      exact (norm_integral_mul_le_sqrt_mul_sqrt hW_lp hf.1).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _))
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ (-Complex.I) * ∫ t : ℝ, fHat f t * w t
      map_add' := fun f₁ f₂ ↦ by
        have hadd : ((𝓕 (f₁ + f₂) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            ((𝓕 f₁ : Lp ℂ 2 volume) : ℝ → ℂ) + ((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) := by
          rw [FourierAdd.fourier_add]; exact Lp.coeFn_add (𝓕 f₁) (𝓕 f₂)
        rw [← mul_add,
          ← integral_add (hint_fn f₁) (hint_fn f₂)]; congr 1; refine integral_congr_ae ?_
        filter_upwards [quasiMeasurePreserving_div_two_pi.tendsto_ae.eventually hadd] with t ht
        dsimp only [fHat, Pi.add_apply] at ht ⊢; rw [ht]; ring
      map_smul' := fun c f ↦ by
        have hsmul : ((𝓕 (c • f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            c • ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) := by
          rw [FourierSMul.fourier_smul]; exact Lp.coeFn_smul c (𝓕 f)
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm]; congr 1; rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [quasiMeasurePreserving_div_two_pi.tendsto_ae.eventually hsmul] with t ht
        dsimp only [fHat, Pi.smul_apply, smul_eq_mul] at ht ⊢; rw [ht]; ring }
    (Real.sqrt (∫ t : ℝ, ‖w t‖ ^ 2) * Real.sqrt (2 * Real.pi)⁻¹) fun f ↦ by
      have hf_hat := memLp_fourier_div_two_pi f; change ‖(-Complex.I) * _‖ ≤ _
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, show (∫ t : ℝ, fHat f t * w t) =
        ∫ t : ℝ, w t * fHat f t from integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)]
      refine (norm_integral_mul_le_sqrt_mul_sqrt hw_lp hf_hat.1).trans ?_
      rw [hf_hat.2, Real.sqrt_mul (inv_nonneg.mpr (by positivity)), Real.sqrt_sq (norm_nonneg _),
        mul_assoc]
  have hL₁ : ∀ f, L₁ f = ∫ ω, W ω * (f : ℝ → ℂ) (X ω + Z ω) ∂P := fun _ ↦
    LinearMap.mkContinuous_apply _ _ _ _
  have hL₂ : ∀ f, L₂ f = (-Complex.I) * ∫ t : ℝ, fHat f t * w t := fun _ ↦
    LinearMap.mkContinuous_apply _ _ _ _
  have h_eq_op : (L₁ : Lp ℂ 2 volume → ℂ) = L₂ :=
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (by norm_num)
      (μ := volume)).equalizer L₁.continuous L₂.continuous (funext fun φ ↦ by
        dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]; rw [hL₁, hL₂]
        simpa only [fHat, w, mul_assoc] using integral_sub_mul_schwartz_eq hXm hZm hX hXZ hZ hσ φ)
  have hlhs_eq : ∫ ω, W ω * g (X ω + Z ω) ∂P = L₁ (hg.toLp g) := by
    rw [hL₁]; refine integral_congr_ae ?_
    filter_upwards [ae_eq_comp_add_gaussian hXm hZm hXZ hZ hg.coeFn_toLp] with ω hω; rw [hω]
  rw [hlhs_eq, congrFun h_eq_op (hg.toLp g), hL₂]; simp only [fHat, w, mul_assoc]

/-- **Remark 1 ($L^2(\mathbb{R})$ characterization)**: orthogonality for all `g ∈ L²(ℝ)` holds
if and only if `Measure.map X P = gaussianReal 0 v`. -/
theorem forall_integral_sub_mul_eq_zero_iff_eq_gaussianReal {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) (v : ℝ≥0) :
    (∀ g : ℝ → ℂ, MemLp g 2 volume →
      ∫ ω, ((X ω - ((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) : ℝ) : ℂ) *
        g (X ω + Z ω) ∂P = 0) ↔ Measure.map X P = gaussianReal 0 v := by
  have hσ : 1 + (v : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one v.coe_nonneg).ne'
  have : IsProbabilityMeasure (Measure.map X P) :=
    isProbabilityMeasure_map_of_aemeasurable hXm.aemeasurable
  have hid : Integrable id (Measure.map X P) :=
    (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr (hX.integrable one_le_two)
  refine ⟨fun h0 ↦ ?_, fun hμ g hg ↦ ?_⟩
  · let w : ℝ → ℂ := fun t ↦
      tildeCharFun (Measure.map X P) (v : ℝ) t * Complex.exp (-((t : ℂ) ^ 2 / 2))
    have hw_cont : Continuous w := by
      have := (differentiable_charFun hid).continuous; have := continuous_charFunDeriv hid
      simp_rw [w, tildeCharFun_apply]; fun_prop
    have hw_comp_cont : Continuous (fun u : ℝ ↦ w (2 * Real.pi * u)) :=
      hw_cont.comp (continuous_const.mul continuous_id)
    have h_zero_test : ∀ η : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η →
        ∫ u : ℝ, η u • w (2 * Real.pi * u) = 0 := fun η hη_diff hη_supp ↦ by
      let ψ : 𝓢(ℝ, ℂ) := (hη_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        ((Complex.ofRealCLM.contDiff.of_le le_top).comp hη_diff)
      let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
      have hφ_lp : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
      have h_lhs0 := h0 (φ : ℝ → ℂ) hφ_lp
      rw [(integral_sub_mul_comp_add_gaussian_eq_of_memLp hXm hZm hX hXZ hZ hσ hφ_lp).2] at h_lhs0
      have h_int0 := (mul_eq_zero.mp h_lhs0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      have hf_ae : ((𝓕 (hφ_lp.toLp (φ : ℝ → ℂ)) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          (ψ : ℝ → ℂ) := by
        rw [show hφ_lp.toLp (φ : ℝ → ℂ) = φ.toLp 2 volume from
            Lp.ext (hφ_lp.coeFn_toLp.trans (φ.coeFn_toLp 2 volume).symm),
          SchwartzMap.toLp_fourier_eq, show 𝓕 φ = ψ from FourierInvPair.fourier_fourierInv_eq ψ]
        exact ψ.coeFn_toLp 2 volume
      have h_comp_ae : ∫ t : ℝ, ((2 * Real.pi)⁻¹ : ℂ) * (ψ (t / (2 * Real.pi))) * w t = 0 := by
        rw [← h_int0]; refine integral_congr_ae ?_
        filter_upwards [quasiMeasurePreserving_div_two_pi.tendsto_ae.eventually hf_ae] with t ht
        rw [ht]; ring
      rw [integral_two_pi_inv_mul_comp_div_eq (ψ : ℝ → ℂ) w] at h_comp_ae
      rwa [show (fun u : ℝ ↦ η u • w (2 * Real.pi * u)) = fun u : ℝ ↦ ψ u * w (2 * Real.pi * u)
        from funext fun u ↦ by rw [Complex.real_smul]; rfl]
    have h_all_u : (fun u : ℝ ↦ w (2 * Real.pi * u)) = 0 := Measure.eq_of_ae_eq
      (ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_comp_cont.locallyIntegrable h_zero_test)
      hw_comp_cont continuous_zero
    refine (charFunDeriv_add_mul_charFun_eq_zero_iff_eq_gaussianReal (Measure.map X P) hid v).mp
      fun t ↦ ?_
    have hwt : w t = 0 := by
      have hu := congrFun h_all_u (t / (2 * Real.pi)); dsimp only [Pi.zero_apply] at hu
      rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at hu
    have htilde := (mul_eq_zero.mp hwt).resolve_right (Complex.exp_ne_zero _)
    rw [tildeCharFun_apply] at htilde
    exact (mul_eq_zero.mp htilde).resolve_left (inv_ne_zero (by exact_mod_cast hσ))
  · rw [(integral_sub_mul_comp_add_gaussian_eq_of_memLp hXm hZm hX hXZ hZ hσ hg).2]
    have hode := (charFunDeriv_add_mul_charFun_eq_zero_iff_eq_gaussianReal
      (Measure.map X P) hid v).mpr hμ
    simp_rw [tildeCharFun_apply, hode, mul_zero, zero_mul, integral_zero, mul_zero]

end Papers.arxiv_2511_16864
