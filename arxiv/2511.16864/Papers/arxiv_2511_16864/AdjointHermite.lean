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

public import Papers.arxiv_2511_16864.Defs
public import Papers.arxiv_2511_16864.GaussianMoments
public import PaperLib.Analysis.SpecialFunctions.DawsonBounds
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import TauCeti.Analysis.Fourier.Inversion

/-! # Adjoint Preimages of Scaled Hermite Functions via the Dawson Function

This module formalizes Section 2.4 (Proposition 5) of Barnes and Dytso, *Functional uniqueness and
stability of Gaussian priors in optimal $L^1$ estimation* (`arXiv:2511.16864v2`), constructing for
each $n \ge 1$ and $a \in (0, 1)$ a function $\varphi_n$ with $T_a^*[\varphi_n] = H_n$,
$e^{-\frac{1-a}{2}y^2}\varphi_n \in L^2(\mathbb{R})$, and
$\|\mathcal{F}[e^{-\frac{1-a}{2}y^2}\varphi_n]\|_1 = \mathcal{O}(n^{1/4})$.

## Main declarations
* `Papers.arxiv_2511_16864.gaussianWeight`, `Papers.arxiv_2511_16864.weightedScaledHermite`,
  `Papers.arxiv_2511_16864.signGaussianKernel`,
  `Papers.arxiv_2511_16864.fourier_signGaussianKernel`,
  `Papers.arxiv_2511_16864.fourier_signGaussianKernel_eq_mul_dawsonKernel`,
  `Papers.arxiv_2511_16864.adjointPreimageFourier`,
  `Papers.arxiv_2511_16864.weightedAdjointPreimage`, `Papers.arxiv_2511_16864.adjointPreimage`,
  `Papers.arxiv_2511_16864.opTStar_adjointPreimage_eq_scaledHermite`,
  `Papers.arxiv_2511_16864.memLp_two_gaussianWeight_mul_adjointPreimage`,
  `Papers.arxiv_2511_16864.exists_const_integral_norm_fourier_adjointPreimage_le`,
  `Papers.arxiv_2511_16864.exists_adjointPreimage_scaledHermite`:
  Fourier-analytic construction of $\varphi_n$ via `Real.dawson` / `Real.dawsonKernel` and
  Proposition 5.

## Source correspondence
* Section 2.4 (`\label{prop:Hermite_output}`, Proposition 5, Eqs. (19)–(33), lines 376–441). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology FourierTransform Interval

namespace Papers.arxiv_2511_16864

private lemma iint {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

/-! ### 1. Gaussian Weight, Kernel Fourier Transforms, and Dawson Kernel -/

/-- The Gaussian weight function `ϕ₀(y) = exp(-(1 - a) y² / 2)`. -/
noncomputable def gaussianWeight (a y : ℝ) : ℝ := Real.exp (-(1 - a) * y ^ 2 / 2)

/-- Function-level unfolding of `gaussianWeight`. -/
theorem gaussianWeight_def (a : ℝ) :
    gaussianWeight a = fun y : ℝ ↦ Real.exp (-(1 - a) * y ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `gaussianWeight`. -/
@[simp, grind =]
theorem gaussianWeight_apply (a y : ℝ) :
    gaussianWeight a y = Real.exp (-(1 - a) * y ^ 2 / 2) := by rfl

/-- The Gaussian weight `gaussianWeight a y` is strictly positive everywhere. -/
theorem gaussianWeight_pos (a y : ℝ) : 0 < gaussianWeight a y := Real.exp_pos _

/-- Continuity of `gaussianWeight a`. -/
@[fun_prop]
theorem continuous_gaussianWeight (a : ℝ) : Continuous (gaussianWeight a) := by
  rw [gaussianWeight_def]
  fun_prop

/-- Weighted dilated Hermite function `exp(-a (1 - a) x² / 2) * scaledHermite a n (a * x)`. -/
noncomputable def weightedScaledHermite (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-a * (1 - a) * x ^ 2 / 2) * scaledHermite a n (a * x)

/-- Function-level unfolding of `weightedScaledHermite`. -/
theorem weightedScaledHermite_def (a : ℝ) (n : ℕ) :
    weightedScaledHermite a n =
      fun x : ℝ ↦ Real.exp (-a * (1 - a) * x ^ 2 / 2) * scaledHermite a n (a * x) := by rfl

/-- Pointwise evaluation of `weightedScaledHermite`. -/
@[simp, grind =]
theorem weightedScaledHermite_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    weightedScaledHermite a n x =
      Real.exp (-a * (1 - a) * x ^ 2 / 2) * scaledHermite a n (a * x) := by rfl

/-- The sign-Gaussian convolution kernel `sign(x) exp(-a x² / 2)`. -/
noncomputable def signGaussianKernel (a x : ℝ) : ℝ :=
  Real.sign x * Real.exp (-a * x ^ 2 / 2)

/-- Function-level unfolding of `signGaussianKernel`. -/
theorem signGaussianKernel_def (a : ℝ) :
    signGaussianKernel a = fun x : ℝ ↦ Real.sign x * Real.exp (-a * x ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `signGaussianKernel`. -/
@[simp, grind =]
theorem signGaussianKernel_apply (a x : ℝ) :
    signGaussianKernel a x = Real.sign x * Real.exp (-a * x ^ 2 / 2) := by rfl

/-- Odd symmetry of `signGaussianKernel a`. -/
theorem signGaussianKernel_neg (a x : ℝ) :
    signGaussianKernel a (-x) = -signGaussianKernel a x := by
  simp only [signGaussianKernel_apply, Real.sign_neg, neg_sq, neg_mul]

/-- For `0 < a`, `signGaussianKernel a` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_signGaussianKernel {a : ℝ} (ha : 0 < a) :
    Integrable (signGaussianKernel a) volume := by
  refine (integrable_exp_neg_mul_sq (half_pos ha)).mono
    (TauCeti.measurable_real_sign.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [signGaussianKernel_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    show -a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring]
  have hs : |Real.sign x| ≤ 1 := by rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hs

/-- Expressing `weightedScaledHermite a n x` as a multiple of
`iteratedDeriv n (exp(-a(1-a)u²))`. -/
theorem weightedScaledHermite_eq_const_mul_iteratedDeriv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) (x : ℝ) :
    weightedScaledHermite a n x =
      (1 / (a ^ n * hermiteNormConst a n)) *
        iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(a * (1 - a) * u ^ 2))) x := by
  have ha_ne : a ≠ 0 := ha0.ne'
  have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hfun : (fun u : ℝ ↦ Real.exp (-(a * (1 - a) * u ^ 2))) =
      fun u : ℝ ↦ Real.exp (-((a * u) ^ 2 / hermiteVar a)) := by
    ext u; rw [hermiteVar_apply]; congr 1; field_simp
  have hsmooth : ContDiff ℝ n (fun v : ℝ ↦ Real.exp (-(v ^ 2 / hermiteVar a))) := by fun_prop
  rw [hfun, congrFun (iteratedDeriv_comp_const_mul hsmooth a) x, weightedScaledHermite_apply,
    scaledHermite_apply]
  have hexp : Real.exp (-a * (1 - a) * x ^ 2 / 2) *
      Real.exp ((a * x) ^ 2 / (2 * hermiteVar a)) = 1 := by
    rw [← Real.exp_add, hermiteVar_apply]
    have hzero : -a * (1 - a) * x ^ 2 / 2 + (a * x) ^ 2 / (2 * (a / (1 - a))) = 0 := by
      field_simp; ring
    rw [hzero, Real.exp_zero]
  have han : a ^ n ≠ 0 := pow_ne_zero n ha_ne
  rw [show Real.exp (-a * (1 - a) * x ^ 2 / 2) *
      (1 / hermiteNormConst a n * Real.exp ((a * x) ^ 2 / (2 * hermiteVar a)) *
        iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) (a * x)) =
      (Real.exp (-a * (1 - a) * x ^ 2 / 2) * Real.exp ((a * x) ^ 2 / (2 * hermiteVar a))) *
        (1 / hermiteNormConst a n *
          iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) (a * x)) by ring,
    hexp, one_mul]
  field_simp [han]

/-- For `a ∈ (0, 1)`, `weightedScaledHermite a n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_weightedScaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Continuous (weightedScaledHermite a n) := by
  rw [weightedScaledHermite_def]
  exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-a * (1 - a) * x ^ 2 / 2)).mul
    ((continuous_scaledHermite ha0 ha1 n).comp (by fun_prop))

/-- For `a ∈ (0, 1)`, `weightedScaledHermite a n` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_weightedScaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Integrable (weightedScaledHermite a n) volume := by
  refine ((integrable_scaledHermite ha0 ha1 n).comp_mul_left' ha0.ne').mono
    (continuous_weightedScaledHermite ha0 ha1 n).aestronglyMeasurable ?_
  filter_upwards with x
  rw [weightedScaledHermite_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hnn : 0 ≤ a * (1 - a) * x ^ 2 := by positivity
  linarith

private lemma integrable_iteratedDeriv_exp_neg_mul_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (k : ℕ) :
    Integrable (iteratedDeriv k (fun u : ℝ ↦ Real.exp (-(a * (1 - a) * u ^ 2)))) volume := by
  have hak : a ^ k ≠ 0 := pow_ne_zero k ha0.ne'
  have hK : hermiteNormConst a k ≠ 0 := hermiteNormConst_ne_zero ha0 ha1 k
  have hfun : iteratedDeriv k (fun u : ℝ ↦ Real.exp (-(a * (1 - a) * u ^ 2))) =
      fun x : ℝ ↦ (a ^ k * hermiteNormConst a k) * weightedScaledHermite a k x := by
    ext x
    rw [weightedScaledHermite_eq_const_mul_iteratedDeriv ha0 ha1 k x]
    field_simp [hak, hK]
  rw [hfun]
  exact (integrable_weightedScaledHermite ha0 ha1 k).const_mul _

private lemma iteratedDeriv_ofReal_comp {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) :
    iteratedDeriv n (fun u : ℝ ↦ (f u : ℂ)) =
      fun u : ℝ ↦ Complex.ofReal (iteratedDeriv n f u) := by
  ext x
  have hsmul : (fun u : ℝ ↦ (f u : ℂ)) = fun u : ℝ ↦ f u • (1 : ℂ) := by ext u; simp
  rw [hsmul, iteratedDeriv_smul_const (𝔸 := ℝ) hf.contDiffAt (1 : ℂ)]
  simp

private lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ c * f x) ω = c * 𝓕 f ω := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)

/-- Explicit formula for the Fourier transform of `weightedScaledHermite a n` for
`a ∈ (0, 1)`. -/
theorem fourier_weightedScaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (weightedScaledHermite a n x : ℂ)) ω =
      (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
        (2 * Real.pi * Complex.I / a) ^ n * (ω : ℂ) ^ n *
        Complex.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)) : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(a * (1 - a) * u ^ 2))
  let gC : ℝ → ℂ := fun u ↦ (g u : ℂ)
  have hg_smooth : ∀ k : ℕ, ContDiff ℝ k g := fun k ↦ by dsimp [g]; fun_prop
  have hgC_smooth : ContDiff ℝ (n : ℕ∞) gC := Complex.ofRealCLM.contDiff.comp (hg_smooth n)
  have hgC_int : ∀ (k : ℕ), (k : ℕ∞) ≤ (n : ℕ∞) → Integrable (iteratedDeriv k gC) volume := by
    intro k _
    rw [iteratedDeriv_ofReal_comp (hg_smooth k)]
    exact (integrable_iteratedDeriv_exp_neg_mul_sq ha0 ha1 k).ofReal
  have hrew : (fun x : ℝ ↦ (weightedScaledHermite a n x : ℂ)) =
      fun x : ℝ ↦ ((1 / (a ^ n * hermiteNormConst a n) : ℝ) : ℂ) * iteratedDeriv n gC x := by
    ext x
    rw [iteratedDeriv_ofReal_comp (hg_smooth n),
      weightedScaledHermite_eq_const_mul_iteratedDeriv ha0 ha1 n x, Complex.ofReal_mul]
  rw [hrew, fourier_const_mul, congrFun (Real.fourier_iteratedDeriv hgC_smooth hgC_int le_rfl) ω,
    smul_eq_mul]
  let b : ℂ := ((a * (1 - a) / Real.pi : ℝ) : ℂ)
  have hb_pos : 0 < a * (1 - a) / Real.pi := div_pos (mul_pos ha0 (sub_pos.mpr ha1)) Real.pi_pos
  have hgC_eq : gC = fun u : ℝ ↦ Complex.exp (-Real.pi * b * (u : ℂ) ^ 2) := by
    ext u; dsimp [gC, g, b]; rw [Complex.ofReal_exp]; congr 1; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hgC_eq, congrFun (fourier_gaussian_pi (by simp [b, hb_pos] : 0 < b.re)) ω]
  have hcpow : (1 : ℂ) / b ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / (a * (1 - a))) : ℝ) : ℂ) := by
    dsimp [b]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hb_pos.le,
      ← Complex.ofReal_one, ← Complex.ofReal_div, one_div, ← Real.inv_rpow hb_pos.le, inv_div,
      Real.sqrt_eq_rpow]
  have hexp_eq : -(Real.pi : ℂ) / b * (ω : ℂ) ^ 2 =
      (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)) : ℝ) : ℂ) := by
    dsimp [b]; push_cast
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have h1a_ne : (1 : ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.mpr ha1).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [ha_ne, h1a_ne, hpi_ne]
  rw [hcpow, hexp_eq, div_pow]
  push_cast
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have han_ne : (a : ℂ) ^ n ≠ 0 := pow_ne_zero n ha_ne
  have hK_ne : (hermiteNormConst a n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hermiteNormConst_ne_zero ha0 ha1 n)
  field_simp [ha_ne, han_ne, hK_ne]
  ring

private noncomputable def signGaussianHalfSin (a ω : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2 / 2) * Real.sin (2 * Real.pi * ω * x)

private lemma signGaussianHalfSin_zero (a : ℝ) : signGaussianHalfSin a 0 = 0 := by
  simp [signGaussianHalfSin]

private lemma integrableOn_exp_mul_sin {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x ^ 2 / 2) * Real.sin (2 * Real.pi * ω * x))
      (Ioi 0) volume := by
  refine (integrable_exp_neg_mul_sq (half_pos ha)).integrableOn.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma integrableOn_mul_exp_mul_cos {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2 / 2) * Real.cos (2 * Real.pi * ω * x))
      (Ioi 0) volume := by
  refine (integrable_abs_pow_mul_exp_neg_mul_sq (half_pos ha) 1).integrableOn.mono'
    (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_one,
    show -a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)
    (Real.abs_cos_le_one _)

private lemma fourier_signGaussianKernel_eq_halfSin {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω =
      -2 * Complex.I * (signGaussianHalfSin a ω : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let c : ℝ := 2 * Real.pi * ω
  let f₁ : ℝ → ℝ := fun x ↦ signGaussianKernel a x * Real.cos (c * x)
  let f₂ : ℝ → ℝ := fun x ↦ signGaussianKernel a x * Real.sin (c * x)
  have hmeas : AEStronglyMeasurable (signGaussianKernel a) volume :=
    (TauCeti.measurable_real_sign.mul (by fun_prop)).aestronglyMeasurable
  have hf₁_int : Integrable f₁ volume := by
    refine (integrable_signGaussianKernel ha).mono (hmeas.mul (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hf₂_int : Integrable f₂ volume := by
    refine (integrable_signGaussianKernel ha).mono (hmeas.mul (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hexp : (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * ω) * Complex.I) • (signGaussianKernel a x : ℂ)) =
      fun x : ℝ ↦ (f₁ x : ℂ) - Complex.I * (f₂ x : ℂ) := by
    ext x
    rw [smul_eq_mul, Complex.exp_mul_I,
      show ((-2 * Real.pi * x * ω : ℝ) : ℂ) = -((c * x : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [f₁, f₂]; push_cast; ring
  have hf₁_zero : ∫ x : ℝ, f₁ x = 0 := by
    have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf₁_int).symm
    have hIic : (∫ x in (Ioi (0 : ℝ))ᶜ, f₁ x) = -(∫ x in Ioi (0 : ℝ), f₁ x) := by
      rw [compl_Ioi, ← integral_neg,
        show (∫ x in Iic (0 : ℝ), f₁ x) = ∫ x in Ioi (0 : ℝ), f₁ (-x) by simp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp [f₁]; rw [signGaussianKernel_neg, mul_neg, Real.cos_neg, neg_mul]
    linarith
  have hf₂_eq : ∫ x : ℝ, f₂ x = 2 * signGaussianHalfSin a ω := by
    have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf₂_int).symm
    have hIic : (∫ x in (Ioi (0 : ℝ))ᶜ, f₂ x) = ∫ x in Ioi (0 : ℝ), f₂ x := by
      rw [compl_Ioi, show (∫ x in Iic (0 : ℝ), f₂ x) = ∫ x in Ioi (0 : ℝ), f₂ (-x) by simp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp [f₂]; rw [signGaussianKernel_neg, mul_neg, Real.sin_neg, mul_neg, neg_mul, neg_neg]
    have hIoi : (∫ x in Ioi (0 : ℝ), f₂ x) = signGaussianHalfSin a ω :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        dsimp [f₂, c]; rw [signGaussianKernel_apply, Real.sign_of_pos hx, one_mul]
    rw [hsplit, hIic, hIoi, two_mul]
  have hsub := integral_sub hf₁_int.ofReal (hf₂_int.ofReal.const_mul Complex.I)
  change (∫ x : ℝ, (f₁ x : ℂ) - Complex.I * (f₂ x : ℂ)) = _ at hsub
  rw [hexp, hsub, integral_const_mul, integral_ofReal, integral_ofReal]
  simp only [RCLike.ofReal_eq_complex_ofReal, hf₁_zero, hf₂_eq]
  push_cast; ring

private lemma hasDerivAt_signGaussianHalfSin {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    HasDerivAt (signGaussianHalfSin a)
      (2 * Real.pi / a - (4 * Real.pi ^ 2 * ω / a) * signGaussianHalfSin a ω) ω := by
  let c : ℝ := 2 * Real.pi * ω
  let e : ℝ → ℝ := fun x ↦ Real.exp (-a * x ^ 2 / 2)
  let F : ℝ → ℝ → ℝ := fun u x ↦ e x * Real.sin (2 * Real.pi * u * x)
  let F' : ℝ → ℝ → ℝ := fun u x ↦ 2 * Real.pi * x * e x * Real.cos (2 * Real.pi * u * x)
  have hparam : HasDerivAt (signGaussianHalfSin a) (∫ x in Ioi (0 : ℝ), F' ω x) ω := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun u ↦
        (by dsimp [F, e]; fun_prop : Continuous (F u)).aestronglyMeasurable)
      (integrableOn_exp_mul_sin ha ω)
      (by dsimp [F', e]; fun_prop : Continuous (F' ω)).aestronglyMeasurable ?_
      ((integrable_abs_pow_mul_exp_neg_mul_sq (half_pos ha) 1).const_mul
        (2 * Real.pi)).integrableOn ?_).2
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx u _
      have hx_pos : 0 < x := hx
      rw [Real.norm_eq_abs]; dsimp [F', e]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * x),
        abs_of_pos (Real.exp_pos _), abs_of_pos hx_pos, pow_one,
        show -a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · filter_upwards with x u _
      dsimp [F, F']
      convert (((hasDerivAt_id' u).const_mul (2 * Real.pi)).mul_const x).sin.const_mul (e x)
        using 1
      ring
  let H : ℝ → ℝ := fun x ↦ -(1 / a) * e x * Real.cos (c * x)
  have hH_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt H (x * e x * Real.cos (c * x) + (c / a) * (e x * Real.sin (c * x))) x := by
    intro x _
    have hd1 : HasDerivAt (fun y : ℝ ↦ -(1 / a) * e y) (x * e x) x := by
      dsimp [e]
      convert (((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2).exp.const_mul (-(1 / a))
        using 1
      field_simp [ha.ne']; ring
    have hl : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id' x).const_mul c
    convert hd1.mul hl.cos using 1; ring
  have hH_int := (integrableOn_mul_exp_mul_cos ha ω).add
    ((integrableOn_exp_mul_sin ha ω).const_mul (c / a))
  have hH_tendsto : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun x : ℝ ↦ (1 / a) * Real.exp (-(a / 2) * x ^ 2))
      (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; dsimp [H, e]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr ha),
        abs_of_pos (Real.exp_pos _), show -a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · simpa using (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop
        two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos ha)))).const_mul (1 / a)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH_int hH_tendsto
  rw [show H 0 = -(1 / a) by simp [H, e], sub_neg_eq_add, zero_add] at hibp
  have hadd := integral_add (integrableOn_mul_exp_mul_cos ha ω)
    ((integrableOn_exp_mul_sin ha ω).const_mul (c / a))
  rw [hibp, integral_const_mul] at hadd
  have hF' : (∫ x in Ioi (0 : ℝ), F' ω x) =
      2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * e x * Real.cos (c * x) := by
    dsimp [F', c]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hsplit : (∫ x in Ioi (0 : ℝ), F' ω x) =
      2 * Real.pi / a - (4 * Real.pi ^ 2 * ω / a) * signGaussianHalfSin a ω := by
    rw [hF']; dsimp [signGaussianHalfSin, c, e] at hadd ⊢
    have hlin :
        (∫ x in Ioi (0 : ℝ), x * Real.exp (-a * x ^ 2 / 2) * Real.cos (2 * Real.pi * ω * x)) =
        1 / a - (2 * Real.pi * ω / a) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2 / 2) * Real.sin (2 * Real.pi * ω * x) := by
      linarith
    rw [hlin]; ring
  rwa [hsplit] at hparam

/-- Fourier transform of `signGaussianKernel a` in terms of `Real.dawson` (`0 < a`):
`𝓕 (signGaussianKernel a) ω = -2 i √(2 / a) Real.dawson (√2 π ω / √a)`. -/
theorem fourier_signGaussianKernel {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω =
      -2 * Complex.I * (Real.sqrt (2 / a) : ℂ) *
        (Real.dawson (Real.sqrt 2 * Real.pi * ω / Real.sqrt a) : ℂ) := by
  let b : ℝ := 2 * Real.pi ^ 2 / a
  let c : ℝ := Real.sqrt 2 * Real.pi / Real.sqrt a
  have hftc : (∫ t in (0 : ℝ)..ω, (2 * Real.pi / a) * Real.exp (b * t ^ 2)) =
      Real.exp (b * ω ^ 2) * signGaussianHalfSin a ω := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ω,
        HasDerivAt (fun v : ℝ ↦ Real.exp (b * v ^ 2) * signGaussianHalfSin a v)
          ((2 * Real.pi / a) * Real.exp (b * u ^ 2)) u := fun u _ ↦ by
      convert ((hasDerivAt_pow 2 u).const_mul b).exp.mul (hasDerivAt_signGaussianHalfSin ha u)
        using 1
      dsimp [b]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (iint (by fun_prop))]
    simp [signGaussianHalfSin_zero]
  have hhalf_int : signGaussianHalfSin a ω =
      (2 * Real.pi / a) * Real.exp (-(b * ω ^ 2)) * ∫ t in (0 : ℝ)..ω, Real.exp (b * t ^ 2) := by
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, hftc, mul_right_comm (Real.exp _),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hc_ne : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' Real.pi_ne_zero)
      (Real.sqrt_pos.mpr ha).ne'
  have hc_sq : ∀ t : ℝ, (c * t) ^ 2 = b * t ^ 2 := fun t ↦ by
    dsimp [c, b]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt ha.le]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (u ^ 2)) hc_ne
    (a := (0 : ℝ)) (b := ω)
  simp only [mul_zero, smul_eq_mul, hc_sq] at hcomp
  have harg : c * ω = Real.sqrt 2 * Real.pi * ω / Real.sqrt a := by dsimp [c]; ring
  have hcoeff : 2 * Real.pi / a = Real.sqrt (2 / a) * c := by
    dsimp [c]; rw [Real.sqrt_div two_pos.le]
    have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsqrt_ne, ha.ne']
    rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt ha.le]; ring
  have hhalf_dawson : signGaussianHalfSin a ω =
      Real.sqrt (2 / a) * Real.dawson (Real.sqrt 2 * Real.pi * ω / Real.sqrt a) := by
    rw [hhalf_int, Real.dawson_def, ← harg, hc_sq ω, hcoeff,
      ← mul_inv_cancel_left₀ hc_ne (∫ u in (0 : ℝ)..c * ω, Real.exp (u ^ 2)), ← hcomp]
    ring
  rw [fourier_signGaussianKernel_eq_halfSin ha ω, hhalf_dawson]
  push_cast; ring

/-- Desingularized form of `fourier_signGaussianKernel` using `Real.dawsonKernel`: for `0 < a` and
`ω : ℝ`, `𝓕 (signGaussianKernel a) ω = (-4 π i / a * Real.dawsonKernel ((√2 π ω / √a)^2)) * ω`. -/
theorem fourier_signGaussianKernel_eq_mul_dawsonKernel {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω =
      (-4 * Real.pi * Complex.I / a *
        (Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2) : ℂ)) * (ω : ℂ) := by
  rw [fourier_signGaussianKernel ha ω, Real.dawson_eq_mul_dawsonKernel]
  have hcoeff : Real.sqrt (2 / a) * (Real.sqrt 2 * Real.pi * ω / Real.sqrt a) =
      (2 * Real.pi / a) * ω := by
    rw [Real.sqrt_div two_pos.le]
    have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsqrt_ne, ha.ne']
    rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt ha.le]; ring
  have hcast : (Real.sqrt (2 / a) : ℂ) *
      ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a *
        Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2) : ℝ) : ℂ) =
      (((2 * Real.pi / a) * ω : ℝ) : ℂ) *
        (Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, hcoeff, Complex.ofReal_mul]
  rw [mul_assoc (-2 * Complex.I), hcast]
  push_cast; ring

/-! ### 2. Desingularized Fourier Profile, Polynomial Growth, and Proposition 5 -/

private def HasPolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ d : ℕ, ∀ ω : ℝ, |f ω| ≤ C * (1 + |ω|) ^ d

private lemma hasPolyGrowth_const (c : ℝ) : HasPolyGrowth (fun _ ↦ c) :=
  ⟨|c| + 1, by positivity, 0, fun _ ↦ by simp⟩

private lemma hasPolyGrowth_id : HasPolyGrowth (fun ω ↦ ω) := ⟨1, zero_lt_one, 1, fun _ ↦ by simp⟩

private lemma hasPolyGrowth_pow (m : ℕ) : HasPolyGrowth (fun ω ↦ ω ^ m) :=
  ⟨1, zero_lt_one, m, fun ω ↦ by
    rw [one_mul, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg ω) (by linarith) m⟩

private lemma HasPolyGrowth.add {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun ω ↦ f ω + g ω) := by
  rcases hf with ⟨Cf, hCf, df, hfb⟩
  rcases hg with ⟨Cg, hCg, dg, hgb⟩
  refine ⟨Cf + Cg, by positivity, df + dg, fun ω ↦ ?_⟩
  have h1 : 1 ≤ 1 + |ω| := by linarith [abs_nonneg ω]
  have hdf := pow_le_pow_right₀ h1 (Nat.le_add_right df dg)
  have hdg := pow_le_pow_right₀ h1 (Nat.le_add_left dg df)
  exact (abs_add_le _ _).trans ((add_le_add (hfb ω) (hgb ω)).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hdf hCf.le) (mul_le_mul_of_nonneg_left hdg hCg.le)).trans_eq
    (by ring)))

private lemma HasPolyGrowth.mul {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun ω ↦ f ω * g ω) := by
  rcases hf with ⟨Cf, hCf, df, hfb⟩
  rcases hg with ⟨Cg, hCg, dg, hgb⟩
  refine ⟨Cf * Cg, by positivity, df + dg, fun ω ↦ ?_⟩
  rw [abs_mul, pow_add]
  exact (mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma HasPolyGrowth.comp_mul_left {f : ℝ → ℝ} (hf : HasPolyGrowth f) (γ : ℝ) :
    HasPolyGrowth (fun ω ↦ f (γ * ω)) := by
  rcases hf with ⟨C, hC, d, hfb⟩
  refine ⟨C * (1 + |γ|) ^ d, by positivity, d, fun ω ↦ ?_⟩
  have h1 : 1 + |γ * ω| ≤ (1 + |γ|) * (1 + |ω|) := by
    rw [abs_mul]; nlinarith [abs_nonneg γ, abs_nonneg ω]
  exact (hfb (γ * ω)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 d) hC.le).trans_eq
      (by rw [mul_pow]; ring))

private lemma hasPolyGrowth_iteratedDeriv_pow (m k : ℕ) :
    HasPolyGrowth (iteratedDeriv k (fun ω : ℝ ↦ ω ^ m)) := by
  have h : iteratedDeriv k (fun ω : ℝ ↦ ω ^ m) = fun ω ↦ (m.descFactorial k : ℝ) * ω ^ (m - k) :=
    funext fun _ ↦ iteratedDeriv_pow m k
  rw [h]
  exact (hasPolyGrowth_const _).mul (hasPolyGrowth_pow (m - k))

private lemma hasPolyGrowth_inv_dawsonKernel_sq :
    HasPolyGrowth (fun z : ℝ ↦ (Real.dawsonKernel (z ^ 2))⁻¹) := by
  refine ⟨2, two_pos, 2, fun z ↦ ?_⟩
  rw [abs_of_pos (inv_pos.mpr (Real.dawsonKernel_pos (z ^ 2)))]
  have hmul : 1 ≤ Real.dawsonKernel (z ^ 2) * (2 * (1 + z ^ 2)) :=
    (div_le_iff₀ (by positivity)).mp (Real.one_div_two_mul_one_add_sq_le_dawsonKernel z)
  have h2 : (Real.dawsonKernel (z ^ 2))⁻¹ ≤ 2 * (1 + z ^ 2) := by
    rw [inv_eq_one_div, div_le_iff₀ (Real.dawsonKernel_pos (z ^ 2))]; linarith
  exact h2.trans (by nlinarith [sq_abs z, abs_nonneg z])

private noncomputable def dawsonKernelDerivIntegrand (k : ℕ) (z u : ℝ) : ℝ :=
  (-(1 - u ^ 2)) ^ k * Real.exp (-z * (1 - u ^ 2))

private lemma continuous_dawsonKernelDerivIntegrand (k : ℕ) (z : ℝ) :
    Continuous (dawsonKernelDerivIntegrand k z) := by
  change Continuous fun u : ℝ ↦ (-(1 - u ^ 2)) ^ k * Real.exp (-z * (1 - u ^ 2))
  fun_prop

private lemma abs_dawsonKernelDerivIntegrand_le {z u : ℝ} (hz : 0 ≤ z)
    (hu : u ∈ Set.uIoc (0 : ℝ) 1) (k : ℕ) :
    |dawsonKernelDerivIntegrand k z u| ≤ 1 := by
  dsimp [dawsonKernelDerivIntegrand]
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hu2 : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hu1, abs_of_pos (Real.exp_pos _)]
  have hpow : (1 - u ^ 2) ^ k ≤ 1 := pow_le_one₀ hu1 hu2
  have hexp : Real.exp (-z * (1 - u ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu1)
  calc
    (1 - u ^ 2) ^ k * Real.exp (-z * (1 - u ^ 2)) ≤ 1 * 1 :=
      mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

private lemma hasDerivAt_dawsonKernelDerivIntegrand (k : ℕ) (z u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ dawsonKernelDerivIntegrand k w u)
      (dawsonKernelDerivIntegrand (k + 1) z u) z := by
  dsimp [dawsonKernelDerivIntegrand]
  have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-w * (1 - u ^ 2)))
      (-(1 - u ^ 2) * Real.exp (-z * (1 - u ^ 2))) z := by
    convert ((hasDerivAt_neg z).mul_const (1 - u ^ 2)).exp using 1; ring
  convert hd.const_mul ((-(1 - u ^ 2)) ^ k) using 1
  rw [pow_succ']; ring

private lemma iteratedDeriv_dawsonKernel_eq (k : ℕ) (z : ℝ) :
    iteratedDeriv k Real.dawsonKernel z =
      ∫ u in (0 : ℝ)..1, dawsonKernelDerivIntegrand k z u := by
  induction k generalizing z with
  | zero =>
    rw [iteratedDeriv_zero, Real.dawsonKernel_def]
    simp [dawsonKernelDerivIntegrand]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k Real.dawsonKernel =
        fun w : ℝ ↦ ∫ u in (0 : ℝ)..1, dawsonKernelDerivIntegrand k w u := funext ih
    rw [hfun]
    let F : ℝ → ℝ → ℝ := dawsonKernelDerivIntegrand k
    let F' : ℝ → ℝ → ℝ := dawsonKernelDerivIntegrand (k + 1)
    let s : Set ℝ := Set.Icc (z - 1) (z + 1)
    let B : ℝ := Real.exp (max (-(z - 1)) 0)
    have hs : s ∈ nhds z := Icc_mem_nhds (by linarith) (by linarith)
    have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) :=
      Filter.Eventually.of_forall fun w ↦
        (continuous_dawsonKernelDerivIntegrand k w).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F z) volume 0 1 :=
      (continuous_dawsonKernelDerivIntegrand k z).intervalIntegrable 0 1
    have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 1)) :=
      (continuous_dawsonKernelDerivIntegrand (k + 1) z).aestronglyMeasurable
    have h_bound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w u‖ ≤ B := by
      refine Filter.Eventually.of_forall fun u hu w hw ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hu2 : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hexp_le : -w * (1 - u ^ 2) ≤ max (-(z - 1)) 0 := by
        have hnw : -w ≤ max (-(z - 1)) 0 := le_trans (neg_le_neg hw.1) (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_right hnw hu1).trans
          ((mul_le_mul_of_nonneg_left hu2 (le_max_right _ _)).trans_eq (mul_one _))
      rw [Real.norm_eq_abs]
      dsimp [F', dawsonKernelDerivIntegrand]
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hu1, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (pow_le_one₀ hu1 hu2) (Real.exp_le_exp.mpr hexp_le)
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul B)
    have h_diff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
        ∀ w ∈ s, HasDerivAt (fun y ↦ F y u) (F' w u) w :=
      Filter.Eventually.of_forall fun u _ w _ ↦ hasDerivAt_dawsonKernelDerivIntegrand k w u
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
      hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.deriv

private lemma abs_iteratedDeriv_dawsonKernel_le {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    |iteratedDeriv k Real.dawsonKernel z| ≤ 1 := by
  rw [iteratedDeriv_dawsonKernel_eq k z]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := dawsonKernelDerivIntegrand k z) fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact abs_dawsonKernelDerivIntegrand_le hz hu k
  simpa using h1

private lemma hasDerivAt_dawsonKernel_comp_sq (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.dawsonKernel (u ^ 2))
      (deriv Real.dawsonKernel (z ^ 2) * (2 * z)) z := by
  have h1 : HasDerivAt Real.dawsonKernel (deriv Real.dawsonKernel (z ^ 2)) (z ^ 2) :=
    (Real.contDiff_dawsonKernel.differentiable (by decide)).differentiableAt.hasDerivAt
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  exact HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) z h1 hsq

private lemma hasPolyGrowth_deriv_dawsonKernel_comp_sq :
    HasPolyGrowth (deriv (fun u : ℝ ↦ Real.dawsonKernel (u ^ 2))) := by
  refine ⟨2, two_pos, 1, fun z ↦ ?_⟩
  rw [(hasDerivAt_dawsonKernel_comp_sq z).deriv, abs_mul, abs_mul, abs_two]
  have hk : |deriv Real.dawsonKernel (z ^ 2)| ≤ 1 := by
    rw [← iteratedDeriv_one]
    exact abs_iteratedDeriv_dawsonKernel_le (sq_nonneg z) 1
  nlinarith [abs_nonneg z]

private lemma hasPolyGrowth_secondDeriv_dawsonKernel_comp_sq :
    HasPolyGrowth (deriv (deriv (fun u : ℝ ↦ Real.dawsonKernel (u ^ 2)))) := by
  have hd : deriv (fun u : ℝ ↦ Real.dawsonKernel (u ^ 2)) =
      fun u : ℝ ↦ deriv Real.dawsonKernel (u ^ 2) * (2 * u) :=
    funext fun u ↦ (hasDerivAt_dawsonKernel_comp_sq u).deriv
  rw [hd]
  refine ⟨6, by positivity, 2, fun z ↦ ?_⟩
  have hK2 : Differentiable ℝ (deriv Real.dawsonKernel) := by
    rw [← iteratedDeriv_one]
    exact Real.contDiff_dawsonKernel.differentiable_iteratedDeriv 1 (by decide)
  have hd1 : HasDerivAt (fun u : ℝ ↦ deriv Real.dawsonKernel (u ^ 2))
      (deriv (deriv Real.dawsonKernel) (z ^ 2) * (2 * z)) z := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) z hK2.differentiableAt.hasDerivAt hsq
  have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 z := by simpa using (hasDerivAt_id' z).const_mul 2
  have hd12 : HasDerivAt (fun u : ℝ ↦ deriv Real.dawsonKernel (u ^ 2) * (2 * u))
      (deriv (deriv Real.dawsonKernel) (z ^ 2) * (2 * z) * (2 * z) +
        deriv Real.dawsonKernel (z ^ 2) * 2) z := hd1.mul hd2
  rw [hd12.deriv]
  have hk1 : |deriv Real.dawsonKernel (z ^ 2)| ≤ 1 := by
    rw [← iteratedDeriv_one]
    exact abs_iteratedDeriv_dawsonKernel_le (sq_nonneg z) 1
  have hk2 : |deriv (deriv Real.dawsonKernel) (z ^ 2)| ≤ 1 := by
    have h2 : deriv (deriv Real.dawsonKernel) = iteratedDeriv 2 Real.dawsonKernel := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact abs_iteratedDeriv_dawsonKernel_le (sq_nonneg z) 2
  calc
    |deriv (deriv Real.dawsonKernel) (z ^ 2) * (2 * z) * (2 * z) +
        deriv Real.dawsonKernel (z ^ 2) * 2|
        ≤ |deriv (deriv Real.dawsonKernel) (z ^ 2) * (2 * z) * (2 * z)| +
          |deriv Real.dawsonKernel (z ^ 2) * 2| := abs_add_le _ _
    _ = |deriv (deriv Real.dawsonKernel) (z ^ 2)| * (4 * |z| ^ 2) +
          |deriv Real.dawsonKernel (z ^ 2)| * 2 := by
        simp only [abs_mul, abs_two]; ring
    _ ≤ 1 * (4 * |z| ^ 2) + 1 * 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hk2 (by positivity))
          (mul_le_mul_of_nonneg_right hk1 (by positivity))
    _ ≤ 6 * (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z]

private lemma hasDerivAt_inv_dawsonKernel_comp (γ ω : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.dawsonKernel ((γ * u) ^ 2))⁻¹)
      (-γ * deriv (fun v : ℝ ↦ Real.dawsonKernel (v ^ 2)) (γ * ω) *
        ((Real.dawsonKernel ((γ * ω) ^ 2))⁻¹) ^ 2) ω := by
  have hd0 := (hasDerivAt_dawsonKernel_comp_sq (γ * ω)).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun u : ℝ ↦ Real.dawsonKernel ((γ * u) ^ 2))
      (γ * deriv (fun v : ℝ ↦ Real.dawsonKernel (v ^ 2)) (γ * ω)) ω := by
    convert hd0.scomp ω ((hasDerivAt_id' ω).const_mul γ) using 1
    · rfl
    · simp [smul_eq_mul]
  convert hd.inv (Real.dawsonKernel_pos _).ne' using 1; ring

private lemma hasPolyGrowth_iteratedDeriv_inv_dawsonKernel_sq (γ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    HasPolyGrowth (iteratedDeriv k (fun ω : ℝ ↦ (Real.dawsonKernel ((γ * ω) ^ 2))⁻¹)) := by
  let q : ℝ → ℝ := fun ω ↦ (Real.dawsonKernel ((γ * ω) ^ 2))⁻¹
  let g : ℝ → ℝ := fun v ↦ Real.dawsonKernel (v ^ 2)
  change HasPolyGrowth (iteratedDeriv k q)
  have hq0 : HasPolyGrowth q := hasPolyGrowth_inv_dawsonKernel_sq.comp_mul_left γ
  have hd1 : deriv q = fun ω ↦ (-γ * deriv g (γ * ω)) * (q ω * q ω) := by
    ext ω; rw [(hasDerivAt_inv_dawsonKernel_comp γ ω).deriv]; ring
  have hq1 : HasPolyGrowth (deriv q) := by
    rw [hd1]
    exact ((hasPolyGrowth_const (-γ)).mul
      (hasPolyGrowth_deriv_dawsonKernel_comp_sq.comp_mul_left γ)).mul (hq0.mul hq0)
  rcases k with _ | _ | _ | k
  · rw [iteratedDeriv_zero]; exact hq0
  · rw [iteratedDeriv_one]; exact hq1
  · have h2 : iteratedDeriv 2 q = deriv (deriv q) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    have hg_smooth : ContDiff ℝ 2 g :=
      (Real.contDiff_dawsonKernel.of_le (by decide)).comp
        ((contDiff_id : ContDiff ℝ 2 (fun x : ℝ ↦ x)).pow 2)
    have hd_d : Differentiable ℝ (deriv g) := by
      rw [← iteratedDeriv_one]
      exact hg_smooth.differentiable_iteratedDeriv 1 (by decide)
    have hd2 : deriv (deriv q) = fun ω ↦
        (-γ ^ 2 * deriv (deriv g) (γ * ω)) * (q ω * q ω) +
          (-γ * deriv g (γ * ω)) * (deriv q ω * q ω + q ω * deriv q ω) := by
      ext ω
      have hcomp : HasDerivAt (fun u : ℝ ↦ deriv g (γ * u)) (γ * deriv (deriv g) (γ * ω)) ω := by
        convert (hd_d.differentiableAt.hasDerivAt).scomp ω ((hasDerivAt_id' ω).const_mul γ)
          using 1
        · rfl
        · simp [smul_eq_mul]
      have hA : HasDerivAt (fun u : ℝ ↦ -γ * deriv g (γ * u))
          (-γ ^ 2 * deriv (deriv g) (γ * ω)) ω := by
        convert hcomp.const_mul (-γ) using 1; ring
      have hq_diff : ∀ u, HasDerivAt q (deriv q u) u := fun u ↦
        (hasDerivAt_inv_dawsonKernel_comp γ u).differentiableAt.hasDerivAt
      have hprod := (hA.mul ((hq_diff ω).mul (hq_diff ω))).deriv
      change deriv (fun u : ℝ ↦ (-γ * deriv g (γ * u)) * (q u * q u)) ω = _ at hprod
      rwa [← hd1] at hprod
    rw [hd2]
    exact (((hasPolyGrowth_const (-γ ^ 2)).mul
      (hasPolyGrowth_secondDeriv_dawsonKernel_comp_sq.comp_mul_left γ)).mul (hq0.mul hq0)).add
      (((hasPolyGrowth_const (-γ)).mul
        (hasPolyGrowth_deriv_dawsonKernel_comp_sq.comp_mul_left γ)).mul
        ((hq1.mul hq0).add (hq0.mul hq1)))
  · omega

private lemma HasPolyGrowth.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, HasPolyGrowth (f i)) : HasPolyGrowth (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyGrowth_const 0
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_of_hasPolyGrowth_mul_exp {β : ℝ} (hβ : 0 < β) {P : ℝ → ℝ}
    (hP_cont : Continuous P) (hP : HasPolyGrowth P) :
    Integrable (fun ω : ℝ ↦ P ω * Real.exp (-β * ω ^ 2)) volume := by
  rcases hP with ⟨C, _, d, hPb⟩
  have hdom : Integrable (fun ω : ℝ ↦ C * ((1 + |ω|) ^ d * Real.exp (-β * ω ^ 2))) volume := by
    refine Integrable.const_mul ?_ C
    have hrew : (fun ω : ℝ ↦ (1 + |ω|) ^ d * Real.exp (-β * ω ^ 2)) =
        fun ω : ℝ ↦ ∑ i ∈ Finset.range (d + 1),
          (d.choose i : ℝ) * (|ω| ^ i * Real.exp (-β * ω ^ 2)) := by
      ext ω; rw [add_comm 1 |ω|, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_abs_pow_mul_exp_neg_mul_sq hβ i).const_mul _
  refine hdom.mono' (hP_cont.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hPb ω) (Real.exp_pos _).le

private lemma hasPolyGrowth_iteratedDeriv_exp_mul_exp (β : ℝ) {k : ℕ} (hk : k ≤ 2) :
    HasPolyGrowth
      (fun ω : ℝ ↦
        iteratedDeriv k (fun u : ℝ ↦ Real.exp (-β * u ^ 2)) ω * Real.exp (β * ω ^ 2)) := by
  let g : ℝ → ℝ := fun ω ↦ Real.exp (-β * ω ^ 2)
  change HasPolyGrowth (fun ω : ℝ ↦ iteratedDeriv k g ω * Real.exp (β * ω ^ 2))
  have hd1 : ∀ ω : ℝ, HasDerivAt g ((-2 * β * ω) * g ω) ω := fun ω ↦ by
    convert ((hasDerivAt_pow 2 ω).const_mul (-β)).exp using 1; ring
  have hderiv1 : deriv g = fun ω ↦ (-2 * β * ω) * g ω := funext fun ω ↦ (hd1 ω).deriv
  have hcancel : ∀ ω : ℝ, g ω * Real.exp (β * ω ^ 2) = 1 := fun ω ↦ by
    dsimp [g]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rcases k with _ | _ | _ | k
  · simp_rw [iteratedDeriv_zero, hcancel]; exact hasPolyGrowth_const 1
  · have h1 : (fun ω : ℝ ↦ iteratedDeriv 1 g ω * Real.exp (β * ω ^ 2)) = fun ω ↦ -2 * β * ω := by
      ext ω; rw [iteratedDeriv_one, hderiv1, mul_assoc, hcancel, mul_one]
    rw [h1]; exact (hasPolyGrowth_const (-2 * β)).mul hasPolyGrowth_id
  · have h2 : (fun ω : ℝ ↦ iteratedDeriv 2 g ω * Real.exp (β * ω ^ 2)) =
        fun ω ↦ -2 * β + (-2 * β * ω) * (-2 * β * ω) := by
      ext ω
      rw [show iteratedDeriv 2 g = deriv (deriv g) by rw [iteratedDeriv_succ, iteratedDeriv_one],
        hderiv1]
      have hA : HasDerivAt (fun u : ℝ ↦ -2 * β * u) (-2 * β) ω := by
        simpa using (hasDerivAt_id' ω).const_mul (-2 * β)
      have hd2 := (hA.mul (hd1 ω)).deriv
      change deriv (fun u : ℝ ↦ -2 * β * u * g u) ω = _ at hd2
      rw [hd2, show (-2 * β * g ω + -2 * β * ω * (-2 * β * ω * g ω)) * Real.exp (β * ω ^ 2) =
        (-2 * β + (-2 * β * ω) * (-2 * β * ω)) * (g ω * Real.exp (β * ω ^ 2)) by ring,
        hcancel, mul_one]
    rw [h2]
    exact (hasPolyGrowth_const (-2 * β)).add
      (((hasPolyGrowth_const (-2 * β)).mul hasPolyGrowth_id).mul
        ((hasPolyGrowth_const (-2 * β)).mul hasPolyGrowth_id))
  · omega

private noncomputable def adjointFreqProfile (a : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  ω ^ (n - 1) * (Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2))⁻¹ *
    Real.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a))))

private lemma contDiff_dawsonKernel_comp_sq_mul {m : ℕ∞} (γ : ℝ) :
    ContDiff ℝ m (fun ω : ℝ ↦ Real.dawsonKernel ((γ * ω) ^ 2)) :=
  (Real.contDiff_dawsonKernel.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)

private lemma contDiff_adjointFreqProfile (a : ℝ) (n : ℕ) {m : ℕ∞} :
    ContDiff ℝ m (adjointFreqProfile a n) := by
  unfold adjointFreqProfile
  refine ((by fun_prop : ContDiff ℝ m fun ω : ℝ ↦ ω ^ (n - 1)).mul ?_).mul (by fun_prop)
  exact ((Real.contDiff_dawsonKernel.of_le
      (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)).inv
    fun ω ↦ (Real.dawsonKernel_pos _).ne'

private lemma integrable_iteratedDeriv_adjointFreqProfile {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) {k : ℕ} (hk : k ≤ 2) :
    Integrable (iteratedDeriv k (adjointFreqProfile a n)) volume := by
  let γ : ℝ := Real.sqrt 2 * Real.pi / Real.sqrt a
  let β : ℝ := Real.pi ^ 2 / (a * (1 - a))
  have hβ : 0 < β := div_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (mul_pos ha0 (sub_pos.mpr ha1))
  let A : ℝ → ℝ := fun ω ↦ ω ^ (n - 1) * (Real.dawsonKernel ((γ * ω) ^ 2))⁻¹
  let B : ℝ → ℝ := fun ω ↦ Real.exp (-β * ω ^ 2)
  have hA_smooth : ContDiff ℝ (k : ℕ∞) A :=
    (by fun_prop : ContDiff ℝ (k : ℕ∞) fun ω : ℝ ↦ ω ^ (n - 1)).mul
      ((contDiff_dawsonKernel_comp_sq_mul γ).inv fun ω ↦ (Real.dawsonKernel_pos _).ne')
  have hB_smooth : ContDiff ℝ (k : ℕ∞) B := by dsimp [B]; fun_prop
  have hprof : adjointFreqProfile a n = A * B := by
    ext ω; dsimp [adjointFreqProfile, A, B, γ, β]
    rw [show Real.sqrt 2 * Real.pi * ω / Real.sqrt a = Real.sqrt 2 * Real.pi / Real.sqrt a * ω
        by ring,
      show -(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a))) = -(Real.pi ^ 2 / (a * (1 - a))) * ω ^ 2
        by ring]
  have hA_poly : ∀ i ≤ k, HasPolyGrowth (iteratedDeriv i A) := fun i hi ↦ by
    have hmul : iteratedDeriv i A = fun ω ↦
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          iteratedDeriv j (fun u : ℝ ↦ u ^ (n - 1)) ω *
          iteratedDeriv (i - j) (fun u : ℝ ↦ (Real.dawsonKernel ((γ * u) ^ 2))⁻¹) ω :=
      funext fun ω ↦ iteratedDeriv_mul
        ((by fun_prop : ContDiff ℝ (i : ℕ∞) fun u : ℝ ↦ u ^ (n - 1)).contDiffAt)
        (((contDiff_dawsonKernel_comp_sq_mul (m := (i : ℕ∞)) γ).inv
          fun u ↦ (Real.dawsonKernel_pos _).ne').contDiffAt)
    rw [hmul]
    exact HasPolyGrowth.finset_sum _ fun j _ ↦
      ((hasPolyGrowth_const _).mul (hasPolyGrowth_iteratedDeriv_pow (n - 1) j)).mul
        (hasPolyGrowth_iteratedDeriv_inv_dawsonKernel_sq γ ((Nat.sub_le i j).trans (hi.trans hk)))
  let P : ℝ → ℝ := fun ω ↦ iteratedDeriv k (adjointFreqProfile a n) ω * Real.exp (β * ω ^ 2)
  have hP_poly : HasPolyGrowth P := by
    have hP_eq : P = fun ω ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i A ω *
          (iteratedDeriv (k - i) B ω * Real.exp (β * ω ^ 2)) := by
      ext ω; dsimp [P]
      rw [hprof, iteratedDeriv_mul hA_smooth.contDiffAt hB_smooth.contDiffAt, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hP_eq]
    exact HasPolyGrowth.finset_sum _ fun i hi ↦
      ((hasPolyGrowth_const _).mul (hA_poly i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).mul
        (hasPolyGrowth_iteratedDeriv_exp_mul_exp β ((Nat.sub_le k i).trans hk))
  have hP_cont : Continuous P :=
    ((contDiff_adjointFreqProfile a n (m := (k : ℕ∞))).continuous_iteratedDeriv k le_rfl).mul
      (by fun_prop)
  have hrew : iteratedDeriv k (adjointFreqProfile a n) = fun ω ↦ P ω * Real.exp (-β * ω ^ 2) := by
    ext ω; dsimp [P]
    rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hrew]
  exact integrable_of_hasPolyGrowth_mul_exp hβ hP_cont hP_poly

/-- Desingularized Fourier ratio defining `𝓕[exp(-(1 - a) x² / 2) φ_n]` on all of `ℝ`. -/
noncomputable def adjointPreimageFourier (a : ℝ) (n : ℕ) (ω : ℝ) : ℂ :=
  (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
    (2 * Real.pi * Complex.I / a) ^ n * (ω : ℂ) ^ (n - 1) *
    (Real.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)))) /
      (-4 * Real.pi * Complex.I / a *
        Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2)))

/-- Function-level unfolding of `adjointPreimageFourier`. -/
theorem adjointPreimageFourier_def (a : ℝ) (n : ℕ) :
    adjointPreimageFourier a n = fun ω : ℝ ↦
      (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
        (2 * Real.pi * Complex.I / a) ^ n * (ω : ℂ) ^ (n - 1) *
        (Real.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)))) /
          (-4 * Real.pi * Complex.I / a *
            Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2))) := by rfl

/-- Pointwise evaluation of `adjointPreimageFourier`. -/
@[simp, grind =]
theorem adjointPreimageFourier_apply (a : ℝ) (n : ℕ) (ω : ℝ) :
    adjointPreimageFourier a n ω =
      (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
        (2 * Real.pi * Complex.I / a) ^ n * (ω : ℂ) ^ (n - 1) *
        (Real.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)))) /
          (-4 * Real.pi * Complex.I / a *
            Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2))) := by rfl

private noncomputable def adjointFreqConst (a : ℝ) (n : ℕ) : ℂ :=
  (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
    (2 * Real.pi * Complex.I / a) ^ n / (-4 * Real.pi * Complex.I / a)

private lemma adjointPreimageFourier_eq_const_mul_profile (a : ℝ) (n : ℕ) (ω : ℝ) :
    adjointPreimageFourier a n ω = adjointFreqConst a n * (adjointFreqProfile a n ω : ℂ) := by
  rw [adjointPreimageFourier_apply]
  dsimp [adjointFreqConst, adjointFreqProfile]
  push_cast; ring

/-- Continuity of `adjointPreimageFourier a n`. -/
@[fun_prop]
theorem continuous_adjointPreimageFourier (a : ℝ) (n : ℕ) :
    Continuous (adjointPreimageFourier a n) := by
  rw [funext (adjointPreimageFourier_eq_const_mul_profile a n)]
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (contDiff_adjointFreqProfile a n (m := 1)).continuous)

/-- For `a ∈ (0, 1)` and any `n : ℕ`, `adjointPreimageFourier a n` is Lebesgue-integrable
on `ℝ`. -/
theorem integrable_adjointPreimageFourier {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Integrable (adjointPreimageFourier a n) volume := by
  rw [funext (adjointPreimageFourier_eq_const_mul_profile a n)]
  have hint := integrable_iteratedDeriv_adjointFreqProfile ha0 ha1 n (k := 0) (by decide)
  rw [iteratedDeriv_zero] at hint
  exact hint.ofReal.const_mul _

/-- Pointwise Fourier multiplier identity: for `a ∈ (0, 1)`, `1 ≤ n`, and `ω : ℝ`,
`𝓕 (signGaussianKernel a) ω * adjointPreimageFourier a n ω = 𝓕 (weightedScaledHermite a n) ω`. -/
theorem fourier_signGaussianKernel_mul_adjointPreimageFourier {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω * adjointPreimageFourier a n ω =
      𝓕 (fun x : ℝ ↦ (weightedScaledHermite a n x : ℂ)) ω := by
  rw [fourier_signGaussianKernel_eq_mul_dawsonKernel ha0 ω,
    fourier_weightedScaledHermite ha0 ha1 n ω, adjointPreimageFourier_apply,
    Complex.ofReal_exp, Complex.ofReal_neg]
  let D : ℂ := -4 * (Real.pi : ℂ) * Complex.I / (a : ℂ) *
    (Real.dawsonKernel ((Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2) : ℂ)
  let C : ℂ := (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n : ℂ) *
    (2 * Real.pi * Complex.I / a) ^ n
  let E : ℂ := Complex.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)) : ℝ))
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    simp [Real.pi_ne_zero, ha0.ne', (Real.dawsonKernel_pos _).ne']
  have hpow : (ω : ℂ) * (ω : ℂ) ^ (n - 1) = (ω : ℂ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  change (D * (ω : ℂ)) * (C * (ω : ℂ) ^ (n - 1) * (E / D)) = C * (ω : ℂ) ^ n * E
  rw [show (D * (ω : ℂ)) * (C * (ω : ℂ) ^ (n - 1) * (E / D)) =
      C * ((ω : ℂ) * (ω : ℂ) ^ (n - 1)) * (D * (E / D)) by ring,
    hpow, mul_div_cancel₀ _ hD_ne]

/-- For `a ∈ (0, 1)`, `1 ≤ n`, and `ω ≠ 0`, `adjointPreimageFourier a n ω` coincides with the exact
quotient `𝓕 (weightedScaledHermite a n) ω / 𝓕 (signGaussianKernel a) ω`. -/
theorem adjointPreimageFourier_eq_div_of_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {ω : ℝ} (hω : ω ≠ 0) :
    adjointPreimageFourier a n ω =
      𝓕 (fun x : ℝ ↦ (weightedScaledHermite a n x : ℂ)) ω /
        𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω := by
  rw [← fourier_signGaussianKernel_mul_adjointPreimageFourier ha0 ha1 hn ω]
  have hne : 𝓕 (fun x : ℝ ↦ (signGaussianKernel a x : ℂ)) ω ≠ 0 := by
    rw [fourier_signGaussianKernel_eq_mul_dawsonKernel ha0 ω]
    simp [Real.pi_ne_zero, ha0.ne', (Real.dawsonKernel_pos _).ne', hω]
  exact (mul_div_cancel_left₀ _ hne).symm

/-- Weighted adjoint preimage `exp(-(1 - a) x² / 2) φ_n(x)`, defined as `Re(𝓕⁻ (...))`. -/
noncomputable def weightedAdjointPreimage (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (𝓕⁻ (adjointPreimageFourier a n) x).re

/-- Function-level unfolding of `weightedAdjointPreimage`. -/
theorem weightedAdjointPreimage_def (a : ℝ) (n : ℕ) :
    weightedAdjointPreimage a n = fun x : ℝ ↦ (𝓕⁻ (adjointPreimageFourier a n) x).re := by rfl

/-- Pointwise evaluation of `weightedAdjointPreimage`. -/
@[simp, grind =]
theorem weightedAdjointPreimage_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    weightedAdjointPreimage a n x = (𝓕⁻ (adjointPreimageFourier a n) x).re := by rfl

/-- Adjoint preimage function `φ_n(x) = exp((1 - a) x² / 2) * weightedAdjointPreimage a n x`. -/
noncomputable def adjointPreimage (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((1 - a) * x ^ 2 / 2) * weightedAdjointPreimage a n x

/-- Function-level unfolding of `adjointPreimage`. -/
theorem adjointPreimage_def (a : ℝ) (n : ℕ) :
    adjointPreimage a n =
      fun x : ℝ ↦ Real.exp ((1 - a) * x ^ 2 / 2) * weightedAdjointPreimage a n x := by rfl

/-- Pointwise evaluation of `adjointPreimage`. -/
@[simp, grind =]
theorem adjointPreimage_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    adjointPreimage a n x = Real.exp ((1 - a) * x ^ 2 / 2) * weightedAdjointPreimage a n x := by
  rfl

/-- Multiplying `adjointPreimage a n` by `gaussianWeight a` gives `weightedAdjointPreimage a n`. -/
@[grind =]
theorem gaussianWeight_mul_adjointPreimage (a : ℝ) (n : ℕ) (x : ℝ) :
    gaussianWeight a x * adjointPreimage a n x = weightedAdjointPreimage a n x := by
  rw [gaussianWeight_apply, adjointPreimage_apply, ← mul_assoc, ← Real.exp_add,
    show -(1 - a) * x ^ 2 / 2 + (1 - a) * x ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]

private lemma adjointPreimageFourier_neg_eq_conj {a : ℝ} (ha0 : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    (ω : ℝ) :
    adjointPreimageFourier a n (-ω) = (starRingEnd ℂ) (adjointPreimageFourier a n ω) := by
  rw [adjointPreimageFourier_eq_const_mul_profile, adjointPreimageFourier_eq_const_mul_profile]
  have hprof : adjointFreqProfile a n (-ω) = (-1 : ℝ) ^ (n - 1) * adjointFreqProfile a n ω := by
    dsimp [adjointFreqProfile]
    have hpow : (-ω) ^ (n - 1) = (-1 : ℝ) ^ (n - 1) * ω ^ (n - 1) := by
      rw [← mul_pow]; ring_nf
    have harg : (Real.sqrt 2 * Real.pi * (-ω) / Real.sqrt a) ^ 2 =
        (Real.sqrt 2 * Real.pi * ω / Real.sqrt a) ^ 2 := by ring
    rw [hpow, harg, neg_sq]
    ring
  have hconst : (starRingEnd ℂ) (adjointFreqConst a n) =
      ((-1 : ℝ) ^ (n - 1) : ℂ) * adjointFreqConst a n := by
    dsimp [adjointFreqConst]
    rw [← Complex.ofReal_div]
    let c₀ : ℝ := Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n
    change (starRingEnd ℂ) ((c₀ : ℂ) * (2 * Real.pi * Complex.I / a) ^ n /
        (-4 * Real.pi * Complex.I / a)) =
      ((-1 : ℝ) ^ (n - 1) : ℂ) * ((c₀ : ℂ) * (2 * Real.pi * Complex.I / a) ^ n /
        (-4 * Real.pi * Complex.I / a))
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow_split : (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) ^ n =
        (2 * (Real.pi : ℂ) / (a : ℂ)) ^ (n - 1) * Complex.I ^ (n - 1) *
          (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) ^ n =
          (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) ^ (n - 1 + 1) by rw [Nat.sub_add_cancel hn],
        pow_succ, show (2 : ℂ) * Real.pi * Complex.I / a = (2 * Real.pi / a) * Complex.I by ring,
        mul_pow]
    have hsimpl : (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) ^ n /
        (-4 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) =
        ((-((1 / 2 : ℝ) * (2 * Real.pi / a) ^ (n - 1)) : ℝ) : ℂ) * Complex.I ^ (n - 1) := by
      rw [hpow_split]; push_cast; field_simp [ha_ne, hpi_ne, Complex.I_ne_zero]; ring
    have hrew : (c₀ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) ^ n /
        (-4 * (Real.pi : ℂ) * Complex.I / (a : ℂ)) =
        ((c₀ * (-((1 / 2 : ℝ) * (2 * Real.pi / a) ^ (n - 1))) : ℝ) : ℂ) *
          Complex.I ^ (n - 1) := by
      rw [mul_div_assoc, hsimpl]; push_cast; ring
    rw [hrew, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_I]
    have hI : (-Complex.I) ^ (n - 1) = ((-1 : ℝ) ^ (n - 1) : ℂ) * Complex.I ^ (n - 1) := by
      push_cast; rw [← mul_pow]; ring_nf
    rw [hI]; ring
  rw [hprof, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, hconst]
  push_cast; ring

/-- The inverse Fourier transform `𝓕⁻ (adjointPreimageFourier a n) x` has zero imaginary part. -/
theorem im_fourierInv_adjointPreimageFourier_eq_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : (𝓕⁻ (adjointPreimageFourier a n) x).im = 0 := by
  rw [Real.fourierInv_eq']
  let h : ℝ → ℂ := fun ω ↦
    Complex.exp (↑(2 * Real.pi * inner ℝ ω x) * Complex.I) • adjointPreimageFourier a n ω
  have hh_int : Integrable h volume := by
    refine ((Real.fourierIntegral_convergent_iff (-x)).mpr
      (integrable_adjointPreimageFourier ha0 ha1 n)).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp [h]; rw [Circle.smul_def, Real.fourierChar_apply]; simp
  have him_int : (∫ ω : ℝ, h ω).im = ∫ ω : ℝ, (h ω).im :=
    (Complex.imCLM.integral_comp_comm hh_int).symm
  rw [him_int]
  have hodd : ∀ ω : ℝ, (h (-ω)).im = -(h ω).im := fun ω ↦ by
    have hconj : h (-ω) = (starRingEnd ℂ) (h ω) := by
      change Complex.exp (↑(2 * Real.pi * inner ℝ (-ω) x) * Complex.I) *
          adjointPreimageFourier a n (-ω) =
        (starRingEnd ℂ) (Complex.exp (↑(2 * Real.pi * inner ℝ ω x) * Complex.I) *
          adjointPreimageFourier a n ω)
      rw [map_mul, adjointPreimageFourier_neg_eq_conj ha0 hn ω]
      congr 1
      rw [inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul, ← Complex.exp_conj]
      congr 1; simp [map_ofNat]
    rw [hconj, Complex.conj_im]
  have hf_int : Integrable (fun ω : ℝ ↦ (h ω).im) volume := Complex.imCLM.integrable_comp hh_int
  have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf_int).symm
  have hIic : (∫ ω in (Ioi (0 : ℝ))ᶜ, (h ω).im) = -(∫ ω in Ioi (0 : ℝ), (h ω).im) := by
    rw [compl_Ioi, ← integral_neg, show (∫ ω in Iic (0 : ℝ), (h ω).im) =
        ∫ ω in Ioi (0 : ℝ), (h (-ω)).im by
      simpa using (integral_comp_neg_Ioi 0 (fun ω : ℝ ↦ (h ω).im)).symm]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ hodd ω
  linarith

/-- Coercing `weightedAdjointPreimage a n x` to `ℂ` equals `𝓕⁻ (adjointPreimageFourier a n) x`. -/
theorem ofReal_weightedAdjointPreimage_eq_fourierInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (weightedAdjointPreimage a n x : ℂ) = 𝓕⁻ (adjointPreimageFourier a n) x := by
  apply Complex.ext
  · rfl
  · simp [im_fourierInv_adjointPreimageFourier_eq_zero ha0 ha1 hn x]

/-- Continuity of `weightedAdjointPreimage a n` for `a ∈ (0, 1)`. -/
@[fun_prop]
theorem continuous_weightedAdjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Continuous (weightedAdjointPreimage a n) := by
  have hrew :
      weightedAdjointPreimage a n = fun x : ℝ ↦ (𝓕 (adjointPreimageFourier a n) (-x)).re := by
    ext x; rw [weightedAdjointPreimage_apply, Real.fourierInv_eq_fourier_neg]
  rw [hrew]
  exact Complex.continuous_re.comp ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (integrable_adjointPreimageFourier ha0 ha1 n)).comp continuous_neg)

/-- Continuity of `adjointPreimage a n` for `a ∈ (0, 1)`. -/
@[fun_prop]
theorem continuous_adjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Continuous (adjointPreimage a n) := by
  rw [adjointPreimage_def]
  exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((1 - a) * x ^ 2 / 2)).mul
    (continuous_weightedAdjointPreimage ha0 ha1 n)

private lemma exists_sq_decay_weightedAdjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) :
    ∃ M ≥ 0, ∀ x : ℝ, |weightedAdjointPreimage a n x| ≤ M * (1 + x ^ 2)⁻¹ := by
  let fC : ℝ → ℂ := fun ω ↦ (adjointFreqProfile a n ω : ℂ)
  have hfC_smooth : ContDiff ℝ 2 fC :=
    Complex.ofRealCLM.contDiff.comp (contDiff_adjointFreqProfile a n)
  have hfC_int : ∀ k ≤ 2, Integrable (iteratedDeriv k fC) volume := fun k hk ↦ by
    rw [iteratedDeriv_ofReal_comp (contDiff_adjointFreqProfile a n)]
    exact (integrable_iteratedDeriv_adjointFreqProfile ha0 ha1 n hk).ofReal
  let M₀ : ℝ := (∫ v : ℝ, ‖fC v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 2 fC v‖
  have hM₀_nonneg : 0 ≤ M₀ :=
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  refine ⟨‖adjointFreqConst a n‖ * M₀, by positivity, fun x ↦ ?_⟩
  have hdecay := Real.one_add_sq_mul_norm_fourier_le hfC_smooth hfC_int (-x)
  rw [neg_sq, ← Real.fourierInv_eq_fourier_neg] at hdecay
  have hconst_inv : 𝓕⁻ (adjointPreimageFourier a n) x = adjointFreqConst a n * 𝓕⁻ fC x := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
      funext (adjointPreimageFourier_eq_const_mul_profile a n), fourier_const_mul]
  have hre : |weightedAdjointPreimage a n x| ≤ ‖adjointFreqConst a n‖ * ‖𝓕⁻ fC x‖ := by
    rw [weightedAdjointPreimage_apply, hconst_inv, ← norm_mul]
    exact Complex.abs_re_le_norm _
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact (mul_le_mul_of_nonneg_left hre hpos.le).trans
    ((by ring : (1 + x ^ 2) * (‖adjointFreqConst a n‖ * ‖𝓕⁻ fC x‖) =
        ‖adjointFreqConst a n‖ * ((1 + x ^ 2) * ‖𝓕⁻ fC x‖)).trans_le
      (mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)))

/-- For `a ∈ (0, 1)`, `weightedAdjointPreimage a n` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_weightedAdjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Integrable (weightedAdjointPreimage a n) volume := by
  rcases exists_sq_decay_weightedAdjointPreimage ha0 ha1 n with ⟨M, _, hM⟩
  refine (integrable_inv_one_add_sq.const_mul M).mono'
    (continuous_weightedAdjointPreimage ha0 ha1 n).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hM x

/-- For `a ∈ (0, 1)`, `y ↦ gaussianWeight a y * adjointPreimage a n y` is integrable on `ℝ`. -/
theorem integrable_gaussianWeight_mul_adjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Integrable (fun y : ℝ ↦ gaussianWeight a y * adjointPreimage a n y) volume := by
  simp_rw [gaussianWeight_mul_adjointPreimage]
  exact integrable_weightedAdjointPreimage ha0 ha1 n

/-- For `a ∈ (0, 1)`, `weightedAdjointPreimage a n` belongs to `L²(ℝ)`. -/
theorem memLp_two_weightedAdjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    MemLp (weightedAdjointPreimage a n) 2 volume := by
  rw [memLp_two_iff_integrable_sq
    (continuous_weightedAdjointPreimage ha0 ha1 n).aestronglyMeasurable]
  rcases exists_sq_decay_weightedAdjointPreimage ha0 ha1 n with ⟨M, hM_nn, hM⟩
  refine (integrable_inv_one_add_sq.const_mul (M ^ 2)).mono'
    ((continuous_weightedAdjointPreimage ha0 ha1 n).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  have hinv_pos : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
  have hsq : |weightedAdjointPreimage a n x| ^ 2 ≤ (M * (1 + x ^ 2)⁻¹) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg hM_nn hinv_pos)]; exact hM x)
  exact hsq.trans ((by ring : (M * (1 + x ^ 2)⁻¹) ^ 2 =
    M ^ 2 * (1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹).trans_le
    ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (mul_one _)))

/-- For `a ∈ (0, 1)` and `n : ℕ`, `y ↦ exp(-(1 - a) y² / 2) φ_n(y)` belongs to `L²(ℝ)`. -/
theorem memLp_two_gaussianWeight_mul_adjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) :
    MemLp (fun y : ℝ ↦ gaussianWeight a y * adjointPreimage a n y) 2 volume := by
  simp_rw [gaussianWeight_mul_adjointPreimage]
  exact memLp_two_weightedAdjointPreimage ha0 ha1 n

/-- Fourier inversion recovery: for `a ∈ (0, 1)` and `1 ≤ n`,
`𝓕 (weightedAdjointPreimage a n) = adjointPreimageFourier a n`. -/
theorem fourier_weightedAdjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    𝓕 (fun y : ℝ ↦ (weightedAdjointPreimage a n y : ℂ)) = adjointPreimageFourier a n := by
  have hfun : (fun y : ℝ ↦ (weightedAdjointPreimage a n y : ℂ)) = 𝓕⁻ (adjointPreimageFourier a n) :=
    funext (ofReal_weightedAdjointPreimage_eq_fourierInv ha0 ha1 hn)
  have hf_int : Integrable (𝓕 (adjointPreimageFourier a n)) volume := by
    have hneg : 𝓕 (adjointPreimageFourier a n) =
        fun y : ℝ ↦ (weightedAdjointPreimage a n (-y) : ℂ) := by
      ext y
      rw [ofReal_weightedAdjointPreimage_eq_fourierInv ha0 ha1 hn (-y),
        Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hneg]
    exact ((integrable_weightedAdjointPreimage ha0 ha1 n).comp_neg).ofReal
  rw [hfun]
  exact (continuous_adjointPreimageFourier a n).fourier_fourierInv_eq
    (integrable_adjointPreimageFourier ha0 ha1 n) hf_int

/-- Fourier transform of `gaussianWeight a * adjointPreimage a n` for `a ∈ (0, 1)` and `1 ≤ n`. -/
theorem fourier_gaussianWeight_mul_adjointPreimage {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) =
      adjointPreimageFourier a n := by
  simp_rw [← Complex.ofReal_mul, gaussianWeight_mul_adjointPreimage]
  exact fourier_weightedAdjointPreimage ha0 ha1 hn

/-- Sup-norm bound `|exp(-(1 - a) y² / 2) φ_n(y)| ≤ ∫ ω, ‖𝓕[exp(-(1 - a) u² / 2) φ_n](ω)‖`. -/
theorem norm_gaussianWeight_mul_adjointPreimage_le_integral_norm_fourier {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    |gaussianWeight a y * adjointPreimage a n y| ≤
      ∫ ω : ℝ, ‖𝓕 (fun u : ℝ ↦ (gaussianWeight a u * adjointPreimage a n u : ℂ)) ω‖ := by
  rw [gaussianWeight_mul_adjointPreimage, fourier_gaussianWeight_mul_adjointPreimage ha0 ha1 hn]
  have h1 : |weightedAdjointPreimage a n y| = ‖(weightedAdjointPreimage a n y : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [h1, ofReal_weightedAdjointPreimage_eq_fourierInv ha0 ha1 hn y,
    Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm (adjointPreimageFourier a n) (-y)

private lemma sign_mul_sub_eq {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    Real.sign (a * x - a * y) = Real.sign (x - y) := by
  rw [← mul_sub]
  rcases lt_trichotomy (x - y) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hlt), Real.sign_of_neg hlt]
  · rw [heq, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos ha hgt), Real.sign_of_pos hgt]

private lemma fourierInv_signGaussianKernel_sub {a : ℝ} (x ω : ℝ) :
    𝓕⁻ (fun y : ℝ ↦ (signGaussianKernel a (x - y) : ℂ)) ω =
      Complex.exp (↑(2 * Real.pi * inner ℝ ω x) * Complex.I) *
        𝓕 (fun u : ℝ ↦ (signGaussianKernel a u : ℂ)) ω := by
  rw [Real.fourierInv_eq', Real.fourier_eq']
  have hsub := integral_sub_left_eq_self (fun u : ℝ ↦
    Complex.exp (↑(2 * Real.pi * inner ℝ (x - u) ω) * Complex.I) • (signGaussianKernel a u : ℂ))
    volume x
  simp only [sub_sub_cancel, smul_eq_mul] at hsub ⊢
  rw [hsub, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- Adjoint operator identity: for `a ∈ (0, 1)`, `1 ≤ n`, and `z : ℝ`,
`T_a^*[φ_n](z) = H_n(z)`. -/
theorem opTStar_adjointPreimage_eq_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    opTStar a (adjointPreimage a n) z = scaledHermite a n z := by
  suffices hmain : ∀ x : ℝ, weightedScaledHermite a n x =
      Real.exp (-a * (1 - a) * x ^ 2 / 2) * opTStar a (adjointPreimage a n) (a * x) by
    have hx := hmain (z / a)
    rw [weightedScaledHermite_apply, mul_div_cancel₀ z ha0.ne'] at hx
    exact mul_left_cancel₀ (Real.exp_pos _).ne' hx.symm
  intro x
  let e1 : ℝ := Real.exp (-a * (1 - a) * x ^ 2 / 2)
  have hconv : e1 * opTStar a (adjointPreimage a n) (a * x) =
      ∫ y : ℝ, signGaussianKernel a (x - y) * weightedAdjointPreimage a n y := by
    rw [opTStar_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [sign_mul_sub_eq ha0 x y, adjointPreimage_apply, signGaussianKernel_apply]
    have hexp : e1 * Real.exp (-(y - a * x) ^ 2 / 2) * Real.exp ((1 - a) * y ^ 2 / 2) =
        Real.exp (-a * (x - y) ^ 2 / 2) := by
      dsimp [e1]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  change weightedScaledHermite a n x = e1 * opTStar a (adjointPreimage a n) (a * x)
  rw [hconv]
  apply Complex.ofReal_injective
  have hcast : ((∫ y : ℝ, signGaussianKernel a (x - y) * weightedAdjointPreimage a n y : ℝ) : ℂ) =
      ∫ y : ℝ, (𝓕⁻ (adjointPreimageFourier a n) y) • (signGaussianKernel a (x - y) : ℂ) := by
    have h1 := integral_ofReal (𝕜 := ℂ) (μ := volume)
      (f := fun y : ℝ ↦ signGaussianKernel a (x - y) * weightedAdjointPreimage a n y)
    simp only [RCLike.ofReal_eq_complex_ofReal] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [Complex.ofReal_mul, ofReal_weightedAdjointPreimage_eq_fourierInv ha0 ha1 hn y,
      smul_eq_mul, mul_comm]
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -innerₗ ℝ) (F := ℂ) Real.continuous_fourierChar
    (-innerSL ℝ).continuous₂ (integrable_adjointPreimageFourier ha0 ha1 n)
    (((integrable_signGaussianKernel ha0).comp_sub_left x).ofReal (𝕜 := ℂ))
  have hLflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by ext; simp [innerₗ]
  rw [hLflip] at hflip
  change (∫ y : ℝ, (𝓕⁻ (adjointPreimageFourier a n) y) • (signGaussianKernel a (x - y) : ℂ)) =
    ∫ ω : ℝ, adjointPreimageFourier a n ω •
      𝓕⁻ (fun y : ℝ ↦ (signGaussianKernel a (x - y) : ℂ)) ω at hflip
  have hrhs : (∫ ω : ℝ, adjointPreimageFourier a n ω •
      𝓕⁻ (fun y : ℝ ↦ (signGaussianKernel a (x - y) : ℂ)) ω) =
      𝓕⁻ (𝓕 (fun u : ℝ ↦ (weightedScaledHermite a n u : ℂ))) x := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [fourierInv_signGaussianKernel_sub x ω, smul_eq_mul, smul_eq_mul,
      ← fourier_signGaussianKernel_mul_adjointPreimageFourier ha0 ha1 hn ω]
    ring
  have hfour_wsh_int :
      Integrable (𝓕 (fun u : ℝ ↦ (weightedScaledHermite a n u : ℂ))) volume := by
    rw [← funext (fourier_signGaussianKernel_mul_adjointPreimageFourier ha0 ha1 hn)]
    refine ((integrable_adjointPreimageFourier ha0 ha1 n).norm.const_mul
      (∫ u : ℝ, ‖(signGaussianKernel a u : ℂ)‖)).mono'
      (((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_signGaussianKernel ha0).ofReal).mul
        (continuous_adjointPreimageFourier a n)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ ω) (norm_nonneg _)
  have hinv := (Complex.continuous_ofReal.comp
    (continuous_weightedScaledHermite ha0 ha1 n)).fourierInv_fourier_eq
    (integrable_weightedScaledHermite ha0 ha1 n).ofReal hfour_wsh_int
  rw [hcast, hflip, hrhs]
  exact (congrFun hinv x).symm

private lemma norm_adjointFreqConst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ‖adjointFreqConst a n‖ =
      (Real.sqrt (Real.pi / (a * (1 - a))) / hermiteNormConst a n) * (2 * Real.pi / a) ^ n *
        (a / (4 * Real.pi)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hK : 0 < hermiteNormConst a n := hermiteNormConst_pos ha0 ha1 n
  dsimp [adjointFreqConst]
  rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_pos.mpr (by positivity)).le, Real.norm_of_nonneg hK.le]
  have hnorm1 : ‖(2 : ℂ) * Real.pi * Complex.I / a‖ = 2 * Real.pi / a := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg ha0.le]
  have hnorm2 : ‖(-4 : ℂ) * Real.pi * Complex.I / a‖ = 4 * Real.pi / a := by
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg ha0.le]
  rw [hnorm1, hnorm2, div_eq_mul_inv, inv_div]

private noncomputable def gammaRatio (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ) * Real.Gamma (((n : ℝ) + 2) / 2)

/-- For `a ∈ (0, 1)`, there exists `C > 0` such that for all `n ≥ 1`,
`∫ ω : ℝ, ‖𝓕 (fun y ↦ gaussianWeight a y * adjointPreimage a n y) ω‖ ≤ C * n ^ (1 / 4)`. -/
theorem exists_const_integral_norm_fourier_adjointPreimage_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) ω‖) ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let β : ℝ := Real.pi ^ 2 / (a * (1 - a))
  have hβ : 0 < β := div_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (mul_pos ha0 h1a)
  let q : ℝ := 4 * Real.pi ^ 2 / a
  let γ : ℝ := Real.sqrt 2 * Real.pi / Real.sqrt a
  rcases exists_const_two_rpow_div_sqrt_factorial_mul_Gamma_le with ⟨C₀, hC₀_pos, hC₀⟩
  let c₀ : ℝ :=
    (Real.sqrt (Real.pi / (a * (1 - a))) * (hermiteStd a) ^ (-1 / 2 : ℝ) / Real.pi ^ (1 / 4 : ℝ)) *
      (a / (4 * Real.pi))
  let Ca : ℝ := c₀ * (4 + q * β⁻¹)
  have hCa_pos : 0 < Ca := by
    dsimp [Ca, c₀, q]; have := hermiteStd_pos ha0 ha1; positivity
  refine ⟨Ca * C₀, mul_pos hCa_pos hC₀_pos, fun n hn ↦ ?_⟩
  rw [fourier_gaussianWeight_mul_adjointPreimage ha0 ha1 hn]
  let K : ℝ := ‖adjointFreqConst a n‖
  have hK_nn : 0 ≤ K := norm_nonneg _
  have hpt : ∀ ω : ℝ, ‖adjointPreimageFourier a n ω‖ ≤
      K * (2 * (|ω| ^ (n - 1) * Real.exp (-β * ω ^ 2)) +
        q * (|ω| ^ (n + 1) * Real.exp (-β * ω ^ 2))) := fun ω ↦ by
    rw [adjointPreimageFourier_eq_const_mul_profile, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp [adjointFreqProfile]
    have hγ : Real.sqrt 2 * Real.pi * ω / Real.sqrt a = γ * ω := by dsimp [γ]; ring
    have hexp_β : Real.exp (-(Real.pi ^ 2 * ω ^ 2 / (a * (1 - a)))) = Real.exp (-β * ω ^ 2) := by
      dsimp [β]; ring_nf
    rw [hγ, hexp_β, abs_mul, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr (Real.dawsonKernel_pos _)), abs_of_pos (Real.exp_pos _)]
    have hdaw : (Real.dawsonKernel ((γ * ω) ^ 2))⁻¹ ≤ 2 + q * |ω| ^ 2 := by
      have hmul : 1 ≤ Real.dawsonKernel ((γ * ω) ^ 2) * (2 * (1 + (γ * ω) ^ 2)) :=
        (div_le_iff₀ (by positivity)).mp (Real.one_div_two_mul_one_add_sq_le_dawsonKernel (γ * ω))
      have h2 : (Real.dawsonKernel ((γ * ω) ^ 2))⁻¹ ≤ 2 * (1 + (γ * ω) ^ 2) := by
        rw [inv_eq_one_div, div_le_iff₀ (Real.dawsonKernel_pos _)]; linarith
      have h3 : 2 * (1 + (γ * ω) ^ 2) = 2 + q * |ω| ^ 2 := by
        dsimp [γ, q]
        rw [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt ha0.le]
        ring
      rwa [h3] at h2
    have hpow_add : |ω| ^ (n - 1) * |ω| ^ 2 = |ω| ^ (n + 1) := by
      rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    have hle := mul_le_mul_of_nonneg_left hdaw
      (by positivity : 0 ≤ K * (|ω| ^ (n - 1) * Real.exp (-β * ω ^ 2)))
    rw [← hpow_add]; linarith
  have hint1 := integrable_abs_pow_mul_exp_neg_mul_sq hβ (n - 1)
  have hint2 := integrable_abs_pow_mul_exp_neg_mul_sq hβ (n + 1)
  have hint_bound : Integrable (fun ω : ℝ ↦
      K * (2 * (|ω| ^ (n - 1) * Real.exp (-β * ω ^ 2)) +
        q * (|ω| ^ (n + 1) * Real.exp (-β * ω ^ 2)))) volume :=
    ((hint1.const_mul 2).add (hint2.const_mul q)).const_mul K
  have hint_we : (∫ ω : ℝ, ‖adjointPreimageFourier a n ω‖) ≤
      K * (2 * gaussianAbsMoment β (n - 1) + q * gaussianAbsMoment β (n + 1)) := by
    have hmono := integral_mono (integrable_adjointPreimageFourier ha0 ha1 n).norm hint_bound hpt
    rwa [integral_const_mul, integral_add (hint1.const_mul 2) (hint2.const_mul q),
      integral_const_mul, integral_const_mul, ← gaussianAbsMoment_apply,
      ← gaussianAbsMoment_apply] at hmono
  let B : ℝ := β ^ (-(n : ℝ) / 2)
  let G : ℝ := Real.Gamma (((n : ℝ) + 2) / 2)
  have hmom1 : gaussianAbsMoment β (n - 1) ≤ 2 * B * G := by
    rw [gaussianAbsMoment_eq_rpow_mul_Gamma hβ (n - 1),
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel],
      show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring]
    have hrec : G = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
      dsimp [G]; rw [show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hgam_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgam_le : Real.Gamma ((n : ℝ) / 2) ≤ 2 * G := by rw [hrec]; nlinarith
    exact (mul_le_mul_of_nonneg_left hgam_le (by positivity)).trans_eq (by ring)
  have hmom2 : gaussianAbsMoment β (n + 1) = β⁻¹ * B * G := by
    dsimp [B, G]
    rw [gaussianAbsMoment_eq_rpow_mul_Gamma hβ (n + 1),
      show (((n + 1 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 2) / 2 by push_cast; ring,
      show -(((n : ℝ) + 2) / 2) = -(n : ℝ) / 2 - 1 by ring,
      Real.rpow_sub_one hβ.ne', div_eq_mul_inv, mul_comm (β ^ _)]
  have hbase : hermiteStd a * (2 * Real.pi / a) * (Real.sqrt (a * (1 - a)) / Real.pi) = 2 := by
    rw [hermiteStd_apply, hermiteVar_apply,
      show Real.sqrt (a / (1 - a)) * (2 * Real.pi / a) * (Real.sqrt (a * (1 - a)) / Real.pi) =
        (Real.sqrt (a / (1 - a)) * Real.sqrt (a * (1 - a))) * (2 * Real.pi / a) / Real.pi
        by ring,
      ← Real.sqrt_mul (by positivity)]
    have hprod : a / (1 - a) * (a * (1 - a)) = a ^ 2 := by have := h1a.ne'; field_simp
    rw [hprod, Real.sqrt_sq ha0.le]
    have := ha0.ne'; have := Real.pi_ne_zero; field_simp
  have hβ_pow : B = (Real.sqrt (a * (1 - a)) / Real.pi) ^ n := by
    have h1 : β ^ (-1 / 2 : ℝ) = Real.sqrt (a * (1 - a)) / Real.pi := by
      dsimp [β]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ.le, ← Real.inv_rpow hβ.le,
        inv_div, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
    dsimp [B]
    rw [show -(n : ℝ) / 2 = (-1 / 2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul hβ.le,
      Real.rpow_natCast, h1]
  have hstd_pow : (hermiteStd a) ^ ((n : ℝ) - 1 / 2) =
      (hermiteStd a) ^ n * (hermiteStd a) ^ (-1 / 2 : ℝ) := by
    rw [show (n : ℝ) - 1 / 2 = (n : ℝ) + (-1 / 2 : ℝ) by ring,
      Real.rpow_add (hermiteStd_pos ha0 ha1), Real.rpow_natCast]
  have htwo_pow : (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_sub two_pos,
      show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring]
  have hK_eq : K = c₀ * ((hermiteStd a) ^ n * (2 * Real.pi / a) ^ n /
      ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))) := by
    dsimp [K, c₀]
    rw [norm_adjointFreqConst ha0 ha1 n, hermiteNormConst_apply, hstd_pow, div_div_eq_mul_div]
    ring
  have hB_eq : (hermiteStd a) ^ n * (2 * Real.pi / a) ^ n * B = (2 : ℝ) ^ n := by
    rw [hβ_pow, ← mul_pow, ← mul_pow, hbase]
  have hfactor : K * (2 * (2 * B * G) + q * (β⁻¹ * B * G)) = Ca * gammaRatio n := by
    rw [show K * (2 * (2 * B * G) + q * (β⁻¹ * B * G)) =
        c₀ * (4 + q * β⁻¹) * (((hermiteStd a) ^ n * (2 * Real.pi / a) ^ n * B) /
          (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ) * G) by
        rw [hK_eq]; ring,
      hB_eq, htwo_pow]
    rfl
  have hstep1 : (∫ ω : ℝ, ‖adjointPreimageFourier a n ω‖) ≤
      K * (2 * (2 * B * G) + q * (β⁻¹ * B * G)) := by
    rw [← hmom2]
    exact hint_we.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hmom1 two_pos.le) _)
        hK_nn)
  exact (hstep1.trans_eq hfactor).trans
    ((mul_le_mul_of_nonneg_left (hC₀ n hn) hCa_pos.le).trans_eq (by ring))

/-- Packaged existential form of the adjoint preimage theorem: for `a ∈ (0, 1)`, there exist
`C > 0` and `φ : ℕ → ℝ → ℝ` with `T_a^*[φ_n] = H_n`, `gaussianWeight a * φ_n ∈ L²(ℝ)`, and
`∫ ω : ℝ, ‖𝓕[y ↦ gaussianWeight a y * φ_n y](ω)‖ ≤ C * n ^ (1 / 4)` for all `n ≥ 1`. -/
theorem exists_adjointPreimage_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C > 0, ∃ φ : ℕ → ℝ → ℝ, ∀ n : ℕ, 1 ≤ n →
      (∀ x : ℝ, opTStar a (φ n) x = scaledHermite a n x) ∧
      MemLp (fun y : ℝ ↦ gaussianWeight a y * φ n y) 2 volume ∧
      (∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * φ n y : ℂ)) ω‖) ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rcases exists_const_integral_norm_fourier_adjointPreimage_le ha0 ha1 with ⟨C, hC_pos, hC⟩
  exact ⟨C, hC_pos, adjointPreimage a, fun n hn ↦
    ⟨opTStar_adjointPreimage_eq_scaledHermite ha0 ha1 hn,
     memLp_two_gaussianWeight_mul_adjointPreimage ha0 ha1 n, hC n hn⟩⟩

end Papers.arxiv_2511_16864
