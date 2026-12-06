module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Tang, "A Selection of Distributions
   and Their Fourier Transforms with Applications in Magnetic Resonance Imaging",
   arXiv:2506.18638, https://arxiv.org/abs/2506.18638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Fourier Transform Conventions, Basic Properties, and Conjugation Symmetry

This module formalizes Section 2 of Kaibo Tang's note on tempered distributions and their Fourier
transforms, comparing the mathematical convention ($\mathcal{F}_1$) and the engineering
convention ($\mathcal{F}_2$) on $\mathbb{R}^n$, $\mathcal{S}(\mathbb{R}^n)$, and
$\mathcal{S}'(\mathbb{R}^n)$, establishing Fourier inversion, homeomorphism properties,
conversion formulas, shifting and scaling identities, conjugation symmetry, and a corrected
decomposition into real and imaginary parts (with a counterexample to the stated formula in
Corollary 2.9 of the source).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Definitions `\ref{F1}` and `\ref{F2}`: `fourierMathIntegral`, `fourierEngIntegral`,
  `fourierMathSchwartz`, `fourierEngSchwartz`
- Fourier inversion theorem, Corollary `\ref{homeo}`, and Proposition on $\mathcal{S}'$:
  `fourierMath_inversion`, `fourierMathSchwartz_homeo`, `fourierEngSchwartz_homeo`,
  `fourierMathDist`, `fourierEngDist`, `fourierMathDist_homeo`, `fourierEngDist_homeo`
- Equations `\ref{convert}`: `fourierMathIntegral_eq_fourierEngIntegral`,
  `fourierEngIntegral_eq_fourierMathIntegral`, `fourierMathSchwartz_apply_eq_fourierEng`,
  `fourierEngSchwartz_apply_eq_fourierMath`
- Proposition `\ref{shifting}`: `fourierMath_timeShift`, `fourierEng_timeShift`,
  `fourierMath_freqShift`, `fourierEng_freqShift`, `fourierMath_timeScale`,
  `fourierEng_timeScale`
- Proposition `\ref{conjugation}` and Corollary `\ref{re_im}`: `fourierMath_conj`,
  `fourierEng_conj`, `fourierMath_real_conjSymm`, `fourierEng_real_conjSymm`,
  `fourierMath_imag_conjSymm`, `fourierEng_imag_conjSymm`, `fourierMath_re`, `fourierMath_im`,
  `fourierEng_re`, `fourierEng_im`, `erratum_re_im_counterexample`
-/

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace SchwartzMap

public section

namespace Papers.arxiv_2506_18638

/-! ### Normalization and scaling helpers -/

private noncomputable def mathNormFactor (n : ℕ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2)

private lemma twoPi_ofReal_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'

private lemma mathNormFactor_ne_zero (n : ℕ) : mathNormFactor n ≠ 0 := by
  unfold mathNormFactor
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl twoPi_ofReal_ne_zero

private lemma mathNormFactor_mul_self (n : ℕ) :
    mathNormFactor n * mathNormFactor n = (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ := by
  unfold mathNormFactor
  rw [← Complex.cpow_add _ _ twoPi_ofReal_ne_zero]
  have hexp : -(n : ℂ) / 2 + -(n : ℂ) / 2 = -(n : ℂ) := by ring
  rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]

private lemma star_mathNormFactor (n : ℕ) : star (mathNormFactor n) = mathNormFactor n := by
  unfold mathNormFactor
  have hreal : ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.two_pi_pos.le]
    push_cast
    rfl
  rw [hreal, Complex.star_def, Complex.conj_ofReal]

private lemma twoPiPow_mul_mathNormFactor (n : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * mathNormFactor n = 1 := by
  unfold mathNormFactor
  rw [← Complex.cpow_add _ _ twoPi_ofReal_ne_zero]
  have hexp : (n : ℂ) / 2 + -(n : ℂ) / 2 = 0 := by ring
  rw [hexp, Complex.cpow_zero]

private noncomputable def scaleEquiv {n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' r x := smul_comm c r x
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ hc x
  right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma scaleEquiv_apply {n : ℕ} (c : ℝ) (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    scaleEquiv c hc x = c • x := rfl

private lemma scaleEquiv_symm_apply {n : ℕ} (c : ℝ) (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (scaleEquiv c hc).symm x = c⁻¹ • x := rfl

/-! ### Definitions `\ref{F1}` and `\ref{F2}`: Fourier Transforms on Functions and `𝓢` -/

/-- Fourier transform under the mathematical convention (`\ref{F1}`):
$\mathcal{F}_1 f(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} e^{-i x \cdot \xi} f(x)\, dx$. -/
noncomputable def fourierMathIntegral (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
    ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- Unapplied definitional equation for `fourierMathIntegral`. -/
theorem fourierMathIntegral_def :
    fourierMathIntegral = fun (n : ℕ) f ξ ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x := by
  unfold fourierMathIntegral
  rfl

/-- Pointwise evaluation of `fourierMathIntegral`. -/
@[simp]
theorem fourierMathIntegral_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathIntegral n f ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x := by
  unfold fourierMathIntegral
  rfl

/-- Fourier transform under the engineering convention (`\ref{F2}`):
$\mathcal{F}_2 f(\xi) = \int_{\mathbb{R}^n} e^{-2\pi i x \cdot \xi} f(x)\, dx$. -/
noncomputable def fourierEngIntegral (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n),
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- Unapplied definitional equation for `fourierEngIntegral`. -/
theorem fourierEngIntegral_def :
    fourierEngIntegral = fun (n : ℕ) f ξ ↦
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * f x := by
  unfold fourierEngIntegral
  rfl

/-- Pointwise evaluation of `fourierEngIntegral`. -/
@[simp]
theorem fourierEngIntegral_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngIntegral n f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * f x := by
  unfold fourierEngIntegral
  rfl

/-- `fourierEngIntegral` coincides with Mathlib's `Real.fourierIntegral` (`𝓕`). -/
theorem fourierEngIntegral_eq_fourier (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngIntegral n f ξ = 𝓕 f ξ := by
  rw [fourierEngIntegral_apply, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Continuous linear Fourier transform operator $\mathcal{F}_2$ on
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$ (engineering convention). -/
noncomputable def fourierEngSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ

/-- Unapplied definitional equation for `fourierEngSchwartz`. -/
theorem fourierEngSchwartz_def :
    fourierEngSchwartz = fun _ ↦ SchwartzMap.fourierTransformCLM ℂ := by
  unfold fourierEngSchwartz
  rfl

/-- Pointwise evaluation of `fourierEngSchwartz` matches `fourierEngIntegral`. -/
@[simp]
theorem fourierEngSchwartz_apply (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngSchwartz n φ ξ = fourierEngIntegral n φ ξ := by
  unfold fourierEngSchwartz
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    fourierEngIntegral_eq_fourier]

/-- `fourierEngSchwartz n φ` agrees with Mathlib's `𝓕 φ`. -/
theorem fourierEngSchwartz_eq_fourier (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierEngSchwartz n φ = 𝓕 φ := by
  unfold fourierEngSchwartz
  exact SchwartzMap.fourierTransformCLM_apply ℂ φ

/-- Continuous linear Fourier transform operator $\mathcal{F}_1$ on
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$ (mathematical convention), obtained by rescaling
$\mathcal{F}_2$ via $\hat{\phi}_1(\xi) = (2\pi)^{-n/2} \hat{\phi}_2(\xi / (2\pi))$. -/
noncomputable def fourierMathSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  mathNormFactor n •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleEquiv (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))).comp
      (fourierEngSchwartz n))

/-- Pointwise evaluation of `fourierMathSchwartz` matches `fourierMathIntegral`. -/
@[simp]
theorem fourierMathSchwartz_apply (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathSchwartz n φ ξ = fourierMathIntegral n φ ξ := by
  simp only [fourierMathSchwartz, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, scaleEquiv_apply, fourierEngSchwartz_apply, fourierEngIntegral_apply,
    fourierMathIntegral_apply, mathNormFactor]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [inner_smul_right]
  push_cast
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := twoPi_ofReal_ne_zero
  field_simp [hpi]

/-! ### Equations `\ref{convert}`: Conversion Between Conventions -/

/-- First conversion formula in `\ref{convert}`:
$\hat{f}_1(\xi) = (2\pi)^{-n/2} \hat{f}_2(\xi / (2\pi))$. -/
theorem fourierMathIntegral_eq_fourierEngIntegral (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathIntegral n f ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        fourierEngIntegral n f ((2 * Real.pi)⁻¹ • ξ) := by
  simp only [fourierMathIntegral_apply, fourierEngIntegral_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [inner_smul_right]
  push_cast
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := twoPi_ofReal_ne_zero
  field_simp [hpi]

/-- Second conversion formula in `\ref{convert}`:
$\hat{f}_2(\xi) = (2\pi)^{n/2} \hat{f}_1(2\pi \xi)$. -/
theorem fourierEngIntegral_eq_fourierMathIntegral (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngIntegral n f ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) *
        fourierMathIntegral n f ((2 * Real.pi) • ξ) := by
  rw [fourierMathIntegral_apply, ← mul_assoc]
  have hnorm : ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) *
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) = 1 :=
    twoPiPow_mul_mathNormFactor n
  rw [hnorm, one_mul, fourierEngIntegral_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [inner_smul_right]
  push_cast
  ring

/-- Conversion from $\mathcal{F}_2$ to $\mathcal{F}_1$ on Schwartz functions (`\ref{convert}`). -/
theorem fourierMathSchwartz_apply_eq_fourierEng (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathSchwartz n φ ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        fourierEngSchwartz n φ ((2 * Real.pi)⁻¹ • ξ) := by
  rw [fourierMathSchwartz_apply, fourierEngSchwartz_apply,
    fourierMathIntegral_eq_fourierEngIntegral]

/-- Conversion from $\mathcal{F}_1$ to $\mathcal{F}_2$ on Schwartz functions (`\ref{convert}`). -/
theorem fourierEngSchwartz_apply_eq_fourierMath (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngSchwartz n φ ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) *
        fourierMathSchwartz n φ ((2 * Real.pi) • ξ) := by
  rw [fourierMathSchwartz_apply, fourierEngSchwartz_apply,
    fourierEngIntegral_eq_fourierMathIntegral]

/-! ### Fourier Inversion Formula, Corollary `\ref{homeo}`, and Extension to `𝓢'` -/

/-- Fourier inversion formula in the mathematical convention:
$g(x) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} e^{i x \cdot \xi} \hat{g}_1(\xi)\, d\xi$. -/
theorem fourierMath_inversion (n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    g x = ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * fourierMathSchwartz n g ξ := by
  have hinv : g = 𝓕⁻ (𝓕 g) := (FourierPair.fourierInv_fourier_eq g).symm
  conv_lhs => rw [hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [fourierMathSchwartz_apply, fourierMathIntegral_apply]
  change _ = mathNormFactor n *
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (mathNormFactor n *
          ∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y)
  have hpull :
      (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          (mathNormFactor n *
            ∫ y : EuclideanSpace ℝ (Fin n),
              Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y)) =
      mathNormFactor n *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
            (∫ y : EuclideanSpace ℝ (Fin n),
              Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hpull, ← mul_assoc, mathNormFactor_mul_self]
  let H : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦
    Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) *
      (∫ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (inner ℝ y ((2 * Real.pi) • η) : ℂ)) * g y)
  have hcomp :
      (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          (∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y)) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), H ((2 * Real.pi)⁻¹ • ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [H, smul_inv_smul₀ Real.two_pi_pos.ne']
  rw [hcomp, Measure.integral_comp_smul_of_nonneg volume H (2 * Real.pi)⁻¹
    (hR := inv_nonneg.mpr Real.two_pi_pos.le)]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, real_smul, Complex.ofReal_pow,
    ← mul_assoc]
  rw [inv_mul_cancel₀ (pow_ne_zero n twoPi_ofReal_ne_zero), one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  simp only [H, smul_eq_mul]
  congr 1
  · congr 1
    rw [inner_smul_right, real_inner_comm]
    push_cast
    ring
  · rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul]
    congr 2
    rw [inner_smul_right]
    push_cast
    ring

/-- Inverse continuous linear operator to `fourierMathSchwartz` on
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$. -/
noncomputable def fourierMathInvSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (mathNormFactor n)⁻¹ •
    ((FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv (2 * Real.pi) Real.two_pi_pos.ne')))

/-- Left inverse property of `fourierMathInvSchwartz` on $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$. -/
theorem fourierMathInvSchwartz_fourierMathSchwartz (n : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMathInvSchwartz n (fourierMathSchwartz n φ) = φ := by
  unfold fourierMathInvSchwartz fourierMathSchwartz
  rw [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    map_smul, map_smul, smul_smul, inv_mul_cancel₀ (mathNormFactor_ne_zero n), one_smul,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hcomp :
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv (2 * Real.pi) Real.two_pi_pos.ne'))
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (scaleEquiv (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
          (fourierEngSchwartz n φ)) =
      fourierEngSchwartz n φ := by
    ext x
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, Function.comp_apply, scaleEquiv_apply, scaleEquiv_apply,
      inv_smul_smul₀ Real.two_pi_pos.ne']
  rw [hcomp, FourierTransform.fourierInvCLM_apply, fourierEngSchwartz_eq_fourier,
    FourierPair.fourierInv_fourier_eq]

/-- Right inverse property of `fourierMathInvSchwartz` on
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$. -/
theorem fourierMathSchwartz_fourierMathInvSchwartz (n : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMathSchwartz n (fourierMathInvSchwartz n φ) = φ := by
  unfold fourierMathInvSchwartz fourierMathSchwartz
  rw [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    map_smul, map_smul, smul_smul, mul_inv_cancel₀ (mathNormFactor_ne_zero n), one_smul,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hinv :
      fourierEngSchwartz n
        ((FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (scaleEquiv (2 * Real.pi) Real.two_pi_pos.ne')) φ)) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv (2 * Real.pi) Real.two_pi_pos.ne')) φ := by
    rw [fourierEngSchwartz_eq_fourier, FourierTransform.fourierInvCLM_apply,
      FourierInvPair.fourier_fourierInv_eq]
  rw [hinv]
  ext x
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleEquiv_apply, smul_inv_smul₀ Real.two_pi_pos.ne']

/-- Corollary `\ref{homeo}`: $\mathcal{F}_1$ is a homeomorphism of
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$ onto itself. -/
noncomputable def fourierMathSchwartz_homeo (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃ₜ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := fourierMathSchwartz n
  invFun := fourierMathInvSchwartz n
  left_inv := fourierMathInvSchwartz_fourierMathSchwartz n
  right_inv := fourierMathSchwartz_fourierMathInvSchwartz n
  continuous_toFun := (fourierMathSchwartz n).continuous
  continuous_invFun := (fourierMathInvSchwartz n).continuous

/-- Pointwise evaluation of `fourierMathSchwartz_homeo`. -/
@[simp]
theorem fourierMathSchwartz_homeo_apply (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMathSchwartz_homeo n φ = fourierMathSchwartz n φ := by
  unfold fourierMathSchwartz_homeo
  rfl

/-- Pointwise evaluation of `(fourierMathSchwartz_homeo n).symm`. -/
@[simp]
theorem fourierMathSchwartz_homeo_symm_apply (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (fourierMathSchwartz_homeo n).symm φ = fourierMathInvSchwartz n φ := by
  unfold fourierMathSchwartz_homeo
  rfl

/-- Engineering-convention counterpart of Corollary `\ref{homeo}`: $\mathcal{F}_2$ is a
homeomorphism of $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$ onto itself. -/
noncomputable def fourierEngSchwartz_homeo (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃ₜ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := fourierEngSchwartz n
  invFun := FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
  left_inv φ := by
    rw [FourierTransform.fourierInvCLM_apply, fourierEngSchwartz_eq_fourier]
    exact FourierPair.fourierInv_fourier_eq φ
  right_inv φ := by
    rw [FourierTransform.fourierInvCLM_apply, fourierEngSchwartz_eq_fourier]
    exact FourierInvPair.fourier_fourierInv_eq φ
  continuous_toFun := (fourierEngSchwartz n).continuous
  continuous_invFun := (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).continuous

/-- Pointwise evaluation of `fourierEngSchwartz_homeo`. -/
@[simp]
theorem fourierEngSchwartz_homeo_apply (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierEngSchwartz_homeo n φ = fourierEngSchwartz n φ := by
  unfold fourierEngSchwartz_homeo
  rfl

/-- Continuous linear Fourier transform $\mathcal{F}_1$ on tempered distributions
$\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$, defined by duality
$\langle \mathcal{F}_1 u, \phi \rangle = \langle u, \mathcal{F}_1 \phi \rangle$. -/
noncomputable def fourierMathDist (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (fourierMathSchwartz n)

/-- Dual pairing action of `fourierMathDist`. -/
@[simp]
theorem fourierMathDist_apply (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMathDist n u φ = u (fourierMathSchwartz n φ) := by
  unfold fourierMathDist
  rfl

/-- Continuous linear Fourier transform $\mathcal{F}_2$ on tempered distributions
$\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$, defined by duality
$\langle \mathcal{F}_2 u, \phi \rangle = \langle u, \mathcal{F}_2 \phi \rangle$. -/
noncomputable def fourierEngDist (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (fourierEngSchwartz n)

/-- Dual pairing action of `fourierEngDist`. -/
@[simp]
theorem fourierEngDist_apply (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierEngDist n u φ = u (fourierEngSchwartz n φ) := by
  unfold fourierEngDist
  rfl

/-- `fourierEngDist` agrees with Mathlib's distributional Fourier transform `𝓕`. -/
theorem fourierEngDist_eq_fourier (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierEngDist n u = 𝓕 u := by
  unfold fourierEngDist fourierEngSchwartz
  rfl

/-- Proposition on $\mathcal{S}'$: $\mathcal{F}_1 : \mathcal{S}'(\mathbb{R}^n, \mathbb{C}) \to
\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$ is a homeomorphism. -/
noncomputable def fourierMathDist_homeo (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ≃ₜ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := fourierMathDist n
  invFun := PointwiseConvergenceCLM.precomp ℂ (fourierMathInvSchwartz n)
  left_inv u := by
    ext φ
    unfold fourierMathDist
    rw [PointwiseConvergenceCLM.precomp_apply, PointwiseConvergenceCLM.precomp_apply]
    exact congrArg u (fourierMathSchwartz_fourierMathInvSchwartz n φ)
  right_inv u := by
    ext φ
    unfold fourierMathDist
    rw [PointwiseConvergenceCLM.precomp_apply, PointwiseConvergenceCLM.precomp_apply]
    exact congrArg u (fourierMathInvSchwartz_fourierMathSchwartz n φ)
  continuous_toFun := (fourierMathDist n).continuous
  continuous_invFun := (PointwiseConvergenceCLM.precomp ℂ (fourierMathInvSchwartz n)).continuous

/-- Pointwise evaluation of `fourierMathDist_homeo`. -/
@[simp]
theorem fourierMathDist_homeo_apply (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMathDist_homeo n u = fourierMathDist n u := by
  unfold fourierMathDist_homeo
  rfl

/-- Engineering-convention counterpart on $\mathcal{S}'$:
$\mathcal{F}_2 : \mathcal{S}'(\mathbb{R}^n, \mathbb{C}) \to \mathcal{S}'(\mathbb{R}^n, \mathbb{C})$
is a homeomorphism. -/
noncomputable def fourierEngDist_homeo (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ≃ₜ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := fourierEngDist n
  invFun := PointwiseConvergenceCLM.precomp ℂ
    (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  left_inv u := by
    ext φ
    unfold fourierEngDist
    rw [PointwiseConvergenceCLM.precomp_apply, PointwiseConvergenceCLM.precomp_apply]
    change u (fourierEngSchwartz n
      (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) φ)) = u φ
    rw [FourierTransform.fourierInvCLM_apply, fourierEngSchwartz_eq_fourier,
      FourierInvPair.fourier_fourierInv_eq]
  right_inv u := by
    ext φ
    unfold fourierEngDist
    rw [PointwiseConvergenceCLM.precomp_apply, PointwiseConvergenceCLM.precomp_apply]
    change u (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
      (fourierEngSchwartz n φ)) = u φ
    rw [fourierEngSchwartz_eq_fourier, FourierTransform.fourierInvCLM_apply,
      FourierPair.fourierInv_fourier_eq]
  continuous_toFun := (fourierEngDist n).continuous
  continuous_invFun :=
    (PointwiseConvergenceCLM.precomp ℂ
      (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))).continuous

/-- Pointwise evaluation of `fourierEngDist_homeo`. -/
@[simp]
theorem fourierEngDist_homeo_apply (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierEngDist_homeo n u = fourierEngDist n u := by
  unfold fourierEngDist_homeo
  rfl

/-! ### Proposition `\ref{shifting}`: Shifting and Scaling Properties -/

/-- Time/spatial shifting for `fourierMathIntegral`: if $h(x) = f(x - x_0)$, then
$\hat{h}_1(\xi) = e^{-i x_0 \cdot \xi} \hat{f}_1(\xi)$. -/
theorem fourierMathIntegral_timeShift (n : ℕ) (f h : EuclideanSpace ℝ (Fin n) → ℂ)
    (x₀ ξ : EuclideanSpace ℝ (Fin n)) (hh : ∀ x, h x = f (x - x₀)) :
    fourierMathIntegral n h ξ =
      Complex.exp (-Complex.I * (inner ℝ x₀ ξ : ℂ)) * fourierMathIntegral n f ξ := by
  simp only [fourierMathIntegral_apply]
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (-Complex.I * (inner ℝ (y + x₀) ξ : ℂ)) * f y
  have htrans :
      (∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * h x) =
      ∫ x : EuclideanSpace ℝ (Fin n), G (x - x₀) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [G, hh, sub_add_cancel]
  rw [htrans, integral_sub_right_eq_self G x₀]
  have hfactor :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
      Complex.exp (-Complex.I * (inner ℝ x₀ ξ : ℂ)) *
        ∫ y : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * f y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [G, inner_add_left, Complex.ofReal_add]
    have hexp : -Complex.I * ((inner ℝ y ξ : ℂ) + (inner ℝ x₀ ξ : ℂ)) =
        -Complex.I * (inner ℝ x₀ ξ : ℂ) + -Complex.I * (inner ℝ y ξ : ℂ) := by ring
    rw [hexp, Complex.exp_add, mul_assoc]
  rw [hfactor]
  ring

/-- Time/spatial shifting for `fourierEngIntegral`: if $h(x) = f(x - x_0)$, then
$\hat{h}_2(\xi) = e^{-2\pi i x_0 \cdot \xi} \hat{f}_2(\xi)$. -/
theorem fourierEngIntegral_timeShift (n : ℕ) (f h : EuclideanSpace ℝ (Fin n) → ℂ)
    (x₀ ξ : EuclideanSpace ℝ (Fin n)) (hh : ∀ x, h x = f (x - x₀)) :
    fourierEngIntegral n h ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x₀ ξ : ℂ)) *
        fourierEngIntegral n f ξ := by
  simp only [fourierEngIntegral_apply]
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (y + x₀) ξ : ℂ)) * f y
  have htrans :
      (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * h x) =
      ∫ x : EuclideanSpace ℝ (Fin n), G (x - x₀) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [G, hh, sub_add_cancel]
  rw [htrans, integral_sub_right_eq_self G x₀, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [G, inner_add_left, Complex.ofReal_add]
  have hexp : -2 * Real.pi * Complex.I * ((inner ℝ y ξ : ℂ) + (inner ℝ x₀ ξ : ℂ)) =
      -2 * Real.pi * Complex.I * (inner ℝ x₀ ξ : ℂ) +
        -2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ) := by ring
  rw [hexp, Complex.exp_add, mul_assoc]

/-- Proposition `\ref{shifting}` (1), mathematical convention: if $h(x) = \phi(x - x_0)$, then
$\hat{h}_1(\xi) = e^{-i x_0 \cdot \xi} \hat{\phi}_1(\xi)$. -/
theorem fourierMath_timeShift (n : ℕ) (φ h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x₀ ξ : EuclideanSpace ℝ (Fin n)) (hh : ∀ x, h x = φ (x - x₀)) :
    fourierMathSchwartz n h ξ =
      Complex.exp (-Complex.I * (inner ℝ x₀ ξ : ℂ)) * fourierMathSchwartz n φ ξ := by
  simp only [fourierMathSchwartz_apply]
  exact fourierMathIntegral_timeShift n φ h x₀ ξ hh

/-- Proposition `\ref{shifting}` (1), engineering convention: if $h(x) = \phi(x - x_0)$, then
$\hat{h}_2(\xi) = e^{-2\pi i x_0 \cdot \xi} \hat{\phi}_2(\xi)$. -/
theorem fourierEng_timeShift (n : ℕ) (φ h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x₀ ξ : EuclideanSpace ℝ (Fin n)) (hh : ∀ x, h x = φ (x - x₀)) :
    fourierEngSchwartz n h ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x₀ ξ : ℂ)) *
        fourierEngSchwartz n φ ξ := by
  simp only [fourierEngSchwartz_apply]
  exact fourierEngIntegral_timeShift n φ h x₀ ξ hh

/-- Frequency shifting for `fourierMathIntegral`: if $g(x) = e^{i x \cdot \xi_0} f(x)$, then
$\hat{g}_1(\xi) = \hat{f}_1(\xi - \xi_0)$. -/
theorem fourierMathIntegral_freqShift (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ x, g x = Complex.exp (Complex.I * (inner ℝ x ξ₀ : ℂ)) * f x) :
    fourierMathIntegral n g ξ = fourierMathIntegral n f (ξ - ξ₀) := by
  simp only [fourierMathIntegral_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hg x, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, Complex.ofReal_sub]
  ring

/-- Frequency shifting for `fourierEngIntegral`: if $g(x) = e^{2\pi i x \cdot \xi_0} f(x)$, then
$\hat{g}_2(\xi) = \hat{f}_2(\xi - \xi_0)$. -/
theorem fourierEngIntegral_freqShift (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ x, g x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ₀ : ℂ)) * f x) :
    fourierEngIntegral n g ξ = fourierEngIntegral n f (ξ - ξ₀) := by
  simp only [fourierEngIntegral_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hg x, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, Complex.ofReal_sub]
  ring

/-- Proposition `\ref{shifting}` (2), mathematical convention: if
$g(x) = e^{i x \cdot \xi_0} \phi(x)$, then $\hat{g}_1(\xi) = \hat{\phi}_1(\xi - \xi_0)$. -/
theorem fourierMath_freqShift (n : ℕ) (φ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ₀ ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ x, g x = Complex.exp (Complex.I * (inner ℝ x ξ₀ : ℂ)) * φ x) :
    fourierMathSchwartz n g ξ = fourierMathSchwartz n φ (ξ - ξ₀) := by
  simp only [fourierMathSchwartz_apply]
  exact fourierMathIntegral_freqShift n φ g ξ₀ ξ hg

/-- Proposition `\ref{shifting}` (2), engineering convention: if
$g(x) = e^{2\pi i x \cdot \xi_0} \phi(x)$, then $\hat{g}_2(\xi) = \hat{\phi}_2(\xi - \xi_0)$. -/
theorem fourierEng_freqShift (n : ℕ) (φ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ₀ ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ x, g x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ₀ : ℂ)) * φ x) :
    fourierEngSchwartz n g ξ = fourierEngSchwartz n φ (ξ - ξ₀) := by
  simp only [fourierEngSchwartz_apply]
  exact fourierEngIntegral_freqShift n φ g ξ₀ ξ hg

/-- Time/spatial scaling for `fourierMathIntegral`: for $\lambda > 0$, if $p(x) = f(\lambda x)$,
then $\hat{p}_1(\xi) = \lambda^{-n} \hat{f}_1(\xi / \lambda)$. -/
theorem fourierMathIntegral_timeScale (n : ℕ) (f p : EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℝ) (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n))
    (hp : ∀ x, p x = f (lam • x)) :
    fourierMathIntegral n p ξ =
      ((lam : ℂ) ^ n)⁻¹ * fourierMathIntegral n f (lam⁻¹ • ξ) := by
  simp only [fourierMathIntegral_apply]
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (-Complex.I * (inner ℝ (lam⁻¹ • y) ξ : ℂ)) * f y
  have hcomp :
      (∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * p x) =
      ∫ x : EuclideanSpace ℝ (Fin n), G (lam • x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [G, hp, inv_smul_smul₀ hlam.ne']
  rw [hcomp, Measure.integral_comp_smul_of_nonneg volume G lam (hR := hlam.le)]
  simp only [finrank_euclideanSpace_fin, real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [mul_left_comm]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [G]
  congr 3
  rw [inner_smul_left, inner_smul_right]
  simp

/-- Time/spatial scaling for `fourierEngIntegral`: for $\lambda > 0$, if $p(x) = f(\lambda x)$,
then $\hat{p}_2(\xi) = \lambda^{-n} \hat{f}_2(\xi / \lambda)$. -/
theorem fourierEngIntegral_timeScale (n : ℕ) (f p : EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℝ) (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n))
    (hp : ∀ x, p x = f (lam • x)) :
    fourierEngIntegral n p ξ =
      ((lam : ℂ) ^ n)⁻¹ * fourierEngIntegral n f (lam⁻¹ • ξ) := by
  simp only [fourierEngIntegral_apply]
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (lam⁻¹ • y) ξ : ℂ)) * f y
  have hcomp :
      (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * p x) =
      ∫ x : EuclideanSpace ℝ (Fin n), G (lam • x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [G, hp, inv_smul_smul₀ hlam.ne']
  rw [hcomp, Measure.integral_comp_smul_of_nonneg volume G lam (hR := hlam.le)]
  simp only [finrank_euclideanSpace_fin, real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [G]
  congr 3
  rw [inner_smul_left, inner_smul_right]
  simp

/-- Proposition `\ref{shifting}` (3), mathematical convention: for $\lambda > 0$, if
$p(x) = \phi(\lambda x)$, then $\hat{p}_1(\xi) = \lambda^{-n} \hat{\phi}_1(\xi / \lambda)$. -/
theorem fourierMath_timeScale (n : ℕ) (φ p : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n))
    (hp : ∀ x, p x = φ (lam • x)) :
    fourierMathSchwartz n p ξ =
      ((lam : ℂ) ^ n)⁻¹ * fourierMathSchwartz n φ (lam⁻¹ • ξ) := by
  simp only [fourierMathSchwartz_apply]
  exact fourierMathIntegral_timeScale n φ p lam hlam ξ hp

/-- Proposition `\ref{shifting}` (3), engineering convention: for $\lambda > 0$, if
$p(x) = \phi(\lambda x)$, then $\hat{p}_2(\xi) = \lambda^{-n} \hat{\phi}_2(\xi / \lambda)$. -/
theorem fourierEng_timeScale (n : ℕ) (φ p : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n))
    (hp : ∀ x, p x = φ (lam • x)) :
    fourierEngSchwartz n p ξ =
      ((lam : ℂ) ^ n)⁻¹ * fourierEngSchwartz n φ (lam⁻¹ • ξ) := by
  simp only [fourierEngSchwartz_apply]
  exact fourierEngIntegral_timeScale n φ p lam hlam ξ hp

/-! ### Proposition `\ref{conjugation}`, Corollary `\ref{re_im}`, and Erratum #1 -/

/-- Conjugation property for `fourierMathIntegral`: if $f(x) = \overline{g(x)}$, then
$\hat{f}_1(\xi) = \overline{\hat{g}_1(-\xi)}$. -/
theorem fourierMathIntegral_conj (n : ℕ) (g f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = star (g x)) :
    fourierMathIntegral n f ξ = star (fourierMathIntegral n g (-ξ)) := by
  change mathNormFactor n * _ = star (mathNormFactor n * _)
  rw [star_mul', star_mathNormFactor, Complex.star_def, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hf x, Complex.star_def, map_mul, ← Complex.exp_conj]
  congr 2
  simp [inner_neg_right]

/-- Conjugation property for `fourierEngIntegral`: if $f(x) = \overline{g(x)}$, then
$\hat{f}_2(\xi) = \overline{\hat{g}_2(-\xi)}$. -/
theorem fourierEngIntegral_conj (n : ℕ) (g f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = star (g x)) :
    fourierEngIntegral n f ξ = star (fourierEngIntegral n g (-ξ)) := by
  simp only [fourierEngIntegral_apply]
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hf x, Complex.star_def, map_mul, ← Complex.exp_conj]
  congr 2
  simp [inner_neg_right, map_ofNat]

/-- Proposition `\ref{conjugation}` (1), mathematical convention: if $f(x) = \overline{\phi(x)}$,
then $\hat{f}_1(\xi) = \overline{\hat{\phi}_1(-\xi)}$. -/
theorem fourierMath_conj (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = star (φ x)) :
    fourierMathSchwartz n f ξ = star (fourierMathSchwartz n φ (-ξ)) := by
  simp only [fourierMathSchwartz_apply]
  exact fourierMathIntegral_conj n φ f ξ hf

/-- Proposition `\ref{conjugation}` (1), engineering convention: if $f(x) = \overline{\phi(x)}$,
then $\hat{f}_2(\xi) = \overline{\hat{\phi}_2(-\xi)}$. -/
theorem fourierEng_conj (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = star (φ x)) :
    fourierEngSchwartz n f ξ = star (fourierEngSchwartz n φ (-ξ)) := by
  simp only [fourierEngSchwartz_apply]
  exact fourierEngIntegral_conj n φ f ξ hf

/-- Conjugate symmetry (`\ref{pf}`) for real-valued Schwartz functions (mathematical convention):
if $\phi$ is real-valued, then $\hat{\phi}_1(-\xi) = \overline{\hat{\phi}_1(\xi)}$. -/
theorem fourierMath_real_conjSymm (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hreal : ∀ x, (φ x).im = 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathSchwartz n φ (-ξ) = star (fourierMathSchwartz n φ ξ) := by
  have hconj : ∀ x, φ x = star (φ x) := fun x ↦
    (Complex.conj_eq_iff_im.mpr (hreal x)).symm
  simpa using fourierMath_conj n φ φ (-ξ) hconj

/-- Conjugate symmetry (`\ref{pf}`) for real-valued Schwartz functions (engineering convention):
if $\phi$ is real-valued, then $\hat{\phi}_2(-\xi) = \overline{\hat{\phi}_2(\xi)}$. -/
theorem fourierEng_real_conjSymm (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hreal : ∀ x, (φ x).im = 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngSchwartz n φ (-ξ) = star (fourierEngSchwartz n φ ξ) := by
  have hconj : ∀ x, φ x = star (φ x) := fun x ↦
    (Complex.conj_eq_iff_im.mpr (hreal x)).symm
  simpa using fourierEng_conj n φ φ (-ξ) hconj

/-- Conjugate anti-symmetry for purely imaginary Schwartz functions (mathematical convention):
if $\Re[\phi(x)] = 0$, then $\hat{\phi}_1(-\xi) = -\overline{\hat{\phi}_1(\xi)}$. -/
theorem fourierMath_imag_conjSymm (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (himag : ∀ x, (φ x).re = 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierMathSchwartz n φ (-ξ) = -star (fourierMathSchwartz n φ ξ) := by
  have hconj : ∀ x, (-φ) x = star (φ x) := fun x ↦ by
    apply Complex.ext <;> simp [himag x]
  have h := fourierMath_conj n φ (-φ) (-ξ) hconj
  rw [map_neg (fourierMathSchwartz n) φ, neg_neg] at h
  change -((fourierMathSchwartz n φ) (-ξ)) = _ at h
  exact neg_eq_iff_eq_neg.mp h

/-- Conjugate anti-symmetry for purely imaginary Schwartz functions (engineering convention):
if $\Re[\phi(x)] = 0$, then $\hat{\phi}_2(-\xi) = -\overline{\hat{\phi}_2(\xi)}$. -/
theorem fourierEng_imag_conjSymm (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (himag : ∀ x, (φ x).re = 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierEngSchwartz n φ (-ξ) = -star (fourierEngSchwartz n φ ξ) := by
  have hconj : ∀ x, (-φ) x = star (φ x) := fun x ↦ by
    apply Complex.ext <;> simp [himag x]
  have h := fourierEng_conj n φ (-φ) (-ξ) hconj
  rw [map_neg (fourierEngSchwartz n) φ, neg_neg] at h
  change -((fourierEngSchwartz n φ) (-ξ)) = _ at h
  exact neg_eq_iff_eq_neg.mp h

private lemma integrable_mathKernel_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * g x) := by
  have h1 := (Real.fourierIntegral_convergent_iff ((2 * Real.pi)⁻¹ • ξ)).mpr hg
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_smul_right]
  congr 2
  push_cast
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := twoPi_ofReal_ne_zero
  field_simp [hpi]

private lemma integrable_engKernel_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * g x) := by
  have h1 := (Real.fourierIntegral_convergent_iff ξ).mpr hg
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma integrable_star_of_integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g) : Integrable (fun x ↦ star (g x)) :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg).congr
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Repaired Corollary `\ref{re_im}` (real part, mathematical convention):
if $f(x) = \Re[\phi(x)]$, then
$\hat{f}_1(\xi) = \frac{1}{2}\bigl(\hat{\phi}_1(\xi) + \overline{\hat{\phi}_1(-\xi)}\bigr)$. -/
theorem fourierMath_re (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = ((φ x).re : ℂ)) :
    fourierMathSchwartz n f ξ =
      (1 / 2 : ℂ) * (fourierMathSchwartz n φ ξ + star (fourierMathSchwartz n φ (-ξ))) := by
  rw [fourierMathSchwartz_apply, fourierMathSchwartz_apply, fourierMathSchwartz_apply,
    ← fourierMathIntegral_conj n φ (fun x ↦ star (φ x)) ξ (fun _ ↦ rfl)]
  simp only [fourierMathIntegral_apply]
  rw [← mul_add, ← integral_add (integrable_mathKernel_mul φ.integrable ξ)
    (integrable_mathKernel_mul (integrable_star_of_integrable φ.integrable) ξ)]
  have hcomm :
      (1 / 2 : ℂ) * (((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ x +
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x))) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) * ((1 / 2 : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ x +
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x))) := by
    ring
  rw [hcomm, ← integral_const_mul (1 / 2 : ℂ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hre : ((φ x).re : ℂ) = (1 / 2 : ℂ) * (φ x + star (φ x)) := by
    apply Complex.ext <;> simp; ring
  rw [hf x, hre]
  ring

/-- Repaired Corollary `\ref{re_im}` (imaginary part, mathematical convention):
if $f(x) = \Im[\phi(x)]$, then
$\hat{f}_1(\xi) = \frac{1}{2i}\bigl(\hat{\phi}_1(\xi) - \overline{\hat{\phi}_1(-\xi)}\bigr)$. -/
theorem fourierMath_im (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = ((φ x).im : ℂ)) :
    fourierMathSchwartz n f ξ =
      (1 / (2 * Complex.I)) *
        (fourierMathSchwartz n φ ξ - star (fourierMathSchwartz n φ (-ξ))) := by
  rw [fourierMathSchwartz_apply, fourierMathSchwartz_apply, fourierMathSchwartz_apply,
    ← fourierMathIntegral_conj n φ (fun x ↦ star (φ x)) ξ (fun _ ↦ rfl)]
  simp only [fourierMathIntegral_apply]
  rw [← mul_sub, ← integral_sub (integrable_mathKernel_mul φ.integrable ξ)
    (integrable_mathKernel_mul (integrable_star_of_integrable φ.integrable) ξ)]
  have hcomm :
      (1 / (2 * Complex.I)) * (((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ x -
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x))) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) * ((1 / (2 * Complex.I)) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ x -
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x))) := by
    ring
  rw [hcomm, ← integral_const_mul (1 / (2 * Complex.I))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have him : ((φ x).im : ℂ) = (1 / (2 * Complex.I)) * (φ x - star (φ x)) := by
    apply Complex.ext <;> simp [div_eq_mul_inv]; ring
  rw [hf x, him]
  ring

/-- Repaired Corollary `\ref{re_im}` (real part, engineering convention):
if $f(x) = \Re[\phi(x)]$, then
$\hat{f}_2(\xi) = \frac{1}{2}\bigl(\hat{\phi}_2(\xi) + \overline{\hat{\phi}_2(-\xi)}\bigr)$. -/
theorem fourierEng_re (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = ((φ x).re : ℂ)) :
    fourierEngSchwartz n f ξ =
      (1 / 2 : ℂ) * (fourierEngSchwartz n φ ξ + star (fourierEngSchwartz n φ (-ξ))) := by
  rw [fourierEngSchwartz_apply, fourierEngSchwartz_apply, fourierEngSchwartz_apply,
    ← fourierEngIntegral_conj n φ (fun x ↦ star (φ x)) ξ (fun _ ↦ rfl)]
  simp only [fourierEngIntegral_apply]
  rw [← integral_add (integrable_engKernel_mul φ.integrable ξ)
    (integrable_engKernel_mul (integrable_star_of_integrable φ.integrable) ξ)]
  have hrhs :
      (1 / 2 : ℂ) * ∫ x : EuclideanSpace ℝ (Fin n),
        (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * φ x +
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x)) =
      ∫ x : EuclideanSpace ℝ (Fin n), (1 / 2 : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * φ x +
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x)) :=
    (integral_const_mul _ _).symm
  rw [hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hre : ((φ x).re : ℂ) = (1 / 2 : ℂ) * (φ x + star (φ x)) := by
    apply Complex.ext <;> simp; ring
  rw [hf x, hre]
  ring

/-- Repaired Corollary `\ref{re_im}` (imaginary part, engineering convention):
if $f(x) = \Im[\phi(x)]$, then
$\hat{f}_2(\xi) = \frac{1}{2i}\bigl(\hat{\phi}_2(\xi) - \overline{\hat{\phi}_2(-\xi)}\bigr)$. -/
theorem fourierEng_im (n : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x = ((φ x).im : ℂ)) :
    fourierEngSchwartz n f ξ =
      (1 / (2 * Complex.I)) *
        (fourierEngSchwartz n φ ξ - star (fourierEngSchwartz n φ (-ξ))) := by
  rw [fourierEngSchwartz_apply, fourierEngSchwartz_apply, fourierEngSchwartz_apply,
    ← fourierEngIntegral_conj n φ (fun x ↦ star (φ x)) ξ (fun _ ↦ rfl)]
  simp only [fourierEngIntegral_apply]
  rw [← integral_sub (integrable_engKernel_mul φ.integrable ξ)
    (integrable_engKernel_mul (integrable_star_of_integrable φ.integrable) ξ)]
  have hrhs :
      (1 / (2 * Complex.I)) * ∫ x : EuclideanSpace ℝ (Fin n),
        (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * φ x -
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x)) =
      ∫ x : EuclideanSpace ℝ (Fin n), (1 / (2 * Complex.I)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * φ x -
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * star (φ x)) :=
    (integral_const_mul _ _).symm
  rw [hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have him : ((φ x).im : ℂ) = (1 / (2 * Complex.I)) * (φ x - star (φ x)) := by
    apply Complex.ext <;> simp [div_eq_mul_inv]; ring
  rw [hf x, him]
  ring

private lemma gaussian_pi_apply (x : EuclideanSpace ℝ (Fin 1)) :
    SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) x =
      (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
  rw [SchwartzMap.gaussian_apply]
  have hexp : -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.ofReal_exp]

/-- Counterexample to the literal statement of Corollary `\ref{re_im}` in the source note, which
wrote $\hat{f}$ instead of $\hat{\phi}$ on the right-hand side: for
$\phi(x) = i e^{-\pi \|x\|^2} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and
$f(x) = \Im[\phi(x)] = e^{-\pi \|x\|^2}$, the right-hand side vanishes identically at $\xi = 0$
by conjugate symmetry of real-valued functions, whereas $\hat{f}_2(0) > 0$. -/
theorem erratum_re_im_counterexample :
    ∃ (φ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      (∀ x, φ x = Complex.I * Complex.exp (-Real.pi * ‖x‖ ^ 2)) ∧
      (∀ x, f x = ((φ x).im : ℂ)) ∧
      fourierEngSchwartz 1 f 0 ≠
        (1 / (2 * Complex.I)) *
          (fourierEngSchwartz 1 f 0 - star (fourierEngSchwartz 1 f (-0))) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      ∀ x, g x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) :=
    ⟨SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos), gaussian_pi_apply⟩
  refine ⟨Complex.I • g, g, ?_, ?_, ?_⟩
  · intro x
    simp only [smul_apply, smul_eq_mul, hg x]
    congr 1
    rw [Complex.ofReal_exp]
    push_cast
    ring
  · intro x
    rw [smul_apply, smul_eq_mul, hg x, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · have hf_real : ∀ x, (g x).im = 0 := fun x ↦ by
      rw [hg x, Complex.ofReal_im]
    have hsymm := fourierEng_real_conjSymm 1 g hf_real 0
    have hrhs : (1 / (2 * Complex.I)) *
        (fourierEngSchwartz 1 g 0 - star (fourierEngSchwartz 1 g (-0))) = 0 := by
      rw [hsymm, star_star, sub_self, mul_zero]
    rw [hrhs]
    have hval : fourierEngSchwartz 1 g 0 =
        ((∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      rw [fourierEngSchwartz_apply, fourierEngIntegral_apply]
      have hint :
          (∫ x : EuclideanSpace ℝ (Fin 1),
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x 0 : ℂ)) * g x) =
          ∫ x : EuclideanSpace ℝ (Fin 1), ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hg x]
        simp
      rw [hint]
      exact integral_ofReal
    rw [hval, Ne, Complex.ofReal_eq_zero]
    have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-Real.pi * ‖x‖ ^ 2) := by
      refine integral_pos_of_integrable_nonneg_ne_zero ?_ ?_ ?_ (x := 0) ?_
      · fun_prop
      · have hint_g := (g.integrable (μ := volume)).re
        refine hint_g.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hg x]
        exact Complex.ofReal_re _
      · intro x
        exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).ne'
    exact hpos.ne'

end Papers.arxiv_2506_18638

end
