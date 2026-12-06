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

public import Papers.arxiv_2506_18638.DiracCombPoisson
public import Papers.arxiv_2506_18638.FourierConventions
public import Papers.arxiv_2506_18638.OneDimDistributions
public import Papers.arxiv_2506_18638.SchwartzCriteria

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summary Table of One-Dimensional Distributions and Fourier Transforms

This module formalizes Table `\ref{tab}` (`main.tex:203-222`) of Kaibo Tang's note on tempered
distributions and their Fourier transforms in magnetic resonance imaging, presenting all nine
transform pairs in both the mathematical convention ($\mathcal{F}_1$) and the engineering
convention ($\mathcal{F}_2$, Mathlib's `𝓕`):

1. **One-Dimensional Mathematical-Convention Operators & Dilated Dirac Comb**:
   - `fourierMathSchwartz1D` and `fourierMathDist1D`, transferring `fourierMathSchwartz 1` to
     `𝓢(ℝ, ℂ)` and `𝓢'(ℝ, ℂ)` via `schwartzRealEquiv`, together with the conversion formula
     `fourierMathSchwartz1D_eq_fourierEng`.
   - `scaledDiracComb`, representing the dilated Dirac comb $\Sh(\xi / a)$ via
     $\langle \Sh(\cdot / a), \varphi \rangle = |a| \sum_{n \in \mathbb{Z}} \varphi(a n)$, and its
     $a = 2\pi$ specialization `scaledDiracComb_twoPi_eq`.
2. **All Nine Rows of Table `\ref{tab}` (`main.tex:209-217`)**:
   - Row 1 ($\sqcap(x)$): `table_row1_F1`, `table_row1_F1_dist`, `table_row1_F2`
   - Row 2 ($e^{-\pi x^2}$): `table_row2_F1`, `table_row2_F1_dist`, `table_row2_F2`
   - Row 3 ($1$): `table_row3_F1`, `table_row3_F2`
   - Row 4 ($\delta(x)$): `table_row4_F1`, `table_row4_F2`
   - Row 5 ($e^{2\pi i x \xi_0}$): `table_row5_F1`, `table_row5_F2`
   - Row 6 ($\delta(x - x_0)$): `table_row6_F1`, `table_row6_F2`
   - Row 7 ($\cos(2\pi x \xi_0)$): `table_row7_F1`, `table_row7_F2`
   - Row 8 ($\sin(2\pi x \xi_0)$): `table_row8_F1`, `table_row8_F2` (with the corrected sign
     established in `OneDimDistributions`)
   - Row 9 ($\Sh(x)$): `table_row9_F1`, `table_row9_F1_apply`, `table_row9_F2`

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap

namespace Papers.arxiv_2506_18638

public section

/-! ### Normalization Helpers for $\sqrt{2\pi}$ -/

private lemma twoPi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 :=
  Real.two_pi_pos.ne'

private lemma twoPi_ofReal_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr twoPi_ne_zero

private lemma sqrtTwoPi_ofReal_ne_zero : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'

private lemma twoPi_cpow_neg_half :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
  have hreal : ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.two_pi_pos.le]
    push_cast
    rfl
  rw [hreal, ← Complex.ofReal_inv]
  congr 1
  rw [neg_div, Real.rpow_neg Real.two_pi_pos.le, ← Real.sqrt_eq_rpow]

private lemma sqrtTwoPi_mul_self :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]

private lemma inv_sqrtTwoPi_mul_twoPi :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  rw [← sqrtTwoPi_mul_self, ← mul_assoc, inv_mul_cancel₀ sqrtTwoPi_ofReal_ne_zero, one_mul]

/-! ### 1D Mathematical-Convention Operators & Scaled Dirac Comb -/

/-- One-dimensional continuous linear Fourier transform operator $\mathcal{F}_1$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ (mathematical convention), obtained by transporting
`fourierMathSchwartz 1` across `schwartzRealEquiv`.

Source correspondence: Definition `\ref{F1}` (`main.tex:79-84`) and Section 3 (`main.tex:199`). -/
noncomputable def fourierMathSchwartz1D : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  schwartzRealEquiv.symm.toContinuousLinearMap.comp
    ((fourierMathSchwartz 1).comp schwartzRealEquiv.toContinuousLinearMap)

/-- Pointwise integral formula for `fourierMathSchwartz1D`:
$\mathcal{F}_1 \varphi(\xi) = (2\pi)^{-1/2} \int_{-\infty}^\infty e^{-i x \xi} \varphi(x)\, dx$. -/
@[simp]
theorem fourierMathSchwartz1D_apply (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fourierMathSchwartz1D φ ξ =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * φ x := by
  unfold fourierMathSchwartz1D
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    schwartzRealEquiv_symm_apply, fourierMathSchwartz_apply, fourierMathIntegral_apply,
    Nat.cast_one]
  congr 1
  rw [← realEquivRn1.measurePreserving.integral_comp
    realEquivRn1.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [realEquivRn1_apply, schwartzRealEquiv_apply, PiLp.single_apply, ↓reduceIte]
  congr 2
  have hinner :
      inner ℝ (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) x)
        (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) ξ) = x * ξ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  push_cast
  ring

/-- Conversion between `fourierMathSchwartz1D` ($\mathcal{F}_1$) and Mathlib's
engineering-convention Fourier transform `𝓕` ($\mathcal{F}_2$) on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$\hat{\varphi}_1(\xi) = (2\pi)^{-1/2} \hat{\varphi}_2(\xi / (2\pi))$.

Source correspondence: Equation `\ref{convert}` (`main.tex:130`) in dimension $n = 1$. -/
theorem fourierMathSchwartz1D_eq_fourierEng (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fourierMathSchwartz1D φ ξ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 𝓕 φ (ξ / (2 * Real.pi)) := by
  rw [fourierMathSchwartz1D_apply, twoPi_cpow_neg_half, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  field_simp [twoPi_ofReal_ne_zero]

/-- One-dimensional continuous linear Fourier transform $\mathcal{F}_1$ on tempered distributions
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$, defined by duality
$\langle \mathcal{F}_1 u, \varphi \rangle = \langle u, \mathcal{F}_1 \varphi \rangle$.

Source correspondence: Section 2.1 (`main.tex:101-107`) and Section 3 (`main.tex:199`). -/
noncomputable def fourierMathDist1D : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ fourierMathSchwartz1D

/-- Dual pairing action of `fourierMathDist1D`. -/
@[simp]
theorem fourierMathDist1D_apply (u : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    fourierMathDist1D u φ = u (fourierMathSchwartz1D φ) := by
  unfold fourierMathDist1D
  rfl

/-- The dilated Dirac comb $\Sh(\xi / a) \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ for $a \neq 0$,
defined distributionally via
$\langle \Sh(\cdot / a), \varphi \rangle = |a| \sum_{n \in \mathbb{Z}} \varphi(a n)$.

Source correspondence: Table `\ref{tab}` Row 9 (`main.tex:217`). -/
noncomputable def scaledDiracComb {a : ℝ} (ha : a ≠ 0) : 𝓢'(ℝ, ℂ) :=
  ((|a| : ℝ) : ℂ) •
    (diracComb.comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha))))

/-- Pairing of `scaledDiracComb ha` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem scaledDiracComb_apply {a : ℝ} (ha : a ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    scaledDiracComb ha φ = ((|a| : ℝ) : ℂ) * ∑' n : ℤ, φ (a * n) := by
  change ((|a| : ℝ) : ℂ) *
      diracComb
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)) φ) =
    ((|a| : ℝ) : ℂ) * ∑' n : ℤ, φ (a * n)
  rw [diracComb_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  change φ ((n : ℝ) * a) = φ (a * (n : ℝ))
  rw [mul_comm]

/-- Simplification of the $(2\pi)^{-1/2} \Sh(\cdot / (2\pi))$ prefactor in Table `\ref{tab}` Row 9
using $|2\pi| / \sqrt{2\pi} = \sqrt{2\pi}$. -/
theorem scaledDiracComb_twoPi_eq :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • scaledDiracComb Real.two_pi_pos.ne' =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        (diracComb.comp
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.unitsEquivAut ℝ
              (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')))) := by
  ext φ
  rw [smul_apply, scaledDiracComb_apply, abs_of_pos Real.two_pi_pos, smul_eq_mul, ← mul_assoc,
    inv_sqrtTwoPi_mul_twoPi]
  change ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℤ, φ (2 * Real.pi * n) =
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      diracComb
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.unitsEquivAut ℝ
            (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) φ)
  rw [diracComb_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  change φ (2 * Real.pi * (n : ℝ)) = φ ((n : ℝ) * (2 * Real.pi))
  rw [mul_comm]

/-- Evaluation of $(2\pi)^{-1/2} \Sh(\cdot / (2\pi))$ on
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ as
$\sqrt{2\pi} \sum_{n \in \mathbb{Z}} \langle \delta_{2\pi n}, \varphi \rangle$. -/
theorem scaledDiracComb_twoPi_apply (φ : 𝓢(ℝ, ℂ)) :
    (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • scaledDiracComb Real.two_pi_pos.ne') φ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℤ, shiftedDirac (2 * Real.pi * n) φ := by
  rw [smul_apply, scaledDiracComb_apply, abs_of_pos Real.two_pi_pos, smul_eq_mul, ← mul_assoc,
    inv_sqrtTwoPi_mul_twoPi]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [shiftedDirac_apply]

/-! ### Table `\ref{tab}` (`main.tex:209-217`): All Nine Rows in Both Conventions -/

/-- **Table 1, Row 1 ($\mathcal{F}_1$)**: the mathematical Fourier transform of $\sqcap(x)$ is
$\frac{1}{\sqrt{2\pi}} \sinc\!\left(\frac{\xi}{2\pi}\right)$.

Source correspondence: Table `\ref{tab}`, Row 1, Column 2 (`main.tex:209`). -/
theorem table_row1_F1 (ξ : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * rectFun x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (normSinc (ξ / (2 * Real.pi)) : ℂ) := by
  rw [twoPi_cpow_neg_half, ← fourierEng_rectFun (ξ / (2 * Real.pi))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  push_cast
  field_simp [twoPi_ofReal_ne_zero]

/-- **Table 1, Row 1 ($\mathcal{F}_1$, distributional pairing)**: action of
$\mathcal{F}_1 \sqcap \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ on
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.

Source correspondence: Table `\ref{tab}`, Row 1, Column 2 (`main.tex:209`). -/
theorem table_row1_F1_dist (φ : 𝓢(ℝ, ℂ)) :
    fourierMathDist1D rectDist φ =
      ∫ ξ : ℝ, φ ξ *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (normSinc (ξ / (2 * Real.pi)) : ℂ)) := by
  rw [fourierMathDist1D_apply, rectDist_apply]
  have hint_prod : Integrable
      (Function.uncurry fun x ξ : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
          Complex.exp (-Complex.I * x * ξ) * φ ξ) * rectFun x)
      (volume.prod volume) := by
    have hdom : Integrable
        (Function.uncurry fun x ξ : ℝ ↦
          ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)‖ * (‖rectFun x‖ * ‖φ ξ‖))
        (volume.prod volume) :=
      (rectFun_integrable.norm.mul_prod φ.integrable.norm).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul
        rectFun_integrable.aestronglyMeasurable.comp_fst
      exact φ.continuous.aestronglyMeasurable.comp_snd
    · dsimp [Function.uncurry]
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, norm_mul, norm_mul, hexp, mul_one]
      ring_nf
      exact le_rfl
  have hrew : (∫ x : ℝ, fourierMathSchwartz1D φ x * rectFun x) =
      ∫ x : ℝ, ∫ ξ : ℝ,
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
          Complex.exp (-Complex.I * x * ξ) * φ ξ) * rectFun x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [fourierMathSchwartz1D_apply, mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpull : (∫ x : ℝ,
      (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        Complex.exp (-Complex.I * x * ξ) * φ ξ) * rectFun x) =
      φ ξ * (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * rectFun x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hpull, table_row1_F1]

/-- **Table 1, Row 1 ($\mathcal{F}_2$)**: the engineering Fourier transform of $\sqcap(x)$ is
$\sinc(\xi)$.

Source correspondence: Table `\ref{tab}`, Row 1, Column 3 (`main.tex:209`). -/
theorem table_row1_F2 : 𝓕 rectDist = normSincDist :=
  fourierEng_rectDist

/-- **Table 1, Row 2 ($\mathcal{F}_1$)**: the mathematical Fourier transform of $e^{-\pi x^2}$ is
$\frac{1}{\sqrt{2\pi}} e^{-\xi^2 / (4\pi)}$.

Source correspondence: Table `\ref{tab}`, Row 2, Column 2 (`main.tex:210`). -/
theorem table_row2_F1 (ξ : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * unitGaussian x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-ξ ^ 2 / (4 * Real.pi)) := by
  rw [twoPi_cpow_neg_half]
  have harg : ((ξ / (2 * Real.pi) : ℝ) : ℂ) = (ξ : ℂ) / (2 * Real.pi) := by
    push_cast
    rfl
  have hint : (∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * unitGaussian x) =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ((ξ / (2 * Real.pi) : ℝ) : ℂ)) *
        unitGaussian x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [harg]
    field_simp [twoPi_ofReal_ne_zero]
  rw [hint, fourierEng_unitGaussian (ξ / (2 * Real.pi)), unitGaussian_apply]
  congr 2
  push_cast
  field_simp [twoPi_ofReal_ne_zero]
  ring

/-- **Table 1, Row 2 ($\mathcal{F}_1$, distributional pairing)**: action of
$\mathcal{F}_1 [e^{-\pi x^2}] \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ on
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.

Source correspondence: Table `\ref{tab}`, Row 2, Column 2 (`main.tex:210`). -/
theorem table_row2_F1_dist (φ : 𝓢(ℝ, ℂ)) :
    fourierMathDist1D unitGaussianDist φ =
      ∫ ξ : ℝ, φ ξ *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-ξ ^ 2 / (4 * Real.pi))) := by
  rw [fourierMathDist1D_apply, unitGaussianDist_apply]
  have hgauss_fn : unitGaussian = fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2) :=
    funext unitGaussian_apply
  have hgauss_int : Integrable unitGaussian volume := by
    have hnorm : Integrable (fun x : ℝ ↦ ‖unitGaussian x‖) volume := by
      have heq : (fun x : ℝ ↦ ‖unitGaussian x‖) = fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) := by
        ext x
        rw [unitGaussian_apply]
        have hexp : -(Real.pi : ℂ) * (x : ℂ) ^ 2 = ((-Real.pi * x ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hexp, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [heq]
      exact integrable_exp_neg_mul_sq Real.pi_pos
    exact hnorm.mono' (Continuous.aestronglyMeasurable (by rw [hgauss_fn]; fun_prop))
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hint_prod : Integrable
      (Function.uncurry fun x ξ : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
          Complex.exp (-Complex.I * x * ξ) * φ ξ) * unitGaussian x)
      (volume.prod volume) := by
    have hdom : Integrable
        (Function.uncurry fun x ξ : ℝ ↦
          ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)‖ * (‖unitGaussian x‖ * ‖φ ξ‖))
        (volume.prod volume) :=
      (hgauss_int.norm.mul_prod φ.integrable.norm).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul
        hgauss_int.aestronglyMeasurable.comp_fst
      exact φ.continuous.aestronglyMeasurable.comp_snd
    · dsimp [Function.uncurry]
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, norm_mul, norm_mul, hexp, mul_one]
      ring_nf
      exact le_rfl
  have hrew : (∫ x : ℝ, fourierMathSchwartz1D φ x * unitGaussian x) =
      ∫ x : ℝ, ∫ ξ : ℝ,
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
          Complex.exp (-Complex.I * x * ξ) * φ ξ) * unitGaussian x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [fourierMathSchwartz1D_apply, mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpull : (∫ x : ℝ,
      (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        Complex.exp (-Complex.I * x * ξ) * φ ξ) * unitGaussian x) =
      φ ξ * (((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) *
        ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) * unitGaussian x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hpull, table_row2_F1]

/-- **Table 1, Row 2 ($\mathcal{F}_2$)**: the engineering Fourier transform of $e^{-\pi x^2}$ is
$e^{-\pi \xi^2}$.

Source correspondence: Table `\ref{tab}`, Row 2, Column 3 (`main.tex:210`). -/
theorem table_row2_F2 : 𝓕 unitGaussianDist = unitGaussianDist :=
  fourierEng_unitGaussianDist

/-- **Table 1, Row 3 ($\mathcal{F}_1$)**: the mathematical Fourier transform of the constant
distribution $1$ is $\sqrt{2\pi}\,\delta(\xi)$.

Source correspondence: Table `\ref{tab}`, Row 3, Column 2 (`main.tex:211`). -/
theorem table_row3_F1 :
    fourierMathDist1D constOneDist =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • diracDelta := by
  ext φ
  rw [fourierMathDist1D_apply, constOneDist_apply, smul_apply, diracDelta_apply, smul_eq_mul]
  have hrew : (∫ ξ : ℝ, fourierMathSchwartz1D φ ξ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, 𝓕 φ (ξ / (2 * Real.pi)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact fourierMathSchwartz1D_eq_fourierEng φ ξ
  rw [hrew, Measure.integral_comp_div (fun η : ℝ ↦ 𝓕 φ η) (2 * Real.pi),
    abs_of_pos Real.two_pi_pos, real_smul]
  have h0 : (∫ η : ℝ, 𝓕 φ η) = φ 0 := by
    have h := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ) fourierEng_constOneDist
    simpa [TemperedDistribution.fourier_apply] using h
  rw [h0, ← mul_assoc, inv_sqrtTwoPi_mul_twoPi]

/-- **Table 1, Row 3 ($\mathcal{F}_2$)**: the engineering Fourier transform of the constant
distribution $1$ is $\delta(\xi)$.

Source correspondence: Table `\ref{tab}`, Row 3, Column 3 (`main.tex:211`). -/
theorem table_row3_F2 : 𝓕 constOneDist = diracDelta :=
  fourierEng_constOneDist

/-- **Table 1, Row 4 ($\mathcal{F}_1$)**: the mathematical Fourier transform of the Dirac delta
$\delta(x)$ is $\frac{1}{\sqrt{2\pi}}$.

Source correspondence: Table `\ref{tab}`, Row 4, Column 2 (`main.tex:212`). -/
theorem table_row4_F1 :
    fourierMathDist1D diracDelta =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • constOneDist := by
  ext φ
  rw [fourierMathDist1D_apply, diracDelta_apply, fourierMathSchwartz1D_eq_fourierEng,
    zero_div, smul_apply, constOneDist_apply, smul_eq_mul]
  have h0 : 𝓕 φ 0 = ∫ x : ℝ, φ x := by
    have h := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ) fourierEng_diracDelta
    simpa [TemperedDistribution.fourier_apply] using h
  rw [h0]

/-- **Table 1, Row 4 ($\mathcal{F}_2$)**: the engineering Fourier transform of the Dirac delta
$\delta(x)$ is the constant distribution $1$.

Source correspondence: Table `\ref{tab}`, Row 4, Column 3 (`main.tex:212`). -/
theorem table_row4_F2 : 𝓕 diracDelta = constOneDist :=
  fourierEng_diracDelta

/-- **Table 1, Row 5 ($\mathcal{F}_1$)**: the mathematical Fourier transform of
$e^{2\pi i x \xi_0}$ is $\sqrt{2\pi}\,\delta(\xi - 2\pi \xi_0)$.

Source correspondence: Table `\ref{tab}`, Row 5, Column 2 (`main.tex:213`). -/
theorem table_row5_F1 (ξ₀ : ℝ) :
    fourierMathDist1D (complexExpDist ξ₀) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • shiftedDirac (2 * Real.pi * ξ₀) := by
  ext φ
  rw [fourierMathDist1D_apply, complexExpDist_apply, smul_apply, shiftedDirac_apply, smul_eq_mul]
  let G : ℝ → ℂ := fun η ↦ 𝓕 φ η * Complex.exp (2 * Real.pi * Complex.I * η * (2 * Real.pi * ξ₀))
  have hrew :
      (∫ ξ : ℝ, fourierMathSchwartz1D φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * ξ₀)) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, G (ξ / (2 * Real.pi)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp [G]
    rw [fourierMathSchwartz1D_eq_fourierEng φ ξ, mul_assoc]
    congr 2
    push_cast
    field_simp [twoPi_ofReal_ne_zero]
  rw [hrew, Measure.integral_comp_div G (2 * Real.pi), abs_of_pos Real.two_pi_pos, real_smul]
  have h0 : (∫ η : ℝ, G η) = φ (2 * Real.pi * ξ₀) := by
    have h := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ) (fourierEng_complexExpDist (2 * Real.pi * ξ₀))
    simpa [G, TemperedDistribution.fourier_apply] using h
  rw [h0, ← mul_assoc, inv_sqrtTwoPi_mul_twoPi]

/-- **Table 1, Row 5 ($\mathcal{F}_2$)**: the engineering Fourier transform of
$e^{2\pi i x \xi_0}$ is $\delta(\xi - \xi_0)$.

Source correspondence: Table `\ref{tab}`, Row 5, Column 3 (`main.tex:213`). -/
theorem table_row5_F2 (ξ₀ : ℝ) :
    𝓕 (complexExpDist ξ₀) = shiftedDirac ξ₀ :=
  fourierEng_complexExpDist ξ₀

/-- **Table 1, Row 6 ($\mathcal{F}_1$)**: the mathematical Fourier transform of
$\delta(x - x_0)$ is $\frac{1}{\sqrt{2\pi}} e^{-i x_0 \xi}$.

Source correspondence: Table `\ref{tab}`, Row 6, Column 2 (`main.tex:214`). -/
theorem table_row6_F1 (x₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    fourierMathDist1D (shiftedDirac x₀) φ =
      ∫ ξ : ℝ, φ ξ *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * x₀ * ξ)) := by
  rw [fourierMathDist1D_apply, shiftedDirac_apply, fourierMathSchwartz1D_apply,
    twoPi_cpow_neg_half, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  ring

/-- **Table 1, Row 6 ($\mathcal{F}_2$)**: the engineering Fourier transform of
$\delta(x - x_0)$ is $e^{-2\pi i x_0 \xi}$.

Source correspondence: Table `\ref{tab}`, Row 6, Column 3 (`main.tex:214`). -/
theorem table_row6_F2 (x₀ : ℝ) :
    𝓕 (shiftedDirac x₀) = complexExpDist (-x₀) :=
  fourierEng_shiftedDirac x₀

/-- **Table 1, Row 7 ($\mathcal{F}_1$)**: the mathematical Fourier transform of
$\cos(2\pi x \xi_0)$ is $\frac{\sqrt{2\pi}}{2}[\delta(\xi - 2\pi\xi_0) + \delta(\xi + 2\pi\xi_0)]$.

Source correspondence: Table `\ref{tab}`, Row 7, Column 2 (`main.tex:215`). -/
theorem table_row7_F1 (ξ₀ : ℝ) :
    fourierMathDist1D (cosModDist ξ₀) =
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) / 2) •
        (shiftedDirac (2 * Real.pi * ξ₀) + shiftedDirac (-(2 * Real.pi * ξ₀))) := by
  rw [cosModDist_eq, map_smul, map_add, table_row5_F1, table_row5_F1, mul_neg]
  ext φ
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

/-- **Table 1, Row 7 ($\mathcal{F}_2$)**: the engineering Fourier transform of
$\cos(2\pi x \xi_0)$ is $\frac{1}{2}[\delta(\xi + \xi_0) + \delta(\xi - \xi_0)]$.

Source correspondence: Table `\ref{tab}`, Row 7, Column 3 (`main.tex:215`). -/
theorem table_row7_F2 (ξ₀ : ℝ) :
    𝓕 (cosModDist ξ₀) = (1 / 2 : ℂ) • (shiftedDirac (-ξ₀) + shiftedDirac ξ₀) :=
  fourierEng_cosModDist ξ₀

/-- **Table 1, Row 8 ($\mathcal{F}_1$)**: the mathematical Fourier transform of
$\sin(2\pi x \xi_0)$ is $\frac{\sqrt{2\pi}}{2i}[\delta(\xi - 2\pi\xi_0) - \delta(\xi + 2\pi\xi_0)]$.

Source correspondence: Table `\ref{tab}`, Row 8, Column 2 (`main.tex:216`). -/
theorem table_row8_F1 (ξ₀ : ℝ) :
    fourierMathDist1D (sinModDist ξ₀) =
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) / (2 * Complex.I)) •
        (shiftedDirac (2 * Real.pi * ξ₀) - shiftedDirac (-(2 * Real.pi * ξ₀))) := by
  rw [sinModDist_eq, map_smul, map_sub, table_row5_F1, table_row5_F1, mul_neg]
  ext φ
  simp only [smul_apply, sub_apply, smul_eq_mul]
  ring

/-- **Table 1, Row 8 ($\mathcal{F}_2$)**: the engineering Fourier transform of
$\sin(2\pi x \xi_0)$ is $\frac{1}{2i}[\delta(\xi - \xi_0) - \delta(\xi + \xi_0)]$
(with the corrected sign established in `OneDimDistributions`).

Source correspondence: repaired Table `\ref{tab}`, Row 8, Column 3 (`main.tex:216`). -/
theorem table_row8_F2 (ξ₀ : ℝ) :
    𝓕 (sinModDist ξ₀) = (1 / (2 * Complex.I)) • (shiftedDirac ξ₀ - shiftedDirac (-ξ₀)) :=
  fourierEng_sinModDist ξ₀

/-- **Table 1, Row 9 ($\mathcal{F}_1$)**: the mathematical Fourier transform of the Dirac comb
$\Sh(x)$ is $\frac{1}{\sqrt{2\pi}} \Sh\!\left(\frac{\xi}{2\pi}\right)$.

Source correspondence: Table `\ref{tab}`, Row 9, Column 2 (`main.tex:217`). -/
theorem table_row9_F1 :
    fourierMathDist1D diracComb =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • scaledDiracComb Real.two_pi_pos.ne' := by
  ext φ
  rw [fourierMathDist1D_apply, diracComb_apply, smul_apply, scaledDiracComb_apply,
    abs_of_pos Real.two_pi_pos, smul_eq_mul]
  have hsum : (∑' n : ℤ, fourierMathSchwartz1D φ n) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∑' n : ℤ, 𝓕 φ ((n : ℝ) / (2 * Real.pi)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    exact fourierMathSchwartz1D_eq_fourierEng φ n
  rw [hsum]
  congr 1
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * Real.pi) twoPi_ne_zero)) φ
  have hψ_apply : ∀ x : ℝ, ψ x = φ (2 * Real.pi * x) := by
    intro x
    dsimp [ψ]
    rw [mul_comm]
  have hfour_ψ : ∀ n : ℤ, 𝓕 φ ((n : ℝ) / (2 * Real.pi)) =
      ((2 * Real.pi : ℝ) : ℂ) * 𝓕 ψ n := by
    intro n
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    let G : ℝ → ℂ := fun y ↦
      Complex.exp (((-2 * Real.pi * (y / (2 * Real.pi) * (n : ℝ)) : ℝ) : ℂ) * Complex.I) * φ y
    have hcomp :
        (∫ v : ℝ,
          Complex.exp (((-2 * Real.pi * ((n : ℝ) * v) : ℝ) : ℂ) * Complex.I) * ψ v) =
        ∫ v : ℝ, G ((2 * Real.pi) * v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp [G]
      rw [hψ_apply v, mul_div_cancel_left₀ _ twoPi_ne_zero, mul_comm (n : ℝ) v]
    rw [hcomp, Measure.integral_comp_mul_left G (2 * Real.pi),
      abs_of_pos (inv_pos.mpr Real.two_pi_pos), real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ twoPi_ofReal_ne_zero, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [G]
    congr 2
    push_cast
    ring
  have htsum_eq : (∑' n : ℤ, 𝓕 φ ((n : ℝ) / (2 * Real.pi))) =
      ((2 * Real.pi : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 ψ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ hfour_ψ n
  rw [htsum_eq, ← poisson_summation_zero ψ]
  congr 1
  refine tsum_congr fun n ↦ hψ_apply n

/-- **Table 1, Row 9 ($\mathcal{F}_1$, expanded series form)**:
$\langle \mathcal{F}_1 \Sh, \varphi \rangle =
\sqrt{2\pi} \sum_{n \in \mathbb{Z}} \langle \delta_{2\pi n}, \varphi \rangle$.

Source correspondence: Table `\ref{tab}`, Row 9, Column 2 (`main.tex:217`). -/
theorem table_row9_F1_apply (φ : 𝓢(ℝ, ℂ)) :
    fourierMathDist1D diracComb φ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℤ, shiftedDirac (2 * Real.pi * n) φ := by
  rw [table_row9_F1, scaledDiracComb_twoPi_apply]

/-- **Table 1, Row 9 ($\mathcal{F}_2$)**: the engineering Fourier transform of the Dirac comb
$\Sh(x)$ is $\Sh(\xi)$.

Source correspondence: Table `\ref{tab}`, Row 9, Column 3 (`main.tex:217`). -/
theorem table_row9_F2 : 𝓕 diracComb = diracComb :=
  fourierEng_diracComb

end

end Papers.arxiv_2506_18638
