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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2506_18638.FourierConventions
public import Papers.arxiv_2506_18638.SchwartzCriteria

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# One-Dimensional Distributions and Their Fourier Transforms

This module formalizes Sections 3.1–3.4 of Kaibo Tang's note on distributions and their Fourier
transforms in magnetic resonance imaging, working on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$ under the engineering Fourier convention $\mathcal{F}_2$
(Mathlib's `𝓕`):

1. **Section 3.1 (Rectangular and Normalized Sinc Functions)**: definitions of `rectFun`
   ($\sqcap$), `rectDist`, `normSinc`, and `normSincDist`, temperate growth of $\sinc$, and the
   direct integral proof that $\mathcal{F}\sqcap = \sinc$.
2. **Section 3.2 (Gaussian Function via ODE Initial Value Problem)**: `unitGaussian`
   ($g(x) = e^{-\pi x^2}$), differentiation under the integral sign and integration by parts
   showing that $\hat{g}$ satisfies $f'(\xi) = -2\pi\xi f(\xi)$ with $f(0) = 1$, ODE uniqueness,
   and $\mathcal{F}g = g$.
3. **Section 3.3 (Dirac Delta and Constant Function)**: `constOneDist` ($1 \in \mathcal{S}'$)
   with explicit $N = 2, C_2 = 2$ seminorm bound, `diracDelta` ($\delta \in \mathcal{S}'$) with
   $N = 1, C_1 = 1$ seminorm bound, and the Fourier transform pair $\mathcal{F}1 = \delta$,
   $\mathcal{F}\delta = 1$.
4. **Section 3.4 (Complex Exponential, Shifted Dirac Delta, Cosine & Sine)**: `complexExpDist`
   ($e^{2\pi i x \xi_0}$), `shiftedDirac` ($\delta(x - x_0)$), their Fourier transforms, the
   cosine and sine distributions, and a counterexample (`erratum_sin_sign_counterexample`)
   disproving the sign of $\mathcal{F}[\sin(2\pi x \xi_0)]$ printed in Section 3.4 and Table 1
   of the source note.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section 3.1 (`main.tex:224-261`): `rectFun`, `rectFun_integrable`, `rectFun_l1_norm`,
  `rectDist`, `normSinc`, `normSinc_hasTemperateGrowth`, `normSincDist`, `fourierEng_rectFun`,
  `fourierEng_rectDist`
- Section 3.2 (`main.tex:263-317`): `unitGaussian`, `unitGaussian_l1_norm`, `unitGaussianDist`,
  `unitGaussian_ivp`, `fourierEng_unitGaussian_ivp`, `ode_gaussian_unique`,
  `fourierEng_unitGaussian`, `fourierEng_unitGaussianDist`
- Section 3.3 (`main.tex:319-389`): `constOneDist`, `constOneDist_bound`, `diracDelta`,
  `diracDelta_bound`, `fourierEng_constOneDist`, `fourierEng_diracDelta`
- Section 3.4 (`main.tex:391-429`): `complexExpDist`, `shiftedDirac`,
  `fourierEng_complexExpDist`, `fourierEng_shiftedDirac`, `cosModDist`, `sinModDist`,
  `fourierEng_cosModDist`, `fourierEng_sinModDist`, `erratum_sin_sign_counterexample`
-/

open MeasureTheory Complex Filter
open scoped ContDiff FourierTransform RealInnerProductSpace Topology SchwartzMap

namespace Papers.arxiv_2506_18638

public section

/-! ### Section 3.1: Rectangular and Normalized Sinc Functions -/

/-- The one-dimensional rectangular function $\sqcap(x) = \mathbf{1}_{[-1/2, 1/2]}(x)$.

Source correspondence: Definition in Section 3.1 (`main.tex:226-235`). -/
noncomputable def rectFun (x : ℝ) : ℂ :=
  if |x| ≤ (1 / 2 : ℝ) then 1 else 0

/-- Unapplied definitional equation for `rectFun`. -/
theorem rectFun_def :
    rectFun = fun x : ℝ ↦ if |x| ≤ (1 / 2 : ℝ) then (1 : ℂ) else 0 := by
  unfold rectFun
  rfl

/-- Pointwise evaluation of `rectFun`. -/
@[simp]
theorem rectFun_apply (x : ℝ) :
    rectFun x = if |x| ≤ (1 / 2 : ℝ) then (1 : ℂ) else 0 := by
  unfold rectFun
  rfl

private theorem rectFun_eq_indicator :
    rectFun = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator 1 := by
  ext x
  simp only [rectFun_apply, Set.indicator, Set.mem_Icc, Pi.one_apply, abs_le]
  by_cases h1 : -1 / 2 ≤ x ∧ x ≤ 1 / 2
  · have h2 : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := ⟨by linarith [h1.1], h1.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
  · have h2 : ¬(-(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := fun h ↦ h1 ⟨by linarith [h.1], h.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- The rectangular function $\sqcap$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem rectFun_integrable : Integrable rectFun volume := by
  rw [rectFun_eq_indicator]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
    measurableSet_Icc

/-- The $L^1(\mathbb{R})$ norm of the rectangular function equals $1$.

Source correspondence: Section 3.1 (`main.tex:237`). -/
theorem rectFun_l1_norm : ∫ x : ℝ, ‖rectFun x‖ = 1 := by
  have hnorm : (fun x : ℝ ↦ ‖rectFun x‖) =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp only [rectFun_apply, Set.indicator, Set.mem_Icc, abs_le]
    by_cases h1 : -1 / 2 ≤ x ∧ x ≤ 1 / 2
    · have h2 : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := ⟨by linarith [h1.1], h1.2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, norm_one]
    · have h2 : ¬(-(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := fun h ↦ h1 ⟨by linarith [h.1], h.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, norm_zero]
  rw [hnorm, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- The rectangular function $\sqcap$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Section 3.1 (`main.tex:237`). -/
noncomputable def rectDist : 𝓢'(ℝ, ℂ) :=
  Lp.toTemperedDistribution ((memLp_one_iff_integrable.mpr rectFun_integrable).toLp rectFun)

/-- Pairing of `rectDist` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem rectDist_apply (φ : 𝓢(ℝ, ℂ)) :
    rectDist φ = ∫ x : ℝ, φ x * rectFun x := by
  unfold rectDist
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_iff_integrable.mpr rectFun_integrable).coeFn_toLp] with x hx
  simp [hx]

/-- Pairing of `rectDist` written as an integral over $[-1/2, 1/2]$. -/
theorem rectDist_apply_eq_setIntegral (φ : 𝓢(ℝ, ℂ)) :
    rectDist φ = ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), φ x := by
  rw [rectDist_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Set.indicator, Set.mem_Icc, rectFun_apply, abs_le]
  by_cases h1 : -1 / 2 ≤ x ∧ x ≤ 1 / 2
  · have h2 : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := ⟨by linarith [h1.1], h1.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h, mul_one]
  · have h2 : ¬(-(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := fun h ↦ h1 ⟨by linarith [h.1], h.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]

/-- The normalized sinc function $\sinc(x) = \sin(\pi x)/(\pi x)$ for $x \neq 0$ and
$\sinc(0) = 1$.

Source correspondence: Definition in Section 3.1 (`main.tex:239-248`). -/
noncomputable def normSinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- Unapplied definitional equation for `normSinc`. -/
theorem normSinc_def :
    normSinc = fun x : ℝ ↦ if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x) := by
  unfold normSinc
  rfl

/-- Value of the normalized sinc function at $0$. -/
@[simp]
theorem normSinc_zero : normSinc 0 = 1 := by
  unfold normSinc
  simp

/-- Value of the normalized sinc function for $x \neq 0$. -/
theorem normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  unfold normSinc
  simp [hx]

/-- Relation between the normalized sinc function and Mathlib's unnormalized `Real.sinc`. -/
theorem normSinc_eq_realSinc (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpix : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    rw [normSinc_of_ne_zero hx, Real.sinc_of_ne_zero hpix]

private theorem contDiff_realSinc : ContDiff ℝ ∞ Real.sinc := by
  rw [Real.sinc_eq_dslope, contDiff_iff_contDiffAt]
  intro x
  exact ((Real.analyticAt_sin (x := x)).dslope 0).contDiffAt

private theorem iteratedDeriv_inv_real :
    ∀ (m : ℕ) (x : ℝ), x ≠ 0 →
      iteratedDeriv m (fun y : ℝ ↦ y⁻¹) x = (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * x⁻¹ ^ (m + 1)
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun y : ℝ ↦ y⁻¹) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * y⁻¹ ^ (m + 1) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact iteratedDeriv_inv_real m y hy
    rw [heq.deriv_eq]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-x ^ (-2 : ℤ)) x := by
      simpa using hasDerivAt_inv hx
    have hd2 : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * x⁻¹ ^ m * (-x ^ (-2 : ℤ))) x :=
      hd1.pow (m + 1)
    have hd3 : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * y⁻¹ ^ (m + 1))
        ((-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          (((m + 1 : ℕ) : ℝ) * x⁻¹ ^ m * (-x ^ (-2 : ℤ)))) x :=
      hd2.const_mul _
    rw [hd3.deriv, zpow_neg, zpow_ofNat, ← inv_pow, Nat.factorial_succ]
    push_cast
    have hpow : x⁻¹ ^ m * x⁻¹ ^ 2 = x⁻¹ ^ (m + 1 + 1) := by
      rw [← pow_add]
    calc
      (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * (((m : ℝ) + 1) * x⁻¹ ^ m * -x⁻¹ ^ 2)
        = (-1 : ℝ) ^ m * (-1 : ℝ) * ((m + 1 : ℝ) * (Nat.factorial m : ℝ)) *
            (x⁻¹ ^ m * x⁻¹ ^ 2) := by ring
      _ = (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℝ) * (Nat.factorial m : ℝ)) *
            x⁻¹ ^ (m + 1 + 1) := by rw [hpow, pow_succ (-1 : ℝ) m]

private theorem realSinc_hasTemperateGrowth : Real.sinc.HasTemperateGrowth := by
  refine ⟨contDiff_realSinc, fun n ↦ ?_⟩
  have hcont : Continuous (iteratedDeriv n Real.sinc) :=
    contDiff_realSinc.continuous_iteratedDeriv n (mod_cast le_top)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let B : ℝ := max C₀ ((2 ^ n : ℝ) * (Nat.factorial n : ℝ))
  refine ⟨0, B, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pow_zero, mul_one]
  by_cases hx : |x| ≤ 1
  · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
    exact (hC₀ x hxIcc).trans (le_max_left _ _)
  · push Not at hx
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      rw [abs_zero] at hx
      linarith
    have heq : Real.sinc =ᶠ[𝓝 x] Real.sin * id⁻¹ := by
      filter_upwards [eventually_ne_nhds hx0] with y hy
      simp [Real.sinc_of_ne_zero hy, div_eq_mul_inv]
    have hmul := iteratedDeriv_mul (n := n) (x := x)
      Real.contDiff_sin.contDiffAt (contDiffAt_id.inv hx0)
    rw [heq.iteratedDeriv_eq, hmul]
    have hsum :
        ‖∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k Real.sin x *
            iteratedDeriv (n - k) id⁻¹ x‖ ≤
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (Nat.factorial n : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, norm_mul, Real.norm_natCast, Real.norm_eq_abs, Pi.inv_def]
      dsimp only [id_eq]
      rw [iteratedDeriv_inv_real (n - k) x hx0, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, Real.norm_natCast, norm_pow, norm_inv, Real.norm_eq_abs]
      have hsin : |iteratedDeriv k Real.sin x| ≤ 1 := Real.abs_iteratedDeriv_sin_le_one k x
      have hinv : |x|⁻¹ ^ (n - k + 1) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        rw [inv_le_one₀ (by positivity)]
        exact hx.le
      have hfac : (Nat.factorial (n - k) : ℝ) ≤ (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le n k)
      calc
        (n.choose k : ℝ) * |iteratedDeriv k Real.sin x| *
            ((Nat.factorial (n - k) : ℝ) * |x|⁻¹ ^ (n - k + 1))
          ≤ (n.choose k : ℝ) * 1 * ((Nat.factorial n : ℝ) * 1) := by gcongr
        _ = (n.choose k : ℝ) * (Nat.factorial n : ℝ) := by ring
    have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (Nat.factorial n : ℝ) =
        (2 ^ n : ℝ) * (Nat.factorial n : ℝ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    exact (hsum.trans_eq hbin).trans (le_max_right _ _)

/-- The complex-valued normalized sinc function has temperate growth on $\mathbb{R}$. -/
theorem normSinc_hasTemperateGrowth :
    (fun x : ℝ ↦ (normSinc x : ℂ)).HasTemperateGrowth := by
  have hcomp : (fun x : ℝ ↦ (normSinc x : ℂ)) =
      Complex.ofReal ∘ Real.sinc ∘ (fun x : ℝ ↦ Real.pi * x) := by
    ext x
    simp [normSinc_eq_realSinc]
  rw [hcomp]
  have hlin : (fun x : ℝ ↦ Real.pi * x).HasTemperateGrowth := by
    have : (fun x : ℝ ↦ Real.pi * x) = (Real.pi • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
      ext x
      simp
    rw [this]
    exact ContinuousLinearMap.hasTemperateGrowth _
  exact Complex.hasTemperateGrowth_ofReal.comp (realSinc_hasTemperateGrowth.comp hlin)

/-- The normalized sinc function viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
noncomputable def normSincDist : 𝓢'(ℝ, ℂ) :=
  normSinc_hasTemperateGrowth.toTemperedDistribution

/-- Pairing of `normSincDist` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem normSincDist_apply (φ : 𝓢(ℝ, ℂ)) :
    normSincDist φ = ∫ x : ℝ, φ x * (normSinc x : ℂ) := by
  unfold normSincDist
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply volume]
  rfl

/-- Direct integral computation of the engineering Fourier transform of the rectangular function:
$\int_{-\infty}^\infty \sqcap(x) e^{-2\pi i x \xi}\, dx = \sinc(\xi)$.

Source correspondence: proof of Proposition in Section 3.1 (`main.tex:256-260`). -/
theorem fourierEng_rectFun (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * rectFun x =
      (normSinc ξ : ℂ) := by
  have hind : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * rectFun x) =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) := by
    ext x
    simp only [Set.indicator, Set.mem_Icc, rectFun_apply, abs_le]
    by_cases h1 : -1 / 2 ≤ x ∧ x ≤ 1 / 2
    · have h2 : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := ⟨by linarith [h1.1], h1.2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, mul_one]
    · have h2 : ¬(-(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := fun h ↦ h1 ⟨by linarith [h.1], h.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp [normSinc_zero]
    norm_num
  · let c : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hξ)
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).const_mul c
      rw [mul_one] at hd1
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x :=
        (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hd1
      have hd3 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ)) * c / c) x :=
        hd2.div_const c
      rw [mul_div_cancel_right₀ _ hc] at hd3
      convert hd3 using 1
      dsimp [c]
      congr 1
      ring
    have hint_int : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) volume (-1 / 2) (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    have h1 : c * ((1 / 2 : ℝ) : ℂ) = -((Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
      dsimp [c]
      push_cast
      ring
    have h2 : c * ((-1 / 2 : ℝ) : ℂ) = ((Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
      dsimp [c]
      push_cast
      ring
    rw [← sub_div, h1, h2]
    have hsin : Complex.exp (-((Real.pi * ξ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * ξ : ℝ) : ℂ) * Complex.I) =
        -2 * Complex.I * Complex.sin ((Real.pi * ξ : ℝ) : ℂ) := by
      rw [Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rw [hsin, normSinc_of_ne_zero hξ, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.ofReal_mul]
    dsimp [c]
    have h2I : -2 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hdenom : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        (-2 * Complex.I) * ((Real.pi : ℂ) * (ξ : ℂ)) := by ring
    rw [hdenom, mul_div_mul_left _ _ h2I]

/-- The Fourier transform of the rectangular distribution
$\sqcap \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ is the normalized sinc distribution
$\sinc \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Proposition in Section 3.1 (`main.tex:250-252`). -/
theorem fourierEng_rectDist : 𝓕 rectDist = normSincDist := by
  ext φ
  rw [TemperedDistribution.fourier_apply, rectDist_apply, normSincDist_apply]
  have hint_prod : Integrable
      (Function.uncurry fun x ξ : ℝ ↦
        (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * rectFun x)
      (volume.prod volume) := by
    have hdom : Integrable
        (Function.uncurry fun x ξ : ℝ ↦ ‖rectFun x‖ * ‖φ ξ‖)
        (volume.prod volume) :=
      rectFun_integrable.norm.mul_prod φ.integrable.norm
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul
        rectFun_integrable.aestronglyMeasurable.comp_fst
      exact φ.continuous.aestronglyMeasurable.comp_snd
    · dsimp [Function.uncurry]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, norm_mul, hexp, one_mul, mul_comm]
  have hrew : (∫ x : ℝ, 𝓕 φ x * rectFun x) =
      ∫ x : ℝ, ∫ ξ : ℝ, (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * rectFun x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpull : (∫ x : ℝ, (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * rectFun x) =
      φ ξ * ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * rectFun x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hpull, fourierEng_rectFun]

/-! ### Section 3.2: Gaussian Function via ODE Initial Value Problem -/

/-- The normalized Gaussian function $g(x) = e^{-\pi x^2}$ on $\mathbb{R}$.

Source correspondence: Section 3.2 (`main.tex:265-268`). -/
noncomputable def unitGaussian (x : ℝ) : ℂ :=
  Complex.exp (-Real.pi * (x : ℂ) ^ 2)

/-- Unapplied definitional equation for `unitGaussian`. -/
theorem unitGaussian_def :
    unitGaussian = fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  unfold unitGaussian
  rfl

/-- Pointwise evaluation of `unitGaussian`. -/
@[simp]
theorem unitGaussian_apply (x : ℝ) :
    unitGaussian x = Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  unfold unitGaussian
  rfl

private noncomputable def unitGaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

private theorem unitGaussian_eq_schwartz :
    unitGaussian = (unitGaussianSchwartz : ℝ → ℂ) := by
  ext x
  simp only [unitGaussian_apply, unitGaussianSchwartz, SchwartzMap.gaussian_apply,
    Real.norm_eq_abs]
  congr 2
  exact_mod_cast (sq_abs x).symm

private theorem continuous_unitGaussian : Continuous unitGaussian := by
  rw [unitGaussian_eq_schwartz]
  exact unitGaussianSchwartz.continuous

private theorem unitGaussian_eq_ofReal (x : ℝ) :
    unitGaussian x = ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
  rw [unitGaussian_apply, Complex.ofReal_exp]
  push_cast
  ring

/-- The Gaussian function $g(x) = e^{-\pi x^2}$ has temperate growth on $\mathbb{R}$. -/
theorem unitGaussian_hasTemperateGrowth : unitGaussian.HasTemperateGrowth := by
  rw [unitGaussian_eq_schwartz]
  exact unitGaussianSchwartz.hasTemperateGrowth

/-- The $L^1(\mathbb{R})$ norm of $g(x) = e^{-\pi x^2}$ equals $1$.

Source correspondence: Section 3.2 (`main.tex:269`). -/
theorem unitGaussian_l1_norm : ∫ x : ℝ, ‖unitGaussian x‖ = 1 := by
  have hnorm : (fun x : ℝ ↦ ‖unitGaussian x‖) = fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) := by
    ext x
    rw [unitGaussian_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm, integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]

/-- The Gaussian function $g(x) = e^{-\pi x^2}$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Section 3.2 (`main.tex:269`). -/
noncomputable def unitGaussianDist : 𝓢'(ℝ, ℂ) :=
  unitGaussian_hasTemperateGrowth.toTemperedDistribution

/-- Pairing of `unitGaussianDist` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem unitGaussianDist_apply (φ : 𝓢(ℝ, ℂ)) :
    unitGaussianDist φ = ∫ x : ℝ, φ x * unitGaussian x := by
  unfold unitGaussianDist
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply volume]
  rfl

/-- The Gaussian $g(x) = e^{-\pi x^2}$ solves the initial value problem
$f'(x) = -2\pi x f(x)$, $f(0) = 1$.

Source correspondence: step 1 of proof in Section 3.2 (`main.tex:285-288`). -/
theorem unitGaussian_ivp :
    (∀ x : ℝ, HasDerivAt unitGaussian (-2 * Real.pi * x * unitGaussian x) x) ∧
      unitGaussian 0 = 1 := by
  refine ⟨fun x ↦ ?_, by simp⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2)
      (-(Real.pi : ℂ) * (2 * (x : ℂ) ^ 1 * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt).pow 2).const_mul (-(Real.pi : ℂ))
  have hd2 : HasDerivAt unitGaussian
      (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
        (-(Real.pi : ℂ) * (2 * (x : ℂ) ^ 1 * 1))) x :=
    (Complex.hasDerivAt_exp _).comp x hd1
  convert hd2 using 1
  rw [unitGaussian_apply]
  ring

/-- The engineering Fourier transform
$\hat{g}(\xi) = \int_{-\infty}^\infty e^{-2\pi i x \xi} g(x)\, dx$ solves the same initial value
problem $f'(\xi) = -2\pi\xi f(\xi)$, $f(0) = 1$, proved via differentiation under the integral sign
and integration by parts.

Source correspondence: step 2 of proof in Section 3.2 (`main.tex:289-312`). -/
theorem fourierEng_unitGaussian_ivp :
    let gHat : ℝ → ℂ :=
      fun ξ ↦ ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * unitGaussian x
    (∀ ξ : ℝ, HasDerivAt gHat (-2 * Real.pi * ξ * gHat ξ) ξ) ∧ gHat 0 = 1 := by
  intro gHat
  refine ⟨fun ξ₀ ↦ ?_, ?_⟩
  · have hg_cont : Continuous unitGaussian := continuous_unitGaussian
    let F : ℝ → ℝ → ℂ :=
      fun ξ x ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * unitGaussian x
    let F' : ℝ → ℝ → ℂ :=
      fun ξ x ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) *
        (-2 * Real.pi * Complex.I * x) * unitGaussian x
    let bound : ℝ → ℝ := fun x ↦ 2 * Real.pi * |x| * Real.exp (-Real.pi * x ^ 2)
    have hF_meas : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (F ξ) volume :=
      Filter.Eventually.of_forall fun ξ ↦ Continuous.aestronglyMeasurable (by fun_prop)
    have hF_int : Integrable (F ξ₀) volume := by
      have hsch : Integrable (unitGaussianSchwartz : ℝ → ℂ) volume :=
        unitGaussianSchwartz.integrable
      refine hsch.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, hexp, one_mul, unitGaussian_eq_schwartz]
    have hF'_meas : AEStronglyMeasurable (F' ξ₀) volume :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h_bound : ∀ᵐ x ∂volume, ∀ ξ ∈ Metric.ball ξ₀ 1, ‖F' ξ x‖ ≤ bound x := by
      refine Filter.Eventually.of_forall fun x ξ _ ↦ ?_
      dsimp [F', bound]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      have hlin : ‖(-2 : ℂ) * Real.pi * Complex.I * (x : ℂ)‖ = 2 * Real.pi * |x| := by
        have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
        rw [norm_mul, norm_mul, norm_mul, h2,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, norm_mul, hexp, one_mul, hlin, unitGaussian_eq_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound_int : Integrable bound volume := by
      let xGauss : 𝓢(ℝ, ℂ) :=
        SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) unitGaussianSchwartz
      have hdom : Integrable (fun x : ℝ ↦ (2 * Real.pi) * ‖xGauss x‖) volume :=
        xGauss.integrable.norm.const_mul (2 * Real.pi)
      refine hdom.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [bound, xGauss]
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), id_eq, real_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, ← unitGaussian_eq_schwartz, unitGaussian_eq_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    have h_diff : ∀ᵐ x ∂volume, ∀ ξ ∈ Metric.ball ξ₀ 1, HasDerivAt (F · x) (F' ξ x) ξ := by
      refine Filter.Eventually.of_forall fun x ξ _ ↦ ?_
      have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ))
          (-2 * Real.pi * Complex.I * (x : ℂ) * 1) ξ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul _
      rw [mul_one] at hd1
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * t))
          (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ξ) *
            (-2 * Real.pi * Complex.I * (x : ℂ))) ξ :=
        (Complex.hasDerivAt_exp _).comp ξ hd1
      exact hd2.mul_const (unitGaussian x)
    have hderiv_int :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds ξ₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
    -- Integration by parts on `H(x) = unitGaussian x * exp(-2π i x ξ₀)`
    let H : ℝ → ℂ :=
      fun x ↦ unitGaussian x * Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)
    let H' : ℝ → ℂ :=
      fun x ↦ (-2 * Real.pi * x * unitGaussian x) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀) +
        unitGaussian x *
          (Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀) *
            (-2 * Real.pi * Complex.I * ξ₀))
    have hH_deriv : ∀ x : ℝ, HasDerivAt H (H' x) x := by
      intro x
      have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * Complex.I * (t : ℂ) * (ξ₀ : ℂ))
          (-2 * Real.pi * Complex.I * 1 * (ξ₀ : ℂ)) x :=
        ((Complex.ofRealCLM.hasDerivAt).const_mul _).mul_const _
      rw [mul_one] at hd1
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ξ₀))
          (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ξ₀) *
            (-2 * Real.pi * Complex.I * (ξ₀ : ℂ))) x :=
        (Complex.hasDerivAt_exp _).comp x hd1
      exact (unitGaussian_ivp.1 x).mul hd2
    have h1_int : Integrable
        (fun x : ℝ ↦ (-2 * Real.pi * x * unitGaussian x) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)) volume := by
      refine hbound_int.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [bound]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      have hx_lin :
          ‖(-2 * (Real.pi : ℂ) * (x : ℂ)) * unitGaussian x‖ =
            2 * Real.pi * |x| * Real.exp (-Real.pi * x ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, unitGaussian_eq_ofReal x]
        simp only [norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [norm_mul, hexp, mul_one, hx_lin]
    have h2_int : Integrable
        (fun x : ℝ ↦ unitGaussian x *
          (Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀) *
            (-2 * Real.pi * Complex.I * ξ₀))) volume := by
      have h2' := hF_int.const_mul (-2 * Real.pi * Complex.I * (ξ₀ : ℂ))
      refine h2'.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F]
      ring
    have hH'_int : Integrable H' volume := h1_int.add h2_int
    have hH_tendsto : Tendsto H (cocompact ℝ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormH : (fun x : ℝ ↦ ‖H x‖) = fun x : ℝ ↦ ‖unitGaussianSchwartz x‖ := by
        ext x
        dsimp [H]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero]
        rw [norm_mul, hexp, mul_one, unitGaussian_eq_schwartz]
      rw [hnormH]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (unitGaussianSchwartz.tendsto_cocompact)
    have hH_top : Tendsto H atTop (𝓝 0) :=
      hH_tendsto.mono_left atTop_le_cocompact
    have hH_bot : Tendsto H atBot (𝓝 0) :=
      hH_tendsto.mono_left atBot_le_cocompact
    have hint_zero : ∫ x : ℝ, H' x = 0 := by
      rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hH_deriv hH'_int hH_bot hH_top,
        sub_self]
    have hsplit : (∫ x : ℝ, H' x) =
        (∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)) +
        (-2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀ := by
      rw [integral_add h1_int h2_int]
      congr 1
      dsimp [gHat]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    have hibp :
        (∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)) =
        (2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀ := by
      have h0 : (∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)) +
          (-2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀ = 0 := by
        rw [← hsplit, hint_zero]
      calc
        (∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
            Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀))
          = ((∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
              Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀)) +
              (-2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀) +
              (2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀ := by ring
        _ = (2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀ := by rw [h0, zero_add]
    have hF'_eq : (∫ x : ℝ, F' ξ₀ x) = -2 * Real.pi * ξ₀ * gHat ξ₀ := by
      have hpull : (∫ x : ℝ, F' ξ₀ x) =
          Complex.I * ∫ x : ℝ, (-2 * Real.pi * x * unitGaussian x) *
            Complex.exp (-2 * Real.pi * Complex.I * x * ξ₀) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp [F']
        ring
      rw [hpull, hibp]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * ((2 * Real.pi * Complex.I * ξ₀) * gHat ξ₀)
          = 2 * Real.pi * (Complex.I * Complex.I) * ξ₀ * gHat ξ₀ := by ring
        _ = -2 * Real.pi * ξ₀ * gHat ξ₀ := by rw [hI2]; ring
    rw [hF'_eq] at hderiv_int
    exact hderiv_int
  · dsimp [gHat]
    have hint :
        (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * 0) * unitGaussian x) =
        ∫ x : ℝ, ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp
    rw [hint, integral_complex_ofReal, integral_gaussian Real.pi,
      div_self Real.pi_ne_zero, Real.sqrt_one, Complex.ofReal_one]

/-- Uniqueness for the Gaussian initial value problem $f'(x) = -2\pi x f(x)$, $f(0) = 1$:
any differentiable solution agrees with $g(x) = e^{-\pi x^2}$ everywhere on $\mathbb{R}$.

Source correspondence: Section 3.2 (`main.tex:283-284`). -/
theorem ode_gaussian_unique {f : ℝ → ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (-2 * Real.pi * x * f x) x)
    (h0 : f 0 = 1) (x : ℝ) :
    f x = unitGaussian x := by
  let h : ℝ → ℂ := fun t ↦ f t * Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
    intro t
    have he1 : HasDerivAt (fun s : ℝ ↦ (Real.pi : ℂ) * (s : ℂ) ^ 2)
        ((Real.pi : ℂ) * (2 * (t : ℂ) ^ 1 * 1)) t :=
      ((Complex.ofRealCLM.hasDerivAt).pow 2).const_mul (Real.pi : ℂ)
    have he2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (s : ℂ) ^ 2))
        (Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2) *
          ((Real.pi : ℂ) * (2 * (t : ℂ) ^ 1 * 1))) t :=
      (Complex.hasDerivAt_exp _).comp t he1
    convert (hderiv t).mul he2 using 1
    ring
  have hh_const : h x = h 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hh_deriv t).differentiableAt)
      (fun t ↦ (hh_deriv t).deriv) x 0
  have hh0 : h 0 = 1 := by
    dsimp [h]
    rw [h0]
    simp
  have hhx : f x * Complex.exp ((Real.pi : ℂ) * (x : ℂ) ^ 2) = 1 := by
    change h x = 1
    rw [hh_const, hh0]
  calc
    f x = f x * (Complex.exp ((Real.pi : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) := by
          rw [← Complex.exp_add]
          have hexp : (Real.pi : ℂ) * (x : ℂ) ^ 2 + -(Real.pi : ℂ) * (x : ℂ) ^ 2 = 0 := by ring
          rw [hexp, Complex.exp_zero, mul_one]
    _ = (f x * Complex.exp ((Real.pi : ℂ) * (x : ℂ) ^ 2)) * unitGaussian x := by
          rw [unitGaussian_apply]
          ring
    _ = unitGaussian x := by rw [hhx, one_mul]

/-- The Gaussian $g(x) = e^{-\pi x^2}$ is fixed by the engineering Fourier transform:
$\int_{-\infty}^\infty e^{-2\pi i x \xi} e^{-\pi x^2}\, dx = e^{-\pi \xi^2}$.

Source correspondence: Proposition in Section 3.2 (`main.tex:271-280`). -/
theorem fourierEng_unitGaussian (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * unitGaussian x =
      unitGaussian ξ :=
  ode_gaussian_unique fourierEng_unitGaussian_ivp.1 fourierEng_unitGaussian_ivp.2 ξ

/-- The Gaussian tempered distribution $g \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ is invariant
under the Fourier transform: $\mathcal{F} g = g$.

Source correspondence: Proposition in Section 3.2 (`main.tex:271-280`). -/
theorem fourierEng_unitGaussianDist : 𝓕 unitGaussianDist = unitGaussianDist := by
  ext φ
  rw [TemperedDistribution.fourier_apply, unitGaussianDist_apply, unitGaussianDist_apply]
  have hint_prod : Integrable
      (Function.uncurry fun x ξ : ℝ ↦
        (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * unitGaussian x)
      (volume.prod volume) := by
    have hgauss_int : Integrable unitGaussian volume := by
      rw [unitGaussian_eq_schwartz]
      exact unitGaussianSchwartz.integrable
    have hdom : Integrable
        (Function.uncurry fun x ξ : ℝ ↦ ‖unitGaussian x‖ * ‖φ ξ‖)
        (volume.prod volume) :=
      hgauss_int.norm.mul_prod φ.integrable.norm
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul
        hgauss_int.aestronglyMeasurable.comp_fst
      exact φ.continuous.aestronglyMeasurable.comp_snd
    · dsimp [Function.uncurry]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, norm_mul, hexp, one_mul, mul_comm]
  have hrew : (∫ x : ℝ, 𝓕 φ x * unitGaussian x) =
      ∫ x : ℝ, ∫ ξ : ℝ,
        (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * unitGaussian x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpull : (∫ x : ℝ,
      (Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * φ ξ) * unitGaussian x) =
      φ ξ * ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * unitGaussian x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hpull, fourierEng_unitGaussian]

/-! ### Section 3.3: Dirac Delta and Constant Function -/

/-- The constant function $1$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Proposition `\ref{const}` (`main.tex:325-327`). -/
noncomputable def constOneDist : 𝓢'(ℝ, ℂ) :=
  volume.toTemperedDistribution

/-- Pairing of `constOneDist` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem constOneDist_apply (φ : 𝓢(ℝ, ℂ)) :
    constOneDist φ = ∫ x : ℝ, φ x :=
  MeasureTheory.Measure.toTemperedDistribution_apply volume φ

private theorem integrableOn_Ioi_one_add_inv_sq :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ (-2 : ℝ)) (Set.Ioi 0) volume := by
  have h0 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have hmp := measurePreserving_add_right volume (1 : ℝ)
  have hpre : (· + (1 : ℝ)) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
    ext x
    simp
  have h1 : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Set.Ioi 0) volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding).mpr h0
  exact h1.congr_fun (fun x _ ↦ by rw [add_comm]) measurableSet_Ioi

private theorem integral_Ioi_one_add_inv_sq :
    ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ (-2 : ℝ) = 1 := by
  let F : ℝ → ℝ := fun x ↦ -(1 + x)⁻¹
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [F]
    fun_prop (disch := norm_num)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((1 + x) ^ (-2 : ℝ)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hpos : (0 : ℝ) ≤ 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) (-(-1 / (1 + x) ^ 2)) x :=
      (hd1.inv hx1).neg
    convert hd2 using 1
    rw [neg_div, neg_neg, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hpos]
    norm_num
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa [F] using (tendsto_inv_atTop_zero.comp h1).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrableOn_Ioi_one_add_inv_sq htend]
  dsimp [F]
  norm_num

private theorem integrableOn_Ioi_one_add_abs_inv_sq :
    IntegrableOn (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) (Set.Ioi 0) volume :=
  integrableOn_Ioi_one_add_inv_sq.congr_fun
    (fun x hx ↦ by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi

private theorem integrableOn_Iic_one_add_abs_inv_sq :
    IntegrableOn (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) (Set.Iic 0) volume := by
  have h : IntegrableOn (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) (Set.Iio 0) volume := by
    have h0 := integrableOn_Ioi_one_add_abs_inv_sq.comp_neg
    rw [Set.neg_Ioi, neg_zero] at h0
    exact h0.congr_fun (fun x _ ↦ by dsimp only; rw [abs_neg]) measurableSet_Iio
  have hunion : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
  rw [hunion]
  exact h.union (MeasureTheory.integrableOn_singleton (by simp) (by simp))

private theorem integral_one_add_abs_inv_sq :
    ∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ) = 2 := by
  have hval_pos : ∫ x in Set.Ioi (0 : ℝ), (1 + |x|) ^ (-2 : ℝ) = 1 := by
    have heq : ∫ x in Set.Ioi (0 : ℝ), (1 + |x|) ^ (-2 : ℝ) =
        ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ (-2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    rw [heq, integral_Ioi_one_add_inv_sq]
  have hneg_eq : (∫ x in Set.Iic (0 : ℝ), (1 + |x|) ^ (-2 : ℝ)) =
      ∫ x in Set.Ioi (0 : ℝ), (1 + |x|) ^ (-2 : ℝ) := by
    have h1 : (∫ x in Set.Iic (0 : ℝ), (1 + |x|) ^ (-2 : ℝ)) =
        ∫ x in Set.Iic (0 : ℝ), (1 + |-x|) ^ (-2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by rw [abs_neg]
    rw [h1, integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)), neg_zero]
  have hint_all : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
    exact integrableOn_Iic_one_add_abs_inv_sq.union integrableOn_Ioi_one_add_abs_inv_sq
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
  rw [← integral_add_compl measurableSet_Iic hint_all, hcompl, hneg_eq, hval_pos]
  norm_num

private theorem integral_norm_le_two_seminormQ (φ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, ‖φ x‖ ≤ 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
  have hint_all : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
    exact integrableOn_Iic_one_add_abs_inv_sq.union integrableOn_Ioi_one_add_abs_inv_sq
  have hint_rhs : Integrable
      (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ) * schwartzSeminormQ 1 2 (schwartzRealEquiv φ)) volume :=
    hint_all.mul_const _
  calc
    ∫ x : ℝ, ‖φ x‖
      ≤ ∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ) * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_rhs (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hq := le_schwartzSeminormQ 1 2 (schwartzRealEquiv φ) (Nat.zero_le 2) (realEquivRn1 x)
        have hnorm_x : ‖realEquivRn1 x‖ = |x| := by
          rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        have hval : ‖iteratedFDeriv ℝ 0 (schwartzRealEquiv φ) (realEquivRn1 x)‖ = ‖φ x‖ := by
          rw [norm_iteratedFDeriv_zero, schwartzRealEquiv_apply, realEquivRn1_apply]
          simp
        rw [hnorm_x, hval] at hq
        have hnonneg : (0 : ℝ) ≤ 1 + |x| := by positivity
        have hpow2 :
            ((1 + |x|) ^ (2 : ℝ)) * ‖φ x‖ ≤ schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
          simpa [Real.rpow_natCast] using hq
        have hmul := mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hnonneg (-2 : ℝ))
        have hcancel : (1 + |x|) ^ (-2 : ℝ) * ((1 + |x|) ^ (2 : ℝ) * ‖φ x‖) = ‖φ x‖ := by
          rw [← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
            one_mul]
        rwa [hcancel] at hmul
    _ = (∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ)) * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) :=
        integral_mul_const _ _
    _ = 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by rw [integral_one_add_abs_inv_sq]

/-- Explicit $N = 2$, $C_2 = 2$ Schwartz seminorm bound establishing that the constant function
$1$ is a tempered distribution.

Source correspondence: Proposition `\ref{const}` (`main.tex:325-338`). -/
theorem constOneDist_bound (φ : 𝓢(ℝ, ℂ)) :
    ‖constOneDist φ‖ ≤ 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
  calc
    ‖constOneDist φ‖ = ‖∫ x : ℝ, φ x‖ := by rw [constOneDist_apply]
    _ ≤ ∫ x : ℝ, ‖φ x‖ := norm_integral_le_integral_norm _
    _ ≤ 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := integral_norm_le_two_seminormQ φ

/-- The Dirac delta distribution $\delta \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ at the origin.

Source correspondence: Definition in Section 3.3 (`main.tex:342-347`). -/
noncomputable def diracDelta : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.delta (0 : ℝ)

/-- Pairing of `diracDelta` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem diracDelta_apply (φ : 𝓢(ℝ, ℂ)) :
    diracDelta φ = φ 0 :=
  TemperedDistribution.delta_apply 0 φ

/-- Explicit $N = 1$, $C_1 = 1$ Schwartz seminorm bound for the Dirac delta distribution.

Source correspondence: Proposition in Section 3.3 (`main.tex:349-359`). -/
theorem diracDelta_bound (φ : 𝓢(ℝ, ℂ)) :
    ‖diracDelta φ‖ ≤ 1 * schwartzSeminormQ 1 1 (schwartzRealEquiv φ) := by
  rw [diracDelta_apply, one_mul]
  have h0 : φ 0 = (schwartzRealEquiv φ) 0 := by
    rw [schwartzRealEquiv_apply, PiLp.zero_apply]
  rw [h0]
  exact norm_le_schwartzSeminormQ 1 1 (schwartzRealEquiv φ) 0

/-- The Fourier transform of the constant distribution $1$ is the Dirac delta $\delta$.

Source correspondence: Proposition in Section 3.3 (`main.tex:363-376`). -/
theorem fourierEng_constOneDist : 𝓕 constOneDist = diracDelta := by
  ext ψ
  rw [TemperedDistribution.fourier_apply, constOneDist_apply, diracDelta_apply]
  have hinv_fn : ψ = 𝓕⁻ (𝓕 ψ) := (FourierPair.fourierInv_fourier_eq ψ).symm
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g 0) hinv_fn.symm
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  have h0 : (∫ v : ℝ, Real.fourierChar (⟪v, (0 : ℝ)⟫) • 𝓕 ψ v) = ∫ v : ℝ, 𝓕 ψ v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp
  rw [h0] at hinv
  exact hinv

/-- The Fourier transform of the Dirac delta $\delta$ is the constant distribution $1$.

Source correspondence: Proposition in Section 3.3 (`main.tex:380-389`). -/
theorem fourierEng_diracDelta : 𝓕 diracDelta = constOneDist :=
  TemperedDistribution.fourier_delta_zero

/-! ### Section 3.4: Complex Exponential, Shifted Dirac Delta, Cosine & Sine -/

private theorem linearFreq_hasTemperateGrowth (ξ₀ : ℝ) :
    (fun x : ℝ ↦ (2 * Real.pi * ξ₀) * x).HasTemperateGrowth := by
  have : (fun x : ℝ ↦ (2 * Real.pi * ξ₀) * x) =
      ((2 * Real.pi * ξ₀) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    ext x
    simp
  rw [this]
  exact ContinuousLinearMap.hasTemperateGrowth _

private theorem complexExpFun_hasTemperateGrowth (ξ₀ : ℝ) :
    (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)).HasTemperateGrowth := by
  have hcomp : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)) =
      (fun y : ℝ ↦ Complex.exp (y * Complex.I)) ∘ (fun x : ℝ ↦ (2 * Real.pi * ξ₀) * x) := by
    ext x
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  rw [hcomp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (linearFreq_hasTemperateGrowth ξ₀)

/-- The complex exponential $x \mapsto e^{2\pi i x \xi_0}$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Section 3.4 (`main.tex:395`). -/
noncomputable def complexExpDist (ξ₀ : ℝ) : 𝓢'(ℝ, ℂ) :=
  (complexExpFun_hasTemperateGrowth ξ₀).toTemperedDistribution

/-- Pairing of `complexExpDist ξ₀` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem complexExpDist_apply (ξ₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    complexExpDist ξ₀ φ =
      ∫ x : ℝ, φ x * Complex.exp (2 * Real.pi * Complex.I * x * ξ₀) := by
  unfold complexExpDist
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply volume]
  rfl

/-- Explicit $N = 2$, $C_2 = 2$ Schwartz seminorm bound for `complexExpDist ξ₀`.

Source correspondence: Section 3.4 (`main.tex:395`). -/
theorem complexExpDist_bound (ξ₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    ‖complexExpDist ξ₀ φ‖ ≤ 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
  calc
    ‖complexExpDist ξ₀ φ‖ =
        ‖∫ x : ℝ, φ x * Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)‖ := by
          rw [complexExpDist_apply]
    _ ≤ ∫ x : ℝ, ‖φ x * Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖φ x‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero]
        rw [norm_mul, hexp, mul_one]
    _ ≤ 2 * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := integral_norm_le_two_seminormQ φ

/-- The shifted Dirac delta distribution $\delta(x - x_0)$ in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Section 3.4 (`main.tex:404-407`). -/
noncomputable def shiftedDirac (x₀ : ℝ) : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.delta x₀

/-- Pairing of `shiftedDirac x₀` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem shiftedDirac_apply (x₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    shiftedDirac x₀ φ = φ x₀ :=
  TemperedDistribution.delta_apply x₀ φ

/-- The Fourier transform of $x \mapsto e^{2\pi i x \xi_0}$ is the shifted Dirac delta
$\delta(\xi - \xi_0)$.

Source correspondence: Proposition part 1 in Section 3.4 (`main.tex:400-403`). -/
theorem fourierEng_complexExpDist (ξ₀ : ℝ) :
    𝓕 (complexExpDist ξ₀) = shiftedDirac ξ₀ := by
  ext ψ
  rw [TemperedDistribution.fourier_apply, complexExpDist_apply, shiftedDirac_apply]
  have hinv_fn : ψ = 𝓕⁻ (𝓕 ψ) := (FourierPair.fourierInv_fourier_eq ψ).symm
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ξ₀) hinv_fn.symm
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  have heq : (∫ v : ℝ, Real.fourierChar (⟪v, ξ₀⟫) • 𝓕 ψ v) =
      ∫ x : ℝ, 𝓕 ψ x * Complex.exp (2 * Real.pi * Complex.I * x * ξ₀) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [heq] at hinv
  exact hinv

/-- The Fourier transform of the shifted Dirac delta $\delta(x - x_0)$ is the complex exponential
$\xi \mapsto e^{-2\pi i x_0 \xi}$.

Source correspondence: Proposition part 2 in Section 3.4 (`main.tex:404-407`). -/
theorem fourierEng_shiftedDirac (x₀ : ℝ) :
    𝓕 (shiftedDirac x₀) = complexExpDist (-x₀) := by
  ext ψ
  rw [TemperedDistribution.fourier_apply, shiftedDirac_apply, complexExpDist_apply,
    SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private theorem cosModFun_hasTemperateGrowth (ξ₀ : ℝ) :
    (fun x : ℝ ↦ (Real.cos (2 * Real.pi * x * ξ₀) : ℂ)).HasTemperateGrowth := by
  have hcomp : (fun x : ℝ ↦ (Real.cos (2 * Real.pi * x * ξ₀) : ℂ)) =
      Complex.ofReal ∘ Real.cos ∘ (fun x : ℝ ↦ (2 * Real.pi * ξ₀) * x) := by
    ext x
    simp only [Function.comp_apply]
    congr 2
    ring
  rw [hcomp]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (Real.hasTemperateGrowth_cos.comp (linearFreq_hasTemperateGrowth ξ₀))

private theorem sinModFun_hasTemperateGrowth (ξ₀ : ℝ) :
    (fun x : ℝ ↦ (Real.sin (2 * Real.pi * x * ξ₀) : ℂ)).HasTemperateGrowth := by
  have hcomp : (fun x : ℝ ↦ (Real.sin (2 * Real.pi * x * ξ₀) : ℂ)) =
      Complex.ofReal ∘ Real.sin ∘ (fun x : ℝ ↦ (2 * Real.pi * ξ₀) * x) := by
    ext x
    simp only [Function.comp_apply]
    congr 2
    ring
  rw [hcomp]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (Real.hasTemperateGrowth_sin.comp (linearFreq_hasTemperateGrowth ξ₀))

/-- The cosine modulation $x \mapsto \cos(2\pi x \xi_0)$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Corollary part 1 in Section 3.4 (`main.tex:420-423`). -/
noncomputable def cosModDist (ξ₀ : ℝ) : 𝓢'(ℝ, ℂ) :=
  (cosModFun_hasTemperateGrowth ξ₀).toTemperedDistribution

/-- Pairing of `cosModDist ξ₀` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem cosModDist_apply (ξ₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    cosModDist ξ₀ φ = ∫ x : ℝ, φ x * (Real.cos (2 * Real.pi * x * ξ₀) : ℂ) := by
  unfold cosModDist
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply volume]
  rfl

/-- The sine modulation $x \mapsto \sin(2\pi x \xi_0)$ viewed as a tempered distribution in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$.

Source correspondence: Corollary part 2 in Section 3.4 (`main.tex:424-428`). -/
noncomputable def sinModDist (ξ₀ : ℝ) : 𝓢'(ℝ, ℂ) :=
  (sinModFun_hasTemperateGrowth ξ₀).toTemperedDistribution

/-- Pairing of `sinModDist ξ₀` with a Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem sinModDist_apply (ξ₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    sinModDist ξ₀ φ = ∫ x : ℝ, φ x * (Real.sin (2 * Real.pi * x * ξ₀) : ℂ) := by
  unfold sinModDist
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply volume]
  rfl

private theorem integrable_mul_complexExp (ξ₀ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ φ x * Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)) volume := by
  refine φ.integrable.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * x * ξ₀)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  rw [norm_mul, hexp, mul_one]

/-- Euler decomposition $\cos(2\pi x \xi_0) = \frac{1}{2}(e^{2\pi i x \xi_0} + e^{-2\pi i x \xi_0})$
in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
theorem cosModDist_eq (ξ₀ : ℝ) :
    cosModDist ξ₀ = (1 / 2 : ℂ) • (complexExpDist ξ₀ + complexExpDist (-ξ₀)) := by
  ext ψ
  rw [cosModDist_apply, smul_apply, add_apply,
    complexExpDist_apply, complexExpDist_apply, smul_eq_mul,
    ← integral_add (integrable_mul_complexExp ξ₀ ψ) (integrable_mul_complexExp (-ξ₀) ψ),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hcos : (Real.cos (2 * Real.pi * x * ξ₀) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * x * ξ₀) +
        Complex.exp (2 * Real.pi * Complex.I * x * (-ξ₀))) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((2 * Real.pi * x * ξ₀ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * x * ξ₀ := by push_cast; ring
    have h2 : (-((2 * Real.pi * x * ξ₀ : ℝ) : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * x * ((-ξ₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h1]
    push_cast
    ring
  rw [hcos]
  push_cast
  ring

/-- Euler decomposition
$\sin(2\pi x \xi_0) = \frac{1}{2i}(e^{2\pi i x \xi_0} - e^{-2\pi i x \xi_0})$
in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
theorem sinModDist_eq (ξ₀ : ℝ) :
    sinModDist ξ₀ = (1 / (2 * Complex.I)) • (complexExpDist ξ₀ - complexExpDist (-ξ₀)) := by
  ext ψ
  rw [sinModDist_apply, smul_apply, sub_apply,
    complexExpDist_apply, complexExpDist_apply, smul_eq_mul,
    ← integral_sub (integrable_mul_complexExp ξ₀ ψ) (integrable_mul_complexExp (-ξ₀) ψ),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsin : (Real.sin (2 * Real.pi * x * ξ₀) : ℂ) =
      (1 / (2 * Complex.I)) * (Complex.exp (2 * Real.pi * Complex.I * x * ξ₀) -
        Complex.exp (2 * Real.pi * Complex.I * x * (-ξ₀))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((2 * Real.pi * x * ξ₀ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * x * ξ₀ := by push_cast; ring
    have h2 : (-((2 * Real.pi * x * ξ₀ : ℝ) : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * x * ((-ξ₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h1]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    push_cast
    ring
  rw [hsin]
  push_cast
  ring

/-- The Fourier transform of $x \mapsto \cos(2\pi x \xi_0)$ is
$\frac{1}{2}\bigl[\delta(\xi + \xi_0) + \delta(\xi - \xi_0)\bigr]$.

Source correspondence: Corollary part 1 in Section 3.4 (`main.tex:420-423`). -/
theorem fourierEng_cosModDist (ξ₀ : ℝ) :
    𝓕 (cosModDist ξ₀) = (1 / 2 : ℂ) • (shiftedDirac (-ξ₀) + shiftedDirac ξ₀) := by
  rw [cosModDist_eq, FourierSMul.fourier_smul, FourierAdd.fourier_add,
    fourierEng_complexExpDist, fourierEng_complexExpDist, add_comm]

/-- The Fourier transform of $x \mapsto \sin(2\pi x \xi_0)$ is
$\frac{1}{2i}\bigl[\delta(\xi - \xi_0) - \delta(\xi + \xi_0)\bigr]$ (with the corrected sign).

Source correspondence: repaired Corollary part 2 in Section 3.4 (`main.tex:424-428`). -/
theorem fourierEng_sinModDist (ξ₀ : ℝ) :
    𝓕 (sinModDist ξ₀) = (1 / (2 * Complex.I)) • (shiftedDirac ξ₀ - shiftedDirac (-ξ₀)) := by
  rw [sinModDist_eq, FourierSMul.fourier_smul, sub_eq_add_neg, FourierAdd.fourier_add,
    ← neg_one_smul ℂ (complexExpDist (-ξ₀)), FourierSMul.fourier_smul,
    fourierEng_complexExpDist, fourierEng_complexExpDist, neg_one_smul, ← sub_eq_add_neg]

/-- Counterexample to the literal sign printed in Section 3.4 (`main.tex:426`) and Table 1
(`main.tex:216`) for $\mathcal{F}_2[\sin(2\pi x \xi_0)]$: at $\xi_0 = 1$, testing on the odd
Schwartz function $\varphi(x) = x e^{-\pi x^2}$ shows that
$\mathcal{F}[\sin(2\pi x)] \neq \frac{1}{2i}\bigl[\delta(\xi + 1) - \delta(\xi - 1)\bigr]$. -/
theorem erratum_sin_sign_counterexample :
    𝓕 (sinModDist (1 : ℝ)) ≠
      (1 / (2 * Complex.I)) • (shiftedDirac (-1) - shiftedDirac 1) := by
  intro h
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) unitGaussianSchwartz
  have hψ : ∀ x : ℝ, ψ x = (x : ℂ) * unitGaussian x := by
    intro x
    dsimp [ψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), id_eq, real_smul,
      unitGaussian_eq_schwartz]
  have h1 : ψ 1 = Complex.exp (-Real.pi) := by
    rw [hψ 1, unitGaussian_apply]
    simp
  have hm1 : ψ (-1) = -Complex.exp (-Real.pi) := by
    rw [hψ (-1), unitGaussian_apply]
    simp
  have heval := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u ψ) h
  rw [fourierEng_sinModDist 1] at heval
  simp only [smul_apply, sub_apply, shiftedDirac_apply, smul_eq_mul, h1, hm1] at heval
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h2I] at heval
  norm_num at heval

end

end Papers.arxiv_2506_18638
