module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs
public import Papers.arxiv_2502_02136.TimeDynamics
public import Papers.arxiv_2502_02136.SteadyStateFlat
public import Papers.arxiv_2502_02136.AprioriBounds
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Analysis, Wirtinger Inequality, and Differentiated ODE Estimates for the FP-LLE

This module develops the $2\pi$-periodic Fourier analysis and differentiated steady-state ODE
estimates used in the proof of Proposition `prop:1443`:

1. **Fourier coefficients on $[-\pi, \pi]$**: linearity, derivative identities
   $\widehat{u'}(n) = i n \widehat{u}(n)$ and $\widehat{u''}(n) = -n^2 \widehat{u}(n)$, Parseval's
   identity, absolute summability for $C^1$ periodic functions, and pointwise Fourier inversion.
2. **Periodic Wirtinger inequality**: $\|\psi'\|_{L^2}^2 \le \|\psi''\|_{L^2}^2$ for
   $2\pi$-periodic $C^2$ functions.
3. **Ring-shaped LLE Fourier mode equations and differentiated ODE estimates**: mode-by-mode
   bounds on $\widehat{\psi}(n)$ and $C^3$ energy identities obtained by differentiating the
   steady-state ODE.

## Main declarations

- `fourierCoeffOnPeriodic`: $n$-th Fourier coefficient $\frac{1}{2\pi}\int_{-\pi}^{\pi}
  e^{-i n \theta} u(\theta)\,d\theta$.
- `wirtinger_periodic`: periodic Wirtinger inequality $\|\psi'\|^2 \le \|\psi''\|^2$.
- `rs_lle_diff_ode_estimates`: differentiated steady-state energy identities and $L^\infty$
  domination estimates.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:1443`.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Fourier Coefficients on $[-\pi, \pi]$ and Wirtinger's Inequality -/

/-- The $n$-th Fourier coefficient
$\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{-i n \theta} u(\theta)\,d\theta$
of a function $u : \mathbb{R} \to \mathbb{C}$ on $[-\pi, \pi]$. -/
@[expose]
noncomputable def fourierCoeffOnPeriodic (u : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) u n

lemma fourierCoeffOnPeriodic_def (u : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOnPeriodic u n =
      fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) u n := rfl

lemma fourierCoeffOnPeriodic_eq_integral (u : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOnPeriodic u n = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi,
        fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ := by
  have hT : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [fourierCoeffOnPeriodic_def, fourierCoeffOn_eq_integral, Complex.real_smul, hT]
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ smul_eq_mul _ _)

lemma fourierCoeffOnPeriodic_add {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (n : ℤ) :
    fourierCoeffOnPeriodic (fun θ ↦ u θ + v θ) n =
      fourierCoeffOnPeriodic u n + fourierCoeffOnPeriodic v n := by
  rw [fourierCoeffOnPeriodic_eq_integral, fourierCoeffOnPeriodic_eq_integral,
    fourierCoeffOnPeriodic_eq_integral, ← mul_add]
  congr 1
  have hfun : (fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * (u θ + v θ)) =
      fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ +
        fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * v θ := by
    ext θ; ring
  have hf_cont : Continuous (fun θ : ℝ ↦
      fourier (-n) (θ : AddCircle (Real.pi - -Real.pi))) :=
    (map_continuous _).comp (AddCircle.continuous_mk' _)
  rw [hfun, intervalIntegral.integral_add
    (f := fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ)
    (g := fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * v θ)
    ((hf_cont.mul hu).intervalIntegrable _ _) ((hf_cont.mul hv).intervalIntegrable _ _)]

lemma fourierCoeffOnPeriodic_sub {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (n : ℤ) :
    fourierCoeffOnPeriodic (fun θ ↦ u θ - v θ) n =
      fourierCoeffOnPeriodic u n - fourierCoeffOnPeriodic v n := by
  have h := fourierCoeffOnPeriodic_add hu hv.neg n
  dsimp only [Pi.neg_apply] at h
  have hneg : fourierCoeffOnPeriodic (-v) n = -fourierCoeffOnPeriodic v n := by
    rw [fourierCoeffOnPeriodic_eq_integral, fourierCoeffOnPeriodic_eq_integral]
    simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]
  have hfun : (fun θ ↦ u θ - v θ) = fun θ ↦ u θ + -v θ :=
    funext fun θ ↦ sub_eq_add_neg _ _
  rw [hfun, h, hneg, sub_eq_add_neg]

lemma fourierCoeffOnPeriodic_const_mul (c : ℂ) (u : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOnPeriodic (fun θ ↦ c * u θ) n = c * fourierCoeffOnPeriodic u n := by
  rw [fourierCoeffOnPeriodic_eq_integral, fourierCoeffOnPeriodic_eq_integral]
  have hfun : (fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * (c * u θ)) =
      fun θ : ℝ ↦ c * (fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ) := by
    ext θ; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

lemma integral_fourier_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (-Real.pi)..Real.pi,
      fourier k (θ : AddCircle (Real.pi - -Real.pi))) = 0 := by
  let _ : Fact (0 < Real.pi - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  have hT : Real.pi - -Real.pi = 2 * Real.pi := by ring
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((Real.pi - -Real.pi : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    rw [hT]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    field_simp [hpi]
    exact mul_ne_zero Complex.I_ne_zero hk'
  have hder : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun y : ℝ ↦ fourier k (y : AddCircle (Real.pi - -Real.pi)))
        (c * fourier k (θ : AddCircle (Real.pi - -Real.pi))) θ :=
    fun θ _ ↦ hasDerivAt_fourier (T := Real.pi - -Real.pi) k θ
  have hderiv_eq :
      (fun θ : ℝ ↦ deriv (fun y : ℝ ↦ fourier k (y : AddCircle (Real.pi - -Real.pi))) θ) =
        fun θ : ℝ ↦ c * fourier k (θ : AddCircle (Real.pi - -Real.pi)) :=
    funext fun θ ↦ (hasDerivAt_fourier (T := Real.pi - -Real.pi) k θ).deriv
  have hint_c : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (fun y : ℝ ↦ fourier k (y : AddCircle (Real.pi - -Real.pi))) θ)
      volume (-Real.pi) Real.pi := by
    rw [hderiv_eq]
    exact (continuous_const.mul
      ((map_continuous _).comp (AddCircle.continuous_mk' _))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun θ hθ ↦ (hder θ hθ).differentiableAt) hint_c
  have hper : (Real.pi : AddCircle (Real.pi - -Real.pi)) =
      ((-Real.pi : ℝ) : AddCircle (Real.pi - -Real.pi)) := by
    have hsub : Real.pi = -Real.pi + (Real.pi - -Real.pi) := by ring
    conv_lhs => arg 1; rw [hsub]
    exact AddCircle.coe_add_period (Real.pi - -Real.pi) (-Real.pi)
  have hper_val :
      fourier k (Real.pi : AddCircle (Real.pi - -Real.pi)) =
        fourier k ((-Real.pi : ℝ) : AddCircle (Real.pi - -Real.pi)) :=
    congrArg (fourier k) hper
  rw [hderiv_eq, hper_val, sub_self, intervalIntegral.integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left hc

lemma fourierCoeffOnPeriodic_const (c : ℂ) (n : ℤ) :
    fourierCoeffOnPeriodic (fun _ : ℝ ↦ c) n = if n = 0 then c else 0 := by
  rw [fourierCoeffOnPeriodic_eq_integral]
  split_ifs with hn
  · subst hn
    simp only [neg_zero, fourier_zero, one_mul, intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, Complex.real_smul]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi]
  · have hfun : (fun θ : ℝ ↦ fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * c) =
        fun θ : ℝ ↦ c * fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_fourier_eq_zero (neg_ne_zero.mpr hn),
      mul_zero, mul_zero]

lemma fourierCoeffOnPeriodic_norm_le_bound {u : ℝ → ℂ} (hu : Continuous u) {B : ℝ}
    (hub : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖u θ‖ ≤ B) (n : ℤ) :
    ‖fourierCoeffOnPeriodic u n‖ ≤ B := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [fourierCoeffOnPeriodic_eq_integral, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hint :
      ‖∫ θ in (-Real.pi)..Real.pi,
          fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ‖ ≤
        (2 * Real.pi) * B := by
    calc
      ‖∫ θ in (-Real.pi)..Real.pi,
          fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ‖
        ≤ ∫ θ in (-Real.pi)..Real.pi,
            ‖fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi_le
      _ = ∫ θ in (-Real.pi)..Real.pi, ‖u θ‖ := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      _ ≤ ∫ _ in (-Real.pi)..Real.pi, B :=
          intervalIntegral.integral_mono_on hpi_le
            ((continuous_norm.comp hu).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) hub
      _ = (2 * Real.pi) * B := by
          rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
  calc
    1 / (2 * Real.pi) *
        ‖∫ θ in (-Real.pi)..Real.pi,
            fourier (-n) (θ : AddCircle (Real.pi - -Real.pi)) * u θ‖
      ≤ 1 / (2 * Real.pi) * ((2 * Real.pi) * B) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = B := by field_simp [h2pi_pos.ne']

lemma hasSum_sq_fourierCoeffOnPeriodic {u : ℝ → ℂ} (hu : Continuous u) :
    HasSum (fun n : ℤ ↦ ‖fourierCoeffOnPeriodic u n‖ ^ 2) ((2 * Real.pi)⁻¹ * energyNormSq u) := by
  have hL2 : MemLp u 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
      ((continuous_norm.comp hu).pow 2).integrableOn_Ioc
  have h := hasSum_sq_fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) hL2
  have hT : Real.pi - -Real.pi = 2 * Real.pi := by ring
  simpa only [fourierCoeffOnPeriodic, hT, smul_eq_mul, energyNormSq_def] using h

lemma fourierCoeffOnPeriodic_norm_le_F {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (n : ℤ) :
    ‖fourierCoeffOnPeriodic ψ n‖ ≤ F := by
  have hsum := hasSum_sq_fourierCoeffOnPeriodic hψ.2.1.continuous
  have hle : ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * energyNormSq ψ :=
    hsum.summable.le_tsum n (fun k _ ↦ sq_nonneg _) |>.trans_eq hsum.tsum_eq
  have hl2 : energyNormSq ψ ≤ 2 * Real.pi * F ^ 2 := steady_state_l2_bound_sq hF hψ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsq : ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 ≤ F ^ 2 := by
    calc
      ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * energyNormSq ψ := hle
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * F ^ 2) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = F ^ 2 := by field_simp [h2pi.ne']
  nlinarith [norm_nonneg (fourierCoeffOnPeriodic ψ n)]

lemma fourierCoeffOnPeriodic_deriv {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (hreg : ContDiff ℝ 1 u) (n : ℤ) :
    fourierCoeffOnPeriodic (deriv u) n = Complex.I * (n : ℂ) * fourierCoeffOnPeriodic u n := by
  have hd_cont : Continuous (deriv u) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hreg).2.2.continuous
  have hbc := periodic_boundary_values hper (hreg.differentiable one_ne_zero)
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOnPeriodic_eq_integral]
    simp only [neg_zero, fourier_zero, one_mul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hreg.differentiable one_ne_zero x)
      (hd_cont.intervalIntegrable _ _), hbc.1, sub_self, mul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt (by linarith [Real.pi_pos] : -Real.pi < Real.pi) hn
      (fun x _ ↦ (hreg.differentiable one_ne_zero x).hasDerivAt)
      (hd_cont.intervalIntegrable _ _)
    rw [← fourierCoeffOnPeriodic_def, ← fourierCoeffOnPeriodic_def] at h
    rw [hbc.1, sub_self, mul_zero, zero_sub] at h
    have hT : ((Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by
      push_cast; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [hT] at h
    have hsimp : fourierCoeffOnPeriodic u n =
        (1 / (Complex.I * (n : ℂ))) * fourierCoeffOnPeriodic (deriv u) n := by
      rw [h]
      field_simp [hpi, Complex.I_ne_zero, hn']
    calc
      fourierCoeffOnPeriodic (deriv u) n =
          Complex.I * (n : ℂ) *
            ((1 / (Complex.I * (n : ℂ))) * fourierCoeffOnPeriodic (deriv u) n) := by
        field_simp [Complex.I_ne_zero, hn']
      _ = Complex.I * (n : ℂ) * fourierCoeffOnPeriodic u n := by rw [← hsimp]

lemma periodic_deriv_of_contDiff {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (hdiff : Differentiable ℝ u) :
    Function.Periodic (deriv u) (2 * Real.pi) := by
  intro x
  have hfun : (fun y ↦ u (y + 2 * Real.pi)) = u := funext hper
  have hd := (((hdiff _).hasDerivAt).scomp x ((hasDerivAt_id x).add_const (2 * Real.pi))).deriv
  simp only [Function.comp_def, id_eq, one_smul] at hd
  rw [← hd, hfun]

lemma fourierCoeffOnPeriodic_deriv_deriv {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) (n : ℤ) :
    fourierCoeffOnPeriodic (deriv (deriv u)) n =
      -((n : ℂ) ^ 2) * fourierCoeffOnPeriodic u n := by
  have hd_per := periodic_deriv_of_contDiff hper (hreg.differentiable two_ne_zero)
  have hd_reg : ContDiff ℝ 1 (deriv u) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hreg).2.2
  rw [fourierCoeffOnPeriodic_deriv hd_per hd_reg n,
    fourierCoeffOnPeriodic_deriv hper (hreg.of_le one_le_two) n]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * fourierCoeffOnPeriodic u n)
      = (Complex.I ^ 2) * ((n : ℂ) ^ 2) * fourierCoeffOnPeriodic u n := by ring
    _ = -((n : ℂ) ^ 2) * fourierCoeffOnPeriodic u n := by rw [hI]; ring

/-- Periodic Wirtinger inequality: for any $2\pi$-periodic $C^2$ function $\psi$,
$\|\psi'\|^2 \le \|\psi''\|^2$. -/
theorem wirtinger_periodic {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hreg : ContDiff ℝ 2 ψ) :
    energyNormSq (deriv ψ) ≤ energyNormSq (deriv (deriv ψ)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hd1_reg : ContDiff ℝ 1 (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hreg).2.2
  have hd2_cont : Continuous (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hd1_reg).2.2.continuous
  have hs1 := hasSum_sq_fourierCoeffOnPeriodic hd1_reg.continuous
  have hs2 := hasSum_sq_fourierCoeffOnPeriodic hd2_cont
  have hle :
      ∑' n : ℤ, ‖fourierCoeffOnPeriodic (deriv ψ) n‖ ^ 2 ≤
        ∑' n : ℤ, ‖fourierCoeffOnPeriodic (deriv (deriv ψ)) n‖ ^ 2 := by
    refine hs1.summable.tsum_le_tsum (fun n ↦ ?_) hs2.summable
    rw [fourierCoeffOnPeriodic_deriv hper (hreg.of_le one_le_two) n,
      fourierCoeffOnPeriodic_deriv_deriv hper hreg n]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_neg, norm_pow]
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        exact_mod_cast Int.one_le_abs hn
      have hn2 : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOnPeriodic ψ n‖]
  rw [hs1.tsum_eq, hs2.tsum_eq] at hle
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr h2pi)).mp hle

lemma summable_fourierCoeffOnPeriodic_norm {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 1 u) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffOnPeriodic u n‖) := by
  have hd_cont : Continuous (deriv u) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hreg).2.2.continuous
  have hs_der := (hasSum_sq_fourierCoeffOnPeriodic hd_cont).summable
  have hs_p : Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa using (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  have hs0 : Summable (Pi.single (0 : ℤ) ‖fourierCoeffOnPeriodic u 0‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦
      Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn) _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((hs_der.mul_left (1 / 2)).add (hs_p.mul_left (1 / 2))).add hs0)
  by_cases hn : n = 0
  · subst hn
    simp only [Pi.single_eq_same, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, inv_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖fourierCoeffOnPeriodic (deriv u) 0‖]
  · simp only [Pi.single_eq_of_ne hn, add_zero]
    have hder := congrArg norm (fourierCoeffOnPeriodic_deriv hper hreg n)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hder
    have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hquot : ‖fourierCoeffOnPeriodic u n‖ =
        ‖fourierCoeffOnPeriodic (deriv u) n‖ * |(n : ℝ)|⁻¹ := by
      rw [hder, mul_comm |(n : ℝ)|, mul_assoc, mul_inv_cancel₀ hnpos.ne', mul_one]
    rw [hquot]
    have hsq_abs : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow, sq_abs]
    nlinarith [sq_nonneg (‖fourierCoeffOnPeriodic (deriv u) n‖ - |(n : ℝ)|⁻¹)]

lemma norm_le_tsum_fourierCoeffOnPeriodic_norm {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 1 u) (θ : ℝ) :
    ‖u θ‖ ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic u n‖ := by
  let _ : Fact (0 < Real.pi - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  have hper' : Function.Periodic u (Real.pi - -Real.pi) := by
    simpa only [sub_neg_eq_add, ← two_mul] using hper
  let f : C(AddCircle (Real.pi - -Real.pi), ℂ) :=
    ⟨hper'.lift, continuous_coinduced_dom.mpr hreg.continuous⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff f n = fourierCoeffOnPeriodic u n := by
    intro n
    have hT' : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [fourierCoeff_eq_intervalIntegral f n (-Real.pi), fourierCoeffOnPeriodic_eq_integral,
      Complex.real_smul]
    congr 1
    · rw [hT']
    · have hadd : -Real.pi + (Real.pi - -Real.pi) = Real.pi := by ring
      rw [hadd]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [f, Function.Periodic.lift_coe]
  have hsum_norm : Summable (fourierCoeff f) := by
    have hsn : Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖) := by
      simpa only [hcoeff] using summable_fourierCoeffOnPeriodic_norm hper hreg
    exact hsn.of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_norm
    (θ : AddCircle (Real.pi - -Real.pi))
  have hpt' : HasSum (fun n : ℤ ↦
      fourierCoeffOnPeriodic u n * fourier n (θ : AddCircle (Real.pi - -Real.pi))) (u θ) := by
    convert hpt using 1
    · ext n
      rw [hcoeff n, smul_eq_mul]
    · simp [f, Function.Periodic.lift_coe]
  rw [← hpt'.tsum_eq]
  have hsumm_norm : Summable (fun n : ℤ ↦
      ‖fourierCoeffOnPeriodic u n * fourier n (θ : AddCircle (Real.pi - -Real.pi))‖) := by
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
      summable_fourierCoeffOnPeriodic_norm hper hreg
  calc
    ‖∑' n : ℤ, fourierCoeffOnPeriodic u n * fourier n (θ : AddCircle (Real.pi - -Real.pi))‖
      ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic u n * fourier n (θ : AddCircle (Real.pi - -Real.pi))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℤ, ‖fourierCoeffOnPeriodic u n‖ := by
        refine tsum_congr fun n ↦ ?_
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-! ### 2. Ring-Shaped LLE Fourier Mode Equations and Differentiated ODE Estimates -/

lemma fourierCoeffOnPeriodic_rs_lle_eq {β α_RS F : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (n : ℤ) :
    ((1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)) *
        fourierCoeffOnPeriodic ψ n =
      Complex.I * fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) n +
        if n = 0 then (F : ℂ) else 0 := by
  have hcont_ψ : Continuous ψ := hψ.2.1.continuous
  have hd1_reg : ContDiff ℝ 1 (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ.2.1).2.2
  have hcont_d2 : Continuous (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hd1_reg).2.2.continuous
  have hcont_cub : Continuous (fun θ : ℝ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) :=
    (Complex.continuous_ofReal.comp ((continuous_norm.comp hcont_ψ).pow 2)).mul hcont_ψ
  have h0 : fourierCoeffOnPeriodic (fun θ ↦ lleSpatialOperator β α_RS 0 F ψ θ) n = 0 := by
    simp only [hψ.2.2, fourierCoeffOnPeriodic_eq_integral, mul_zero, intervalIntegral.integral_zero]
  let g1 : ℝ → ℂ := fun θ ↦ (-Complex.I * ((β : ℂ) / 2)) * deriv (deriv ψ) θ
  let g2 : ℝ → ℂ := fun θ ↦ ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ψ θ
  let g3 : ℝ → ℂ := fun θ ↦ Complex.I * (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ)
  let g4 : ℝ → ℂ := fun _ : ℝ ↦ (F : ℂ)
  have hexpand :
      (fun θ ↦ lleSpatialOperator β α_RS 0 F ψ θ) =
        fun θ ↦ ((g1 θ - g2 θ) + g3 θ) + g4 θ := by
    ext θ
    simp only [g1, g2, g3, g4, lleSpatialOperator_def,
      zero_div, zero_mul, Complex.ofReal_zero, add_zero]
    ring
  have hc1 : Continuous g1 := continuous_const.mul hcont_d2
  have hc2 : Continuous g2 := continuous_const.mul hcont_ψ
  have hc3 : Continuous g3 := continuous_const.mul hcont_cub
  have hc4 : Continuous g4 := continuous_const
  rw [hexpand] at h0
  rw [fourierCoeffOnPeriodic_add (u := fun θ ↦ (g1 θ - g2 θ) + g3 θ) (v := g4)
      ((hc1.sub hc2).add hc3) hc4 n,
    fourierCoeffOnPeriodic_add (u := fun θ ↦ g1 θ - g2 θ) (v := g3)
      (hc1.sub hc2) hc3 n,
    fourierCoeffOnPeriodic_sub (u := g1) (v := g2) hc1 hc2 n] at h0
  dsimp only [g1, g2, g3, g4] at h0
  rw [fourierCoeffOnPeriodic_const_mul, fourierCoeffOnPeriodic_const_mul,
    fourierCoeffOnPeriodic_const_mul, fourierCoeffOnPeriodic_const,
    fourierCoeffOnPeriodic_deriv_deriv hψ.1 hψ.2.1 n] at h0
  push_cast at h0 ⊢
  linear_combination -h0

lemma norm_one_add_I_mul_ge (x : ℝ) :
    1 ≤ ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ ∧ |x| ≤ ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ := by
  have hsq : ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hnn : 0 ≤ ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ := norm_nonneg _
  refine ⟨by nlinarith, ?_⟩
  have hxa : |x| ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (x : ℂ)‖ ^ 2 := by
    rw [sq_abs]; linarith
  nlinarith [abs_nonneg x]

lemma fourierCoeffOnPeriodic_rs_lle_norm_bounds {β α_RS F M : ℝ} (hF : 0 < F) (hM : 0 ≤ M)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M) :
    (∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeffOnPeriodic ψ n‖ ≤
        M * F ^ 2 / ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖) ∧
    (α_RS ≠ 0 → ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (M * F ^ 2 + F) / |α_RS|) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hl2 : energyNormSq ψ ≤ 2 * Real.pi * F ^ 2 := steady_state_l2_bound_sq hF hψ
  have hcub_norm : ∀ m : ℤ,
      ‖fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) m‖ ≤ M * F ^ 2 := by
    intro m
    rw [fourierCoeffOnPeriodic_eq_integral, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hint :
        ‖∫ θ in (-Real.pi)..Real.pi,
            fourier (-m) (θ : AddCircle (Real.pi - -Real.pi)) *
              (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ)‖ ≤
          (2 * Real.pi) * (M * F ^ 2) := by
      calc
        ‖∫ θ in (-Real.pi)..Real.pi,
            fourier (-m) (θ : AddCircle (Real.pi - -Real.pi)) *
              (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ)‖
          ≤ ∫ θ in (-Real.pi)..Real.pi,
              ‖fourier (-m) (θ : AddCircle (Real.pi - -Real.pi)) *
                (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hpi_le
        _ = ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 3 := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            ring
        _ ≤ ∫ θ in (-Real.pi)..Real.pi, M * ‖ψ θ‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on hpi_le
              (((continuous_norm.comp hψ.2.1.continuous).pow 3).intervalIntegrable _ _)
              ((continuous_const.mul
                ((continuous_norm.comp hψ.2.1.continuous).pow 2)).intervalIntegrable _ _)
              fun θ _ ↦ ?_
            have h1 := hbound θ
            have h2 := norm_nonneg (ψ θ)
            nlinarith [sq_nonneg (‖ψ θ‖)]
        _ = M * energyNormSq ψ := by
            rw [intervalIntegral.integral_const_mul, energyNormSq_def]
        _ ≤ (2 * Real.pi) * (M * F ^ 2) := by nlinarith
    calc
      1 / (2 * Real.pi) *
          ‖∫ θ in (-Real.pi)..Real.pi,
              fourier (-m) (θ : AddCircle (Real.pi - -Real.pi)) *
                (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ)‖
        ≤ 1 / (2 * Real.pi) * ((2 * Real.pi) * (M * F ^ 2)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M * F ^ 2 := by field_simp [h2pi_pos.ne']
  refine ⟨fun n hn ↦ ?_, fun hα ↦ ?_⟩
  · have heq := congrArg norm (fourierCoeffOnPeriodic_rs_lle_eq hψ n)
    simp only [hn, ↓reduceIte, add_zero, norm_mul, Complex.norm_I, one_mul] at heq
    have hden_pos : 0 < ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (norm_one_add_I_mul_ge _).1
    rw [le_div_iff₀ hden_pos, mul_comm]
    linarith [hcub_norm n]
  · have heq := congrArg norm (fourierCoeffOnPeriodic_rs_lle_eq hψ 0)
    simp only [↓reduceIte, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, norm_mul] at heq
    have h1 := norm_add_le
      (Complex.I * fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) 0) (F : ℂ)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hF.le] at h1
    have hden : |α_RS| ≤ ‖(1 : ℂ) + Complex.I * (α_RS : ℂ)‖ := (norm_one_add_I_mul_ge α_RS).2
    have hα_pos : 0 < |α_RS| := abs_pos.mpr hα
    rw [le_div_iff₀ hα_pos]
    have hcub0 := hcub_norm 0
    nlinarith [norm_nonneg (fourierCoeffOnPeriodic ψ 0)]

lemma summable_inv_nat_sq_tail (N : ℕ) :
    Summable (fun k : ℕ ↦ (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
    (fun a b (hab : N + 1 + a = N + 1 + b) ↦ by omega)
  simpa only [Function.comp_def, one_div] using h

lemma tsum_inv_nat_sq_tail_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ k : ℕ,
      (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤
        1 / ((N + k : ℕ) : ℝ) - 1 / ((N + 1 + k : ℕ) : ℝ) := by
    intro k
    have ha : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [inv_eq_one_div, div_sub_div _ _ ha.ne' hb.ne',
      div_le_div_iff₀ (by positivity) (mul_pos ha hb)]
    nlinarith
  have htele_exact : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + 1 + k : ℕ) : ℝ)) =
        1 / (N : ℝ) - 1 / ((N + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, show N + 1 + m = N + (m + 1) by omega]
      ring
  have htele : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (N : ℝ) := by
    intro K
    calc
      ∑ k ∈ Finset.range K, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.range K, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + 1 + k : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = 1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := htele_exact K
      _ ≤ 1 / (N : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
          linarith
  refine (summable_inv_nat_sq_tail N).tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ i ∈ s, (((N + 1 + i : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range (s.sup id + 1), (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ s)
          fun _ _ _ ↦ by positivity
    _ ≤ 1 / (N : ℝ) := htele (s.sup id + 1)

lemma tsum_int_outside_Icc_le {g : ℤ → ℝ} (hg : Summable g) (N : ℕ) :
    ∑' n : ℤ, g n ≤
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n) +
        (∑' k : ℕ, g ((N + 1 + k : ℕ) : ℤ)) +
        (∑' k : ℕ, g (-((N + 1 + k : ℕ) : ℤ))) := by
  let e : (Finset.Icc (-(N : ℤ)) (N : ℤ)) ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.1
        | Sum.inr (Sum.inl k) => ((N + 1 + k : ℕ) : ℤ)
        | Sum.inr (Sum.inr k) => -((N + 1 + k : ℕ) : ℤ)
      invFun := fun n ↦
        if h : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then Sum.inl ⟨n, h⟩
        else if hpos : (N : ℤ) < n then
          Sum.inr (Sum.inl (n - (N : ℤ) - 1).toNat)
        else
          Sum.inr (Sum.inr (-n - (N : ℤ) - 1).toNat)
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | k | k
        · simp [hi]
        · have hnot : ¬(((N + 1 + k : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          have hgt : (N : ℤ) < ((N + 1 + k : ℕ) : ℤ) := by omega
          simp only [hnot, ↓reduceDIte, hgt]
          congr 2; omega
        · have hnot : ¬(-((N + 1 + k : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          have hngt : ¬((N : ℤ) < -((N + 1 + k : ℕ) : ℤ)) := by omega
          simp only [hnot, ↓reduceDIte, hngt]
          congr 2; omega
      right_inv := fun n ↦ by
        simp only
        split_ifs with h1 h2
        · rfl
        · dsimp only; simp only [Finset.mem_Icc] at h1; omega
        · dsimp only; simp only [Finset.mem_Icc] at h1; omega }
  have hg_e : Summable (fun x ↦ g (e x)) := (Equiv.summable_iff e).mpr hg
  have hg_inl : Summable ((fun x ↦ g (e x)) ∘ Sum.inl) := hg_e.comp_injective Sum.inl_injective
  have hg_inr : Summable ((fun x ↦ g (e x)) ∘ Sum.inr) := hg_e.comp_injective Sum.inr_injective
  have h1 := Summable.tsum_sum hg_inl hg_inr
  have h2 := Summable.tsum_sum (hg_inr.comp_injective Sum.inl_injective)
    (hg_inr.comp_injective Sum.inr_injective)
  dsimp only [Function.comp_def] at h2
  have hsum_inl :
      ∑ b : Finset.Icc (-(N : ℤ)) (N : ℤ), g (e (Sum.inl b)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n :=
    Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) g
  rw [← e.tsum_eq g, h1, h2, tsum_fintype, hsum_inl]
  dsimp only [e, Equiv.coe_fn_mk]
  linarith

private lemma rs_lle_contDiff_three {β α_RS F : ℝ} (hβ : β ≠ 0) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) :
    ContDiff ℝ 3 ψ := by
  set cβ : ℂ := -Complex.I * ((β : ℂ) / 2)
  have hcβ : cβ ≠ 0 := by
    dsimp only [cβ]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero hβc (by norm_num))
  have hd2_eq : deriv (deriv ψ) = fun θ : ℝ ↦
      cβ⁻¹ * (((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ψ θ -
        Complex.I * ψ θ * (((ψ θ).re ^ 2 + (ψ θ).im ^ 2 : ℝ) : ℂ) - (F : ℂ)) := by
    ext θ
    have hode := hψ.2.2 θ
    rw [lleSpatialOperator_def] at hode
    simp only [zero_div, zero_mul, Complex.ofReal_zero, add_zero] at hode
    have hnorm : ‖ψ θ‖ ^ 2 = (ψ θ).re ^ 2 + (ψ θ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm] at hode
    have hlin : cβ * deriv (deriv ψ) θ =
        ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ψ θ -
          Complex.I * ψ θ * (((ψ θ).re ^ 2 + (ψ θ).im ^ 2 : ℝ) : ℂ) - (F : ℂ) := by
      dsimp only [cβ]
      linear_combination hode
    rw [← hlin, inv_mul_cancel_left₀ hcβ]
  have hre_c2 : ContDiff ℝ 2 (fun θ : ℝ ↦ (ψ θ).re) := Complex.reCLM.contDiff.comp hψ.2.1
  have him_c2 : ContDiff ℝ 2 (fun θ : ℝ ↦ (ψ θ).im) := Complex.imCLM.contDiff.comp hψ.2.1
  have hd2_c2 : ContDiff ℝ 2 (deriv (deriv ψ)) := by
    rw [hd2_eq]
    exact contDiff_const.mul
      (((contDiff_const.mul hψ.2.1).sub
        ((contDiff_const.mul hψ.2.1).mul
          (Complex.ofRealCLM.contDiff.comp ((hre_c2.pow 2).add (him_c2.pow 2))))).sub
        contDiff_const)
  have hd1_c2 : ContDiff ℝ 2 (deriv ψ) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ.2.1).2.2.differentiable one_ne_zero,
        fun h ↦ absurd h (by decide), hd2_c2.of_le one_le_two⟩
  exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr
    ⟨hψ.2.1.differentiable two_ne_zero, fun h ↦ absurd h (by decide), hd1_c2⟩

/-- Differentiated steady-state energy identities and $L^\infty$ domination estimates for the
ring-shaped LLE ($\sigma = 0$). -/
theorem rs_lle_diff_ode_estimates {β α_RS F M : ℝ} (hβ : β ≠ 0) (hM : 0 ≤ M) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M) :
    energyNormSq (deriv ψ) ≤ M ^ 2 * energyNormSq (deriv ψ) ∧
      (β / 2) * energyNormSq (deriv (deriv ψ)) - α_RS * energyNormSq (deriv ψ) ≤
        3 * M ^ 2 * energyNormSq (deriv ψ) ∧
      -(β / 2) * energyNormSq (deriv (deriv ψ)) + α_RS * energyNormSq (deriv ψ) ≤
        3 * M ^ 2 * energyNormSq (deriv ψ) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hc3 : ContDiff ℝ 3 ψ := rs_lle_contDiff_three hβ hψ
  have hd1_per : Function.Periodic (deriv ψ) (2 * Real.pi) :=
    periodic_deriv_of_contDiff hψ.1 (hψ.2.1.differentiable two_ne_zero)
  have hd1_c2 : ContDiff ℝ 2 (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hc3).2.2
  have hd2_c1 : ContDiff ℝ 1 (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hd1_c2).2.2
  have hd3_cont : Continuous (deriv (deriv (deriv ψ))) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hd2_c1).2.2.continuous
  have hd1_diff : Differentiable ℝ (deriv ψ) := hd1_c2.differentiable two_ne_zero
  have hd2_diff : Differentiable ℝ (deriv (deriv ψ)) := hd2_c1.differentiable one_ne_zero
  have hψ_diff : Differentiable ℝ ψ := hψ.2.1.differentiable two_ne_zero
  have hdiff_ode : ∀ θ : ℝ,
      -Complex.I * ((β : ℂ) / 2) * deriv (deriv (deriv ψ)) θ -
        ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * deriv ψ θ +
        Complex.I * (2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ +
          ψ θ ^ 2 * star (deriv ψ θ)) = 0 := by
    intro θ
    have hnorm_eq : (fun x : ℝ ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) = fun x ↦ ψ x * star (ψ x) := by
      ext x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm_der :
        HasDerivAt (fun x : ℝ ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ))
          (deriv ψ θ * star (ψ θ) + ψ θ * star (deriv ψ θ)) θ := by
      rw [hnorm_eq]
      exact (hψ_diff θ).hasDerivAt.mul (hψ_diff θ).hasDerivAt.star
    have hcub_der :
        HasDerivAt (fun x : ℝ ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ψ x)
          (2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ + ψ θ ^ 2 * star (deriv ψ θ)) θ := by
      have hm := hnorm_der.mul (hψ_diff θ).hasDerivAt
      convert hm using 1
      have hst : ψ θ * star (ψ θ) = ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ + ψ θ ^ 2 * star (deriv ψ θ)
          = (ψ θ * star (ψ θ)) * deriv ψ θ + ψ θ ^ 2 * star (deriv ψ θ) +
              ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ := by rw [hst]; ring
        _ = (deriv ψ θ * star (ψ θ) + ψ θ * star (deriv ψ θ)) * ψ θ +
              ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ := by ring
    have hfull_der :
        HasDerivAt (fun x : ℝ ↦ lleSpatialOperator β α_RS 0 F ψ x)
          (-Complex.I * ((β : ℂ) / 2) * deriv (deriv (deriv ψ)) θ -
            ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * deriv ψ θ +
            Complex.I * (2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ +
              ψ θ ^ 2 * star (deriv ψ θ))) θ := by
      have hfn : (fun x : ℝ ↦ lleSpatialOperator β α_RS 0 F ψ x) =
          fun x ↦ (-Complex.I * ((β : ℂ) / 2)) * deriv (deriv ψ) x -
            ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ψ x +
            Complex.I * (((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ψ x) + (F : ℂ) := by
        ext x
        simp only [lleSpatialOperator_def, zero_div, zero_mul, Complex.ofReal_zero, add_zero]
        ring
      rw [hfn]
      exact ((((hd2_diff θ).hasDerivAt.const_mul _).sub
        ((hψ_diff θ).hasDerivAt.const_mul _)).add
        (hcub_der.const_mul Complex.I)).add_const (F : ℂ)
    have h0 : deriv (fun x : ℝ ↦ lleSpatialOperator β α_RS 0 F ψ x) θ = 0 := by
      simp only [hψ.2.2, deriv_const']
    rw [← h0, hfull_der.deriv]
  set Q : ℂ := ∫ θ in (-Real.pi)..Real.pi, ψ θ ^ 2 * star (deriv ψ θ) ^ 2
  have hQ_cont : Continuous (fun θ : ℝ ↦ ψ θ ^ 2 * star (deriv ψ θ) ^ 2) :=
    (hψ.2.1.continuous.pow 2).mul ((continuous_star.comp hd1_diff.continuous).pow 2)
  have hint_id :
      Complex.I * ((β : ℂ) / 2) * ((energyNormSq (deriv (deriv ψ)) : ℝ) : ℂ) -
        ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ((energyNormSq (deriv ψ) : ℝ) : ℂ) +
        Complex.I * (2 * ((∫ θ in (-Real.pi)..Real.pi,
          ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 : ℝ) : ℂ) + Q) = 0 := by
    have hibp := integral_second_deriv_mul_conj_periodic hd1_per hd1_c2
    have hd1_star :
        (∫ θ in (-Real.pi)..Real.pi, deriv ψ θ * star (deriv ψ θ)) =
          ((energyNormSq (deriv ψ) : ℝ) : ℂ) := by
      have hcongr :
          (∫ θ in (-Real.pi)..Real.pi, deriv ψ θ * star (deriv ψ θ)) =
            ∫ θ in (-Real.pi)..Real.pi, ((‖deriv ψ θ‖ ^ 2 : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hcongr, intervalIntegral.integral_ofReal, energyNormSq_def]
    have hreal_cub :
        (∫ θ in (-Real.pi)..Real.pi,
          ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * (deriv ψ θ * star (deriv ψ θ))) =
          ((∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 : ℝ) : ℂ) := by
      have hcongr :
          (∫ θ in (-Real.pi)..Real.pi,
            ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * (deriv ψ θ * star (deriv ψ θ))) =
            ∫ θ in (-Real.pi)..Real.pi, ((‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        push_cast; ring
      rw [hcongr, intervalIntegral.integral_ofReal]
    have hzero_int :
        (∫ θ in (-Real.pi)..Real.pi,
          (-Complex.I * ((β : ℂ) / 2) * deriv (deriv (deriv ψ)) θ -
            ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * deriv ψ θ +
            Complex.I * (2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ +
              ψ θ ^ 2 * star (deriv ψ θ))) * star (deriv ψ θ)) = 0 := by
      simp only [hdiff_ode, zero_mul, intervalIntegral.integral_zero]
    have h_i1 : IntervalIntegrable
        (fun θ : ℝ ↦ deriv (deriv (deriv ψ)) θ * star (deriv ψ θ)) volume (-Real.pi) Real.pi :=
      (hd3_cont.mul (continuous_star.comp hd1_diff.continuous)).intervalIntegrable _ _
    have h_i2 : IntervalIntegrable
        (fun θ : ℝ ↦ deriv ψ θ * star (deriv ψ θ)) volume (-Real.pi) Real.pi :=
      (hd1_diff.continuous.mul (continuous_star.comp hd1_diff.continuous)).intervalIntegrable _ _
    have h_i3 : IntervalIntegrable
        (fun θ : ℝ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * (deriv ψ θ * star (deriv ψ θ)))
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_ofReal.comp ((continuous_norm.comp hψ.2.1.continuous).pow 2)).mul
        (hd1_diff.continuous.mul (continuous_star.comp hd1_diff.continuous))).intervalIntegrable
        _ _
    have h_i4 : IntervalIntegrable
        (fun θ : ℝ ↦ ψ θ ^ 2 * star (deriv ψ θ) ^ 2) volume (-Real.pi) Real.pi :=
      hQ_cont.intervalIntegrable _ _
    have hdecomp :
        (fun θ : ℝ ↦
          (-Complex.I * ((β : ℂ) / 2) * deriv (deriv (deriv ψ)) θ -
            ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * deriv ψ θ +
            Complex.I * (2 * ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * deriv ψ θ +
              ψ θ ^ 2 * star (deriv ψ θ))) * star (deriv ψ θ)) =
          fun θ ↦
            ((-Complex.I * ((β : ℂ) / 2)) * (deriv (deriv (deriv ψ)) θ * star (deriv ψ θ)) -
              ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * (deriv ψ θ * star (deriv ψ θ))) +
            (2 * Complex.I) * (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * (deriv ψ θ * star (deriv ψ θ))) +
            Complex.I * (ψ θ ^ 2 * star (deriv ψ θ) ^ 2) := by
      ext θ; ring
    rw [hdecomp,
      intervalIntegral.integral_add
        (((h_i1.const_mul _).sub (h_i2.const_mul _)).add (h_i3.const_mul _))
        (h_i4.const_mul _),
      intervalIntegral.integral_add ((h_i1.const_mul _).sub (h_i2.const_mul _))
        (h_i3.const_mul _),
      intervalIntegral.integral_sub (h_i1.const_mul _) (h_i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp, hd1_star, hreal_cub, intervalIntegral.integral_ofReal, ← energyNormSq_def] at hzero_int
    linear_combination hzero_int
  have hL4_le :
      (∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2) ≤
        M ^ 2 * energyNormSq (deriv ψ) := by
    have hf_int : IntervalIntegrable
        (fun θ : ℝ ↦ ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2) volume (-Real.pi) Real.pi :=
      (((continuous_norm.comp hψ.2.1.continuous).pow 2).mul
        ((continuous_norm.comp hd1_diff.continuous).pow 2)).intervalIntegrable _ _
    have hg_int : IntervalIntegrable
        (fun θ : ℝ ↦ M ^ 2 * ‖deriv ψ θ‖ ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul
        ((continuous_norm.comp hd1_diff.continuous).pow 2)).intervalIntegrable _ _
    calc
      (∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2)
        ≤ ∫ θ in (-Real.pi)..Real.pi, M ^ 2 * ‖deriv ψ θ‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on hpi_le hf_int hg_int fun θ _ ↦ ?_
          have h1 := hbound θ
          have h2 := norm_nonneg (ψ θ)
          have hsq : ‖ψ θ‖ ^ 2 ≤ M ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = M ^ 2 * energyNormSq (deriv ψ) := by
          rw [intervalIntegral.integral_const_mul, energyNormSq_def]
  have hQ_le : ‖Q‖ ≤ M ^ 2 * energyNormSq (deriv ψ) := by
    calc
      ‖Q‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ ^ 2 * star (deriv ψ θ) ^ 2‖ :=
        intervalIntegral.norm_integral_le_integral_norm hpi_le
      _ = ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [norm_mul, norm_pow, norm_star]
      _ ≤ M ^ 2 * energyNormSq (deriv ψ) := hL4_le
  have hint_id' :
      Complex.I * (((β / 2 : ℝ) : ℂ)) * ((energyNormSq (deriv (deriv ψ)) : ℝ) : ℂ) -
        ((1 : ℂ) + Complex.I * (α_RS : ℂ)) * ((energyNormSq (deriv ψ) : ℝ) : ℂ) +
        Complex.I * ((((2 * ∫ θ in (-Real.pi)..Real.pi,
          ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 : ℝ) : ℝ) : ℂ) + Q) = 0 := by
    push_cast at hint_id ⊢
    exact hint_id
  have hre : -energyNormSq (deriv ψ) + -Q.im = 0 := by
    have h := congrArg Complex.re hint_id'
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re] using h
  have him :
      (β / 2) * energyNormSq (deriv (deriv ψ)) - α_RS * energyNormSq (deriv ψ) +
        ((2 * ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2) + Q.re) = 0 := by
    have h := congrArg Complex.im hint_id'
    simpa [Complex.add_im, Complex.sub_im, Complex.mul_im] using h
  have hQ_im_abs : |Q.im| ≤ ‖Q‖ := Complex.abs_im_le_norm Q
  have hQ_re_abs : |Q.re| ≤ ‖Q‖ := Complex.abs_re_le_norm Q
  have hside2 : energyNormSq (deriv ψ) ≤ M ^ 2 * energyNormSq (deriv ψ) := by
    have h1 : energyNormSq (deriv ψ) = -Q.im := by linarith
    have h2 : -Q.im ≤ |Q.im| := neg_le_abs Q.im
    linarith
  have hside1a :
      (β / 2) * energyNormSq (deriv (deriv ψ)) - α_RS * energyNormSq (deriv ψ) ≤
        3 * M ^ 2 * energyNormSq (deriv ψ) := by
    have h1 : (β / 2) * energyNormSq (deriv (deriv ψ)) - α_RS * energyNormSq (deriv ψ) =
        -(2 * ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2) - Q.re := by linarith
    have hL4_nn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ by positivity
    have h2 : -Q.re ≤ |Q.re| := neg_le_abs Q.re
    linarith
  have hside1b :
      -(β / 2) * energyNormSq (deriv (deriv ψ)) + α_RS * energyNormSq (deriv ψ) ≤
        3 * M ^ 2 * energyNormSq (deriv ψ) := by
    have h1 : -(β / 2) * energyNormSq (deriv (deriv ψ)) + α_RS * energyNormSq (deriv ψ) =
        2 * (∫ θ in (-Real.pi)..Real.pi, ‖ψ θ‖ ^ 2 * ‖deriv ψ θ‖ ^ 2) + Q.re := by linarith
    have h2 : Q.re ≤ |Q.re| := le_abs_self Q.re
    linarith
  exact ⟨hside2, hside1a, hside1b⟩

end Papers.arxiv_2502_02136
