module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Temporal Harmonic-Oscillator Calculus, Resonant Modes, and Zank Fourier Modes

This module develops the one-dimensional temporal ODE, weak-derivative, energy, and Weyl series
calculus underlying the Fourier-mode analysis of the scalar wave equation in `arXiv:2512.23807v2`:

1. **Duhamel harmonic-oscillator modes (`duhamelMode`, `duhamelDeriv`)**: trigonometric-primitive
   representation of $\omega^{-1} \int_0^t \sin(\omega(t - s)) f(s) \, \mathrm{d}s$, continuity on
   $[0, T]$, weak first and second derivatives on $(0, T)$, algebraic rotation identity, sharp
   pointwise energy bound $z'(t)^2 + \omega^2 z(t)^2 \le t \|g\|_{L^2(0, T)}^2$, integrated
   stability bound $\int_0^T (z'(t)^2 + \omega^2 z(t)^2) \, \mathrm{d}t \le \frac{T^2}{2} \|g\|^2$,
   and homogeneous uniqueness in both primitive and variational forms.
2. **Resonant modes (`resonantMode`)**: smooth modes $t \mapsto t \sin(\omega t)$ solving
   $z''(t) + \omega^2 z(t) = 2 \omega \cos(\omega t)$ with cubic-quadratic energy growth
   $\frac{T^3}{6} \omega^2 - T \le \int_0^T (z'(t)^2 + \omega^2 z(t)^2) \, \mathrm{d}t$.
3. **Zank's counterexample modes (`zankMode`)**: closed-form evaluation of
   $v_\mu(t) = \int_0^t s \sin(\sqrt{\mu} \, s) \, \mathrm{d}s$, derivatives and wave-ODE identity
   $v_\mu''(t) + \mu v_\mu(t) = 2 \sin(\sqrt{\mu} \, t)$, all four exact $L^2(0, T)$ squared-norm
   formulas, and two-sided Weyl $p$-series summability and divergence theorems.

## Main declarations

* `Papers.«arxiv-2512.23807».duhamelCosInt`, `Papers.«arxiv-2512.23807».duhamelSinInt`,
  `Papers.«arxiv-2512.23807».duhamelMode`, `Papers.«arxiv-2512.23807».duhamelDeriv`,
  `Papers.«arxiv-2512.23807».duhamelMode_eq_inv_mul_integral`: Duhamel cosine/sine primitives,
  mode, formal velocity, and equivalence with the convolution integral.
* `Papers.«arxiv-2512.23807».continuousOn_duhamelMode`,
  `Papers.«arxiv-2512.23807».continuousOn_duhamelDeriv`,
  `Papers.«arxiv-2512.23807».continuousOn_duhamelMode_lp`,
  `Papers.«arxiv-2512.23807».continuousOn_duhamelDeriv_lp`: continuity on $[0, T]$.
* `Papers.«arxiv-2512.23807».hasWeakLineDerivOn_duhamelMode`,
  `Papers.«arxiv-2512.23807».hasWeakLineDerivOn_duhamelDeriv`: weak derivatives on $(0, T)$
  solving $z' = \dot{z}$ and $\dot{z}' = -\omega^2 z + g$.
* `Papers.«arxiv-2512.23807».duhamelDeriv_sq_add_mul_duhamelMode_sq`,
  `Papers.«arxiv-2512.23807».duhamelDeriv_sq_add_mul_duhamelMode_sq_le`,
  `Papers.«arxiv-2512.23807».integral_duhamelDeriv_sq_add_mul_integral_duhamelMode_sq_le`:
  rotation identity, pointwise energy bound, and integrated $\frac{T^2}{2}$ stability estimate.
* `Papers.«arxiv-2512.23807».harmonicOscillator_ae_eq_zero_of_primitive`,
  `Papers.«arxiv-2512.23807».harmonicOscillator_ae_eq_zero_of_variational`: homogeneous 1D
  harmonic-oscillator uniqueness on $(0, T)$.
* `Papers.«arxiv-2512.23807».resonantMode`,
  `Papers.«arxiv-2512.23807».deriv_deriv_resonantMode_add_sq_mul`,
  `Papers.«arxiv-2512.23807».le_integral_deriv_resonantMode_sq_add_mul_sq`: resonant mode
  $t \sin(\omega t)$, forcing identity, and lower energy bound.
* `Papers.«arxiv-2512.23807».zankMode`, `Papers.«arxiv-2512.23807».zankMode_eq`,
  `Papers.«arxiv-2512.23807».deriv_deriv_zankMode_add_mul`,
  `Papers.«arxiv-2512.23807».integral_zankMode_sq`,
  `Papers.«arxiv-2512.23807».integral_zankMode_sq_rpow`,
  `Papers.«arxiv-2512.23807».integral_deriv_zankMode_sq`,
  `Papers.«arxiv-2512.23807».integral_deriv_zankMode_sq_rpow`,
  `Papers.«arxiv-2512.23807».integral_two_sin_sqrt_mul_sq`,
  `Papers.«arxiv-2512.23807».integral_deriv_deriv_zankMode_sq`: Zank's Fourier mode and its exact
  $L^2(0, T)$ norm identities.
* `Papers.«arxiv-2512.23807».summable_zankMode_l2_series`,
  `Papers.«arxiv-2512.23807».summable_deriv_zankMode_l2_series`,
  `Papers.«arxiv-2512.23807».summable_grad_zankMode_l2_series`,
  `Papers.«arxiv-2512.23807».summable_waveOp_zankMode_l2_series`,
  `Papers.«arxiv-2512.23807».not_summable_secondDeriv_zankMode_l2_series`: Weyl-weighted mode
  series convergence in $H^1(Q)$ and $L^2(Q)$ wave-operator norm versus divergence of the
  $\partial_{tt}$ series.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1, equations `zank:einf:VFH1`–`zank:einf:stab` (lines 64–74): `duhamelMode`,
  `duhamelDeriv`, `hasWeakLineDerivOn_duhamelMode`, `hasWeakLineDerivOn_duhamelDeriv`,
  `duhamelDeriv_sq_add_mul_duhamelMode_sq_le`,
  `integral_duhamelDeriv_sq_add_mul_integral_duhamelMode_sq_le`,
  `harmonicOscillator_ae_eq_zero_of_variational`.
* Section 1, `zank:einf:thm:InfSupH1` (lines 79–94): `resonantMode`,
  `deriv_deriv_resonantMode_add_sq_mul`, `le_integral_deriv_resonantMode_sq_add_mul_sq`.
* Section 3, Lemma 2 uniqueness input (lines 141–154):
  `harmonicOscillator_ae_eq_zero_of_primitive`.
* Section 3, `zank:VF:Weyl` and non-$H^2$ counterexample proof (lines 217–284): `zankMode`,
  `zankMode_eq`, `integral_zankMode_sq`, `integral_zankMode_sq_rpow`,
  `integral_deriv_zankMode_sq`, `integral_deriv_zankMode_sq_rpow`,
  `integral_two_sin_sqrt_mul_sq`, `integral_deriv_deriv_zankMode_sq`,
  `summable_zankMode_l2_series`, `summable_deriv_zankMode_l2_series`,
  `summable_grad_zankMode_l2_series`, `summable_waveOp_zankMode_l2_series`,
  `not_summable_secondDeriv_zankMode_l2_series`.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

/-! ### Part 1: Duhamel Harmonic-Oscillator Mode Calculus -/

section DuhamelMode

/-- Cosine-weighted primitive $\int_0^t \cos(\omega s) f(s) \, \mathrm{d}s$ appearing in the
trigonometric expansion of the 1D Duhamel harmonic-oscillator mode. -/
def duhamelCosInt (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.cos (ω * s) * f s

theorem duhamelCosInt_def (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelCosInt ω f t = ∫ s in (0 : ℝ)..t, Real.cos (ω * s) * f s := by
  rfl

@[simp]
theorem duhamelCosInt_zero (ω : ℝ) (f : ℝ → ℝ) : duhamelCosInt ω f 0 = 0 := by
  simp [duhamelCosInt_def]

/-- Sine-weighted primitive $\int_0^t \sin(\omega s) f(s) \, \mathrm{d}s$ appearing in the
trigonometric expansion of the 1D Duhamel harmonic-oscillator mode. -/
def duhamelSinInt (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * f s

theorem duhamelSinInt_def (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelSinInt ω f t = ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * f s := by
  rfl

@[simp]
theorem duhamelSinInt_zero (ω : ℝ) (f : ℝ → ℝ) : duhamelSinInt ω f 0 = 0 := by
  simp [duhamelSinInt_def]

/-- One-dimensional Duhamel harmonic-oscillator mode
$\frac{\sin(\omega t)}{\omega} \int_0^t \cos(\omega s) f(s) \, \mathrm{d}s -
\frac{\cos(\omega t)}{\omega} \int_0^t \sin(\omega s) f(s) \, \mathrm{d}s$ solving
$z'' + \omega^2 z = f$ with homogeneous initial conditions $z(0) = z'(0) = 0$. -/
def duhamelMode (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sin (ω * t) / ω) * duhamelCosInt ω f t -
    (Real.cos (ω * t) / ω) * duhamelSinInt ω f t

theorem duhamelMode_def (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelMode ω f t =
      (Real.sin (ω * t) / ω) * duhamelCosInt ω f t -
        (Real.cos (ω * t) / ω) * duhamelSinInt ω f t := by
  rfl

@[simp]
theorem duhamelMode_zero (ω : ℝ) (f : ℝ → ℝ) : duhamelMode ω f 0 = 0 := by
  simp [duhamelMode_def]

/-- Velocity companion
$\cos(\omega t) \int_0^t \cos(\omega s) f(s) \, \mathrm{d}s +
\sin(\omega t) \int_0^t \sin(\omega s) f(s) \, \mathrm{d}s$ representing the weak time derivative
of `duhamelMode ω f`. -/
def duhamelDeriv (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (ω * t) * duhamelCosInt ω f t + Real.sin (ω * t) * duhamelSinInt ω f t

theorem duhamelDeriv_def (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelDeriv ω f t =
      Real.cos (ω * t) * duhamelCosInt ω f t + Real.sin (ω * t) * duhamelSinInt ω f t := by
  rfl

@[simp]
theorem duhamelDeriv_zero (ω : ℝ) (f : ℝ → ℝ) : duhamelDeriv ω f 0 = 0 := by
  simp [duhamelDeriv_def]

/-- For $\omega > 0$ and $f$ interval-integrable on $[0, t]$, `duhamelMode ω f t` agrees with the
Duhamel convolution integral $\omega^{-1} \int_0^t \sin(\omega(t - s)) f(s) \, \mathrm{d}s$. -/
theorem duhamelMode_eq_inv_mul_integral {ω t : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    duhamelMode ω f t = ω⁻¹ * ∫ s in (0 : ℝ)..t, Real.sin (ω * (t - s)) * f s := by
  have hcos : IntervalIntegrable (fun s ↦ Real.cos (ω * s) * f s) volume 0 t :=
    hf.continuousOn_mul (by fun_prop)
  have hsin : IntervalIntegrable (fun s ↦ Real.sin (ω * s) * f s) volume 0 t :=
    hf.continuousOn_mul (by fun_prop)
  have hexp : (fun s ↦ Real.sin (ω * (t - s)) * f s) =
      fun s ↦ Real.sin (ω * t) * (Real.cos (ω * s) * f s) -
        Real.cos (ω * t) * (Real.sin (ω * s) * f s) := by
    ext s
    rw [mul_sub, Real.sin_sub]
    ring
  rw [eq_inv_mul_iff_mul_eq₀ hω.ne', duhamelMode_def, mul_sub,
    ← mul_assoc, mul_div_cancel₀ _ hω.ne', ← mul_assoc, mul_div_cancel₀ _ hω.ne',
    hexp, intervalIntegral.integral_sub (hcos.const_mul _) (hsin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    duhamelCosInt_def, duhamelSinInt_def]

private lemma integrableOn_cos_mul {T : ℝ} (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.cos (ω * s) * f s) (Ioo 0 T) volume :=
  hf.bdd_mul (by fun_prop)
    (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma integrableOn_sin_mul {T : ℝ} (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.sin (ω * s) * f s) (Ioo 0 T) volume :=
  hf.bdd_mul (by fun_prop)
    (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private lemma integrableOn_lp_Ioo {T : ℝ} (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (g : ℝ → ℝ) (Ioo 0 T) volume :=
  (Lp.memLp g).integrable one_le_two

/-- If $0 \le T$ and $f$ is integrable on $(0, T)$, then `duhamelCosInt ω f` is continuous on
$[0, T]$. -/
theorem continuousOn_duhamelCosInt {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ContinuousOn (duhamelCosInt ω f) (Icc 0 T) := by
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (integrableOn_cos_mul ω hf) (left_mem_Icc.2 hT)

/-- If $0 \le T$ and $f$ is integrable on $(0, T)$, then `duhamelSinInt ω f` is continuous on
$[0, T]$. -/
theorem continuousOn_duhamelSinInt {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ContinuousOn (duhamelSinInt ω f) (Icc 0 T) := by
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (integrableOn_sin_mul ω hf) (left_mem_Icc.2 hT)

/-- If $0 \le T$ and $f$ is integrable on $(0, T)$, then `duhamelMode ω f` is continuous on
$[0, T]$. -/
theorem continuousOn_duhamelMode {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ContinuousOn (duhamelMode ω f) (Icc 0 T) := by
  exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const
    ω).continuousOn.mul (continuousOn_duhamelCosInt hT ω hf)).sub
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const ω).continuousOn.mul
      (continuousOn_duhamelSinInt hT ω hf))

/-- If $0 \le T$ and $f$ is integrable on $(0, T)$, then `duhamelDeriv ω f` is continuous on
$[0, T]$. -/
theorem continuousOn_duhamelDeriv {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ContinuousOn (duhamelDeriv ω f) (Icc 0 T) := by
  exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_duhamelCosInt hT ω hf)).add
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_duhamelSinInt hT ω hf))

/-- For $0 \le T$ and $g \in L^2(0, T)$, `duhamelMode ω g` is continuous on $[0, T]$. -/
theorem continuousOn_duhamelMode_lp {T : ℝ} (hT : 0 ≤ T) (ω : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (duhamelMode ω g) (Icc 0 T) := by
  exact continuousOn_duhamelMode hT ω (integrableOn_lp_Ioo g)

/-- For $0 \le T$ and $g \in L^2(0, T)$, `duhamelDeriv ω g` is continuous on $[0, T]$. -/
theorem continuousOn_duhamelDeriv_lp {T : ℝ} (hT : 0 ≤ T) (ω : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (duhamelDeriv ω g) (Icc 0 T) := by
  exact continuousOn_duhamelDeriv hT ω (integrableOn_lp_Ioo g)

private lemma hasWeakLineDerivOn_mul_of_contDiff {Ω : Opens ℝ} {ψ ψ' u u' : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ' : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hu : HasWeakLineDerivOn volume Ω u u' 1) :
    HasWeakLineDerivOn volume Ω (fun t ↦ ψ t * u t) (fun t ↦ ψ t * u' t + ψ' t * u t) 1 := by
  refine (hu.contDiff_smul hψ).congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
  simp [(hψ' t).hasFDerivAt.fderiv]

/-- For $\omega > 0$ and $f$ integrable on $(0, T)$, `duhamelMode ω f` has weak derivative
`duhamelDeriv ω f` on $(0, T)$. -/
theorem hasWeakLineDerivOn_duhamelMode_of_integrableOn {T ω : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (duhamelMode ω f) (duhamelDeriv ω f) 1 := by
  have hC : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelCosInt ω f) (fun t ↦ Real.cos (ω * t) * f t) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left (integrableOn_cos_mul ω hf)
  have hS : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelSinInt ω f) (fun t ↦ Real.sin (ω * t) * f t) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left (integrableOn_sin_mul ω hf)
  have h1 := hasWeakLineDerivOn_mul_of_contDiff (ψ := fun t ↦ Real.sin (ω * t) / ω)
    (ψ' := fun t ↦ Real.cos (ω * t)) (by fun_prop)
    (fun t ↦ by
      simpa [mul_div_cancel_right₀ _ hω.ne'] using
        (((hasDerivAt_id t).const_mul ω).sin).div_const ω) hC
  have h2 := hasWeakLineDerivOn_mul_of_contDiff (ψ := fun t ↦ Real.cos (ω * t) / ω)
    (ψ' := fun t ↦ -Real.sin (ω * t)) (by fun_prop)
    (fun t ↦ by
      simpa [neg_div, mul_div_cancel_right₀ _ hω.ne'] using
        (((hasDerivAt_id t).const_mul ω).cos).div_const ω) hS
  refine (h1.sub h2).congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, duhamelDeriv_def]
  ring

/-- For $\omega > 0$ and $f$ integrable on $(0, T)$, `duhamelDeriv ω f` has weak derivative
$t \mapsto -\omega^2 \, \mathrm{duhamelMode}(\omega, f, t) + f(t)$ on $(0, T)$. -/
theorem hasWeakLineDerivOn_duhamelDeriv_of_integrableOn {T ω : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (duhamelDeriv ω f)
      (fun t ↦ -(ω ^ 2) * duhamelMode ω f t + f t) 1 := by
  have hC : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelCosInt ω f) (fun t ↦ Real.cos (ω * t) * f t) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left (integrableOn_cos_mul ω hf)
  have hS : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelSinInt ω f) (fun t ↦ Real.sin (ω * t) * f t) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left (integrableOn_sin_mul ω hf)
  have h1 := hasWeakLineDerivOn_mul_of_contDiff (ψ := fun t ↦ Real.cos (ω * t))
    (ψ' := fun t ↦ -ω * Real.sin (ω * t)) (by fun_prop)
    (fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).cos) hC
  have h2 := hasWeakLineDerivOn_mul_of_contDiff (ψ := fun t ↦ Real.sin (ω * t))
    (ψ' := fun t ↦ ω * Real.cos (ω * t)) (by fun_prop)
    (fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).sin) hS
  refine (h1.add h2).congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply]
  have hmode : -(ω ^ 2) * duhamelMode ω f t =
      -ω * Real.sin (ω * t) * duhamelCosInt ω f t +
        ω * Real.cos (ω * t) * duhamelSinInt ω f t := by
    rw [duhamelMode_def]
    field_simp [hω.ne']
    ring
  rw [hmode]
  linear_combination f t * Real.cos_sq_add_sin_sq (ω * t)

/-- For $\omega > 0$ and $g \in L^2(0, T)$, `duhamelMode ω g` has weak derivative
`duhamelDeriv ω g` on $(0, T)$. -/
theorem hasWeakLineDerivOn_duhamelMode {T ω : ℝ} (hω : 0 < ω)
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (duhamelMode ω g) (duhamelDeriv ω g) 1 := by
  exact hasWeakLineDerivOn_duhamelMode_of_integrableOn hω (integrableOn_lp_Ioo g)

/-- For $\omega > 0$ and $g \in L^2(0, T)$, `duhamelDeriv ω g` has weak derivative
$t \mapsto -\omega^2 \, \mathrm{duhamelMode}(\omega, g, t) + g(t)$ on $(0, T)$. -/
theorem hasWeakLineDerivOn_duhamelDeriv {T ω : ℝ} (hω : 0 < ω)
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (duhamelDeriv ω g)
      (fun t ↦ -(ω ^ 2) * duhamelMode ω g t + g t) 1 := by
  exact hasWeakLineDerivOn_duhamelDeriv_of_integrableOn hω (integrableOn_lp_Ioo g)

/-- **Orthogonal rotation identity for Duhamel modes.** For $\omega > 0$,
$\mathrm{duhamelDeriv}(\omega, f, t)^2 + \omega^2 \, \mathrm{duhamelMode}(\omega, f, t)^2 =
\mathrm{duhamelCosInt}(\omega, f, t)^2 + \mathrm{duhamelSinInt}(\omega, f, t)^2$. -/
theorem duhamelDeriv_sq_add_mul_duhamelMode_sq {ω : ℝ} (hω : 0 < ω) (f : ℝ → ℝ) (t : ℝ) :
    (duhamelDeriv ω f t) ^ 2 + ω ^ 2 * (duhamelMode ω f t) ^ 2 =
      (duhamelCosInt ω f t) ^ 2 + (duhamelSinInt ω f t) ^ 2 := by
  have hmul : ω * duhamelMode ω f t =
      Real.sin (ω * t) * duhamelCosInt ω f t - Real.cos (ω * t) * duhamelSinInt ω f t := by
    rw [duhamelMode_def, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hω.ne',
      ← mul_assoc, mul_div_cancel₀ _ hω.ne']
  have hsq : ω ^ 2 * (duhamelMode ω f t) ^ 2 = (ω * duhamelMode ω f t) ^ 2 := by ring
  rw [hsq, hmul, duhamelDeriv_def]
  linear_combination ((duhamelCosInt ω f t) ^ 2 + (duhamelSinInt ω f t) ^ 2) *
    Real.cos_sq_add_sin_sq (ω * t)

private lemma integral_Ioo_lp_sq {T : ℝ} (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ∫ s in Ioo 0 T, (g s) ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp [sq]

private lemma sq_intervalIntegral_le_mul {h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : IntervalIntegrable (fun s ↦ (h s) ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (h s) ^ 2 := by
  have habs : |∫ s in (0 : ℝ)..t, h s| ≤
      Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, (h s) ^ 2) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hneg := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq ht (g := fun s ↦ -h s)
        (by simpa using hh)
      rw [intervalIntegral.integral_neg, sub_zero] at hneg
      simpa using neg_le_of_neg_le hneg
    · simpa [sub_zero] using TauCeti.integral_le_sqrt_mul_sqrt_integral_sq ht hh
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (h s) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  calc (∫ s in (0 : ℝ)..t, h s) ^ 2
      = |∫ s in (0 : ℝ)..t, h s| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, (h s) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = t * ∫ s in (0 : ℝ)..t, (h s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hnn]

/-- **Sharp pointwise energy bound for Duhamel modes.** For $\omega > 0$, $g \in L^2(0, T)$, and
$t \in [0, T]$,
$\mathrm{duhamelDeriv}(\omega, g, t)^2 + \omega^2 \, \mathrm{duhamelMode}(\omega, g, t)^2 \le
t \|g\|_{L^2(0, T)}^2$. -/
theorem duhamelDeriv_sq_add_mul_duhamelMode_sq_le {T ω : ℝ} (hω : 0 < ω)
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (duhamelDeriv ω g t) ^ 2 + ω ^ 2 * (duhamelMode ω g t) ^ 2 ≤ t * ‖g‖ ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hg_sq_Ioo : IntegrableOn (fun s ↦ (g s) ^ 2) (Ioo 0 T) volume := by
    rw [IntegrableOn]
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top
  have hg_sq : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hg_sq_Ioo
  have hg_sq_t : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 t :=
    hg_sq.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hcos_sq : IntervalIntegrable (fun s ↦ (Real.cos (ω * s) * g s) ^ 2) volume 0 t := by
    have heq : (fun s ↦ (Real.cos (ω * s) * g s) ^ 2) =
        fun s ↦ Real.cos (ω * s) ^ 2 * (g s) ^ 2 := by ext s; ring
    rw [heq]
    exact hg_sq_t.continuousOn_mul (by fun_prop)
  have hsin_sq : IntervalIntegrable (fun s ↦ (Real.sin (ω * s) * g s) ^ 2) volume 0 t := by
    have heq : (fun s ↦ (Real.sin (ω * s) * g s) ^ 2) =
        fun s ↦ Real.sin (ω * s) ^ 2 * (g s) ^ 2 := by ext s; ring
    rw [heq]
    exact hg_sq_t.continuousOn_mul (by fun_prop)
  rw [duhamelDeriv_sq_add_mul_duhamelMode_sq hω, duhamelCosInt_def, duhamelSinInt_def]
  calc (∫ s in (0 : ℝ)..t, Real.cos (ω * s) * g s) ^ 2 +
          (∫ s in (0 : ℝ)..t, Real.sin (ω * s) * g s) ^ 2
      ≤ t * (∫ s in (0 : ℝ)..t, (Real.cos (ω * s) * g s) ^ 2) +
          t * (∫ s in (0 : ℝ)..t, (Real.sin (ω * s) * g s) ^ 2) :=
        add_le_add (sq_intervalIntegral_le_mul ht.1 hcos_sq)
          (sq_intervalIntegral_le_mul ht.1 hsin_sq)
    _ = t * ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by
        rw [← mul_add, ← intervalIntegral.integral_add hcos_sq hsin_sq]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        linear_combination (g s) ^ 2 * Real.cos_sq_add_sin_sq (ω * s)
    _ ≤ t * ∫ s in (0 : ℝ)..T, (g s) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_sq) ht.1
    _ = t * ‖g‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo, integral_Ioo_lp_sq]

/-- **Integrated stability bound for Duhamel modes.** For $\omega > 0$, $0 \le T$, and
$g \in L^2(0, T)$,
$\int_0^T \mathrm{duhamelDeriv}(\omega, g, t)^2 \, \mathrm{d}t +
\omega^2 \int_0^T \mathrm{duhamelMode}(\omega, g, t)^2 \, \mathrm{d}t \le
\frac{T^2}{2} \|g\|_{L^2(0, T)}^2$. -/
theorem integral_duhamelDeriv_sq_add_mul_integral_duhamelMode_sq_le {T ω : ℝ}
    (hω : 0 < ω) (hT : 0 ≤ T) (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, (duhamelDeriv ω g t) ^ 2) +
      ω ^ 2 * (∫ t in Ioo 0 T, (duhamelMode ω g t) ^ 2) ≤ (T ^ 2 / 2) * ‖g‖ ^ 2 := by
  have hd_int : IntegrableOn (fun t ↦ (duhamelDeriv ω g t) ^ 2) (Ioo 0 T) volume :=
    (((continuousOn_duhamelDeriv_lp hT ω g).pow 2).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hm_int : IntegrableOn (fun t ↦ (duhamelMode ω g t) ^ 2) (Ioo 0 T) volume :=
    (((continuousOn_duhamelMode_lp hT ω g).pow 2).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hrhs_int : IntegrableOn (fun t ↦ t * ‖g‖ ^ 2) (Ioo 0 T) volume :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc (∫ t in Ioo 0 T, (duhamelDeriv ω g t) ^ 2) +
          ω ^ 2 * (∫ t in Ioo 0 T, (duhamelMode ω g t) ^ 2)
      = ∫ t in Ioo 0 T, ((duhamelDeriv ω g t) ^ 2 + ω ^ 2 * (duhamelMode ω g t) ^ 2) := by
        rw [← integral_const_mul, ← integral_add hd_int (hm_int.const_mul _)]
    _ ≤ ∫ t in Ioo 0 T, t * ‖g‖ ^ 2 :=
        setIntegral_mono_on (hd_int.add (hm_int.const_mul _)) hrhs_int measurableSet_Ioo
          fun t ht ↦ duhamelDeriv_sq_add_mul_duhamelMode_sq_le hω g (Ioo_subset_Icc_self ht)
    _ = (T ^ 2 / 2) * ‖g‖ ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
          intervalIntegral.integral_mul_const, integral_id]
        ring

/-- **Homogeneous 1D harmonic-oscillator uniqueness (primitive initial-value form).**
If $\kappa > 0$ and integrable functions $z, \mathrm{dz}$ on $(0, T)$ satisfy
$z(t) = \int_0^t \mathrm{dz}(s) \, \mathrm{d}s$ and
$\mathrm{dz}(t) = \int_0^t (-\kappa z(s)) \, \mathrm{d}s$ almost everywhere on $(0, T)$, then
$z = 0$ and $\mathrm{dz} = 0$ almost everywhere on $(0, T)$. -/
theorem harmonicOscillator_ae_eq_zero_of_primitive {T κ : ℝ} (hκ : 0 < κ) {z dz : ℝ → ℝ}
    (hz_int : IntegrableOn z (Ioo 0 T) volume) (hdz_int : IntegrableOn dz (Ioo 0 T) volume)
    (hz_prim : z =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in (0 : ℝ)..t, dz s)
    (hdz_prim : dz =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in (0 : ℝ)..t, (-κ * z s)) :
    z =ᵐ[volume.restrict (Ioo 0 T)] 0 ∧ dz =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rcases le_or_gt T 0 with hT0 | hT
  · have h0 : volume.restrict (Ioo 0 T) = 0 := by simp [Ioo_eq_empty_of_le hT0]
    exact ⟨by simp [h0, EventuallyEq], by simp [h0, EventuallyEq]⟩
  let Z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, dz s
  let DZ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (-κ * z s)
  have hZ_cont : ContinuousOn Z (Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hdz_int
      (left_mem_Icc.2 hT.le)
  have hDZ_cont : ContinuousOn DZ (Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (hz_int.const_mul (-κ)) (left_mem_Icc.2 hT.le)
  have hZ_eq : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t, DZ s := fun t ht ↦ by
    dsimp only [Z]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
      hdz_prim)
  have hDZ_eq : ∀ t ∈ Icc 0 T, DZ t = ∫ s in (0 : ℝ)..t, (-κ * Z s) := fun t ht ↦ by
    dsimp only [DZ]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hz_prim]
      with s hs
    rw [hs]
  obtain ⟨F₁, -, hF₁_deriv, hF₁_sub⟩ :=
    TauCeti.intervalIntegral.exists_continuous_primitive_Icc hDZ_cont
  obtain ⟨F₂, -, hF₂_deriv, hF₂_sub⟩ :=
    TauCeti.intervalIntegral.exists_continuous_primitive_Icc (continuousOn_const.mul hZ_cont)
  let Z₁ : ℝ → ℝ := fun t ↦ F₁ t - F₁ 0
  let DZ₁ : ℝ → ℝ := fun t ↦ F₂ t - F₂ 0
  have hZ₁_eq : ∀ t ∈ Icc 0 T, Z₁ t = Z t := fun t ht ↦
    (hF₁_sub 0 (left_mem_Icc.2 hT.le) t ht).trans (hZ_eq t ht).symm
  have hDZ₁_eq : ∀ t ∈ Icc 0 T, DZ₁ t = DZ t := fun t ht ↦
    (hF₂_sub 0 (left_mem_Icc.2 hT.le) t ht).trans (hDZ_eq t ht).symm
  let E : ℝ → ℝ := fun t ↦ (DZ₁ t) ^ 2 + κ * (Z₁ t) ^ 2
  have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivAt E 0 s := fun s hs ↦ by
    have hdZ₁ : HasDerivAt Z₁ (DZ s) s := by simpa [Z₁] using (hF₁_deriv s hs).sub_const (F₁ 0)
    have hdDZ₁ : HasDerivAt DZ₁ (-κ * Z s) s := by
      simpa [DZ₁] using (hF₂_deriv s hs).sub_const (F₂ 0)
    have hdE := (hdDZ₁.pow 2).add ((hdZ₁.pow 2).const_mul κ)
    convert hdE using 1
    rw [hZ₁_eq s hs, hDZ₁_eq s hs]
    ring
  have hzero : ∀ t ∈ Icc 0 T, Z t = 0 ∧ DZ t = 0 := fun t ht ↦ by
    have hEt : E t - E 0 = ∫ s in (0 : ℝ)..t, (0 : ℝ) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hE_deriv s (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)))
        intervalIntegrable_const).symm
    have hE0 : E 0 = 0 := by simp [E, Z₁, DZ₁]
    rw [hE0, sub_zero, intervalIntegral.integral_zero] at hEt
    dsimp only [E] at hEt
    rw [hZ₁_eq t ht, hDZ₁_eq t ht] at hEt
    have hZ_sq : (Z t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (DZ t), sq_nonneg (Z t)]
    have hDZ_sq : (DZ t) ^ 2 = 0 := by
      rw [hZ_sq, mul_zero, add_zero] at hEt
      exact hEt
    exact ⟨sq_eq_zero_iff.1 hZ_sq, sq_eq_zero_iff.1 hDZ_sq⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hz_prim] with t ht hzt
    exact hzt.trans (hzero t (Ioo_subset_Icc_self ht)).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hdz_prim] with t ht hdzt
    exact hdzt.trans (hzero t (Ioo_subset_Icc_self ht)).2

/-- **Homogeneous 1D harmonic-oscillator uniqueness (variational terminal-test form).** For $T > 0$,
$\kappa > 0$, and $z, \mathrm{dz} \in L^2(0, T)$ satisfying $z(t) = \int_0^t \mathrm{dz}(s) \,
\mathrm{d}s$ almost everywhere on $(0, T)$, if
$\int_0^T (-\mathrm{dz}(t) \eta'(t) + \kappa z(t) \eta(t)) \, \mathrm{d}t = 0$ holds for every
$\eta \in C^1(\mathbb{R})$ with $\eta(T) = 0$, then $z = 0$ and $\mathrm{dz} = 0$ almost everywhere
on $(0, T)$. -/
theorem harmonicOscillator_ae_eq_zero_of_variational {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {z dz : ℝ → ℝ} (hz : MemLp z 2 (volume.restrict (Ioo 0 T)))
    (hdz : MemLp dz 2 (volume.restrict (Ioo 0 T)))
    (hz_prim : z =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in (0 : ℝ)..t, dz s)
    (hvar : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η T = 0 →
      ∫ t in Ioo 0 T, (-dz t * deriv η t + κ * z t * η t) = 0) :
    z =ᵐ[volume.restrict (Ioo 0 T)] 0 ∧ dz =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hz_int : IntegrableOn z (Ioo 0 T) volume := hz.integrable one_le_two
  have hdz_int : IntegrableOn dz (Ioo 0 T) volume := hdz.integrable one_le_two
  have hkz_int : IntegrableOn (fun t ↦ -κ * z t) (Ioo 0 T) volume := hz_int.const_mul (-κ)
  have hdz_weak : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ dz (fun t ↦ -κ * z t) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hdz_int.locallyIntegrableOn, hkz_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hφT : (φ : ℝ → ℝ) T = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (by simp : T ∉ Ioo 0 T) (φ.tsupport_subset h)
    have hint1 : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • dz t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hdz_int.locallyIntegrableOn φ 1
    have hint2 : Integrable (fun t ↦ (φ : ℝ → ℝ) t • (-κ * z t)) volume :=
      φ.integrable_smul hkz_int.locallyIntegrableOn
    have hv := hvar φ hφ1 hφT
    have hrew : (fun t ↦ -dz t * deriv (φ : ℝ → ℝ) t + κ * z t * (φ : ℝ → ℝ) t) =
        fun t ↦ -(lineDeriv ℝ (φ : ℝ → ℝ) t 1 • dz t + (φ : ℝ → ℝ) t • (-κ * z t)) := by
      ext t
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) t 1 = deriv (φ : ℝ → ℝ) t := by simp
      rw [hld, smul_eq_mul, smul_eq_mul]
      ring
    have hset1 : ∫ t in Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • dz t =
        ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • dz t :=
      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) φ 1
    have hset2 : ∫ t in Ioo 0 T, (φ : ℝ → ℝ) t • (-κ * z t) =
        ∫ t, (φ : ℝ → ℝ) t • (-κ * z t) :=
      setIntegral_smul_eq_integral_smul (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) φ
    rw [hrew, integral_neg, integral_add hint1.integrableOn hint2.integrableOn, hset1, hset2] at hv
    linarith
  obtain ⟨c, hc⟩ := hdz_weak.exists_ae_eq_add_intervalIntegral_left hkz_int
  let DZ : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, (-κ * z s)
  have hDZ_cont : ContinuousOn DZ (Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hkz_int
        (left_mem_Icc.2 hT.le))
  let η : ℝ → ℝ := fun t ↦ T - t
  have hη : ContDiff ℝ 1 η := contDiff_const.sub contDiff_id
  have hη_deriv : ∀ t, deriv η t = -1 := fun t ↦ deriv_const_sub_id T
  have hibp := hdz_weak.integral_deriv_smul_eq_sub hkz_int hDZ_cont hc hT.le hη
  have hL : ∫ t in (0 : ℝ)..T, deriv η t • DZ t = ∫ t in Ioo 0 T, (-dz t) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hc] with t ht
    change deriv η t * (c + ∫ s in (0 : ℝ)..t, (-κ * z s)) = -dz t
    rw [hη_deriv t, ← ht]
    ring
  have hR : ∫ t in (0 : ℝ)..T, η t • (-κ * z t) = ∫ t in Ioo 0 T, (-κ * z t * η t) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change η t * (-κ * z t) = -κ * z t * η t
    ring
  have hDZ0 : DZ 0 = c := by simp [DZ]
  have hηT : η T = 0 := sub_self T
  have hη0 : η 0 = T := sub_zero T
  rw [hL, hR, hηT, hη0, hDZ0, zero_smul, zero_sub, smul_eq_mul] at hibp
  have hvη := hvar η hη hηT
  have hint_kzη : IntegrableOn (fun t ↦ κ * z t * η t) (Ioo 0 T) volume := by
    have heq : (fun t ↦ κ * z t * η t) = fun t ↦ η t * (κ * z t) := by ext t; ring
    rw [heq]
    refine (hz_int.const_mul κ).bdd_mul (c := T) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, show η t = T - t from rfl, abs_of_pos (sub_pos.2 ht.2)]
    linarith [ht.1]
  have hvη' : (∫ t in Ioo 0 T, dz t) + ∫ t in Ioo 0 T, κ * z t * η t = 0 := by
    rw [← integral_add hdz_int hint_kzη]
    have heq : (fun t ↦ dz t + κ * z t * η t) =
        fun t ↦ -dz t * deriv η t + κ * z t * η t := by
      ext t; rw [hη_deriv t]; ring
    rw [heq]
    exact hvη
  have hneg_dz : ∫ t in Ioo 0 T, (-dz t) = -∫ t in Ioo 0 T, dz t := integral_neg _
  have hneg_kzη : ∫ t in Ioo 0 T, (-κ * z t * η t) = -∫ t in Ioo 0 T, κ * z t * η t := by
    have heq : (fun t ↦ -κ * z t * η t) = fun t ↦ -(κ * z t * η t) := by ext t; ring
    rw [heq, integral_neg]
  rw [hneg_dz, hneg_kzη, sub_neg_eq_add] at hibp
  have hTc : T * c = 0 := by linarith
  have hc0 : c = 0 := (mul_eq_zero.1 hTc).resolve_left hT.ne'
  refine harmonicOscillator_ae_eq_zero_of_primitive hκ hz_int hdz_int hz_prim ?_
  filter_upwards [hc] with t ht
  simpa [hc0] using ht

end DuhamelMode

/-! ### Part 2: Resonant Mode Calculus -/

section ResonantMode

/-- Resonant temporal mode $t \mapsto t \sin(\omega t)$ exhibiting linear amplitude growth under
harmonic forcing $2 \omega \cos(\omega t)$. -/
def resonantMode (ω t : ℝ) : ℝ :=
  t * Real.sin (ω * t)

theorem resonantMode_def (ω t : ℝ) : resonantMode ω t = t * Real.sin (ω * t) := by
  rfl

/-- `resonantMode ω` is $C^n$ on $\mathbb{R}$ for every smoothness order $n$. -/
theorem contDiff_resonantMode (ω : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (resonantMode ω) := by
  exact contDiff_id.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

@[simp]
theorem resonantMode_zero (ω : ℝ) : resonantMode ω 0 = 0 := by
  simp [resonantMode_def]

private lemma hasDerivAt_of_eq {F G : ℝ → ℝ} {f' g' t : ℝ} (hd : HasDerivAt G g' t)
    (hFG : ∀ x, F x = G x) (hfg : g' = f') : HasDerivAt F f' t := by
  rw [funext hFG, ← hfg]
  exact hd

private lemma hasDerivAt_resonantMode (ω t : ℝ) :
    HasDerivAt (resonantMode ω) (Real.sin (ω * t) + ω * t * Real.cos (ω * t)) t := by
  refine hasDerivAt_of_eq ((hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul ω).sin))
    (fun _ ↦ rfl) ?_
  simp only [id_eq]
  ring

/-- First derivative of `resonantMode ω`: $\frac{\mathrm{d}}{\mathrm{d}t}(t \sin(\omega t)) =
\sin(\omega t) + \omega t \cos(\omega t)$. -/
theorem deriv_resonantMode (ω t : ℝ) :
    deriv (resonantMode ω) t = Real.sin (ω * t) + ω * t * Real.cos (ω * t) := by
  exact (hasDerivAt_resonantMode ω t).deriv

@[simp]
theorem deriv_resonantMode_zero (ω : ℝ) : deriv (resonantMode ω) 0 = 0 := by
  simp [deriv_resonantMode]

/-- Second derivative of `resonantMode ω`:
$\frac{\mathrm{d}^2}{\mathrm{d}t^2}(t \sin(\omega t)) =
2 \omega \cos(\omega t) - \omega^2 t \sin(\omega t)$. -/
theorem deriv_deriv_resonantMode (ω t : ℝ) :
    deriv (deriv (resonantMode ω)) t =
      2 * ω * Real.cos (ω * t) - ω ^ 2 * t * Real.sin (ω * t) := by
  rw [funext (deriv_resonantMode ω)]
  have hd : HasDerivAt (fun x ↦ Real.sin (ω * x) + ω * x * Real.cos (ω * x))
      (2 * ω * Real.cos (ω * t) - ω ^ 2 * t * Real.sin (ω * t)) t := by
    refine hasDerivAt_of_eq
      ((((hasDerivAt_id t).const_mul ω).sin).add
        (((hasDerivAt_id t).const_mul ω).mul (((hasDerivAt_id t).const_mul ω).cos)))
      (fun _ ↦ rfl) ?_
    simp only [id_eq]
    ring
  exact hd.deriv

/-- Harmonic-oscillator forcing identity for `resonantMode ω`:
$z''(t) + \omega^2 z(t) = 2 \omega \cos(\omega t)$. -/
theorem deriv_deriv_resonantMode_add_sq_mul (ω t : ℝ) :
    deriv (deriv (resonantMode ω)) t + ω ^ 2 * resonantMode ω t = 2 * ω * Real.cos (ω * t) := by
  rw [deriv_deriv_resonantMode, resonantMode_def]
  ring

/-- **Energy growth lower bound for `resonantMode ω`.** For $0 \le T$,
$\frac{T^3}{6} \omega^2 - T \le \int_0^T (z'(t)^2 + \omega^2 z(t)^2) \, \mathrm{d}t$. -/
theorem le_integral_deriv_resonantMode_sq_add_mul_sq {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) :
    T ^ 3 / 6 * ω ^ 2 - T ≤
      ∫ t in Ioo 0 T, ((deriv (resonantMode ω) t) ^ 2 + ω ^ 2 * (resonantMode ω t) ^ 2) := by
  have hpt : ∀ t : ℝ, (1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1 ≤
      (deriv (resonantMode ω) t) ^ 2 + ω ^ 2 * (resonantMode ω t) ^ 2 := fun t ↦ by
    rw [deriv_resonantMode, resonantMode_def]
    have hdiff : ((Real.sin (ω * t) + ω * t * Real.cos (ω * t)) ^ 2 +
          ω ^ 2 * (t * Real.sin (ω * t)) ^ 2) - ((1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) =
        (1 / 2 : ℝ) * (2 * Real.sin (ω * t) + ω * t * Real.cos (ω * t)) ^ 2 +
          (1 / 2 : ℝ) * (ω * t * Real.sin (ω * t)) ^ 2 + (Real.cos (ω * t)) ^ 2 := by
      linear_combination ((1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) * Real.sin_sq_add_cos_sq (ω * t)
    linarith [sq_nonneg (2 * Real.sin (ω * t) + ω * t * Real.cos (ω * t)),
      sq_nonneg (ω * t * Real.sin (ω * t)), sq_nonneg (Real.cos (ω * t))]
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) (Ioo 0 T) volume :=
    (((((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)).continuousOn
      ).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ (deriv (resonantMode ω) t) ^ 2 + ω ^ 2 * (resonantMode ω t) ^ 2)
      (Ioo 0 T) volume := by
    have hcd : Continuous (deriv (resonantMode ω)) := by
      rw [funext (deriv_resonantMode ω)]; fun_prop
    have hcm : Continuous (resonantMode ω) := (contDiff_resonantMode ω (n := 0)).continuous
    exact ((((hcd.pow 2).add (continuous_const.mul (hcm.pow 2))).continuousOn
      ).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hF : ∀ t : ℝ, HasDerivAt (fun s ↦ s ^ 3 / 6 * ω ^ 2 - s)
      ((1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) t := fun t ↦ by
    refine hasDerivAt_of_eq (((((hasDerivAt_id t).pow 3).div_const 6).mul_const (ω ^ 2)).sub
      (hasDerivAt_id t)) (fun _ ↦ rfl) ?_
    simp only [id_eq]
    push_cast
    ring
  calc T ^ 3 / 6 * ω ^ 2 - T
      = ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
          (Continuous.intervalIntegrable (by fun_prop) 0 T)]
        ring
    _ = ∫ t in Ioo 0 T, ((1 / 2 : ℝ) * ω ^ 2 * t ^ 2 - 1) := by
        rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ t in Ioo 0 T, ((deriv (resonantMode ω) t) ^ 2 + ω ^ 2 * (resonantMode ω t) ^ 2) :=
        setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo fun t _ ↦ hpt t

end ResonantMode

/-! ### Part 3: Zank's Counterexample Mode, Exact Integral Identities, and Weyl Series -/

section ZankMode

/-- Zank's temporal Fourier mode $v_\mu(t) = \int_0^t s \sin(\sqrt{\mu} \, s) \, \mathrm{d}s$
used to construct a wave solution in $H^1_{0;0,}(Q;\square) \setminus H^2(0, T; L^2(\Omega))$. -/
def zankMode (μ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, s * Real.sin (Real.sqrt μ * s)

theorem zankMode_def (μ t : ℝ) :
    zankMode μ t = ∫ s in (0 : ℝ)..t, s * Real.sin (Real.sqrt μ * s) := by
  rfl

@[simp]
theorem zankMode_zero (μ : ℝ) : zankMode μ 0 = 0 := by
  simp [zankMode_def]

private lemma hasDerivAt_zankMode (μ t : ℝ) :
    HasDerivAt (zankMode μ) (t * Real.sin (Real.sqrt μ * t)) t := by
  have hc : Continuous (fun s : ℝ ↦ s * Real.sin (Real.sqrt μ * s)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Closed-form trigonometric evaluation of `zankMode μ t` for $\mu > 0$:
$v_\mu(t) = \frac{\sin(\sqrt{\mu} \, t)}{\mu} - \frac{t \cos(\sqrt{\mu} \, t)}{\sqrt{\mu}}$. -/
theorem zankMode_eq {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    zankMode μ t =
      Real.sin (Real.sqrt μ * t) / μ - t * Real.cos (Real.sqrt μ * t) / Real.sqrt μ := by
  set ω := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hμ_eq : μ = ω ^ 2 := (Real.sq_sqrt hμ.le).symm
  let F : ℝ → ℝ := fun s ↦ Real.sin (ω * s) / μ - s * Real.cos (ω * s) / ω
  have hF : ∀ s : ℝ, HasDerivAt F (s * Real.sin (ω * s)) s := fun s ↦ by
    have hd1 := (((hasDerivAt_id s).const_mul ω).sin).div_const μ
    have hd2 := ((hasDerivAt_id s).mul (((hasDerivAt_id s).const_mul ω).cos)).div_const ω
    refine hasDerivAt_of_eq (hd1.sub hd2) (fun _ ↦ rfl) ?_
    simp only [id_eq]
    rw [hμ_eq]
    field_simp [hω.ne']
    ring
  have hc : Continuous (fun s : ℝ ↦ s * Real.sin (ω * s)) := by fun_prop
  rw [zankMode_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    (hc.intervalIntegrable 0 t)]
  simp [F]

/-- First derivative of `zankMode μ`: $v_\mu'(t) = t \sin(\sqrt{\mu} \, t)$. -/
theorem deriv_zankMode (μ t : ℝ) :
    deriv (zankMode μ) t = t * Real.sin (Real.sqrt μ * t) := by
  exact (hasDerivAt_zankMode μ t).deriv

@[simp]
theorem deriv_zankMode_zero (μ : ℝ) : deriv (zankMode μ) 0 = 0 := by
  simp [deriv_zankMode]

/-- `zankMode μ` is $C^n$ on $\mathbb{R}$ for every smoothness order $n$ (including $C^\infty$ and
$C^\omega$). -/
theorem contDiff_zankMode (μ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (zankMode μ) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · have h0 : zankMode μ = fun _ ↦ 0 := by
      ext t
      rw [zankMode_def, Real.sqrt_eq_zero_of_nonpos hμ]
      simp
    rw [h0]
    exact contDiff_const
  · rw [funext (zankMode_eq hμ)]
    exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const μ).sub
      ((contDiff_id.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const
        (Real.sqrt μ))

/-- Second derivative of `zankMode μ`:
$v_\mu''(t) = \sin(\sqrt{\mu} \, t) + \sqrt{\mu} \, t \cos(\sqrt{\mu} \, t)$. -/
theorem deriv_deriv_zankMode (μ t : ℝ) :
    deriv (deriv (zankMode μ)) t =
      Real.sin (Real.sqrt μ * t) + Real.sqrt μ * t * Real.cos (Real.sqrt μ * t) := by
  have heq : deriv (zankMode μ) = resonantMode (Real.sqrt μ) := funext (deriv_zankMode μ)
  rw [heq, deriv_resonantMode]

/-- Wave-ODE identity for `zankMode μ` ($\mu > 0$):
$v_\mu''(t) + \mu v_\mu(t) = 2 \sin(\sqrt{\mu} \, t)$. -/
theorem deriv_deriv_zankMode_add_mul {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    deriv (deriv (zankMode μ)) t + μ * zankMode μ t = 2 * Real.sin (Real.sqrt μ * t) := by
  have hω : (Real.sqrt μ) ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  rw [deriv_deriv_zankMode, zankMode_eq hμ, mul_sub, mul_div_cancel₀ _ hμ.ne']
  have hcos : μ * (t * Real.cos (Real.sqrt μ * t) / Real.sqrt μ) =
      Real.sqrt μ * t * Real.cos (Real.sqrt μ * t) := by
    nth_rw 1 [← hsq]
    field_simp [hω]
  rw [hcos]
  ring

private lemma hasDerivAt_sin_two_mul_const (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (2 * s * ω)) (2 * ω * Real.cos (2 * t * ω)) t := by
  refine hasDerivAt_of_eq (((hasDerivAt_id t).const_mul (2 * ω)).sin)
    (fun s ↦ by simp only [id_eq]; ring_nf) ?_
  simp only [id_eq, show 2 * ω * t = 2 * t * ω by ring]
  ring

private lemma hasDerivAt_cos_two_mul_const (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * s * ω)) (-(2 * ω * Real.sin (2 * t * ω))) t := by
  refine hasDerivAt_of_eq (((hasDerivAt_id t).const_mul (2 * ω)).cos)
    (fun s ↦ by simp only [id_eq]; ring_nf) ?_
  simp only [id_eq, show 2 * ω * t = 2 * t * ω by ring]
  ring

private lemma sin_two_mul_const_eq (ω t : ℝ) :
    Real.sin (2 * t * ω) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
  have h : 2 * t * ω = 2 * (ω * t) := by ring
  rw [h, Real.sin_two_mul]

private lemma cos_two_mul_const_eq (ω t : ℝ) :
    Real.cos (2 * t * ω) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
  have h : 2 * t * ω = 2 * (ω * t) := by ring
  rw [h, Real.cos_two_mul]

private lemma rpow_three_halves {μ : ℝ} (hμ : 0 < μ) :
    μ ^ (3 / 2 : ℝ) = μ * Real.sqrt μ := by
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hμ, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_five_halves {μ : ℝ} (hμ : 0 < μ) :
    μ ^ (5 / 2 : ℝ) = μ ^ 2 * Real.sqrt μ := by
  have hsplit : (5 / 2 : ℝ) = 2 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hμ, Real.rpow_two, Real.sqrt_eq_rpow]

/-- Exact $L^2(0, T)$ squared-norm formula for `zankMode μ` ($\mu > 0$, $0 \le T$), expressed in
polynomial and `Real.sqrt` denominators:
$\int_0^T v_\mu(t)^2 \, \mathrm{d}t = \frac{T^3}{6\mu} +
\frac{T^2 \sin(2 T \sqrt{\mu})}{4 \mu \sqrt{\mu}} + \frac{T}{2 \mu^2} -
\frac{5 \sin(2 T \sqrt{\mu})}{8 \mu^2 \sqrt{\mu}} +
\frac{3 T \cos(2 T \sqrt{\mu})}{4 \mu^2}$. -/
theorem integral_zankMode_sq {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (zankMode μ t) ^ 2 =
      T ^ 3 / (6 * μ) + T ^ 2 * Real.sin (2 * T * Real.sqrt μ) / (4 * (μ * Real.sqrt μ)) +
        T / (2 * μ ^ 2) - 5 * Real.sin (2 * T * Real.sqrt μ) / (8 * (μ ^ 2 * Real.sqrt μ)) +
        3 * T * Real.cos (2 * T * Real.sqrt μ) / (4 * μ ^ 2) := by
  set ω := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hμ_eq : μ = ω ^ 2 := (Real.sq_sqrt hμ.le).symm
  let F : ℝ → ℝ := fun t ↦
    t ^ 3 / (6 * μ) + t ^ 2 * Real.sin (2 * t * ω) / (4 * (μ * ω)) +
      t / (2 * μ ^ 2) - 5 * Real.sin (2 * t * ω) / (8 * (μ ^ 2 * ω)) +
      3 * t * Real.cos (2 * t * ω) / (4 * μ ^ 2)
  have hF : ∀ t : ℝ, HasDerivAt F ((zankMode μ t) ^ 2) t := fun t ↦ by
    have hd1 := ((hasDerivAt_id t).pow 3).div_const (6 * μ)
    have hd2 := (((hasDerivAt_id t).pow 2).mul (hasDerivAt_sin_two_mul_const ω t)).div_const
      (4 * (μ * ω))
    have hd3 := (hasDerivAt_id t).div_const (2 * μ ^ 2)
    have hd4 := ((hasDerivAt_sin_two_mul_const ω t).const_mul 5).div_const (8 * (μ ^ 2 * ω))
    have hd5 := (((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_cos_two_mul_const ω t)).div_const
      (4 * μ ^ 2)
    refine hasDerivAt_of_eq ((((hd1.add hd2).add hd3).sub hd4).add hd5) (fun _ ↦ rfl) ?_
    simp only [id_eq, Pi.pow_apply]
    push_cast
    rw [zankMode_eq hμ t, sin_two_mul_const_eq ω t, cos_two_mul_const_eq ω t]
    simp only [← show ω = Real.sqrt μ from rfl]
    rw [hμ_eq]
    field_simp [hω.ne']
    ring_nf; simp only [Real.sin_sq]; ring
  have hc : Continuous (fun t : ℝ ↦ (zankMode μ t) ^ 2) :=
    ((contDiff_zankMode μ (n := 0)).continuous).pow 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hc.intervalIntegrable 0 T)]
  simp [F]

/-- Exact $L^2(0, T)$ squared-norm formula for `zankMode μ` ($\mu > 0$, $0 \le T$) in fractional
power (`rpow`) form with $\mu^{3/2}$ and $\mu^{5/2}$. -/
theorem integral_zankMode_sq_rpow {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (zankMode μ t) ^ 2 =
      T ^ 3 / (6 * μ) + T ^ 2 * Real.sin (2 * T * Real.sqrt μ) / (4 * μ ^ (3 / 2 : ℝ)) +
        T / (2 * μ ^ 2) - 5 * Real.sin (2 * T * Real.sqrt μ) / (8 * μ ^ (5 / 2 : ℝ)) +
        3 * T * Real.cos (2 * T * Real.sqrt μ) / (4 * μ ^ 2) := by
  rw [rpow_three_halves hμ, rpow_five_halves hμ, integral_zankMode_sq hμ hT]

/-- Exact $L^2(0, T)$ squared-norm formula for `deriv (zankMode μ)` ($\mu > 0$, $0 \le T$),
expressed with $\mu \sqrt{\mu}$:
$\int_0^T v_\mu'(t)^2 \, \mathrm{d}t = -\frac{T^2 \sin(2 T \sqrt{\mu})}{4 \sqrt{\mu}} +
\frac{\sin(2 T \sqrt{\mu})}{8 \mu \sqrt{\mu}} - \frac{T \cos(2 T \sqrt{\mu})}{4 \mu} +
\frac{T^3}{6}$. -/
theorem integral_deriv_zankMode_sq {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (deriv (zankMode μ) t) ^ 2 =
      -T ^ 2 * Real.sin (2 * T * Real.sqrt μ) / (4 * Real.sqrt μ) +
        Real.sin (2 * T * Real.sqrt μ) / (8 * (μ * Real.sqrt μ)) -
        T * Real.cos (2 * T * Real.sqrt μ) / (4 * μ) + T ^ 3 / 6 := by
  set ω := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hμ_eq : μ = ω ^ 2 := (Real.sq_sqrt hμ.le).symm
  let F : ℝ → ℝ := fun t ↦
    -t ^ 2 * Real.sin (2 * t * ω) / (4 * ω) +
      Real.sin (2 * t * ω) / (8 * (μ * ω)) -
      t * Real.cos (2 * t * ω) / (4 * μ) + t ^ 3 / 6
  have hF : ∀ t : ℝ, HasDerivAt F ((deriv (zankMode μ) t) ^ 2) t := fun t ↦ by
    have hd1 := ((((hasDerivAt_id t).pow 2).neg).mul (hasDerivAt_sin_two_mul_const ω t)).div_const
      (4 * ω)
    have hd2 := (hasDerivAt_sin_two_mul_const ω t).div_const (8 * (μ * ω))
    have hd3 := ((hasDerivAt_id t).mul (hasDerivAt_cos_two_mul_const ω t)).div_const (4 * μ)
    have hd4 := ((hasDerivAt_id t).pow 3).div_const 6
    refine hasDerivAt_of_eq (((hd1.add hd2).sub hd3).add hd4) (fun _ ↦ rfl) ?_
    simp only [id_eq, Pi.neg_apply, Pi.pow_apply]
    push_cast
    rw [deriv_zankMode, sin_two_mul_const_eq ω t, cos_two_mul_const_eq ω t]
    simp only [← show ω = Real.sqrt μ from rfl]
    rw [hμ_eq]
    field_simp [hω.ne']
    ring_nf; simp only [Real.sin_sq]; ring
  have hc : Continuous (fun t : ℝ ↦ (deriv (zankMode μ) t) ^ 2) := by
    rw [funext (deriv_zankMode μ)]; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hc.intervalIntegrable 0 T)]
  simp [F]

/-- Exact $L^2(0, T)$ squared-norm formula for `deriv (zankMode μ)` ($\mu > 0$, $0 \le T$) in
fractional power (`rpow`) form with $\mu^{3/2}$. -/
theorem integral_deriv_zankMode_sq_rpow {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (deriv (zankMode μ) t) ^ 2 =
      -T ^ 2 * Real.sin (2 * T * Real.sqrt μ) / (4 * Real.sqrt μ) +
        Real.sin (2 * T * Real.sqrt μ) / (8 * μ ^ (3 / 2 : ℝ)) -
        T * Real.cos (2 * T * Real.sqrt μ) / (4 * μ) + T ^ 3 / 6 := by
  rw [rpow_three_halves hμ, integral_deriv_zankMode_sq hμ hT]

/-- Exact $L^2(0, T)$ squared-norm formula for the modal wave forcing $2 \sin(\sqrt{\mu} \, t)$
($\mu > 0$, $0 \le T$):
$\int_0^T (2 \sin(\sqrt{\mu} \, t))^2 \, \mathrm{d}t =
2 T - \frac{\sin(2 T \sqrt{\mu})}{\sqrt{\mu}}$. -/
theorem integral_two_sin_sqrt_mul_sq {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (2 * Real.sin (Real.sqrt μ * t)) ^ 2 =
      2 * T - Real.sin (2 * T * Real.sqrt μ) / Real.sqrt μ := by
  set ω := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  let F : ℝ → ℝ := fun t ↦ 2 * t - Real.sin (2 * t * ω) / ω
  have hF : ∀ t : ℝ, HasDerivAt F ((2 * Real.sin (ω * t)) ^ 2) t := fun t ↦ by
    have hd := ((hasDerivAt_id t).const_mul 2).sub
      ((hasDerivAt_sin_two_mul_const ω t).div_const ω)
    refine hasDerivAt_of_eq hd (fun _ ↦ rfl) ?_
    rw [cos_two_mul_const_eq ω t, Real.cos_sq']
    field_simp [hω.ne']
    ring
  have hc : Continuous (fun t : ℝ ↦ (2 * Real.sin (ω * t)) ^ 2) := by fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hc.intervalIntegrable 0 T)]
  simp [F]

/-- Exact $L^2(0, T)$ squared-norm formula for `deriv (deriv (zankMode μ))` ($\mu > 0$, $0 \le T$):
$\int_0^T v_\mu''(t)^2 \, \mathrm{d}t = \frac{T^3 \mu}{6} +
\frac{1}{4} T^2 \sqrt{\mu} \sin(2 T \sqrt{\mu}) - \frac{\sin(2 T \sqrt{\mu})}{8 \sqrt{\mu}} -
\frac{1}{4} T \cos(2 T \sqrt{\mu}) + \frac{T}{2}$. -/
theorem integral_deriv_deriv_zankMode_sq {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, (deriv (deriv (zankMode μ)) t) ^ 2 =
      T ^ 3 * μ / 6 + (1 / 4) * T ^ 2 * Real.sqrt μ * Real.sin (2 * T * Real.sqrt μ) -
        Real.sin (2 * T * Real.sqrt μ) / (8 * Real.sqrt μ) -
        (1 / 4) * T * Real.cos (2 * T * Real.sqrt μ) + T / 2 := by
  set ω := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hμ_eq : μ = ω ^ 2 := (Real.sq_sqrt hμ.le).symm
  let F : ℝ → ℝ := fun t ↦
    t ^ 3 * μ / 6 + (1 / 4) * t ^ 2 * ω * Real.sin (2 * t * ω) -
      Real.sin (2 * t * ω) / (8 * ω) - (1 / 4) * t * Real.cos (2 * t * ω) + t / 2
  have hF : ∀ t : ℝ, HasDerivAt F ((deriv (deriv (zankMode μ)) t) ^ 2) t := fun t ↦ by
    have hd1 := (((hasDerivAt_id t).pow 3).mul_const μ).div_const 6
    have hd2 := ((((hasDerivAt_id t).pow 2).const_mul (1 / 4)).mul_const ω).mul
      (hasDerivAt_sin_two_mul_const ω t)
    have hd3 := (hasDerivAt_sin_two_mul_const ω t).div_const (8 * ω)
    have hd4 := (((hasDerivAt_id t).const_mul (1 / 4)).mul (hasDerivAt_cos_two_mul_const ω t))
    have hd5 := (hasDerivAt_id t).div_const 2
    refine hasDerivAt_of_eq ((((hd1.add hd2).sub hd3).sub hd4).add hd5) (fun _ ↦ rfl) ?_
    simp only [id_eq, Pi.pow_apply]
    push_cast
    rw [deriv_deriv_zankMode, sin_two_mul_const_eq ω t, cos_two_mul_const_eq ω t]
    simp only [← show ω = Real.sqrt μ from rfl]
    rw [hμ_eq]
    field_simp [hω.ne']
    ring_nf; simp only [Real.sin_sq]; ring
  have hc : Continuous (fun t : ℝ ↦ (deriv (deriv (zankMode μ)) t) ^ 2) := by
    rw [funext (deriv_deriv_zankMode μ)]; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hc.intervalIntegrable 0 T)]
  simp [F]

/-! #### Weyl-Weighted Series Summability and Divergence -/

private lemma pos_of_weyl_lower {d : ℕ} {μ : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
    (j : ℕ) : 0 < μ j := by
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos j)
  have hr : 0 < ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hj _
  linarith [(hweyl j).1, mul_pos hc₁ hr]

private lemma summable_weyl_weight {d : ℕ} [NeZero d] {μ : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    Summable fun j : ℕ ↦ (μ j) ^ (-(d : ℝ) / 2 - 1) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hexp_neg : -(d : ℝ) / 2 - 1 < 0 := by linarith
  have hp_lt : ((2 : ℝ) / (d : ℝ)) * (-(d : ℝ) / 2 - 1) < -1 := by
    have heq : ((2 : ℝ) / (d : ℝ)) * (-(d : ℝ) / 2 - 1) = -1 - 2 / (d : ℝ) := by
      field_simp [hd.ne']
    rw [heq]
    linarith [div_pos two_pos hd]
  have hpseries : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^
      (((2 : ℝ) / (d : ℝ)) * (-(d : ℝ) / 2 - 1))) :=
    (Real.summable_nat_rpow.2 hp_lt).comp_injective (add_left_injective 1)
  refine Summable.of_nonneg_of_le
    (fun j ↦ Real.rpow_nonneg (pos_of_weyl_lower hc₁ hweyl j).le _)
    (fun j ↦ ?_) (hpseries.mul_left (c₁ ^ (-(d : ℝ) / 2 - 1)))
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos j)
  have hr : 0 < ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hj _
  have hlow_pos : 0 < c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := mul_pos hc₁ hr
  calc (μ j) ^ (-(d : ℝ) / 2 - 1)
      ≤ (c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ^ (-(d : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hlow_pos (hweyl j).1 hexp_neg.le
    _ = c₁ ^ (-(d : ℝ) / 2 - 1) *
          ((j + 1 : ℕ) : ℝ) ^ (((2 : ℝ) / (d : ℝ)) * (-(d : ℝ) / 2 - 1)) := by
        rw [Real.mul_rpow hc₁.le hr.le, ← Real.rpow_mul hj.le]

private lemma summable_weyl_mul_of_bdd {d : ℕ} [NeZero d] {μ : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
    {A : ℕ → ℝ} {M : ℝ} (hA0 : ∀ j, 0 ≤ A j) (hAM : ∀ j, A j ≤ M) :
    Summable fun j : ℕ ↦ (μ j) ^ (-(d : ℝ) / 2 - 1) * A j := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (pos_of_weyl_lower hc₁ hweyl j).le _) (hA0 j))
    (fun j ↦ mul_le_mul_of_nonneg_left (hAM j)
      (Real.rpow_nonneg (pos_of_weyl_lower hc₁ hweyl j).le _))
    ((summable_weyl_weight hc₁ hweyl).mul_right M)

private lemma setIntegral_Ioo_le_mul_const {T M : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : Continuous f) (hbound : ∀ t ∈ Icc 0 T, f t ≤ M) :
    ∫ t in Ioo 0 T, f t ≤ T * M := by
  calc ∫ t in Ioo 0 T, f t
      = ∫ t in (0 : ℝ)..T, f t := by
        rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ _ in (0 : ℝ)..T, M :=
        intervalIntegral.integral_mono_on hT (hf.intervalIntegrable 0 T) intervalIntegrable_const
          hbound
    _ = T * M := by simp

/-- **Weyl $L^2(Q)$-series summability for Zank's Fourier mode.** Under two-sided Weyl bounds
$c_1 (j + 1)^{2/d} \le \mu_j \le c_2 (j + 1)^{2/d}$ with $d \ge 1$ and $c_1 > 0$,
$\sum_{j=0}^\infty \mu_j^{-d/2 - 1} \int_0^T v_{\mu_j}(t)^2 \, \mathrm{d}t < \infty$. -/
theorem summable_zankMode_l2_series {d : ℕ} [NeZero d] {T : ℝ} {μ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    Summable fun j ↦ (μ j) ^ (-(d : ℝ) / 2 - 1) * ∫ t in Ioo 0 T, (zankMode (μ j) t) ^ 2 := by
  rcases le_or_gt T 0 with hT0 | hT
  · simp [Ioo_eq_empty_of_le hT0]
  refine summable_weyl_mul_of_bdd hc₁ hweyl (M := T * (T ^ 2) ^ 2)
    (fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) fun j ↦ ?_
  refine setIntegral_Ioo_le_mul_const hT.le
    (((contDiff_zankMode (μ j) (n := 0)).continuous).pow 2) fun t ht ↦ ?_
  have hnorm : |zankMode (μ j) t| ≤ T ^ 2 := by
    rw [zankMode_def]
    have hint : IntervalIntegrable (fun s ↦ |s * Real.sin (Real.sqrt (μ j) * s)|) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    calc |∫ s in (0 : ℝ)..t, s * Real.sin (Real.sqrt (μ j) * s)|
        ≤ ∫ s in (0 : ℝ)..t, |s * Real.sin (Real.sqrt (μ j) * s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, T := by
          refine intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const fun s hs ↦ ?_
          rw [abs_mul]
          calc |s| * |Real.sin (Real.sqrt (μ j) * s)|
              ≤ |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg s)
            _ = s := by rw [mul_one, abs_of_nonneg hs.1]
            _ ≤ T := hs.2.trans ht.2
      _ = t * T := by simp
      _ ≤ T ^ 2 := by nlinarith [ht.2]
  calc (zankMode (μ j) t) ^ 2 = |zankMode (μ j) t| ^ 2 := (sq_abs _).symm
    _ ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2

/-- **Weyl $\partial_t$-series summability for Zank's Fourier mode.** Under two-sided Weyl bounds
$c_1 (j + 1)^{2/d} \le \mu_j \le c_2 (j + 1)^{2/d}$ with $d \ge 1$ and $c_1 > 0$,
$\sum_{j=0}^\infty \mu_j^{-d/2 - 1} \int_0^T v_{\mu_j}'(t)^2 \, \mathrm{d}t < \infty$. -/
theorem summable_deriv_zankMode_l2_series {d : ℕ} [NeZero d] {T : ℝ} {μ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    Summable fun j ↦
      (μ j) ^ (-(d : ℝ) / 2 - 1) * ∫ t in Ioo 0 T, (deriv (zankMode (μ j)) t) ^ 2 := by
  rcases le_or_gt T 0 with hT0 | hT
  · simp [Ioo_eq_empty_of_le hT0]
  refine summable_weyl_mul_of_bdd hc₁ hweyl (M := T * T ^ 2)
    (fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) fun j ↦ ?_
  have hc : Continuous (fun t : ℝ ↦ (deriv (zankMode (μ j)) t) ^ 2) := by
    rw [funext (deriv_zankMode (μ j))]; fun_prop
  refine setIntegral_Ioo_le_mul_const hT.le hc fun t ht ↦ ?_
  rw [deriv_zankMode, mul_pow]
  calc t ^ 2 * (Real.sin (Real.sqrt (μ j) * t)) ^ 2
      ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (sq_nonneg t)
    _ ≤ T ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ ht.1 ht.2 2

/-- **Weyl $\nabla_x$-series summability for Zank's Fourier mode.** Under two-sided Weyl bounds
$c_1 (j + 1)^{2/d} \le \mu_j \le c_2 (j + 1)^{2/d}$ with $d \ge 1$ and $c_1 > 0$,
$\sum_{j=0}^\infty \mu_j^{-d/2 - 1} (\mu_j \int_0^T v_{\mu_j}(t)^2 \, \mathrm{d}t) < \infty$. -/
theorem summable_grad_zankMode_l2_series {d : ℕ} [NeZero d] {T : ℝ} {μ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    Summable fun j ↦
      (μ j) ^ (-(d : ℝ) / 2 - 1) * (μ j * ∫ t in Ioo 0 T, (zankMode (μ j) t) ^ 2) := by
  rcases le_or_gt T 0 with hT0 | hT
  · simp [Ioo_eq_empty_of_le hT0]
  refine summable_weyl_mul_of_bdd hc₁ hweyl (M := T * (2 * T) ^ 2)
    (fun j ↦ mul_nonneg (pos_of_weyl_lower hc₁ hweyl j).le
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)) fun j ↦ ?_
  have hμj : 0 < μ j := pos_of_weyl_lower hc₁ hweyl j
  have hω : 0 < Real.sqrt (μ j) := Real.sqrt_pos.2 hμj
  rw [← integral_const_mul]
  refine setIntegral_Ioo_le_mul_const hT.le
    (continuous_const.mul (((contDiff_zankMode (μ j) (n := 0)).continuous).pow 2)) fun t ht ↦ ?_
  have hsq : μ j * (zankMode (μ j) t) ^ 2 = (Real.sqrt (μ j) * zankMode (μ j) t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμj.le]
  have habs : |Real.sqrt (μ j) * zankMode (μ j) t| ≤ 2 * T := by
    have hexp : Real.sqrt (μ j) * zankMode (μ j) t =
        Real.sin (Real.sqrt (μ j) * t) / Real.sqrt (μ j) -
          t * Real.cos (Real.sqrt (μ j) * t) := by
      rw [zankMode_eq hμj t]
      set ω := Real.sqrt (μ j)
      have hμ_eq : μ j = ω ^ 2 := (Real.sq_sqrt hμj.le).symm
      rw [hμ_eq]
      field_simp [hω.ne']
    rw [hexp]
    have h1 : |Real.sin (Real.sqrt (μ j) * t) / Real.sqrt (μ j)| ≤ T := by
      rw [abs_div, abs_of_pos hω, div_le_iff₀ hω]
      calc |Real.sin (Real.sqrt (μ j) * t)|
          ≤ |Real.sqrt (μ j) * t| := Real.abs_sin_le_abs
        _ = Real.sqrt (μ j) * t := abs_of_nonneg (mul_nonneg hω.le ht.1)
        _ ≤ T * Real.sqrt (μ j) := by nlinarith [ht.2, hω]
    have h2 : |t * Real.cos (Real.sqrt (μ j) * t)| ≤ T := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |Real.cos (Real.sqrt (μ j) * t)|
          ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) ht.1
        _ ≤ T := by linarith [ht.2]
    exact (abs_sub _ _).trans (by linarith)
  rw [hsq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- **Weyl $\square$-series summability for Zank's Fourier mode.** Under two-sided Weyl bounds
$c_1 (j + 1)^{2/d} \le \mu_j \le c_2 (j + 1)^{2/d}$ with $d \ge 1$ and $c_1 > 0$,
$\sum_{j=0}^\infty \mu_j^{-d/2 - 1} \int_0^T (2 \sin(\sqrt{\mu_j} \, t))^2 \, \mathrm{d}t <
\infty$. -/
theorem summable_waveOp_zankMode_l2_series {d : ℕ} [NeZero d] {T : ℝ} {μ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    Summable fun j ↦
      (μ j) ^ (-(d : ℝ) / 2 - 1) *
        ∫ t in Ioo 0 T, (2 * Real.sin (Real.sqrt (μ j) * t)) ^ 2 := by
  rcases le_or_gt T 0 with hT0 | hT
  · simp [Ioo_eq_empty_of_le hT0]
  refine summable_weyl_mul_of_bdd hc₁ hweyl (M := T * 4)
    (fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) fun j ↦ ?_
  refine setIntegral_Ioo_le_mul_const hT.le (by fun_prop) fun t _ ↦ ?_
  rw [mul_pow]
  have h1 : (Real.sin (Real.sqrt (μ j) * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  linarith

/-- **Weyl $\partial_{tt}$-series divergence for Zank's Fourier mode.** For $d \ge 1$, $T > 0$, and
any sequence $\mu_j$ satisfying $c_1 (j + 1)^{2/d} \le \mu_j \le c_2 (j + 1)^{2/d}$ with $c_1 > 0$,
the weighted second-derivative series
$\sum_{j=0}^\infty \mu_j^{-d/2 - 1} \int_0^T v_{\mu_j}''(t)^2 \, \mathrm{d}t$ is not summable. -/
theorem not_summable_secondDeriv_zankMode_l2_series {d : ℕ} [NeZero d] {T : ℝ} (hT : 0 < T)
    {μ : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hweyl : ∀ j : ℕ, c₁ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ μ j ∧
      μ j ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :
    ¬ Summable fun j ↦
      (μ j) ^ (-(d : ℝ) / 2 - 1) *
        ∫ t in Ioo 0 T, (deriv (deriv (zankMode (μ j))) t) ^ 2 := by
  intro hsum
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hμ_pos : ∀ j : ℕ, 0 < μ j := pos_of_weyl_lower hc₁ hweyl
  have hc₂ : 0 < c₂ := by
    have h0 := (hweyl 0).2
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one] at h0
    exact (hμ_pos 0).trans_le h0
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (((9 / T ^ 2) / c₁) ^ ((d : ℝ) / 2))
  have hlarge : ∀ j ≥ J₀, 9 / T ^ 2 ≤ μ j := fun j hj ↦ by
    have hbase_nn : 0 ≤ ((9 / T ^ 2) / c₁) ^ ((d : ℝ) / 2) :=
      Real.rpow_nonneg (by positivity) _
    have hj_ge : ((9 / T ^ 2) / c₁) ^ ((d : ℝ) / 2) ≤ ((j + 1 : ℕ) : ℝ) :=
      hJ₀.trans (by exact_mod_cast Nat.le_succ_of_le hj)
    have hrpow : (9 / T ^ 2) / c₁ ≤ ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      calc (9 / T ^ 2) / c₁
          = (((9 / T ^ 2) / c₁) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul (by positivity),
              show ((d : ℝ) / 2) * ((2 : ℝ) / (d : ℝ)) = 1 by field_simp [hd.ne'], Real.rpow_one]
        _ ≤ ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow hbase_nn hj_ge (by positivity)
    exact ((div_le_iff₀ hc₁).1 hrpow).trans (by rw [mul_comm]; exact (hweyl j).1)
  have hint_lower : ∀ j ≥ J₀,
      (T ^ 3 / 12) * μ j ≤ ∫ t in Ioo 0 T, (deriv (deriv (zankMode (μ j))) t) ^ 2 :=
    fun j hj ↦ by
    rw [integral_deriv_deriv_zankMode_sq (hμ_pos j) hT.le]
    set ω := Real.sqrt (μ j)
    have hω : 0 < ω := Real.sqrt_pos.2 (hμ_pos j)
    have hω_ge : 3 / T ≤ ω := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / T)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow]
      convert hlarge j hj using 1
      norm_num
    have h1 : |(1 / 4 : ℝ) * T ^ 2 * ω * Real.sin (2 * T * ω)| ≤ (1 / 4 : ℝ) * T ^ 2 * ω := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) * T ^ 2 * ω)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 : |Real.sin (2 * T * ω) / (8 * ω)| ≤ T / 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 8 * ω), div_le_iff₀ (by positivity)]
      calc |Real.sin (2 * T * ω)|
          ≤ |2 * T * ω| := Real.abs_sin_le_abs
        _ = 2 * T * ω := abs_of_nonneg (by positivity)
        _ = (T / 4) * (8 * ω) := by ring
    have h3 : |(1 / 4 : ℝ) * T * Real.cos (2 * T * ω)| ≤ T / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) * T)]
      calc (1 / 4 : ℝ) * T * |Real.cos (2 * T * ω)|
          ≤ (1 / 4 : ℝ) * T * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = T / 4 := by ring
    have hω_mul : (1 / 4 : ℝ) * T ^ 2 * ω ≤ (T ^ 3 / 12) * μ j := by
      have hmul : 3 * ω ≤ T * ω ^ 2 := by
        have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).1 hω_ge) hω.le
        linarith
      have hμ_sq : μ j = ω ^ 2 := (Real.sq_sqrt (hμ_pos j).le).symm
      rw [hμ_sq]
      nlinarith [sq_nonneg T]
    linarith [neg_abs_le ((1 / 4 : ℝ) * T ^ 2 * ω * Real.sin (2 * T * ω)),
      le_abs_self (Real.sin (2 * T * ω) / (8 * ω)),
      le_abs_self ((1 / 4 : ℝ) * T * Real.cos (2 * T * ω))]
  set C : ℝ := (T ^ 3 / 12) * c₂ ^ (-(d : ℝ) / 2)
  have hC_pos : 0 < C := mul_pos (by positivity) (Real.rpow_pos_of_pos hc₂ _)
  have hshift : Summable (fun k : ℕ ↦
      (μ (k + J₀)) ^ (-(d : ℝ) / 2 - 1) *
        ∫ t in Ioo 0 T, (deriv (deriv (zankMode (μ (k + J₀)))) t) ^ 2) :=
    (summable_nat_add_iff J₀).2 hsum
  have hdom : Summable (fun k : ℕ ↦ C * ((k + J₀ + 1 : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
    have hj_ge : J₀ ≤ k + J₀ := Nat.le_add_left J₀ k
    have hμk : 0 < μ (k + J₀) := hμ_pos (k + J₀)
    have hbase : (0 : ℝ) < ((k + J₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos (k + J₀))
    calc C * ((k + J₀ + 1 : ℕ) : ℝ)⁻¹
        = (T ^ 3 / 12) * (c₂ * ((k + J₀ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ^ (-(d : ℝ) / 2) := by
          dsimp only [C]
          rw [mul_assoc, Real.mul_rpow hc₂.le (Real.rpow_nonneg hbase.le _),
            ← Real.rpow_mul hbase.le,
            show ((2 : ℝ) / (d : ℝ)) * (-(d : ℝ) / 2) = -1 by field_simp [hd.ne'],
            Real.rpow_neg_one]
      _ ≤ (T ^ 3 / 12) * (μ (k + J₀)) ^ (-(d : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hμk (hweyl (k + J₀)).2 (by linarith)
      _ = (μ (k + J₀)) ^ (-(d : ℝ) / 2 - 1) * ((T ^ 3 / 12) * μ (k + J₀)) := by
          have hrp : (μ (k + J₀)) ^ (-(d : ℝ) / 2) =
              (μ (k + J₀)) ^ (-(d : ℝ) / 2 - 1) * μ (k + J₀) := by
            rw [← Real.rpow_add_one hμk.ne', show -(d : ℝ) / 2 - 1 + 1 = -(d : ℝ) / 2 by ring]
          rw [hrp]
          ring
      _ ≤ (μ (k + J₀)) ^ (-(d : ℝ) / 2 - 1) *
            ∫ t in Ioo 0 T, (deriv (deriv (zankMode (μ (k + J₀)))) t) ^ 2 :=
          mul_le_mul_of_nonneg_left (hint_lower (k + J₀) hj_ge) (Real.rpow_nonneg hμk.le _)
  have hinv : Summable (fun k : ℕ ↦ ((k + (J₀ + 1) : ℕ) : ℝ)⁻¹) := by
    have h := hdom.mul_left C⁻¹
    simpa [inv_mul_cancel_left₀ hC_pos.ne', Nat.add_assoc] using h
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (J₀ + 1)).1 hinv)

end ZankMode

end Papers.arxiv_2512_23807

end
