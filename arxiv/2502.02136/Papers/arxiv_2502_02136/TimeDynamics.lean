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
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Time-Dynamic Properties and Energy Estimate for the Fabry-Perot LLE

This module formalizes the mathematical properties of time-dependent solutions to the
Fabry-Perot Lugiato-Lefever equation (FP-LLE):

1. **Forward and backward electric field envelopes**: representation of $E_F(z, t)$ and $E_B(z, t)$
   via spatial Fourier coefficients $g_n(t)$ and mirror boundary identities at $z = 0$ and $z = L$.
2. **Spatial translation invariance**: invariance of the squared $L^2$ energy norm and of
   $2\pi$-periodic time-dynamic solutions under spatial shifts $\theta \mapsto \theta - c$.
3. **Spatial dilation symmetry in $\beta$**: sub-period energy identity on $[-\pi/p, \pi/p]$ and
   rescaling of $2\pi$-periodic solutions $\psi(\theta, t)$ to $(2\pi/p)$-periodic solutions
   $\varphi(\theta, t) = \psi(p\theta, t)$ with dispersion parameter $\beta / p^2$.
4. **Energy balance and exponential energy bound**: integration by parts for $2\pi$-periodic $C^2$
   functions, differentiation of the energy norm under the integral sign, the differential energy
   identity, and the exponential upper bound for all $T \ge 0$ and $\sigma \in \mathbb{R}$.

## Main declarations

- `forwardEnvelope`, `backwardEnvelope`: slowly varying forward and backward electric field
  envelopes in a Fabry-Perot cavity of length $L$.
- `forwardEnvelope_eq_fourierSeries`, `backwardEnvelope_eq_fourierSeries`: phase-shifted Fourier
  series identities for $E_F$ and $E_B$.
- `energyNormSq_translate`, `IsTimeDynamicLLE.translate`: spatial translation invariance of the
  energy norm and of time-dynamic LLE solutions.
- `integral_sq_norm_subperiod`, `IsTimeDynamicLLE.dilate`: sub-period integral identity and
  spatial dilation symmetry $(\beta, \psi) \mapsto (\beta / p^2, \psi(p \cdot, \cdot))$.
- `integral_second_deriv_mul_conj_periodic`: integration by parts identity
  $\int_{-\pi}^{\pi} u''(\theta)\overline{u(\theta)}\,d\theta =
  -\int_{-\pi}^{\pi} |u'(\theta)|^2\,d\theta$.
- `IsTimeDynamicLLE.energy_deriv_eq`: differential energy balance identity.
- `IsTimeDynamicLLE.energy_estimate`: exponential energy bound
  $\|\psi(\cdot, T)\|^2 \le e^{-T}\|\psi_0\|^2 + 2\pi F^2 (1 - e^{-T})$.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`),
  Equations `\eqref{eq:1131}`, `\eqref{eq:1124}`, `\eqref{eq:1115}`, `\eqref{eq:1232}`,
  `\eqref{eq:1124a}`, Section 2.1 (`\ref{sec:21}`), and Appendix A (`\ref{app:1124}`).
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory

/-! ### Forward and backward electric field envelopes -/

/-- The slowly varying forward electric field envelope
$E_F(z, t) = \sum_{n \in \mathbb{Z}} g_n(t) \exp\left(i \frac{\pi n}{L}(v_g t - z)\right)$
in a Fabry-Perot cavity of length $L$ with group velocity $v_g$. -/
@[expose] noncomputable def forwardEnvelope (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) : ℂ :=
  ∑' n : ℤ, g t n *
    Complex.exp (Complex.I * (Real.pi * (n : ℂ) / (L : ℂ)) * ((v_g * t - z : ℝ) : ℂ))

/-- The slowly varying backward electric field envelope
$E_B(z, t) = \sum_{n \in \mathbb{Z}} g_n(t) \exp\left(i \frac{\pi n}{L}(v_g t + z)\right)$
in a Fabry-Perot cavity of length $L$ with group velocity $v_g$. -/
@[expose] noncomputable def backwardEnvelope (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) : ℂ :=
  ∑' n : ℤ, g t n *
    Complex.exp (Complex.I * (Real.pi * (n : ℂ) / (L : ℂ)) * ((v_g * t + z : ℝ) : ℂ))

lemma forwardEnvelope_def (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) :
    forwardEnvelope g L v_g z t =
      ∑' n : ℤ, g t n *
        Complex.exp (Complex.I * (Real.pi * (n : ℂ) / (L : ℂ)) * ((v_g * t - z : ℝ) : ℂ)) := rfl

lemma backwardEnvelope_def (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) :
    backwardEnvelope g L v_g z t =
      ∑' n : ℤ, g t n *
        Complex.exp (Complex.I * (Real.pi * (n : ℂ) / (L : ℂ)) * ((v_g * t + z : ℝ) : ℂ)) := rfl

/-- The forward envelope $E_F(z, t)$ equals the spatial Fourier series
$\sum_{n \in \mathbb{Z}} g_n(t) e^{i n \theta}$ evaluated at the characteristic phase
$\theta = \frac{\pi}{L}(v_g t - z)$. -/
theorem forwardEnvelope_eq_fourierSeries (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) :
    forwardEnvelope g L v_g z t =
      ∑' n : ℤ, g t n *
        Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / L * (v_g * t - z) : ℝ) : ℂ)) := by
  simp only [forwardEnvelope_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]
  refine tsum_congr fun n ↦ ?_
  congr 2
  ring

/-- The backward envelope $E_B(z, t)$ equals the spatial Fourier series
$\sum_{n \in \mathbb{Z}} g_n(t) e^{i n \theta}$ evaluated at the characteristic phase
$\theta = \frac{\pi}{L}(v_g t + z)$. -/
theorem backwardEnvelope_eq_fourierSeries (g : ℝ → ℤ → ℂ) (L v_g z t : ℝ) :
    backwardEnvelope g L v_g z t =
      ∑' n : ℤ, g t n *
        Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / L * (v_g * t + z) : ℝ) : ℂ)) := by
  simp only [backwardEnvelope_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
  refine tsum_congr fun n ↦ ?_
  congr 2
  ring

/-- At the left mirror $z = 0$, the forward and backward envelopes coincide:
$E_F(0, t) = E_B(0, t)$. -/
theorem forwardEnvelope_zero_eq_backwardEnvelope_zero (g : ℝ → ℤ → ℂ) (L v_g t : ℝ) :
    forwardEnvelope g L v_g 0 t = backwardEnvelope g L v_g 0 t := by
  simp [forwardEnvelope_def, backwardEnvelope_def]

/-- At the right mirror $z = L$ (for $L > 0$), the forward and backward envelopes coincide:
$E_F(L, t) = E_B(L, t)$. -/
theorem forwardEnvelope_length_eq_backwardEnvelope_length (g : ℝ → ℤ → ℂ) {L : ℝ} (hL : 0 < L)
    (v_g t : ℝ) :
    forwardEnvelope g L v_g L t = backwardEnvelope g L v_g L t := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp only [forwardEnvelope_def, backwardEnvelope_def, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hexp :
      Complex.I * ((Real.pi : ℂ) * (n : ℂ) / (L : ℂ)) * ((v_g : ℂ) * (t : ℂ) - (L : ℂ)) =
        Complex.I * ((Real.pi : ℂ) * (n : ℂ) / (L : ℂ)) * ((v_g : ℂ) * (t : ℂ) + (L : ℂ)) +
          ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hLc]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Spatial translation invariance -/

/-- The squared $L^2$ energy norm on $[-\pi, \pi]$ of a $2\pi$-periodic function is invariant
under spatial translation $\theta \mapsto u(\theta - c)$. -/
theorem energyNormSq_translate {u : ℝ → ℂ} (hu : Function.Periodic u (2 * Real.pi)) (c : ℝ) :
    energyNormSq (fun θ ↦ u (θ - c)) = energyNormSq u := by
  simp only [energyNormSq_def]
  rw [intervalIntegral.integral_comp_sub_right (fun θ ↦ ‖u θ‖ ^ 2) c]
  have hf : Function.Periodic (fun θ ↦ ‖u θ‖ ^ 2) (2 * Real.pi) := fun θ ↦ by
    simp [hu θ]
  have h1 : Real.pi - c = (-Real.pi - c) + 2 * Real.pi := by ring
  have h2 : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [h1, hf.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi), ← h2]

private lemma deriv_comp_sub_const {u : ℝ → ℂ} (hdiff : Differentiable ℝ u) (c θ : ℝ) :
    deriv (fun x ↦ u (x - c)) θ = deriv u (θ - c) := by
  have hd := ((hdiff (θ - c)).hasDerivAt.scomp θ ((hasDerivAt_id θ).sub_const c)).deriv
  simpa only [Function.comp_def, id_eq, one_smul] using hd

/-- Equivariance of the spatial LLE operator under spatial translation for $2\pi$-periodic
$C^2$ functions. -/
theorem lleSpatialOperator_translate (β α σ F : ℝ) {u : ℝ → ℂ}
    (hu : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) (c θ : ℝ) :
    lleSpatialOperator β α σ F (fun ζ ↦ u (ζ - c)) θ = lleSpatialOperator β α σ F u (θ - c) := by
  have hd1 : Differentiable ℝ u := hreg.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv.mp hreg).2.2).differentiable one_ne_zero
  have hderiv1 : deriv (fun x ↦ u (x - c)) = fun x ↦ deriv u (x - c) :=
    funext (deriv_comp_sub_const hd1 c)
  have hderiv2 : deriv (deriv (fun x ↦ u (x - c))) θ = deriv (deriv u) (θ - c) := by
    rw [hderiv1]
    exact deriv_comp_sub_const hd2 c θ
  simp only [lleSpatialOperator_def, hderiv2, energyNormSq_translate hu c]

/-- Spatial translation invariance of time-dynamic solutions to the Fabry-Perot LLE:
if $\psi(\theta, t)$ is a $2\pi$-periodic solution with initial condition $\psi_0$, then for any
$c \in \mathbb{R}$, $(\theta, t) \mapsto \psi(\theta - c, t)$ is a $2\pi$-periodic solution with
initial condition $\theta \mapsto \psi_0(\theta - c)$. -/
theorem IsTimeDynamicLLE.translate {β α σ F : ℝ} {ψ₀ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : IsTimeDynamicLLE β α σ F ψ₀ ψ) (c : ℝ) :
    IsTimeDynamicLLE β α σ F (fun θ ↦ ψ₀ (θ - c)) (fun θ t ↦ ψ (θ - c) t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t θ
    have h := hψ.1 t (θ - c)
    simpa [sub_add_eq_add_sub] using h
  · intro t
    exact (hψ.2.1 t).comp (contDiff_id.sub contDiff_const)
  · intro θ
    exact hψ.2.2.1 (θ - c)
  · intro θ t
    rw [hψ.2.2.2.1 (θ - c) t, ← lleSpatialOperator_translate β α σ F (hψ.1 t) (hψ.2.1 t) c θ]
  · intro θ
    exact hψ.2.2.2.2 (θ - c)

/-! ### Spatial dilation symmetry in $\beta$ -/

/-- For any integer $p \ge 1$ and any $(2\pi / p)$-periodic continuous function
$\varphi : \mathbb{R} \to \mathbb{C}$,
$p \int_{-\pi/p}^{\pi/p} \|\varphi(\zeta)\|^2\, d\zeta =
\int_{-\pi}^{\pi} \|\varphi(\zeta)\|^2\, d\zeta$. -/
theorem integral_sq_norm_subperiod {p : ℕ} (hp : 1 ≤ p) {φ : ℝ → ℂ}
    (hφ : Function.Periodic φ (2 * Real.pi / (p : ℝ))) (hcont : Continuous φ) :
    (p : ℝ) * ∫ ζ in (-Real.pi / (p : ℝ))..(Real.pi / (p : ℝ)), ‖φ ζ‖ ^ 2 =
      energyNormSq φ := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ → ℝ := fun ζ ↦ ‖φ ζ‖ ^ 2
  have hf_per : Function.Periodic f (2 * Real.pi / (p : ℝ)) := fun ζ ↦ by
    simp [f, hφ ζ]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    ((continuous_norm.comp hcont).pow 2).intervalIntegrable a b
  have hsum := hf_per.intervalIntegral_add_zsmul_eq (p : ℤ) (-Real.pi) hf_int
  have hperiod_mul : -Real.pi + (p : ℤ) • (2 * Real.pi / (p : ℝ)) = Real.pi := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hp0]
    ring
  have hshift := hf_per.intervalIntegral_add_eq (-Real.pi) (-Real.pi / (p : ℝ))
  have hsub_end : -Real.pi / (p : ℝ) + 2 * Real.pi / (p : ℝ) = Real.pi / (p : ℝ) := by
    ring
  rw [hperiod_mul, hshift, hsub_end, zsmul_eq_mul, Int.cast_natCast] at hsum
  simpa [energyNormSq_def, f] using hsum.symm

/-- For $p \ge 1$ and a $2\pi$-periodic continuous function $u$, the dilated function
$\theta \mapsto u(p\theta)$ has the same squared $L^2$ energy norm on $[-\pi, \pi]$ as $u$. -/
theorem energyNormSq_dilate {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℂ}
    (hu : Function.Periodic u (2 * Real.pi)) (hcont : Continuous u) :
    energyNormSq (fun θ ↦ u ((p : ℝ) * θ)) = energyNormSq u := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ_per : Function.Periodic (fun θ ↦ u ((p : ℝ) * θ)) (2 * Real.pi / (p : ℝ)) := by
    intro θ
    have hmul : (p : ℝ) * (θ + 2 * Real.pi / (p : ℝ)) = (p : ℝ) * θ + 2 * Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hp0]
    simp [hmul, hu ((p : ℝ) * θ)]
  have hφ_cont : Continuous (fun θ ↦ u ((p : ℝ) * θ)) :=
    hcont.comp (continuous_const.mul continuous_id)
  rw [← integral_sq_norm_subperiod hp hφ_per hφ_cont]
  rw [intervalIntegral.integral_comp_mul_left (fun ζ ↦ ‖u ζ‖ ^ 2) hp0]
  have ha : (p : ℝ) * (-Real.pi / (p : ℝ)) = -Real.pi := by
    rw [mul_div_cancel₀ _ hp0]
  have hb : (p : ℝ) * (Real.pi / (p : ℝ)) = Real.pi := by
    rw [mul_div_cancel₀ _ hp0]
  rw [ha, hb, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul, energyNormSq_def]

private lemma deriv_comp_const_mul {u : ℝ → ℂ} (hdiff : Differentiable ℝ u) (a θ : ℝ) :
    deriv (fun x ↦ u (a * x)) θ = (a : ℂ) * deriv u (a * θ) := by
  have hd := ((hdiff (a * θ)).hasDerivAt.scomp θ ((hasDerivAt_id θ).const_mul a)).deriv
  simpa only [Function.comp_def, id_eq, mul_one, Complex.real_smul] using hd

/-- Transformation of the spatial LLE operator under dilation $\theta \mapsto p\theta$ and
dispersion rescaling $\beta \mapsto \beta / p^2$. -/
theorem lleSpatialOperator_dilate (β α σ F : ℝ) {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℂ}
    (hu : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) (θ : ℝ) :
    lleSpatialOperator (β / (p : ℝ) ^ 2) α σ F (fun ζ ↦ u ((p : ℝ) * ζ)) θ =
      lleSpatialOperator β α σ F u ((p : ℝ) * θ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpc0 : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  have hd1 : Differentiable ℝ u := hreg.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv.mp hreg).2.2).differentiable one_ne_zero
  have hderiv1 : deriv (fun x ↦ u ((p : ℝ) * x)) = fun x ↦ ((p : ℝ) : ℂ) * deriv u ((p : ℝ) * x) :=
    funext (deriv_comp_const_mul hd1 (p : ℝ))
  have hd_comp : Differentiable ℝ (fun x ↦ deriv u ((p : ℝ) * x)) := fun x ↦
    ((hd2 ((p : ℝ) * x)).hasDerivAt.scomp x ((hasDerivAt_id x).const_mul (p : ℝ))).differentiableAt
  have hderiv2 :
      deriv (deriv (fun x ↦ u ((p : ℝ) * x))) θ =
        ((p : ℝ) : ℂ) ^ 2 * deriv (deriv u) ((p : ℝ) * θ) := by
    rw [hderiv1, (((hd_comp θ).hasDerivAt.const_mul ((p : ℝ) : ℂ)).deriv),
      deriv_comp_const_mul hd2 (p : ℝ) θ]
    ring
  rw [lleSpatialOperator_def, lleSpatialOperator_def, hderiv2,
    energyNormSq_dilate hp hu hreg.continuous]
  push_cast
  have hdisp :
      -Complex.I * ((β : ℂ) / ((p : ℂ) ^ 2) / 2) * (((p : ℂ) ^ 2) * deriv (deriv u) ((p : ℝ) * θ)) =
        -Complex.I * ((β : ℂ) / 2) * deriv (deriv u) ((p : ℝ) * θ) := by
    have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpc0
    calc
      -Complex.I * ((β : ℂ) / ((p : ℂ) ^ 2) / 2) *
          (((p : ℂ) ^ 2) * deriv (deriv u) ((p : ℝ) * θ))
        = -Complex.I * ((β : ℂ) / 2) *
            (((p : ℂ) ^ 2) / ((p : ℂ) ^ 2)) * deriv (deriv u) ((p : ℝ) * θ) := by ring
      _ = -Complex.I * ((β : ℂ) / 2) * deriv (deriv u) ((p : ℝ) * θ) := by
        rw [div_self hp2, mul_one]
  rw [hdisp]

/-- Spatial dilation symmetry of time-dynamic FP-LLE solutions: for any integer $p \ge 1$, if
$\psi(\theta, t)$ is a $2\pi$-periodic solution with dispersion parameter $\beta$, then
$\varphi(\theta, t) = \psi(p\theta, t)$ is $(2\pi/p)$-periodic in $\theta$ and solves the
time-dynamic FP-LLE with dispersion parameter $\beta / p^2$. -/
theorem IsTimeDynamicLLE.dilate {β α σ F : ℝ} {ψ₀ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : IsTimeDynamicLLE β α σ F ψ₀ ψ) {p : ℕ} (hp : 1 ≤ p) :
    (∀ t : ℝ, Function.Periodic (fun θ ↦ ψ ((p : ℝ) * θ) t) (2 * Real.pi / (p : ℝ))) ∧
    IsTimeDynamicLLE (β / (p : ℝ) ^ 2) α σ F
      (fun θ ↦ ψ₀ ((p : ℝ) * θ)) (fun θ t ↦ ψ ((p : ℝ) * θ) t) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hper : ∀ t : ℝ, Function.Periodic (fun θ ↦ ψ ((p : ℝ) * θ) t) (2 * Real.pi / (p : ℝ)) := by
    intro t θ
    have hmul : (p : ℝ) * (θ + 2 * Real.pi / (p : ℝ)) = (p : ℝ) * θ + 2 * Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hp0]
    simp [hmul, hψ.1 t ((p : ℝ) * θ)]
  refine ⟨hper, ?_, ?_, ?_, ?_, ?_⟩
  · intro t θ
    dsimp only
    have hmul : (p : ℝ) * (θ + 2 * Real.pi) = (p : ℝ) * θ + (p : ℝ) * (2 * Real.pi) := by ring
    rw [hmul]
    exact (hψ.1 t).nat_mul p ((p : ℝ) * θ)
  · intro t
    exact (hψ.2.1 t).comp (contDiff_const.mul contDiff_id)
  · intro θ
    exact hψ.2.2.1 ((p : ℝ) * θ)
  · intro θ t
    rw [hψ.2.2.2.1 ((p : ℝ) * θ) t, ← lleSpatialOperator_dilate β α σ F hp (hψ.1 t) (hψ.2.1 t) θ]
  · intro θ
    exact hψ.2.2.2.2 ((p : ℝ) * θ)

/-! ### Appendix A: Energy balance and exponential energy estimate -/

/-- Integration by parts on $[-\pi, \pi]$ for $2\pi$-periodic $C^2$ functions:
$\int_{-\pi}^{\pi} u''(\theta) \overline{u(\theta)}\, d\theta =
-\int_{-\pi}^{\pi} |u'(\theta)|^2\, d\theta$. -/
theorem integral_second_deriv_mul_conj_periodic {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) :
    ∫ θ in (-Real.pi)..Real.pi, deriv (deriv u) θ * star (u θ) =
      -∫ θ in (-Real.pi)..Real.pi, ((‖deriv u θ‖ ^ 2 : ℝ) : ℂ) := by
  have hd1 : Differentiable ℝ u := hreg.differentiable two_ne_zero
  have hreg1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hreg).2.2
  have hd2 : Differentiable ℝ (deriv u) := hreg1.differentiable one_ne_zero
  have hconj_deriv : ∀ θ : ℝ, HasDerivAt (fun x ↦ star (u x)) (star (deriv u θ)) θ := fun θ ↦
    (hd1 θ).hasDerivAt.star
  have hstar_int : IntervalIntegrable (fun θ ↦ star (deriv u θ)) volume (-Real.pi) Real.pi :=
    (continuous_star.comp hreg1.continuous).intervalIntegrable _ _
  have hd2_int : IntervalIntegrable (deriv (deriv u)) volume (-Real.pi) Real.pi :=
    (contDiff_zero.mp (contDiff_succ_iff_deriv.mp hreg1).2.2).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hconj_deriv θ) (fun θ _ ↦ (hd2 θ).hasDerivAt) hstar_int hd2_int
  have hbc := periodic_boundary_values hper hd1
  rw [hbc.1, hbc.2, sub_self, zero_sub] at hibp
  have hcongr1 :
      (∫ θ in (-Real.pi)..Real.pi, deriv (deriv u) θ * star (u θ)) =
        ∫ θ in (-Real.pi)..Real.pi, star (u θ) * deriv (deriv u) θ :=
    intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  have hcongr2 :
      (∫ θ in (-Real.pi)..Real.pi, star (deriv u θ) * deriv u θ) =
        ∫ θ in (-Real.pi)..Real.pi, ((‖deriv u θ‖ ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hcongr1, hibp, hcongr2]

/-- Complex $L^2$ pairing of the spatial LLE operator against $\overline{u}$ for a
$2\pi$-periodic $C^2$ function $u$. -/
theorem integral_lleSpatialOperator_mul_conj (β α σ F : ℝ) {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) :
    (∫ θ in (-Real.pi)..Real.pi, lleSpatialOperator β α σ F u θ * star (u θ)) =
      Complex.I * ((β : ℂ) / 2) *
        (∫ θ in (-Real.pi)..Real.pi, ((‖deriv u θ‖ ^ 2 : ℝ) : ℂ)) -
      ((1 : ℂ) + Complex.I * (α : ℂ)) * ((energyNormSq u : ℝ) : ℂ) +
      Complex.I * (∫ θ in (-Real.pi)..Real.pi, ((‖u θ‖ ^ 4 : ℝ) : ℂ)) +
      Complex.I * ((σ / Real.pi * energyNormSq u ^ 2 : ℝ) : ℂ) +
      (F : ℂ) * ∫ θ in (-Real.pi)..Real.pi, star (u θ) := by
  have hreg1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hreg).2.2
  have hcont_u : Continuous u := hreg.continuous
  have hcont_d2 : Continuous (deriv (deriv u)) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp hreg1).2.2
  have h_int1 :
      IntervalIntegrable (fun θ ↦ deriv (deriv u) θ * star (u θ)) volume (-Real.pi) Real.pi :=
    (hcont_d2.mul (continuous_star.comp hcont_u)).intervalIntegrable _ _
  have h_int2 : IntervalIntegrable (fun θ ↦ u θ * star (u θ)) volume (-Real.pi) Real.pi :=
    (hcont_u.mul (continuous_star.comp hcont_u)).intervalIntegrable _ _
  have h_int3 : IntervalIntegrable (fun θ ↦ ((‖u θ‖ ^ 4 : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp ((continuous_norm.comp hcont_u).pow 4)).intervalIntegrable _ _
  have h_int4 : IntervalIntegrable (fun θ ↦ star (u θ)) volume (-Real.pi) Real.pi :=
    (continuous_star.comp hcont_u).intervalIntegrable _ _
  have h_expand :
      (fun θ ↦ lleSpatialOperator β α σ F u θ * star (u θ)) =
        fun θ ↦
          (-Complex.I * ((β : ℂ) / 2)) * (deriv (deriv u) θ * star (u θ)) -
          ((1 : ℂ) + Complex.I * (α : ℂ)) * (u θ * star (u θ)) +
          Complex.I * ((‖u θ‖ ^ 4 : ℝ) : ℂ) +
          (Complex.I * ((σ / Real.pi * energyNormSq u : ℝ) : ℂ)) * (u θ * star (u θ)) +
          (F : ℂ) * star (u θ) := by
    ext θ
    have hmul_conj : u θ * star (u θ) = ((‖u θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [lleSpatialOperator_def]
    calc
      (-Complex.I * ((β : ℂ) / 2) * deriv (deriv u) θ -
          ((1 : ℂ) + Complex.I * (α : ℂ)) * u θ +
          Complex.I * u θ *
            (((‖u θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq u : ℝ) : ℂ)) +
          (F : ℂ)) * star (u θ)
        = (-Complex.I * ((β : ℂ) / 2)) * (deriv (deriv u) θ * star (u θ)) -
            ((1 : ℂ) + Complex.I * (α : ℂ)) * (u θ * star (u θ)) +
            Complex.I * (u θ * star (u θ)) * ((‖u θ‖ ^ 2 : ℝ) : ℂ) +
            (Complex.I * ((σ / Real.pi * energyNormSq u : ℝ) : ℂ)) * (u θ * star (u θ)) +
            (F : ℂ) * star (u θ) := by ring
      _ = _ := by
        rw [hmul_conj]
        push_cast
        ring
  have h_u_star :
      (∫ θ in (-Real.pi)..Real.pi, u θ * star (u θ)) = ((energyNormSq u : ℝ) : ℂ) := by
    have hcongr :
        (∫ θ in (-Real.pi)..Real.pi, u θ * star (u θ)) =
          ∫ θ in (-Real.pi)..Real.pi, ((‖u θ‖ ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hcongr, intervalIntegral.integral_ofReal, energyNormSq_def]
  let g1 : ℝ → ℂ := fun θ ↦ (-Complex.I * ((β : ℂ) / 2)) * (deriv (deriv u) θ * star (u θ))
  let g2 : ℝ → ℂ := fun θ ↦
    ((1 : ℂ) + Complex.I * (α : ℂ) - Complex.I * ((σ / Real.pi * energyNormSq u : ℝ) : ℂ)) *
      (u θ * star (u θ))
  let g3 : ℝ → ℂ := fun θ ↦ Complex.I * ((‖u θ‖ ^ 4 : ℝ) : ℂ)
  let g4 : ℝ → ℂ := fun θ ↦ (F : ℂ) * star (u θ)
  have h_expand2 :
      (fun θ ↦ lleSpatialOperator β α σ F u θ * star (u θ)) =
        fun θ ↦ (g1 θ - g2 θ) + g3 θ + g4 θ := by
    ext θ
    rw [congr_fun h_expand θ]
    dsimp only [g1, g2, g3, g4]
    ring
  have hg1 : IntervalIntegrable g1 volume (-Real.pi) Real.pi := h_int1.const_mul _
  have hg2 : IntervalIntegrable g2 volume (-Real.pi) Real.pi := h_int2.const_mul _
  have hg3 : IntervalIntegrable g3 volume (-Real.pi) Real.pi := h_int3.const_mul _
  have hg4 : IntervalIntegrable g4 volume (-Real.pi) Real.pi := h_int4.const_mul _
  rw [h_expand2,
    intervalIntegral.integral_add ((hg1.sub hg2).add hg3) hg4,
    intervalIntegral.integral_add (hg1.sub hg2) hg3,
    intervalIntegral.integral_sub hg1 hg2]
  dsimp only [g1, g2, g3, g4]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_second_deriv_mul_conj_periodic hper hreg, h_u_star]
  push_cast
  ring

/-- Real part of the spatial LLE $L^2$ pairing:
$\mathrm{Re} \int_{-\pi}^{\pi} \mathcal{L}(\psi)(\theta)\overline{\psi(\theta)}\, d\theta =
-\|\psi\|^2 + F \int_{-\pi}^{\pi} \mathrm{Re}(\psi(\theta))\, d\theta$. -/
theorem re_integral_lleSpatialOperator_mul_conj (β α σ F : ℝ) {u : ℝ → ℂ}
    (hper : Function.Periodic u (2 * Real.pi)) (hreg : ContDiff ℝ 2 u) :
    (∫ θ in (-Real.pi)..Real.pi, lleSpatialOperator β α σ F u θ * star (u θ)).re =
      -energyNormSq u + F * ∫ θ in (-Real.pi)..Real.pi, (u θ).re := by
  rw [integral_lleSpatialOperator_mul_conj β α σ F hper hreg]
  have h1 :
      (∫ θ in (-Real.pi)..Real.pi, ((‖deriv u θ‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ θ in (-Real.pi)..Real.pi, ‖deriv u θ‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have h2 :
      (∫ θ in (-Real.pi)..Real.pi, ((‖u θ‖ ^ 4 : ℝ) : ℂ)) =
        ((∫ θ in (-Real.pi)..Real.pi, ‖u θ‖ ^ 4 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have h3 :
      (∫ θ in (-Real.pi)..Real.pi, star (u θ)).re =
        ∫ θ in (-Real.pi)..Real.pi, (u θ).re := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
      ((continuous_star.comp hreg.continuous).intervalIntegrable (-Real.pi) Real.pi)
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.star_def,
      Complex.conj_re] using hcomm.symm
  rw [h1, h2]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, zero_mul, sub_zero, one_mul, h3]
  ring

private lemma hasDerivAt_sq_norm {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2) (2 * (z' * star (z t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (z s).re) z'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun s ↦ (z s).im) z'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hsq : HasDerivAt (fun s ↦ (z s).re * (z s).re + (z s).im * (z s).im)
      ((z'.re * (z t).re + (z t).re * z'.re) + (z'.im * (z t).im + (z t).im * z'.im)) t :=
    (HasDerivAt.mul hre hre).add (HasDerivAt.mul him him)
  have heq : (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re * (z s).re + (z s).im * (z s).im := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  convert hsq using 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Differentiation under the integral sign for the squared $L^2$ energy norm of a jointly $C^1$
solution to the time-dynamic Fabry-Perot LLE. -/
theorem IsTimeDynamicLLE.hasDerivAt_energyNormSq {β α σ F : ℝ} {ψ₀ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : IsTimeDynamicLLE β α σ F ψ₀ ψ) (hsmooth : ContDiff ℝ 1 (Function.uncurry ψ)) (t : ℝ) :
    HasDerivAt (fun s ↦ energyNormSq (fun θ ↦ ψ θ s))
      (2 * ∫ θ in (-Real.pi)..Real.pi, (deriv (fun r ↦ ψ θ r) t * star (ψ θ t)).re) t := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F_int : ℝ → ℝ → ℝ := fun s θ ↦ ‖ψ θ s‖ ^ 2
  let F'_int : ℝ → ℝ → ℝ := fun s θ ↦ 2 * (deriv (fun r ↦ ψ θ r) s * star (ψ θ s)).re
  have h_deriv_eq : ∀ p : ℝ × ℝ,
      deriv (fun r ↦ ψ p.1 r) p.2 = fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
    intro ⟨θ, s⟩
    have hcomp : (fun r ↦ ψ θ r) = (Function.uncurry ψ) ∘ (fun r ↦ (θ, r)) := rfl
    have hline : HasDerivAt (fun r : ℝ ↦ (θ, r)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
    have hd := (hsmooth.differentiable one_ne_zero (θ, s)).hasFDerivAt.comp_hasDerivAt s hline
    rw [hcomp]
    exact hd.deriv
  have hF'_cont : Continuous (Function.uncurry F'_int) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ψ p.1 r) p.2) := by
      have h_eq : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ψ p.1 r) p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := funext h_deriv_eq
      rw [h_eq]
      exact (hsmooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ ↦ ψ p.1 p.2) :=
      hsmooth.continuous.comp (continuous_fst.prodMk continuous_snd)
    have h3 :
        Continuous (fun p : ℝ × ℝ ↦
          2 * (deriv (fun r ↦ ψ p.1 r) p.2 * star (ψ p.1 p.2)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (h1.mul (continuous_star.comp h2)))
    exact h3.comp (continuous_snd.prodMk continuous_fst)
  have hK_compact : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨(t, 0), ⟨by linarith, by linarith⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ s in nhds t, AEStronglyMeasurable (F_int s) μ :=
    Filter.Eventually.of_forall fun s ↦
      ((continuous_norm.comp (hψ.2.1 s).continuous).pow 2).aestronglyMeasurable
  have hF_int : Integrable (F_int t) μ :=
    (((continuous_norm.comp (hψ.2.1 t).continuous).pow 2).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F'_int t) μ :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ s ∈ Metric.ball t 1, ‖F'_int s θ‖ ≤ M := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact hM (s, θ) ⟨⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hθ⟩
  have hM_int : Integrable (fun _ : ℝ ↦ M) μ := continuous_const.integrableOn_Ioc
  have h_diff : ∀ᵐ θ ∂μ, ∀ s ∈ Metric.ball t 1, HasDerivAt (F_int · θ) (F'_int s θ) s :=
    Filter.Eventually.of_forall fun θ s _ ↦
      hasDerivAt_sq_norm ((hψ.2.2.1 θ).differentiable one_ne_zero s).hasDerivAt
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas h_bound hM_int h_diff
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcongr_lhs :
      (fun s ↦ ∫ θ, F_int s θ ∂μ) = fun s ↦ energyNormSq (fun θ ↦ ψ θ s) := by
    ext s
    rw [energyNormSq_def, intervalIntegral.integral_of_le hpi_le]
  have hrhs :
      (∫ θ, F'_int t θ ∂μ) =
        2 * ∫ θ in (-Real.pi)..Real.pi, (deriv (fun r ↦ ψ θ r) t * star (ψ θ t)).re := by
    rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const_mul]
  rw [hcongr_lhs, hrhs] at hderiv
  exact hderiv

/-- Appendix A differential energy balance identity (`\eqref{eq:1232}`):
$\frac{1}{2} \frac{d}{dt}\|\psi(\cdot, t)\|^2 + \|\psi(\cdot, t)\|^2 =
F \int_{-\pi}^{\pi} \mathrm{Re}(\psi(\theta, t))\, d\theta$. -/
theorem IsTimeDynamicLLE.energy_deriv_eq {β α σ F : ℝ} {ψ₀ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : IsTimeDynamicLLE β α σ F ψ₀ ψ) (hsmooth : ContDiff ℝ 1 (Function.uncurry ψ)) (t : ℝ) :
    (1 / 2) * deriv (fun s ↦ energyNormSq (fun θ ↦ ψ θ s)) t + energyNormSq (fun θ ↦ ψ θ t) =
      F * ∫ θ in (-Real.pi)..Real.pi, (ψ θ t).re := by
  rw [(hψ.hasDerivAt_energyNormSq hsmooth t).deriv]
  have hcongr :
      (∫ θ in (-Real.pi)..Real.pi, (deriv (fun r ↦ ψ θ r) t * star (ψ θ t)).re) =
        ∫ θ in (-Real.pi)..Real.pi,
          (lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) θ * star (ψ θ t)).re :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hψ.2.2.2.1 θ t]
  have hcomm :
      (∫ θ in (-Real.pi)..Real.pi,
          (lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) θ * star (ψ θ t)).re) =
        (∫ θ in (-Real.pi)..Real.pi,
          lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) θ * star (ψ θ t)).re := by
    have hreg1 : ContDiff ℝ 1 (deriv (fun ζ ↦ ψ ζ t)) :=
      (contDiff_succ_iff_deriv.mp (hψ.2.1 t)).2.2
    have hcont_d2 : Continuous (deriv (deriv (fun ζ ↦ ψ ζ t))) :=
      contDiff_zero.mp (contDiff_succ_iff_deriv.mp hreg1).2.2
    have hcont_u : Continuous (fun ζ ↦ ψ ζ t) := (hψ.2.1 t).continuous
    have hcont_op : Continuous (lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t)) := by
      have h_eq : lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) = fun θ ↦
          -Complex.I * ((β : ℂ) / 2) * deriv (deriv (fun ζ ↦ ψ ζ t)) θ -
            ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ t +
            Complex.I * ψ θ t *
              (((‖ψ θ t‖ ^ 2 : ℝ) : ℂ) +
                ((σ / Real.pi * energyNormSq (fun ζ ↦ ψ ζ t) : ℝ) : ℂ)) +
            (F : ℂ) :=
        funext fun θ ↦ lleSpatialOperator_def _ _ _ _ _ θ
      rw [h_eq]
      fun_prop
    exact Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
      ((hcont_op.mul (continuous_star.comp hcont_u)).intervalIntegrable (-Real.pi) Real.pi)
  rw [hcongr, hcomm, re_integral_lleSpatialOperator_mul_conj β α σ F (hψ.1 t) (hψ.2.1 t)]
  ring

private lemma driving_re_integral_bound (F : ℝ) {u : ℝ → ℂ} (hcont : Continuous u) :
    F * ∫ θ in (-Real.pi)..Real.pi, (u θ).re ≤
      Real.pi * F ^ 2 + (1 / 2) * energyNormSq u := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h_int1 : IntervalIntegrable (fun θ ↦ F * (u θ).re) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_re.comp hcont)).intervalIntegrable _ _
  have h_int2 : IntervalIntegrable (fun θ ↦ (1 / 2) * F ^ 2 + (1 / 2) * ‖u θ‖ ^ 2)
      volume (-Real.pi) Real.pi :=
    (continuous_const.add
      (continuous_const.mul ((continuous_norm.comp hcont).pow 2))).intervalIntegrable _ _
  have h_mono := intervalIntegral.integral_mono_on hpi_le h_int1 h_int2 fun θ _ ↦ by
    have h1 : F * (u θ).re ≤ (1 / 2) * F ^ 2 + (1 / 2) * (u θ).re ^ 2 := by
      nlinarith [sq_nonneg (F - (u θ).re)]
    have h2 : (u θ).re ^ 2 ≤ ‖u θ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (u θ).im]
    linarith
  rw [intervalIntegral.integral_const_mul] at h_mono
  have h_add :
      (∫ θ in (-Real.pi)..Real.pi, ((1 / 2) * F ^ 2 + (1 / 2) * ‖u θ‖ ^ 2)) =
        (∫ θ in (-Real.pi)..Real.pi, ((1 / 2) * F ^ 2 : ℝ)) +
        ∫ θ in (-Real.pi)..Real.pi, (1 / 2) * ‖u θ‖ ^ 2 :=
    intervalIntegral.integral_add
      (continuous_const.intervalIntegrable (-Real.pi) Real.pi)
      ((continuous_const.mul ((continuous_norm.comp hcont).pow 2)).intervalIntegrable
        (-Real.pi) Real.pi)
  have h_rhs :
      (∫ θ in (-Real.pi)..Real.pi, ((1 / 2) * F ^ 2 + (1 / 2) * ‖u θ‖ ^ 2)) =
        Real.pi * F ^ 2 + (1 / 2) * energyNormSq u := by
    rw [h_add, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      energyNormSq_def, smul_eq_mul]
    ring
  linarith

/-- Appendix A exponential energy estimate (`\eqref{eq:1124}` / `\eqref{eq:1124a}`):
for every $T \ge 0$ and all $\beta, \alpha, \sigma, F \in \mathbb{R}$,
$\|\psi(\cdot, T)\|^2 \le e^{-T} \|\psi_0\|^2 + 2\pi F^2 (1 - e^{-T})$. -/
theorem IsTimeDynamicLLE.energy_estimate {β α σ F : ℝ} {ψ₀ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : IsTimeDynamicLLE β α σ F ψ₀ ψ) (hsmooth : ContDiff ℝ 1 (Function.uncurry ψ))
    {T : ℝ} (hT : 0 ≤ T) :
    energyNormSq (fun θ ↦ ψ θ T) ≤
      Real.exp (-T) * energyNormSq ψ₀ + 2 * Real.pi * F ^ 2 * (1 - Real.exp (-T)) := by
  let E : ℝ → ℝ := fun t ↦ energyNormSq (fun θ ↦ ψ θ t)
  have hE_hasDeriv : ∀ t : ℝ, HasDerivAt E (deriv E t) t := fun t ↦
    (hψ.hasDerivAt_energyNormSq hsmooth t).differentiableAt.hasDerivAt
  have hE_diff : Differentiable ℝ E := fun t ↦ (hE_hasDeriv t).differentiableAt
  have hE_ineq : ∀ t : ℝ, deriv E t + E t ≤ 2 * Real.pi * F ^ 2 := by
    intro t
    have hbal := hψ.energy_deriv_eq hsmooth t
    have hbnd := driving_re_integral_bound F (hψ.2.1 t).continuous
    linarith
  let Φ : ℝ → ℝ := fun t ↦ Real.exp t * E t - 2 * Real.pi * F ^ 2 * Real.exp t
  have hΦ_hasDeriv : ∀ t : ℝ,
      HasDerivAt Φ (Real.exp t * (deriv E t + E t - 2 * Real.pi * F ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ Real.exp s * E s) (Real.exp t * E t + Real.exp t * deriv E t) t :=
      (Real.hasDerivAt_exp t).mul (hE_hasDeriv t)
    have h2 : HasDerivAt (fun s ↦ 2 * Real.pi * F ^ 2 * Real.exp s)
        (2 * Real.pi * F ^ 2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul (2 * Real.pi * F ^ 2)
    convert h1.sub h2 using 1
    ring
  have hΦ_anti : Antitone Φ := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hΦ_hasDeriv t).differentiableAt) fun t ↦ ?_
    rw [(hΦ_hasDeriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le (by linarith [hE_ineq t])
  have hΦ_le : Φ T ≤ Φ 0 := hΦ_anti hT
  have hE0 : E 0 = energyNormSq ψ₀ := by
    simp only [E, hψ.2.2.2.2]
  simp only [Φ, Real.exp_zero, one_mul, mul_one, hE0] at hΦ_le
  have hexp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have hmul := mul_le_mul_of_nonneg_left hΦ_le hexp_pos.le
  have hexp_cancel : Real.exp (-T) * Real.exp T = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    E T = Real.exp (-T) * (Real.exp T * E T) := by
      rw [← mul_assoc, hexp_cancel, one_mul]
    _ ≤ Real.exp (-T) * (energyNormSq ψ₀ + 2 * Real.pi * F ^ 2 * (Real.exp T - 1)) := by
      linarith
    _ = Real.exp (-T) * energyNormSq ψ₀ + 2 * Real.pi * F ^ 2 * (1 - Real.exp (-T)) := by
      have hterm : Real.exp (-T) * (Real.exp T - 1) = 1 - Real.exp (-T) := by
        rw [mul_sub, hexp_cancel, mul_one]
      calc
        Real.exp (-T) * (energyNormSq ψ₀ + 2 * Real.pi * F ^ 2 * (Real.exp T - 1))
          = Real.exp (-T) * energyNormSq ψ₀ +
              2 * Real.pi * F ^ 2 * (Real.exp (-T) * (Real.exp T - 1)) := by ring
        _ = Real.exp (-T) * energyNormSq ψ₀ + 2 * Real.pi * F ^ 2 * (1 - Real.exp (-T)) := by
          rw [hterm]

/-- Intended-domain non-vacuity check: for any parameters $(\beta, \sigma, F)$ with $F > 0$ and
$\alpha = (1 + 2\sigma) F^2$, the spatially and temporally constant function $\psi(\theta, t) = F$
is a jointly $C^1$ classical solution to the time-dynamic Fabry-Perot LLE. -/
example (β σ F : ℝ) (hF : 0 < F) :
    ∃ ψ : ℝ → ℝ → ℂ,
      IsTimeDynamicLLE β ((1 + 2 * σ) * F ^ 2) σ F (fun _ ↦ (F : ℂ)) ψ ∧
      ContDiff ℝ 1 (Function.uncurry ψ) ∧
      ψ 0 0 = (F : ℂ) := by
  refine ⟨fun _ _ ↦ (F : ℂ), ?_, contDiff_const, rfl⟩
  refine ⟨fun _ _ ↦ rfl, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun θ t ↦ ?_, fun _ ↦ rfl⟩
  simp only [deriv_const', lleSpatialOperator_def, mul_zero, zero_sub, norm_real,
    Real.norm_eq_abs, abs_of_pos hF, energyNormSq_def, intervalIntegral.integral_const,
    sub_neg_eq_add, ← two_mul, smul_eq_mul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

end Papers.arxiv_2502_02136
