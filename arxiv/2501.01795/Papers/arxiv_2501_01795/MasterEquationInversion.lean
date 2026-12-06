module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.MasterEquation

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Master Equation Fourier Inversion and Real-Space Verification (Section 2)

Real-space Fourier inversion `(2.12)` and classical verification of the master equation
`(1.1)-(1.3)` for `masterRealSol`, including Gaussian non-vacuity, following Section 2 of
P. O. Mchedlov-Petrosyan and L. N. Davydov (`arXiv:2501.01795v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.masterRealSol`: Inverse Fourier real-space candidate `(2.12)`.
* `Papers.arxiv_2501_01795.conj_masterFourierSol`,
  `Papers.arxiv_2501_01795.ofReal_masterRealSol`,
  `Papers.arxiv_2501_01795.fourierRep_masterRealSol`: Reality and Fourier inversion recovery.
* `Papers.arxiv_2501_01795.isMasterEquationSol_masterRealSol`: Verification of `(1.1)-(1.3)`.
* `Papers.arxiv_2501_01795.isMasterEquationSol_masterRealSol_gaussian`:
  Unconditional Gaussian non-vacuity on `Set.univ`.

## Source correspondence

* Equations `(1.1)-(1.3)` and `(2.12)` in `main.tex`
  (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology FourierTransform

section InversionHelpers

private theorem two_pi_ne_zero_c : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem integral_ofReal_c (f : ℝ → ℝ) :
    ∫ z : ℝ, (f z : ℂ) = ((∫ z : ℝ, f z : ℝ) : ℂ) := integral_ofReal

private theorem norm_cexp_I_mul (a b : ℝ) : ‖Complex.exp (I * a * b)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem norm_cexp_neg_I_mul (a b : ℝ) : ‖Complex.exp (-I * a * b)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem hasDerivAt_ofReal_mul_const (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * (x : ℂ) * b) (a * b) s := by
  simpa [mul_assoc] using ((hasDerivAt_id s).ofReal_comp.const_mul a).mul_const b

private theorem integrable_cexp_I_mul {φ : ℝ → ℂ} (hφ : Integrable φ) (x : ℝ) :
    Integrable (fun ω : ℝ ↦ Complex.exp (I * ω * x) * φ ω) :=
  hφ.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
    hφ.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul])

private theorem norm_integral_cexp_mul_le (F : ℝ → ℂ) (x : ℝ) :
    ‖∫ ω : ℝ, Complex.exp (I * ω * x) * F ω‖ ≤ ∫ ω : ℝ, ‖F ω‖ :=
  (norm_integral_le_integral_norm _).trans_eq <| congrArg (integral volume)
    (funext fun ω ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul])

private theorem norm_fourierRep_le {g : ℝ → ℝ} (ω : ℝ) :
    ‖fourierRep g (ω : ℂ)‖ ≤ (2 * π)⁻¹ * ∫ z : ℝ, |g z| := by
  rw [fourierRep_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq <| congrArg
    (integral volume) (funext fun z ↦ by
      rw [norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]))
    (by positivity)

private theorem cexp_neg_I_mul_I (a z : ℝ) :
    Complex.exp (-I * (I * (a : ℂ)) * (z : ℂ)) = (Real.exp (a * z) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; ring_nf; rw [Complex.I_sq]; push_cast; ring

private theorem exp_mul_le_exp_add_exp {a b c z : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Real.exp (b * z) ≤ Real.exp (c * z) + Real.exp (a * z) := by
  rcases le_total 0 z with hz | hz
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hz), Real.exp_pos (a * z)]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h1 hz), Real.exp_pos (c * z)]

private theorem integrable_abs_mul_exp_add_exp {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ |w z| * (Real.exp (a * z) + Real.exp (b * z))) :=
  ((integrable_abs_pow_mul_exp_mul_abs w hw 0 a).add
    (integrable_abs_pow_mul_exp_mul_abs w hw 0 b)).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, pow_zero, one_mul]; ring)

end InversionHelpers

section RealSpaceInversion

/-- Inverse Fourier real-space candidate `(2.12)` recovered from `masterFourierSol`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def masterRealSol (k : ℝ) (w f₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ ω : ℝ, Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t).re

theorem masterRealSol_def (k : ℝ) (w f₀ : ℝ → ℝ) (x t : ℝ) :
    masterRealSol k w f₀ x t =
      (∫ ω : ℝ, Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t).re := rfl

/-- Hermitian conjugate symmetry of `masterFourierSol` on the real frequency axis. -/
theorem conj_masterFourierSol {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    {t : ℝ} (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) (ω : ℝ) :
    star (masterFourierSol k w f₀ (ω : ℂ) t) = masterFourierSol k w f₀ ((-ω : ℝ) : ℂ) t := by
  rw [masterFourierSol_eq_factorization hw hZ, masterFourierSol_eq_factorization hw hZ]
  change (starRingEnd ℂ) _ = _
  simp only [map_mul, map_div₀, map_inv₀, map_ofNat, ← integral_conj, ← Complex.exp_conj,
    Complex.conj_ofReal, map_sub, map_one, map_neg, Complex.conj_I]
  congr 1
  · congr 2; congr 1; congr 1 with z; push_cast; ring_nf
  · congr 2; congr 1 with z; push_cast; ring_nf

/-- Reality of the Fourier inversion integral of `masterFourierSol`. -/
theorem ofReal_masterRealSol {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    {t : ℝ} (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) (x : ℝ) :
    ((masterRealSol k w f₀ x t : ℝ) : ℂ) =
      ∫ ω : ℝ, Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t := by
  rw [masterRealSol_def]
  have him : (∫ ω : ℝ, Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← integral_conj, show (fun ω : ℝ ↦ (starRingEnd ℂ)
          (Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t)) =
        fun ω : ℝ ↦ Complex.exp (I * ((-ω : ℝ) : ℂ) * x) *
          masterFourierSol k w f₀ ((-ω : ℝ) : ℂ) t from funext fun ω ↦ by
      rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]; change _ * star (masterFourierSol k w f₀ (ω : ℂ) t) = _
      rw [conj_masterFourierSol hw hZ ω]; congr 2; push_cast; ring]
    exact integral_neg_eq_self
      (fun ω : ℝ ↦ Complex.exp (I * ω * x) * masterFourierSol k w f₀ (ω : ℂ) t) volume
  exact Complex.ext rfl him.symm

/-- Fourier inversion identity
`fourierRep (masterRealSol k w f₀ · t) ω = masterFourierSol k w f₀ ω t` for real `ω : ℝ`. -/
theorem fourierRep_masterRealSol {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {t : ℝ} (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0)
    (hF_int : Integrable (fun ω : ℝ ↦ masterFourierSol k w f₀ (ω : ℂ) t))
    (hf_int : Integrable (fun x : ℝ ↦ masterRealSol k w f₀ x t)) (ω : ℝ) :
    fourierRep (fun x : ℝ ↦ masterRealSol k w f₀ x t) (ω : ℂ) =
      masterFourierSol k w f₀ (ω : ℂ) t := by
  let G : ℝ → ℂ := fun ξ ↦ masterFourierSol k w f₀ (ξ : ℂ) t
  let G₀ : ℝ → ℂ := fun v ↦ G (2 * π * v)
  have hG₀_int : Integrable G₀ := hF_int.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hie : ∀ x : ℝ, 𝓕⁻ G₀ x = (2 * π : ℂ)⁻¹ * (masterRealSol k w f₀ x t : ℂ) := fun x ↦ by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
      ofReal_masterRealSol hw hZ x]
    have hsc := Measure.integral_comp_mul_left (fun ξ : ℝ ↦ Complex.exp (I * ξ * x) * G ξ) (2 * π)
    rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Complex.real_smul] at hsc
    rw [show (fun v : ℝ ↦ Complex.exp (((-2 * π * v * -x : ℝ) : ℂ) * I) • G₀ v) =
        fun v : ℝ ↦ Complex.exp (I * ((2 * π * v : ℝ) : ℂ) * x) * G (2 * π * v) from
      funext fun v ↦ by rw [smul_eq_mul]; congr 2; push_cast; ring, hsc]; push_cast; rfl
  have hFi : Integrable (𝓕 G₀) :=
    ((hf_int.ofReal.const_mul (2 * π : ℂ)⁻¹).congr
      (ae_of_all _ fun x ↦ (hie x).symm)).comp_neg.congr
      (ae_of_all _ fun x ↦ by simp [Real.fourierInv_eq_fourier_neg])
  have hGc : ContinuousAt G₀ (ω / (2 * π)) :=
    (((differentiable_masterFourierSol hw hf t).continuous.comp Complex.continuous_ofReal).comp
      (continuous_const.mul continuous_id)).continuousAt
  rw [fourierRep_ofReal_eq_fourierIntegral, show (2 * π : ℂ)⁻¹ *
      𝓕 (fun z : ℝ ↦ (masterRealSol k w f₀ z t : ℂ)) (ω / (2 * π)) = 𝓕 (𝓕⁻ G₀) (ω / (2 * π)) by
      rw [show 𝓕⁻ G₀ = fun z : ℝ ↦ (2 * π : ℂ)⁻¹ • (masterRealSol k w f₀ z t : ℂ) from
        funext fun z ↦ by rw [hie z, smul_eq_mul], Real.fourier_real_eq_integral_exp_smul,
        Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      congr 1; ext z; simp only [smul_eq_mul]; ring, hG₀_int.fourier_fourierInv_eq hFi hGc]
  dsimp only [G₀, G]; rw [show 2 * π * (ω / (2 * π)) = ω by field_simp [Real.pi_ne_zero]]

private theorem integral_cexp_mul_deriv_eq {φ φ' : ℝ → ℂ}
    (hd : ∀ ω : ℝ, HasDerivAt φ (φ' ω) ω) (hφ : Integrable φ) (hφ' : Integrable φ') (x : ℝ) :
    ∫ ω : ℝ, Complex.exp (I * ω * x) * (I * φ' ω) =
      (x : ℂ) * ∫ ω : ℝ, Complex.exp (I * ω * x) * φ ω := by
  let u : ℝ → ℂ := fun ω ↦ Complex.exp (I * ω * x)
  have hu : ∀ ω : ℝ, HasDerivAt u (I * x * u ω) ω := fun ω ↦
    (hasDerivAt_ofReal_mul_const I x ω).cexp.congr_deriv (by dsimp [u]; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun ω _ ↦ hu ω) (fun ω _ ↦ hd ω)
    (integrable_cexp_I_mul hφ' x) (((integrable_cexp_I_mul hφ x).const_mul (I * x)).congr
      (ae_of_all _ fun _ ↦ by dsimp [u]; ring)) (integrable_cexp_I_mul hφ x)
  rw [show ∫ ω : ℝ, Complex.exp (I * ω * x) * (I * φ' ω) = I * ∫ ω : ℝ, u ω * φ' ω by
      rw [← integral_const_mul]; congr with ω; dsimp only [u]; ring, hibp,
    show ∫ ω : ℝ, (I * x * u ω) * φ ω = I * x * ∫ ω : ℝ, u ω * φ ω by
      rw [← integral_const_mul]; congr with ω; dsimp only [u]; ring,
    show I * -(I * x * ∫ ω : ℝ, u ω * φ ω) = -(I * I) * x * ∫ ω : ℝ, u ω * φ ω by ring,
    Complex.I_mul_I]; simp [u]

private theorem hasDerivAt_fourierRep_pow_real {g : ℝ → ℝ} (n : ℕ)
    (hg0 : Integrable (fun z : ℝ ↦ z ^ n * g z))
    (hg1 : Integrable (fun z : ℝ ↦ z ^ (n + 1) * g z)) (ω : ℝ) :
    HasDerivAt (fun ω' : ℝ ↦ (2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ n * Complex.exp (-I * (ω' : ℂ) * z) * (g z : ℂ))
      ((2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ (n + 1) * Complex.exp (-I * (ω : ℂ) * z) * (g z : ℂ)) ω := by
  have hm : ∀ k (hk : Integrable (fun z : ℝ ↦ z ^ k * g z)) (ω' : ℝ),
      AEStronglyMeasurable (fun z : ℝ ↦ (-I * (z : ℂ)) ^ k *
        Complex.exp (-I * (ω' : ℂ) * z) * (g z : ℂ)) volume := fun k hk ω' ↦
    ((Complex.continuous_exp.comp (by fun_prop : Continuous fun z : ℝ ↦ -I * (ω' : ℂ) * z)
      ).aestronglyMeasurable.mul (hk.ofReal.const_mul ((-I) ^ k)).aestronglyMeasurable).congr
      (ae_of_all _ fun z ↦ by
        simp only [Function.comp_def, Pi.mul_apply, coe_algebraMap, Complex.ofReal_mul,
          Complex.ofReal_pow, mul_pow]; ring)
  have hbd : ∀ k (ω' z : ℝ), ‖(-I * (z : ℂ)) ^ k * Complex.exp (-I * (ω' : ℂ) * z) *
      (g z : ℂ)‖ ≤ |z ^ k * g z| := fun k ω' z ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_cexp_neg_I_mul, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ← abs_pow, ← abs_mul]
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ω one_pos)
    (Eventually.of_forall fun ω' ↦ hm n hg0 ω')
    (hg0.abs.mono' (hm n hg0 ω) (ae_of_all _ (hbd n ω))) (hm (n + 1) hg1 ω)
    (ae_of_all _ fun z ω' _ ↦ hbd (n + 1) ω' z) hg1.abs (ae_of_all _ fun z ω' _ ↦
      (((hasDerivAt_ofReal_mul_const (-I) (z : ℂ) ω').cexp.const_mul
        ((-I * (z : ℂ)) ^ n)).mul_const (g z : ℂ)).congr_deriv (by ring))).2).const_mul
    (2 * π : ℂ)⁻¹

private theorem deriv_ofReal_eq_pow_one {F : ℂ → ℂ} {g : ℝ → ℝ}
    (hg : Integrable g) (hxg : Integrable (fun z : ℝ ↦ z * g z))
    (heq : ∀ ω : ℝ, fourierRep g (ω : ℂ) = F (ω : ℂ)) {ω : ℝ}
    (hF : DifferentiableAt ℂ F (ω : ℂ)) :
    deriv F (ω : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ z : ℝ, (-I * (z : ℂ)) ^ 1 * Complex.exp (-I * (ω : ℂ) * z) * (g z : ℂ) := by
  have hFd := hF.hasDerivAt.comp_ofReal
  rw [show (fun ω' : ℝ ↦ F (ω' : ℂ)) = fun ω' : ℝ ↦ (2 * π : ℂ)⁻¹ *
      ∫ z : ℝ, (-I * (z : ℂ)) ^ 0 * Complex.exp (-I * (ω' : ℂ) * z) * (g z : ℂ) from
    funext fun ω' ↦ by simp [← heq ω', fourierRep_def]] at hFd
  exact hFd.unique (hasDerivAt_fourierRep_pow_real 0 (by simpa using hg) (by simpa using hxg) ω)

/-- Moment-derivative identity `2πi F'(0) = ∫ z g(z) dz` under Fourier inversion. -/
theorem two_pi_I_mul_deriv_eq_integral_mul {F : ℂ → ℂ} {g : ℝ → ℝ}
    (hF : DifferentiableAt ℂ F 0) (hg : Integrable g) (hxg : Integrable (fun z : ℝ ↦ z * g z))
    (heq : ∀ ω : ℝ, fourierRep g (ω : ℂ) = F (ω : ℂ)) :
    (2 * π * I : ℂ) * deriv F 0 = ((∫ z : ℝ, z * g z : ℝ) : ℂ) := by
  have h1 := deriv_ofReal_eq_pow_one hg hxg heq (ω := 0) (by simpa using hF)
  rw [Complex.ofReal_zero] at h1
  rw [h1, show ∫ z : ℝ, (-I * (z : ℂ)) ^ 1 * Complex.exp (-I * 0 * z) * (g z : ℂ) =
      (-I) * ((∫ z, z * g z : ℝ) : ℂ) by
    rw [← integral_ofReal_c, ← integral_const_mul]; congr with z; simp; ring]
  field_simp [two_pi_ne_zero_c]; rw [Complex.I_sq]; ring

/-- Second moment-derivative identity `-2π F''(0) = ∫ z^2 g(z) dz` under Fourier inversion. -/
theorem neg_two_pi_mul_second_deriv_eq_integral_sq_mul {F : ℂ → ℂ} {g : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hg : Integrable g) (hxg : Integrable (fun z : ℝ ↦ z * g z))
    (hx2g : Integrable (fun z : ℝ ↦ z ^ 2 * g z))
    (heq : ∀ ω : ℝ, fourierRep g (ω : ℂ) = F (ω : ℂ)) :
    -(2 * π : ℂ) * iteratedDeriv 2 F 0 = ((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ) := by
  have hFd2 := ((hF.deriv 0).hasDerivAt.comp_ofReal).congr_of_eventuallyEq
    (Eventually.of_forall fun ω ↦ (deriv_ofReal_eq_pow_one hg hxg heq (hF (ω : ℂ))).symm)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    hFd2.unique (hasDerivAt_fourierRep_pow_real 1 (by simpa using hxg) hx2g 0),
    show ∫ z : ℝ, (-I * (z : ℂ)) ^ (1 + 1) * Complex.exp (-I * ((0 : ℝ) : ℂ) * z) * (g z : ℂ) =
      -((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ) by
    rw [← integral_ofReal_c, ← integral_neg]; congr with z; simp [mul_pow, Complex.I_sq]]
  field_simp [two_pi_ne_zero_c]

/-- Fourier inversion recovers a real solution `(1.1)-(1.3)` of the master equation from
`masterFourierSol` whenever `F`, `∂_ω F`, `f`, `x f` are integrable and `∂_t F` is locally
dominated. -/
theorem isMasterEquationSol_masterRealSol {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (hf1 : ∫ z : ℝ, f₀ z = 1) {T : Set ℝ}
    (hZ : ∀ t ∈ T, ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0)
    (hF_int : ∀ t ∈ T, Integrable (fun ω : ℝ ↦ masterFourierSol k w f₀ (ω : ℂ) t))
    (hdF_int : ∀ t ∈ T,
      Integrable (fun ω : ℝ ↦ deriv (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' t) (ω : ℂ)))
    (hf_int : ∀ t ∈ T, Integrable (fun x : ℝ ↦ masterRealSol k w f₀ x t))
    (hxf_int : ∀ t ∈ T, Integrable (fun x : ℝ ↦ x * masterRealSol k w f₀ x t))
    (h_dom : ∀ t ∈ T, ∃ r > 0, Metric.ball t r ⊆ T ∧ ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ (ω : ℝ) ∂volume, ∀ s ∈ Metric.ball t r,
        ‖(k : ℂ) * (I * deriv (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' s) (ω : ℂ) -
            2 * π * I * masterFourierSol k w f₀ (ω : ℂ) s *
              deriv (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' s) 0) +
          2 * π * masterFourierSol k w f₀ (ω : ℂ) s *
            (fourierRep w (ω : ℂ) - fourierRep w 0)‖ ≤ B ω) :
    isMasterEquationDiffKernel k w (masterRealSol k w f₀) T := by
  rw [isMasterEquationDiffKernel_iff, isMasterEquationSol_def]; intro t ht
  have hZ_t := hZ t ht; have hF_t := hF_int t ht; have hdF_t := hdF_int t ht
  have hf_t := hf_int t ht; have hxf_t := hxf_int t ht
  have h_inv_t := fourierRep_masterRealSol hw hf hZ_t hF_t hf_t
  refine ⟨?_, hxf_t, fun x ↦ ?_⟩
  · have h0 := congrArg (fun z : ℂ ↦ (2 * π : ℂ) * z) (h_inv_t 0)
    rw [Complex.ofReal_zero, fourierRep_zero, masterFourierSol_zero_freq hZ_t,
      ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_c, one_mul] at h0
    exact Complex.ofReal_eq_one.mp h0
  · let F := masterFourierSol k w f₀; let R := masterRealSol k w f₀
    have hw0 : Integrable w := by simpa using hw 0
    have hw_sub : Integrable (fun x' : ℝ ↦ w (x - x')) := by
      simpa [sub_eq_add_neg, add_comm] using hw0.comp_neg.comp_add_left (-x)
    have hx1 : Integrable (fun x' : ℝ ↦ (w (x - x') : ℂ) * (R x' t : ℂ)) :=
      (hw_sub.norm.const_mul (∫ ω : ℝ, ‖F (ω : ℂ) t‖)).mono'
        (hw_sub.ofReal.aestronglyMeasurable.mul hf_t.ofReal.aestronglyMeasurable)
        (ae_of_all _ fun x' ↦ by
          rw [norm_mul, Complex.norm_real, ofReal_masterRealSol hw hZ_t x',
            mul_comm (∫ ω : ℝ, ‖F (ω : ℂ) t‖)]
          exact mul_le_mul_of_nonneg_left (norm_integral_cexp_mul_le _ _) (norm_nonneg _))
    have hx2 : Integrable (fun x' : ℝ ↦ (w (x' - x) : ℂ) * (R x t : ℂ)) := by
      simpa [coe_algebraMap] using (hw0.comp_sub_right x).ofReal.mul_const (R x t : ℂ)
    refine ⟨(Complex.reCLM.integrable_comp (hx1.sub hx2)).congr
      (ae_of_all _ fun _ ↦ by simp; rfl), ?_⟩
    let e : ℝ → ℂ := fun ω ↦ Complex.exp (I * ω * x)
    let G : ℝ → ℝ → ℂ := fun s ω ↦ (k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ) -
        2 * π * I * F (ω : ℂ) s * deriv (fun ω' : ℂ ↦ F ω' s) 0) +
      2 * π * F (ω : ℂ) s * (fourierRep w (ω : ℂ) - fourierRep w 0)
    have hF_diff : ∀ s, Differentiable ℂ (fun ω' : ℂ ↦ F ω' s) :=
      differentiable_masterFourierSol hw hf
    obtain ⟨r, hr, hball, B, hB, hbound⟩ := h_dom t ht
    have he_m : AEStronglyMeasurable e volume := (by fun_prop : Continuous e).aestronglyMeasurable
    have hF_exp : Integrable (fun ω ↦ e ω * F (ω : ℂ) t) := integrable_cexp_I_mul hF_t x
    have hg1 : Integrable (fun ω ↦ e ω * ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ)))) :=
      integrable_cexp_I_mul ((hdF_t.const_mul I).const_mul (k : ℂ)) x
    have hg2 : Integrable (fun ω ↦ e ω * ((k : ℂ) * (2 * π * I * F (ω : ℂ) t *
        deriv (fun ω' : ℂ ↦ F ω' t) 0))) :=
      (hF_exp.const_mul ((k : ℂ) * (2 * π * I * deriv (fun ω' : ℂ ↦ F ω' t) 0))).congr
        (ae_of_all _ fun _ ↦ by ring)
    have hg_w : Integrable (fun ω ↦ e ω * (2 * π * F (ω : ℂ) t * fourierRep w (ω : ℂ))) := by
      refine (hF_t.norm.const_mul (∫ z : ℝ, |w z|)).mono' (he_m.mul ((hF_t.const_mul (2 * π : ℂ)
        ).aestronglyMeasurable.mul ((differentiable_fourierRep_real hw).continuous.comp
          Complex.continuous_ofReal).aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul, norm_cexp_I_mul, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm (∫ z : ℝ, |w z|)]
      exact (mul_le_mul_of_nonneg_left (norm_fourierRep_le ω) (by positivity)).trans_eq
        (by dsimp only [F]; field_simp [Real.pi_ne_zero])
    have hg_0 : Integrable (fun ω ↦ e ω * (2 * π * F (ω : ℂ) t * fourierRep w 0)) :=
      (hF_exp.const_mul (2 * π * fourierRep w 0)).congr (ae_of_all _ fun _ ↦ by ring)
    have hg3 : Integrable (fun ω ↦
        e ω * (2 * π * F (ω : ℂ) t * (fourierRep w (ω : ℂ) - fourierRep w 0))) :=
      (hg_w.sub hg_0).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hg12 : Integrable (fun ω ↦
        e ω * ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ))) -
        e ω * ((k : ℂ) * (2 * π * I * F (ω : ℂ) t * deriv (fun ω' : ℂ ↦ F ω' t) 0))) :=
      hg1.sub hg2
    have hd_c := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr)
      (Eventually.mono (Metric.ball_mem_nhds t hr) fun s hs ↦
        he_m.mul (hF_int s (hball hs)).aestronglyMeasurable) hF_exp
      ((hg12.add hg3).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
        ).aestronglyMeasurable
      (hbound.mono fun ω hω s hs ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul]; exact hω s hs) hB
      (ae_of_all _ fun ω s hs ↦ ((((masterFourierExact_def _ _ _ _).mp
        (masterFourierExact_masterFourierSol hk hw hf hf1 hZ)).2 s (hball hs)
          (ω : ℂ)).2.const_mul (e ω) :
        HasDerivAt (fun s' ↦ e ω * F (ω : ℂ) s') (e ω * G s ω) s))).2
    have h_d0 := two_pi_I_mul_deriv_eq_integral_mul (hF_diff t 0) hf_t hxf_t h_inv_t
    have h_ibp : ∫ ω, e ω * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ)) = (x : ℂ) * (R x t : ℂ) :=
      (ofReal_masterRealSol hw hZ_t x) ▸ integral_cexp_mul_deriv_eq
        (fun ω ↦ (hF_diff t (ω : ℂ)).hasDerivAt.comp_ofReal) hF_t hdF_t x
    have h_fubini : ∫ ω, e ω * (2 * π * F (ω : ℂ) t * (fourierRep w (ω : ℂ) - fourierRep w 0)) =
        ((∫ x' : ℝ, (w (x - x') * R x' t - w (x' - x) * R x t) : ℝ) : ℂ) := by
      have h_prod : Integrable (fun p : ℝ × ℝ ↦ (w (x - p.1) : ℂ) *
          (Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ)) * F (p.2 : ℂ) t)) (volume.prod volume) :=
        (hw_sub.norm.mul_prod hF_t.norm).mono'
          ((hw_sub.ofReal.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
              Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ))).aestronglyMeasurable.mul
            (hF_t.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)))
          (ae_of_all _ fun _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, norm_cexp_I_mul, one_mul])
      have h1_eval : (∫ x' : ℝ, (w (x - x') : ℂ) * (R x' t : ℂ)) =
          ∫ ω : ℝ, e ω * (2 * π * F (ω : ℂ) t * fourierRep w (ω : ℂ)) := by
        rw [show (∫ x' : ℝ, (w (x - x') : ℂ) * (R x' t : ℂ)) = ∫ x' : ℝ, ∫ ω : ℝ,
            (w (x - x') : ℂ) * (Complex.exp (I * ω * x') * F (ω : ℂ) t) by
              congr with x'; rw [ofReal_masterRealSol hw hZ_t x', ← integral_const_mul],
          integral_integral_swap h_prod]
        congr with ω
        have hws : ∫ x' : ℝ, (w (x - x') : ℂ) * Complex.exp (I * ω * x') =
            e ω * (2 * π * fourierRep w (ω : ℂ)) := by
          rw [show (fun x' : ℝ ↦ (w (x - x') : ℂ) * Complex.exp (I * ω * x')) = fun x' : ℝ ↦
              (w (x - x') : ℂ) * Complex.exp (I * ω * ((x - (x - x') : ℝ) : ℂ)) from
                funext fun x' ↦ by congr 3; push_cast; ring,
            integral_sub_left_eq_self
              (fun z : ℝ ↦ (w z : ℂ) * Complex.exp (I * ω * ((x - z : ℝ) : ℂ))) volume x,
            show (fun z : ℝ ↦ (w z : ℂ) * Complex.exp (I * ω * ((x - z : ℝ) : ℂ))) =
              fun z : ℝ ↦ e ω * (Complex.exp (-I * ω * z) * (w z : ℂ)) from funext fun z ↦ by
                dsimp only [e]; rw [mul_comm (w z : ℂ), ← mul_assoc, ← Complex.exp_add]
                congr 2; push_cast; ring,
            integral_const_mul, fourierRep_def w (ω : ℂ), ← mul_assoc (2 * π : ℂ),
            mul_inv_cancel₀ two_pi_ne_zero_c, one_mul]
        rw [show (fun x' ↦ (w (x - x') : ℂ) * (Complex.exp (I * ω * x') * F (ω : ℂ) t)) =
            fun x' ↦ F (ω : ℂ) t * ((w (x - x') : ℂ) * Complex.exp (I * ω * x')) from
              funext fun _ ↦ by ring, integral_const_mul, hws]; ring
      have h2_eval : (∫ x' : ℝ, (w (x' - x) : ℂ) * (R x t : ℂ)) =
          ∫ ω : ℝ, e ω * (2 * π * F (ω : ℂ) t * fourierRep w 0) := by
        rw [show (fun ω ↦ e ω * (2 * π * F (ω : ℂ) t * fourierRep w 0)) = fun ω ↦
            ((2 * π : ℂ) * fourierRep w 0) * (e ω * F (ω : ℂ) t) from funext fun _ ↦ by ring,
          integral_const_mul, ← ofReal_masterRealSol hw hZ_t x,
          show (fun x' ↦ (w (x' - x) : ℂ) * (R x t : ℂ)) = fun x' ↦ (R x t : ℂ) * (w (x' - x) : ℂ)
            from funext fun _ ↦ by ring, integral_const_mul,
          integral_sub_right_eq_self (fun u : ℝ ↦ (w u : ℂ)) x, integral_ofReal_c,
          fourierRep_zero w]
        dsimp only [R]; field_simp [two_pi_ne_zero_c]
      rw [← integral_ofReal_c, show (fun x' ↦ ((w (x - x') * R x' t - w (x' - x) * R x t : ℝ) : ℂ))
          = fun x' ↦ (w (x - x') : ℂ) * (R x' t : ℂ) - (w (x' - x) : ℂ) * (R x t : ℂ) from
            funext fun _ ↦ by push_cast; ring,
        integral_sub hx1 hx2, h1_eval, h2_eval, ← integral_sub hg_w hg_0]; congr with ω; ring
    have hGt : ∫ ω : ℝ, e ω * G t ω = ((k * (x - ∫ y, y * R y t) * R x t +
        ∫ x' : ℝ, (w (x - x') * R x' t - w (x' - x) * R x t) : ℝ) : ℂ) := by
      rw [show (fun ω ↦ e ω * G t ω) = fun ω ↦
          (e ω * ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ))) -
            e ω * ((k : ℂ) * (2 * π * I * F (ω : ℂ) t * deriv (fun ω' : ℂ ↦ F ω' t) 0))) +
            e ω * (2 * π * F (ω : ℂ) t * (fourierRep w (ω : ℂ) - fourierRep w 0)) from
          funext fun ω ↦ by dsimp only [G]; ring,
        integral_add hg12 hg3, integral_sub hg1 hg2, h_fubini,
        show ∫ ω, e ω * ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ))) =
          (k : ℂ) * (x : ℂ) * (R x t : ℂ) by
          rw [show (fun ω ↦ e ω * ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ)))) =
              fun ω ↦ (k : ℂ) * (e ω * (I * deriv (fun ω' : ℂ ↦ F ω' t) (ω : ℂ))) from
            funext fun _ ↦ by ring, integral_const_mul, h_ibp]; ring,
        show ∫ ω, e ω * ((k : ℂ) * (2 * π * I * F (ω : ℂ) t * deriv (fun ω' : ℂ ↦ F ω' t) 0)) =
          (k : ℂ) * ((∫ y, y * R y t : ℝ) : ℂ) * (R x t : ℂ) by
          rw [show (fun ω ↦ e ω * ((k : ℂ) * (2 * π * I * F (ω : ℂ) t *
              deriv (fun ω' : ℂ ↦ F ω' t) 0))) = fun ω ↦ ((k : ℂ) * (2 * π * I *
              deriv (fun ω' : ℂ ↦ F ω' t) 0)) * (e ω * F (ω : ℂ) t) from funext fun _ ↦ by ring,
            integral_const_mul, h_d0, ← ofReal_masterRealSol hw hZ_t x]]
      push_cast; ring
    rw [hGt] at hd_c
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hd_c.congr_of_eventuallyEq (Eventually.mono (Metric.ball_mem_nhds t hr) fun s hs ↦
        ofReal_masterRealSol hw (hZ s (hball hs)) x))

private theorem integrable_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun ω : ℝ ↦ Real.exp (-ω ^ 2 / (8 * α ^ 2))) := by
  refine ((integrable_exp_mul_gaussianDensity (by positivity : 0 < (2 * √2 * α)⁻¹) 0 0).const_mul
    (2 * √2 * α * √π)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [zero_mul, Real.exp_zero, one_mul, gaussianDensity_def,
    show -((2 * √2 * α)⁻¹) ^ 2 * (ω - 0) ^ 2 = -ω ^ 2 / (8 * α ^ 2) by
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring]
  field_simp [hα.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private theorem integrable_re_fourier_of_two_derivs {φ φ' φ'' : ℝ → ℂ}
    (h1 : ∀ ω : ℝ, HasDerivAt φ (φ' ω) ω) (h2 : ∀ ω : ℝ, HasDerivAt φ' (φ'' ω) ω)
    (hi0 : Integrable φ) (hi1 : Integrable φ') (hi2 : Integrable φ'') :
    Integrable (fun x : ℝ ↦ (∫ ω : ℝ, Complex.exp (I * ω * x) * φ ω).re) := by
  have hcont : Continuous (fun x : ℝ ↦ (∫ ω : ℝ, Complex.exp (I * ω * x) * φ ω).re) :=
    Complex.continuous_re.comp (continuous_of_dominated
      (fun _ ↦ (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        hi0.aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun ω ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul]) hi0.norm
      (ae_of_all _ fun ω ↦ (Complex.continuous_exp.comp (by fun_prop)).mul_const (φ ω)))
  refine (integrable_inv_one_add_sq.const_mul ((∫ ω, ‖φ ω‖) + ∫ ω, ‖φ'' ω‖)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  let J : ℂ := ∫ ω : ℝ, Complex.exp (I * ω * x) * φ ω
  have hx2 : (x : ℂ) ^ 2 * J = -∫ ω : ℝ, Complex.exp (I * ω * x) * φ'' ω := by
    rw [show (x : ℂ) ^ 2 * J = (x : ℂ) * ((x : ℂ) * J) by ring,
      ← integral_cexp_mul_deriv_eq h1 hi0 hi1 x, ← integral_cexp_mul_deriv_eq
        (fun ω ↦ (h2 ω).const_mul I) (hi1.const_mul I) (hi2.const_mul I) x, ← integral_neg]
    congr with ω; rw [show Complex.exp (I * ω * x) * (I * (I * φ'' ω)) =
      Complex.exp (I * ω * x) * ((I * I) * φ'' ω) by ring, Complex.I_mul_I]; ring
  have hb2 : x ^ 2 * ‖J‖ ≤ ∫ ω : ℝ, ‖φ'' ω‖ := by
    rw [show x ^ 2 * ‖J‖ = ‖(x : ℂ) ^ 2 * J‖ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hx2, norm_neg]
    exact norm_integral_cexp_mul_le φ'' x
  have hb0 := norm_integral_cexp_mul_le φ x; have h1x : 0 < 1 + x ^ 2 := by positivity
  calc ‖J.re‖ ≤ ‖J‖ := Complex.abs_re_le_norm _
    _ = ((1 + x ^ 2) * ‖J‖) * (1 + x ^ 2)⁻¹ := by field_simp [h1x.ne']
    _ ≤ ((∫ ω, ‖φ ω‖) + ∫ ω, ‖φ'' ω‖) * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private noncomputable def gaussF0 (k α X s : ℝ) (ω : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ *
    Complex.exp (-I * ω * ((X + k * s / (2 * α ^ 2) : ℝ) : ℂ) - ω ^ 2 / (4 * (α : ℂ) ^ 2))

private theorem masterFourierSol_gaussian_eq {k α : ℝ} (hα : 0 < α) {w : ℝ → ℝ} (X t : ℝ)
    (ω : ℂ) : masterFourierSol k w (gaussianDensity α X) ω t =
      gaussF0 k α X t ω * Complex.exp (factorPsi k w t ω) := by
  rw [masterFourierSol_def, masterRho_def, masterRho_def, factorPsi_def, gaussF0,
    fourierRep_gaussianDensity hα X, fourierRep_gaussianDensity hα X]
  have h2pe := Complex.exp_ne_zero (-I * (I * k * t) * X - (I * k * t) ^ 2 / (4 * α ^ 2))
  have hwe := Complex.exp_ne_zero (integratingFactorW k w (I * k * t))
  rw [show (2 * π : ℂ)⁻¹ * Complex.exp (-I * (ω + I * k * t) * X -
          (ω + I * k * t) ^ 2 / (4 * α ^ 2)) *
        Complex.exp (integratingFactorW k w (ω + I * k * t)) /
      (2 * π * ((2 * π : ℂ)⁻¹ * Complex.exp (-I * (I * k * t) * X -
          (I * k * t) ^ 2 / (4 * α ^ 2)) *
        Complex.exp (integratingFactorW k w (I * k * t)))) *
      Complex.exp (-integratingFactorW k w ω) =
    (2 * π : ℂ)⁻¹ * (Complex.exp (-I * (ω + I * k * t) * X -
          (ω + I * k * t) ^ 2 / (4 * α ^ 2)) /
        Complex.exp (-I * (I * k * t) * X - (I * k * t) ^ 2 / (4 * α ^ 2))) *
      (Complex.exp (integratingFactorW k w (ω + I * k * t)) /
        Complex.exp (integratingFactorW k w (I * k * t)) *
        Complex.exp (-integratingFactorW k w ω)) by
    field_simp [two_pi_ne_zero_c, h2pe, hwe]]
  rw [← Complex.exp_sub, ← Complex.exp_sub, ← Complex.exp_add, ← sub_eq_add_neg]
  congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']; ring

private theorem norm_exp_sub_one_div_le (a z : ℝ) :
    ‖(((Real.exp (a * z) - 1) / z : ℝ) : ℂ)‖ ≤ |a| * (1 + Real.exp (a * z)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hrem : (((Real.exp (a * z) - 1) / z : ℝ) : ℂ) = remSingExp (I * a) z := by
      rw [remSingExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz, cexp_neg_I_mul_I]
      push_cast; ring
    simpa [← hrem, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
      norm_remSingExp_le (I * a) z

private theorem norm_exp_factorPsi_le {k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (t₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Metric.ball t₀ 1, ∀ z : ℂ, |z.im| ≤ 1 →
      ‖Complex.exp (factorPsi k w s z)‖ ≤ M := by
  let R₀ : ℝ := |k| * (|t₀| + 1)
  let Bψ : ℝ → ℝ := fun u ↦ |w u| * (Real.exp ((R₀ + 1) * u) + Real.exp (-(R₀ + 1) * u))
  let Mψ : ℝ := 4 * (|t₀| + 1) * ∫ u : ℝ, Bψ u
  refine ⟨Real.exp Mψ, (Real.exp_pos _).le, fun s hs z hz ↦ ?_⟩
  refine (Complex.norm_exp _).trans_le (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
  by_cases hk : k = 0
  · subst hk; rw [factorPsi_eq_integral hw s z]; norm_num
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by dsimp [Bψ]; positivity)
  · rw [factorPsi_eq_integral hw s z, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have h_int : ‖∫ u : ℝ, (w u : ℂ) * (((Real.exp (k * s * u) - 1) / u : ℝ) : ℂ) *
          (Complex.exp (-I * z * u) - 1)‖ ≤ 4 * |k| * (|t₀| + 1) * ∫ u : ℝ, Bψ u := by
      refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((integrable_abs_mul_exp_add_exp hw (R₀ + 1) (-(R₀ + 1))).const_mul _)
        (ae_of_all _ fun u ↦ ?_)
      have hks : |k * s| ≤ R₀ := (abs_mul k s).trans_le <| mul_le_mul_of_nonneg_left
        (by linarith [Real.dist_eq s t₀ ▸ (Metric.mem_ball.mp hs).le, abs_sub_abs_le_abs_sub s t₀])
        (abs_nonneg _)
      have ha : ‖(((Real.exp (k * s * u) - 1) / u : ℝ) : ℂ)‖ ≤ 2 * R₀ * Real.exp (R₀ * |u|) :=
        (norm_exp_sub_one_div_le (k * s) u).trans <| by
          have h1 : (1 : ℝ) ≤ Real.exp (R₀ * |u|) := Real.one_le_exp (by dsimp [R₀]; positivity)
          have hku : Real.exp (k * s * u) ≤ Real.exp (R₀ * |u|) := Real.exp_le_exp.mpr <|
            (le_abs_self _).trans ((abs_mul (k * s) u).symm ▸ mul_le_mul_of_nonneg_right hks
              (abs_nonneg u))
          nlinarith [abs_nonneg (k * s)]
      have hb : ‖Complex.exp (-I * z * u) - 1‖ ≤ 2 * Real.exp |u| := (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp, show (-I * z * (u : ℂ)).re = z.im * u by simp [Complex.mul_re],
          norm_one]
        have hle : Real.exp (z.im * u) ≤ Real.exp |u| := Real.exp_le_exp.mpr
          ((le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz)
        linarith [Real.one_le_exp (abs_nonneg u)])
      have heu : Real.exp ((R₀ + 1) * |u|) ≤
          Real.exp ((R₀ + 1) * u) + Real.exp (-(R₀ + 1) * u) := by
        rcases le_total 0 u with hu | hu <;> simp only [abs_of_nonneg, abs_of_nonpos, hu]
        · linarith [Real.exp_pos (-(R₀ + 1) * u)]
        · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos ((R₀ + 1) * u)]
      dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |w u| * (2 * R₀ * Real.exp (R₀ * |u|)) * (2 * Real.exp |u|) := by gcongr
        _ = 4 * R₀ * |w u| * Real.exp ((R₀ + 1) * |u|) := by
          rw [show (R₀ + 1) * |u| = R₀ * |u| + |u| by ring, Real.exp_add]; ring
        _ ≤ 4 * R₀ * |w u| * (Real.exp ((R₀ + 1) * u) + Real.exp (-(R₀ + 1) * u)) := by gcongr
        _ = _ := by dsimp only [Bψ, R₀]; ring
    calc |k|⁻¹ * ‖∫ u : ℝ, _‖ ≤ |k|⁻¹ * (4 * |k| * (|t₀| + 1) * ∫ u : ℝ, Bψ u) := by gcongr
      _ = Mψ := by dsimp only [Mψ]; field_simp [abs_ne_zero.mpr hk]

private theorem norm_iteratedDeriv_masterFourierSol_gaussian_le {k α : ℝ} (hα : 0 < α)
    {w : ℝ → ℝ} (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (X t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), ∀ s ∈ Metric.ball t₀ 1, ∀ ω : ℝ,
      ‖iteratedDeriv n (fun z ↦ masterFourierSol k w (gaussianDensity α X) z s) (ω : ℂ)‖ ≤
        (n.factorial : ℝ) * C * Real.exp (-ω ^ 2 / (8 * α ^ 2)) := by
  obtain ⟨Mψ, _, hE⟩ := norm_exp_factorPsi_le (k := k) hw t₀
  let cα : ℝ := (2 * α ^ 2)⁻¹; let A₀ : ℝ := |X| + |k| * (|t₀| + 1) * cα
  let C₀ : ℝ := (2 * π)⁻¹ * Real.exp (A₀ + cα) * Mψ
  refine ⟨C₀, by dsimp [C₀]; positivity, fun n s hs ω ↦ ?_⟩
  have hd : DiffContOnCl ℂ (fun z ↦ masterFourierSol k w (gaussianDensity α X) z s)
      (Metric.ball (ω : ℂ) 1) :=
    (differentiable_masterFourierSol hw (integrable_exp_mul_gaussianDensity hα X)
      s).differentiableOn.diffContOnCl
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos hd
    (C := C₀ * Real.exp (-ω ^ 2 / (8 * α ^ 2))) fun z hz ↦ ?_).trans_eq (by simp; ring)
  have hzd : ‖z - ω‖ ≤ 1 := (mem_sphere_iff_norm.mp hz).le
  have him : |z.im| ≤ 1 := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - ω)).trans hzd
  have hre : |z.re - ω| ≤ 1 := by
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - ω)).trans hzd
  have hs1 : |s| ≤ |t₀| + 1 := by
    linarith [(Real.dist_eq s t₀ ▸ (Metric.mem_ball.mp hs)).le, abs_sub_abs_le_abs_sub s t₀]
  have hm : |X + k * s / (2 * α ^ 2)| ≤ A₀ := (abs_add_le _ _).trans (by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * α ^ 2), div_eq_mul_inv]
    dsimp [A₀, cα]; gcongr)
  have hF0 : ‖gaussF0 k α X s z‖ ≤
      (2 * π)⁻¹ * Real.exp (A₀ + cα) * Real.exp (-ω ^ 2 / (8 * α ^ 2)) := by
    rw [gaussF0, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_exp, mul_assoc (2 * π)⁻¹]
    refine mul_le_mul_of_nonneg_left (Real.exp_add _ _ ▸ Real.exp_le_exp.mpr ?_) (by positivity)
    have hre2 : ω ^ 2 / 2 - 1 ≤ z.re ^ 2 := by
      have hsq : (z.re - ω) ^ 2 ≤ 1 := by
        rw [← sq_abs (z.re - ω)]; nlinarith [abs_nonneg (z.re - ω)]
      nlinarith [sq_nonneg (2 * z.re - ω)]
    have him2 : z.im ^ 2 ≤ 1 := by rw [← sq_abs z.im]; nlinarith [abs_nonneg z.im]
    have him_m : z.im * (X + k * s / (2 * α ^ 2)) ≤ A₀ :=
      (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (X + k * s / (2 * α ^ 2))])
    have hre1 : (-I * z * ((X + k * s / (2 * α ^ 2) : ℝ) : ℂ)).re =
        z.im * (X + k * s / (2 * α ^ 2)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
    have hre_q : (z ^ 2 / (4 * (α : ℂ) ^ 2)).re = (z.re ^ 2 - z.im ^ 2) / (4 * α ^ 2) := by
      rw [show (4 * (α : ℂ) ^ 2) = ((4 * α ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, sq, Complex.mul_re]; ring
    rw [Complex.sub_re, hre1, hre_q]; have hα2 : 0 < 4 * α ^ 2 := by positivity
    calc _ = z.im * (X + k * s / (2 * α ^ 2)) + (-z.re ^ 2 + z.im ^ 2) / (4 * α ^ 2) := by ring
      _ ≤ A₀ + (-(ω ^ 2 / 2 - 1) + 1) / (4 * α ^ 2) := by gcongr
      _ = A₀ + cα + -ω ^ 2 / (8 * α ^ 2) := by dsimp [cα]; field_simp; ring
  rw [masterFourierSol_gaussian_eq hα X s z, norm_mul]
  exact (mul_le_mul hF0 (hE s hs z him) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Integrability of `ω ↦ masterFourierSol k w (gaussianDensity α X) ω t` on `ℝ`. -/
theorem integrable_masterFourierSol_gaussian {k α : ℝ} (hα : 0 < α) {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (X t : ℝ) :
    Integrable (fun ω : ℝ ↦ masterFourierSol k w (gaussianDensity α X) (ω : ℂ) t) := by
  obtain ⟨C, _, hb⟩ := norm_iteratedDeriv_masterFourierSol_gaussian_le (k := k) hα hw X t
  refine ((integrable_exp_neg_sq hα).const_mul C).mono'
    (((differentiable_masterFourierSol hw (integrable_exp_mul_gaussianDensity hα X)
      t).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simpa using hb 0 t (Metric.mem_ball_self one_pos) ω

/-- Gaussian non-vacuity: for any `w` with all exponential moments, `f₀ = gaussianDensity α X`
(`0 < α`), and `k ≠ 0`, `masterRealSol k w f₀` satisfies `(1.1)-(1.3)` on all of `ℝ`. -/
theorem isMasterEquationSol_masterRealSol_gaussian {k α : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    {w : ℝ → ℝ} (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (X : ℝ) :
    isMasterEquationDiffKernel k w (masterRealSol k w (gaussianDensity α X)) Set.univ := by
  let F := masterFourierSol k w (gaussianDensity α X)
  let R := masterRealSol k w (gaussianDensity α X)
  have hf := integrable_exp_mul_gaussianDensity hα X
  have hf1 : ∫ z : ℝ, gaussianDensity α X z = 1 := integral_gaussianDensity hα X
  have hZ : ∀ t ∈ (Set.univ : Set ℝ),
      ∫ z : ℝ, Real.exp (k * t * z) * gaussianDensity α X z ≠ 0 :=
    fun t _ ↦ by rw [integral_exp_mul_gaussianDensity hα X]; exact (Real.exp_pos _).ne'
  have hd_iter : ∀ t (n : ℕ), Differentiable ℂ (iteratedDeriv n (fun z ↦ F z t)) := fun t n ↦ by
    induction n with
    | zero => simpa using differentiable_masterFourierSol hw hf t
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have h_int : ∀ t (n : ℕ), Integrable (fun ω : ℝ ↦ iteratedDeriv n (fun z ↦ F z t) (ω : ℂ)) :=
    fun t n ↦ by
      obtain ⟨C, _, hb⟩ := norm_iteratedDeriv_masterFourierSol_gaussian_le (k := k) hα hw X t
      exact ((integrable_exp_neg_sq hα).const_mul ((n.factorial : ℝ) * C)).mono'
        ((hd_iter t n).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa [mul_assoc] using hb n t (Metric.mem_ball_self one_pos) ω)
  have hhas : ∀ t (n : ℕ) (ω : ℝ),
      HasDerivAt (fun ω' : ℝ ↦ iteratedDeriv n (fun z ↦ F z t) (ω' : ℂ))
        (iteratedDeriv (n + 1) (fun z ↦ F z t) (ω : ℂ)) ω := fun t n ω ↦ by
    rw [iteratedDeriv_succ]; exact ((hd_iter t n) (ω : ℂ)).hasDerivAt.comp_ofReal
  have h_dom : ∀ t ∈ (Set.univ : Set ℝ), ∃ r > 0, Metric.ball t r ⊆ Set.univ ∧
      ∃ B : ℝ → ℝ, Integrable B ∧ ∀ᵐ (ω : ℝ) ∂volume, ∀ s ∈ Metric.ball t r,
        ‖(k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ) -
            2 * π * I * F (ω : ℂ) s * deriv (fun ω' : ℂ ↦ F ω' s) 0) +
          2 * π * F (ω : ℂ) s * (fourierRep w (ω : ℂ) - fourierRep w 0)‖ ≤ B ω := by
    intro t _
    obtain ⟨C, _, hb⟩ := norm_iteratedDeriv_masterFourierSol_gaussian_le (k := k) hα hw X t
    let M0 : ℝ := |k| * (C + 2 * π * C ^ 2) + 2 * π * C * (π⁻¹ * ∫ z : ℝ, |w z|)
    refine ⟨1, one_pos, Set.subset_univ _, _, (integrable_exp_neg_sq hα).const_mul M0,
      ae_of_all _ fun ω s hs ↦ ?_⟩
    have hb0 : ‖F (ω : ℂ) s‖ ≤ C * Real.exp (-ω ^ 2 / (8 * α ^ 2)) := by simpa using hb 0 s hs ω
    have hb1 : ‖deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ)‖ ≤ C * Real.exp (-ω ^ 2 / (8 * α ^ 2)) := by
      simpa using hb 1 s hs ω
    have hb10 : ‖deriv (fun ω' : ℂ ↦ F ω' s) 0‖ ≤ C := by
      have h := hb 1 s hs 0; norm_num at h; exact h
    have hWd : ‖fourierRep w (ω : ℂ) - fourierRep w 0‖ ≤ π⁻¹ * ∫ z : ℝ, |w z| :=
      (norm_sub_le _ _).trans ((add_le_add (norm_fourierRep_le ω)
        (by simpa using norm_fourierRep_le (g := w) 0)).trans_eq (by ring))
    have htri := norm_add_le ((k : ℂ) * (I * deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ) -
        2 * π * I * F (ω : ℂ) s * deriv (fun ω' : ℂ ↦ F ω' s) 0))
      (2 * π * F (ω : ℂ) s * (fourierRep w (ω : ℂ) - fourierRep w 0))
    have hsub := norm_sub_le (I * deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ))
      (2 * π * I * F (ω : ℂ) s * deriv (fun ω' : ℂ ↦ F ω' s) 0)
    simp only [norm_mul, Complex.norm_I, one_mul, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at htri hsub
    calc _ ≤ |k| * (‖deriv (fun ω' : ℂ ↦ F ω' s) (ω : ℂ)‖ +
            2 * π * ‖F (ω : ℂ) s‖ * ‖deriv (fun ω' : ℂ ↦ F ω' s) 0‖) +
          2 * π * ‖F (ω : ℂ) s‖ * ‖fourierRep w (ω : ℂ) - fourierRep w 0‖ :=
            htri.trans (by gcongr)
      _ ≤ M0 * Real.exp (-ω ^ 2 / (8 * α ^ 2)) := by
          dsimp [M0]; calc _ ≤ |k| * (C * Real.exp (-ω ^ 2 / (8 * α ^ 2)) +
              2 * π * (C * Real.exp (-ω ^ 2 / (8 * α ^ 2))) * C) +
            2 * π * (C * Real.exp (-ω ^ 2 / (8 * α ^ 2))) * (π⁻¹ * ∫ z : ℝ, |w z|) := by gcongr
          _ = _ := by ring
  refine isMasterEquationSol_masterRealSol hk hw hf hf1 hZ
    (fun t _ ↦ integrable_masterFourierSol_gaussian hα hw X t)
    (fun t _ ↦ by simpa only [iteratedDeriv_one] using h_int t 1)
    (fun t _ ↦ ?_) (fun t _ ↦ ?_) h_dom
  · simp_rw [funext fun x ↦ masterRealSol_def k w (gaussianDensity α X) x t]
    exact integrable_re_fourier_of_two_derivs (hhas t 0) (hhas t 1)
      (integrable_masterFourierSol_gaussian hα hw X t) (h_int t 1) (h_int t 2)
  · rw [show (fun x : ℝ ↦ x * R x t) = fun x : ℝ ↦ (∫ ω : ℝ, Complex.exp (I * ω * x) *
          (I * iteratedDeriv 1 (fun z ↦ F z t) (ω : ℂ))).re from funext fun x ↦ by
      have h1 := integral_cexp_mul_deriv_eq (hhas t 0)
        (integrable_masterFourierSol_gaussian hα hw X t) (h_int t 1) x
      simp only [iteratedDeriv_zero, Nat.zero_add] at h1
      rw [← ofReal_masterRealSol hw (hZ t trivial) x] at h1
      simpa using (congrArg Complex.re h1).symm]
    exact integrable_re_fourier_of_two_derivs (fun ω ↦ (hhas t 1 ω).const_mul I)
      (fun ω ↦ (hhas t 2 ω).const_mul I) ((h_int t 1).const_mul I) ((h_int t 2).const_mul I)
      ((h_int t 3).const_mul I)

end RealSpaceInversion

end Papers.arxiv_2501_01795
