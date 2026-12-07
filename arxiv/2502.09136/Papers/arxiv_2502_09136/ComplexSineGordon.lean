module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.GenericQBallRG

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 5 (Part 1): Integrable Complex Sine-Gordon and Two-$Q$-Ball Profiles

Formalizes the first part of Section 5 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`,
Eqs. 907–939):
* The integrable complex sine-Gordon ($\mathbb{C}$sG) PDE (Eq. 907):
  `(1 - |\Psi|^2)(\partial^2 + 1)\Psi = (1 - |\Psi|^2)\Psi |\Psi|^2 -`
  `\bar{\Psi}(\partial_\mu \Psi \partial^\mu \Psi)`
  and its Lagrangian density `csGLagrangian` (Eq. 911), linked to `universalQBallLagrangian`.
* Exact verification that `stationaryQBall lam` solves the $\mathbb{C}$sG PDE pointwise on `ℝ^2`
  for every `|\lambda| \le 1` (Section 5.1, line 909), because `\partial_\mu\Psi\partial^\mu\Psi =
  -|\Psi|^2(1 - |\Psi|^2)`.
* Full Lorentz-boosted single $Q$-ball `\Psi_k` and kink `\Psi_k^K` (Eqs. 921–929) and the full
  boosted Bowcock–Corrigan–Linton two-$Q$-ball formula `\Psi_{12}` (Eq. 917).
* Specialization to the coincident stationary two-$Q$-ball state `\Psi_{12}(x, t)` (Eq. 937).
* Exact discriminant identity controlling `D^2 - |N|^2` proving that on the open disk
  `\lambda_1^2 + \lambda_2^2 < 1` (`|\lambda_1| \neq |\lambda_2|`), the denominator `D` is strictly
  positive and `|\Psi_{12}(x, t)| < 1` everywhere on `ℝ^2`, plus boundary saturation
  `|\Psi_{12}(0, 5\pi)| = 1` at `\lambda_1 = 3/5, \lambda_2 = -4/5`.
* Module scope: `csGLagrangian` (and its link to `universalQBallLagrangian`),
  `stationaryQBall_solves_csG`, `boostedTwoQBall`, `twoQBall`, `twoQBall_den_pos_and_norm_lt_one`,
  and `twoQBall_boundary_saturation` live in this file; `contDiff_twoQBall`,
  `twoQBall_tendsto_zero_right`, `twoQBall_solves_csG`, and `phi3TwoQBallDressed_formula` live
  in `Papers.arxiv_2502_09136.TwoQBallPDE`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 5, Eqs. (907)–(939).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma one_sub_tanh_sq' (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [hpos]
  linarith

/-! ### 1. Integrable $\mathbb{C}$sG PDE, Lagrangian, and Single $Q$-Ball (Eqs. 907–912) -/

section ComplexSineGordonPDE

/-- Integrable complex sine-Gordon ($\mathbb{C}$sG) PDE residual (cleared-denominator form of
Eq. 907):
`(1 - |\Psi|^2)(\partial^2 + 1)\Psi - (1 - |\Psi|^2)\Psi|\Psi|^2 +`
`\bar{\Psi}(\partial_\mu \Psi \partial^\mu \Psi) = 0`. -/
def csGPdeResidual (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * kleinGordonOp Ψ p -
    ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * Ψ p * (Complex.normSq (Ψ p) : ℂ) +
    star (Ψ p) * minkowskiGradientSq Ψ p

theorem csGPdeResidual_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csGPdeResidual Ψ p =
      ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * kleinGordonOp Ψ p -
        ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * Ψ p * (Complex.normSq (Ψ p) : ℂ) +
        star (Ψ p) * minkowskiGradientSq Ψ p := rfl

/-- Complex sine-Gordon Lagrangian density (Eq. 911):
`\mathcal{L}_{\mathbb{C}sG} = \frac{1}{1 - |\Psi|^2}`
`(|\partial_t\Psi|^2 - |\partial_x\Psi|^2 - |\Psi|^2 + |\Psi|^4)`. -/
def csGLagrangian (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (1 - Complex.normSq (Ψ p))⁻¹ *
    (Complex.normSq (partialT Ψ p) - Complex.normSq (partialX Ψ p) -
      Complex.normSq (Ψ p) + (Complex.normSq (Ψ p)) ^ 2)

theorem csGLagrangian_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csGLagrangian Ψ p =
      (1 - Complex.normSq (Ψ p))⁻¹ *
        (Complex.normSq (partialT Ψ p) - Complex.normSq (partialX Ψ p) -
          Complex.normSq (Ψ p) + (Complex.normSq (Ψ p)) ^ 2) := rfl

/-- Relates the integrable complex sine-Gordon ($\mathbb{C}$sG) Lagrangian density (Eq. 911) to
the universal `|\Psi|^4` `Q`-ball Lagrangian density (Eq. 460):
`\mathcal{L}_{\mathbb{C}sG}(\Psi) = \mathcal{L}(\Psi) / (1 - |\Psi|^2)`. -/
theorem csGLagrangian_eq_div_one_sub_normSq (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csGLagrangian Ψ p = universalQBallLagrangian Ψ p / (1 - Complex.normSq (Ψ p)) := by
  rw [csGLagrangian_apply, universalQBallLagrangian_apply, div_eq_inv_mul]

/-- Cleared-denominator identity
`(1 - |\Psi|^2) \mathcal{L}_{\mathbb{C}sG}(\Psi) = \mathcal{L}(\Psi)` away from the unit circle
`|\Psi(p)|^2 = 1` (Eqs. 911, 460). -/
theorem csGLagrangian_mul_one_sub_normSq {Ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (h : Complex.normSq (Ψ p) ≠ 1) :
    (1 - Complex.normSq (Ψ p)) * csGLagrangian Ψ p = universalQBallLagrangian Ψ p := by
  have h1 : 1 - Complex.normSq (Ψ p) ≠ 0 := sub_ne_zero.mpr h.symm
  rw [csGLagrangian_eq_div_one_sub_normSq, mul_div_cancel₀ _ h1]

/-- Exact difference between the $\mathbb{C}$sG and universal `Q`-ball Lagrangian densities
(Eqs. 911, 460):
`\mathcal{L}_{\mathbb{C}sG} - \mathcal{L} = \frac{|\Psi|^2}{1 - |\Psi|^2} \mathcal{L}`
whenever `|\Psi(p)|^2 \ne 1`. -/
theorem csGLagrangian_sub_universalQBallLagrangian {Ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (h : Complex.normSq (Ψ p) ≠ 1) :
    csGLagrangian Ψ p - universalQBallLagrangian Ψ p =
      (Complex.normSq (Ψ p) / (1 - Complex.normSq (Ψ p))) * universalQBallLagrangian Ψ p := by
  have h1 : 1 - Complex.normSq (Ψ p) ≠ 0 := sub_ne_zero.mpr h.symm
  rw [csGLagrangian_eq_div_one_sub_normSq]
  field_simp [h1]
  ring

/-- For the single stationary `Q`-ball `\Psi(x, t) = f(x) e^{i\omega t}` (`|\lambda| \le 1`),
`\partial_\mu \Psi \partial^\mu \Psi = -(1 - |\Psi|^2) \Psi^2`, so that
`(1 - |\Psi|^2)(\partial^2 + 1)\Psi = (1 - |\Psi|^2)\Psi|\Psi|^2 -
\bar{\Psi}(\partial_\mu\Psi\partial^\mu\Psi)` holds identically on `ℝ^2`. -/
theorem stationaryQBall_minkowskiGradientSq {lam : ℝ} (hlam : |lam| ≤ 1) (p : ℝ × ℝ) :
    minkowskiGradientSq (stationaryQBall lam) p =
      -((1 - Complex.normSq (stationaryQBall lam p) : ℝ) : ℂ) *
        (stationaryQBall lam p) ^ 2 := by
  let r : ℝ → ℝ := fun x ↦ lam * (Real.cosh (lam * x))⁻¹
  let w := Real.sqrt (1 - lam ^ 2)
  have hr_deriv (x : ℝ) : HasDerivAt r (-lam * Real.tanh (lam * x) * r x) x := by
    have hd := (hasDerivAt_inv_cosh_mul lam x).const_mul lam
    refine hd.congr_deriv ?_
    simp only [r]; ring
  let e (t : ℝ) : ℂ := Complex.exp (Complex.I * (w * t : ℂ))
  have he_deriv (t : ℝ) : HasDerivAt e (Complex.I * (w : ℂ) * e t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
      simpa using (hasDerivAt_id t).const_mul w
    have h2 : HasDerivAt (fun s : ℝ ↦ ((w * s : ℝ) : ℂ)) (w : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
    have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((w * s : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((w * t : ℝ) : ℂ)) * (Complex.I * (w : ℂ))) t :=
      (h2.const_mul Complex.I).cexp
    have heq : (fun s : ℝ ↦ Complex.exp (Complex.I * ((w * s : ℝ) : ℂ))) = e := by
      ext s; dsimp [e]; rw [Complex.ofReal_mul]
    rw [heq] at h3
    refine h3.congr_deriv ?_
    dsimp [e]; rw [Complex.ofReal_mul]; ring
  have hpx : partialX (stationaryQBall lam) p =
      ((-lam * Real.tanh (lam * p.1) * r p.1 : ℝ) : ℂ) * e p.2 := by
    simp only [partialX_apply, partialFst_def]
    have hx : HasDerivAt (fun x : ℝ ↦ ((r x : ℝ) : ℂ) * e p.2)
        (((-lam * Real.tanh (lam * p.1) * r p.1 : ℝ) : ℂ) * e p.2) p.1 := by
      have hrc : HasDerivAt (fun x : ℝ ↦ ((r x : ℝ) : ℂ))
          ((-lam * Real.tanh (lam * p.1) * r p.1 : ℝ) : ℂ) p.1 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hr_deriv p.1)).congr_deriv (by simp)
      exact hrc.mul_const (e p.2)
    have heq : (fun x : ℝ ↦ stationaryQBall lam (x, p.2)) =
        fun x : ℝ ↦ ((r x : ℝ) : ℂ) * e p.2 := by
      ext x; simp [stationaryQBall_apply, r, w, e]
    rw [heq, hx.deriv]
  have hpt : partialT (stationaryQBall lam) p =
      ((r p.1 : ℝ) : ℂ) * (Complex.I * (w : ℂ) * e p.2) := by
    simp only [partialT_apply, partialSnd_def]
    have ht : HasDerivAt (fun t : ℝ ↦ ((r p.1 : ℝ) : ℂ) * e t)
        (((r p.1 : ℝ) : ℂ) * (Complex.I * (w : ℂ) * e p.2)) p.2 :=
      (he_deriv p.2).const_mul ((r p.1 : ℝ) : ℂ)
    have heq : (fun t : ℝ ↦ stationaryQBall lam (p.1, t)) =
        fun t : ℝ ↦ ((r p.1 : ℝ) : ℂ) * e t := by
      ext t; simp [stationaryQBall_apply, r, w, e]
    rw [heq, ht.deriv]
  have hω2 : w ^ 2 = 1 - lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by
      have := (sq_le_one_iff_abs_le_one lam).mpr hlam; linarith
    exact Real.sq_sqrt hnn
  have hth : Real.tanh (lam * p.1) ^ 2 = 1 - (Real.cosh (lam * p.1))⁻¹ ^ 2 := by
    have h0 := one_sub_tanh_sq' (lam * p.1)
    linarith
  rw [minkowskiGradientSq_apply, hpx, hpt, stationaryQBall_normSq]
  have hPsi_eq : stationaryQBall lam p = ((r p.1 : ℝ) : ℂ) * e p.2 := by
    simp [stationaryQBall_apply, r, w, e]
  rw [hPsi_eq]
  have hreal_id : w ^ 2 + lam ^ 2 * Real.tanh (lam * p.1) ^ 2 =
      1 - lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 := by
    rw [hω2, hth]; ring
  have hC_id : ((w : ℝ) : ℂ) ^ 2 + ((lam : ℝ) : ℂ) ^ 2 * ((Real.tanh (lam * p.1) : ℝ) : ℂ) ^ 2 =
      1 - ((lam : ℝ) : ℂ) ^ 2 * ((Real.cosh (lam * p.1) : ℝ) : ℂ)⁻¹ ^ 2 := by
    have h0 := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal_id
    simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_inv] using h0
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (((r p.1 : ℝ) : ℂ) * (Complex.I * (w : ℂ) * e p.2)) ^ 2 -
        (((-lam * Real.tanh (lam * p.1) * r p.1 : ℝ) : ℂ) * e p.2) ^ 2
      = (((r p.1 : ℝ) : ℂ) * e p.2) ^ 2 *
          ((Complex.I ^ 2) * (w : ℂ) ^ 2 -
            (lam : ℂ) ^ 2 * ((Real.tanh (lam * p.1) : ℝ) : ℂ) ^ 2) := by
        push_cast; ring
    _ = (((r p.1 : ℝ) : ℂ) * e p.2) ^ 2 *
          (-((w : ℂ) ^ 2 + (lam : ℂ) ^ 2 * ((Real.tanh (lam * p.1) : ℝ) : ℂ) ^ 2)) := by
        rw [hi2]; ring
    _ = -((1 - (lam : ℂ) ^ 2 * ((Real.cosh (lam * p.1) : ℝ) : ℂ)⁻¹ ^ 2)) *
          (((r p.1 : ℝ) : ℂ) * e p.2) ^ 2 := by
        rw [hC_id]; ring
    _ = -((1 - lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 : ℝ) : ℂ) *
          (((r p.1 : ℝ) : ℂ) * e p.2) ^ 2 := by
        push_cast; ring

/-- Exact verification that `stationaryQBall lam` satisfies the integrable `\mathbb{C}`sG PDE
(Eq. 907) pointwise on `ℝ^2` for all `|\lambda| \le 1` (line 909). -/
theorem stationaryQBall_solves_csG {lam : ℝ} (hlam : |lam| ≤ 1) (p : ℝ × ℝ) :
    csGPdeResidual (stationaryQBall lam) p = 0 := by
  rw [csGPdeResidual, stationaryQBall_solves_universal_eq hlam p,
    stationaryQBall_minkowskiGradientSq hlam p]
  have hns : star (stationaryQBall lam p) * (stationaryQBall lam p) ^ 2 =
      (Complex.normSq (stationaryQBall lam p) : ℂ) * stationaryQBall lam p := by
    have hmc : star (stationaryQBall lam p) * stationaryQBall lam p =
        (Complex.normSq (stationaryQBall lam p) : ℂ) := by
      change starRingEnd ℂ (stationaryQBall lam p) * stationaryQBall lam p = _
      rw [mul_comm]
      exact Complex.mul_conj _
    calc
      star (stationaryQBall lam p) * (stationaryQBall lam p) ^ 2
        = (star (stationaryQBall lam p) * stationaryQBall lam p) * stationaryQBall lam p := by ring
      _ = (Complex.normSq (stationaryQBall lam p) : ℂ) * stationaryQBall lam p := by rw [hmc]
  push_cast
  calc
    (1 - (Complex.normSq (stationaryQBall lam p) : ℂ)) *
        (2 * stationaryQBall lam p * (Complex.normSq (stationaryQBall lam p) : ℂ)) -
      (1 - (Complex.normSq (stationaryQBall lam p) : ℂ)) * stationaryQBall lam p *
        (Complex.normSq (stationaryQBall lam p) : ℂ) +
      star (stationaryQBall lam p) *
        (-(1 - (Complex.normSq (stationaryQBall lam p) : ℂ)) * (stationaryQBall lam p) ^ 2)
      = (1 - (Complex.normSq (stationaryQBall lam p) : ℂ)) *
          (stationaryQBall lam p * (Complex.normSq (stationaryQBall lam p) : ℂ) -
            star (stationaryQBall lam p) * (stationaryQBall lam p) ^ 2) := by ring
    _ = 0 := by rw [hns]; ring

end ComplexSineGordonPDE

/-! ### 2. Lorentz-Boosted Single $Q$-Ball, Kink, and Two-$Q$-Ball Solutions (Eqs. 917–939) -/

section TwoQBallDefinitions

/-- Lorentz-boosted single `Q`-ball `\Psi_k(x, t)` (Eq. 920) with scale `\lambda`, boost `v`,
and center shift `a`. -/
def boostedQBall (lam v a : ℝ) (p : ℝ × ℝ) : ℂ :=
  let γ := (Real.sqrt (1 - v ^ 2))⁻¹
  let w := Real.sqrt (1 - lam ^ 2)
  let ξ := γ * (p.1 - v * p.2 - a)
  let τ := γ * (p.2 - v * (p.1 - a))
  ((lam * (Real.cosh (lam * ξ))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (w * τ : ℂ))

/-- Associated Lorentz-boosted kink `\Psi_k^K(x, t)` (Eq. 926). -/
def boostedKink (lam v a : ℝ) (p : ℝ × ℝ) : ℂ :=
  let γ := (Real.sqrt (1 - v ^ 2))⁻¹
  let ξ := γ * (p.1 - v * p.2 - a)
  (-(lam * Real.tanh (lam * ξ) : ℝ) : ℂ) - Complex.I * ((Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ)

/-- Boost parameter `\delta(v) = \sqrt{(1 - v) / (1 + v)}` (Eq. 922). -/
def boostDelta (v : ℝ) : ℝ :=
  Real.sqrt ((1 - v) / (1 + v))

/-- Full boosted Bowcock–Corrigan–Linton two-`Q`-ball superposition `\Psi_{12}` (Eq. 917). -/
def boostedTwoQBall (lam₁ v₁ a₁ lam₂ v₂ a₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let Ψ₁ := boostedQBall lam₁ v₁ a₁ p
  let Ψ₂ := boostedQBall lam₂ v₂ a₂ p
  let K₁ := boostedKink lam₁ v₁ a₁ p
  let K₂ := boostedKink lam₂ v₂ a₂ p
  let δ₁ := (boostDelta v₁ : ℂ)
  let δ₂ := (boostDelta v₂ : ℂ)
  ((Ψ₁ * δ₁ - Ψ₂ * δ₂) * (star K₁ * δ₂ - star K₂ * δ₁) -
      (Ψ₂ * δ₁ - Ψ₁ * δ₂) * (K₂ * δ₂ - K₁ * δ₁)) /
    (δ₁ ^ 2 + δ₂ ^ 2 - δ₁ * δ₂ * (Ψ₁ * star Ψ₂ + star Ψ₁ * Ψ₂ + K₁ * star K₂ + star K₁ * K₂))

/-- Numerator of the coincident stationary two-`Q`-ball solution (Eq. 937):
`N_{12}(x, t) = i (\omega_1 - \omega_2) (\frac{\lambda_1}{\cosh(\lambda_1 x)} e^{i\omega_1 t} -
  \frac{\lambda_2}{\cosh(\lambda_2 x)} e^{i\omega_2 t})`. -/
def twoQBallNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  Complex.I * ((w₁ - w₂ : ℝ) : ℂ) *
    (((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (w₁ * p.2 : ℂ)) -
      ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (w₂ * p.2 : ℂ)))

/-- Denominator of the coincident stationary two-`Q`-ball solution (Eq. 937):
`D_{12}(x, t) = 1 - \omega_1\omega_2 - \lambda_1\lambda_2 \bigl(\tanh(\lambda_1 x)`
`\tanh(\lambda_2 x) + \frac{\cos(t(\omega_1 - \omega_2))}{\cosh(\lambda_1 x)\cosh(\lambda_2 x)}`
`\bigr)`. -/
def twoQBallDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  1 - w₁ * w₂ - lam₁ * lam₂ *
    (Real.tanh (lam₁ * p.1) * Real.tanh (lam₂ * p.1) +
      Real.cos (p.2 * (w₁ - w₂)) * (Real.cosh (lam₁ * p.1))⁻¹ * (Real.cosh (lam₂ * p.1))⁻¹)

/-- Compact coincident stationary two-`Q`-ball solution `\Psi_{12}(x, t) = N_{12} / D_{12}`
(Eq. 937). -/
def twoQBall (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  twoQBallNum lam₁ lam₂ p / (twoQBallDen lam₁ lam₂ p : ℂ)

theorem twoQBallNum_apply (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallNum lam₁ lam₂ p =
      let w₁ := Real.sqrt (1 - lam₁ ^ 2)
      let w₂ := Real.sqrt (1 - lam₂ ^ 2)
      Complex.I * ((w₁ - w₂ : ℝ) : ℂ) *
        (((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (w₁ * p.2 : ℂ)) -
          ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (w₂ * p.2 : ℂ))) := rfl

theorem twoQBallDen_apply (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallDen lam₁ lam₂ p =
      let w₁ := Real.sqrt (1 - lam₁ ^ 2)
      let w₂ := Real.sqrt (1 - lam₂ ^ 2)
      1 - w₁ * w₂ - lam₁ * lam₂ *
        (Real.tanh (lam₁ * p.1) * Real.tanh (lam₂ * p.1) +
          Real.cos (p.2 * (w₁ - w₂)) * (Real.cosh (lam₁ * p.1))⁻¹ *
            (Real.cosh (lam₂ * p.1))⁻¹) := rfl

theorem twoQBall_apply (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBall lam₁ lam₂ p = twoQBallNum lam₁ lam₂ p / (twoQBallDen lam₁ lam₂ p : ℂ) := rfl

/-- Equivalence of the full boosted formula `boostedTwoQBall` at `v_1 = v_2 = a_1 = a_2 = 0`
with the compact formula `twoQBall` (Eq. 917 → Eq. 937). -/
theorem boostedTwoQBall_stationary_eq (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    boostedTwoQBall lam₁ 0 0 lam₂ 0 0 p = twoQBall lam₁ lam₂ p := by
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  let r₁ := lam₁ * (Real.cosh (lam₁ * p.1))⁻¹
  let r₂ := lam₂ * (Real.cosh (lam₂ * p.1))⁻¹
  let t₁ := lam₁ * Real.tanh (lam₁ * p.1)
  let t₂ := lam₂ * Real.tanh (lam₂ * p.1)
  let e₁ := Complex.exp (Complex.I * (w₁ * p.2 : ℂ))
  let e₂ := Complex.exp (Complex.I * (w₂ * p.2 : ℂ))
  have hδ : boostDelta 0 = 1 := by simp [boostDelta]
  have hΨ₁ : boostedQBall lam₁ 0 0 p = (r₁ : ℂ) * e₁ := by
    simp [boostedQBall, r₁, w₁, e₁]
  have hΨ₂ : boostedQBall lam₂ 0 0 p = (r₂ : ℂ) * e₂ := by
    simp [boostedQBall, r₂, w₂, e₂]
  have hK₁ : boostedKink lam₁ 0 0 p = -(t₁ : ℂ) - Complex.I * (w₁ : ℂ) := by
    simp [boostedKink, t₁, w₁]
  have hK₂ : boostedKink lam₂ 0 0 p = -(t₂ : ℂ) - Complex.I * (w₂ : ℂ) := by
    simp [boostedKink, t₂, w₂]
  have hsK₁ : star (-(t₁ : ℂ) - Complex.I * (w₁ : ℂ)) = -(t₁ : ℂ) + Complex.I * (w₁ : ℂ) := by
    simp
  have hsK₂ : star (-(t₂ : ℂ) - Complex.I * (w₂ : ℂ)) = -(t₂ : ℂ) + Complex.I * (w₂ : ℂ) := by
    simp
  have hse₁ : star e₁ = Complex.exp (-Complex.I * (w₁ * p.2 : ℂ)) := by
    change (starRingEnd ℂ) _ = _
    dsimp [e₁]; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  have hse₂ : star e₂ = Complex.exp (-Complex.I * (w₂ * p.2 : ℂ)) := by
    change (starRingEnd ℂ) _ = _
    dsimp [e₂]; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  have hcos : e₁ * star e₂ + star e₁ * e₂ = (2 * Real.cos (p.2 * (w₁ - w₂)) : ℂ) := by
    rw [hse₁, hse₂]
    have hsub1 : Complex.I * (w₁ * p.2 : ℂ) + -Complex.I * (w₂ * p.2 : ℂ) =
        ((p.2 * (w₁ - w₂) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hsub2 : -Complex.I * (w₁ * p.2 : ℂ) + Complex.I * (w₂ * p.2 : ℂ) =
        -(((p.2 * (w₁ - w₂) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [← Complex.exp_add, ← Complex.exp_add, hsub1, hsub2]
    have hθ := p.2 * (w₁ - w₂)
    have hp1 : Complex.exp ((p.2 * (w₁ - w₂) : ℝ) * Complex.I) =
        (Real.cos (p.2 * (w₁ - w₂)) : ℂ) + (Real.sin (p.2 * (w₁ - w₂)) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hp2 : Complex.exp (-(((p.2 * (w₁ - w₂) : ℝ) : ℂ) * Complex.I)) =
        (Real.cos (p.2 * (w₁ - w₂)) : ℂ) - (Real.sin (p.2 * (w₁ - w₂)) : ℂ) * Complex.I := by
      rw [show -(((p.2 * (w₁ - w₂) : ℝ) : ℂ) * Complex.I) =
          ((-(p.2 * (w₁ - w₂)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hp1, hp2]
    push_cast; ring
  simp only [boostedTwoQBall, hδ, Complex.ofReal_one, one_pow, mul_one, one_mul, hΨ₁, hΨ₂, hK₁,
    hK₂, hsK₁, hsK₂]
  have hnum : ((r₁ : ℂ) * e₁ - (r₂ : ℂ) * e₂) *
        ((-(t₁ : ℂ) + Complex.I * (w₁ : ℂ)) - (-(t₂ : ℂ) + Complex.I * (w₂ : ℂ))) -
      ((r₂ : ℂ) * e₂ - (r₁ : ℂ) * e₁) *
        ((-(t₂ : ℂ) - Complex.I * (w₂ : ℂ)) - (-(t₁ : ℂ) - Complex.I * (w₁ : ℂ))) =
      2 * twoQBallNum lam₁ lam₂ p := by
    simp only [twoQBallNum, r₁, r₂, w₁, w₂, e₁, e₂]
    push_cast
    ring
  have hden : 1 + 1 -
      ((r₁ : ℂ) * e₁ * star ((r₂ : ℂ) * e₂) + star ((r₁ : ℂ) * e₁) * ((r₂ : ℂ) * e₂) +
        (-(t₁ : ℂ) - Complex.I * (w₁ : ℂ)) * (-(t₂ : ℂ) + Complex.I * (w₂ : ℂ)) +
        (-(t₁ : ℂ) + Complex.I * (w₁ : ℂ)) * (-(t₂ : ℂ) - Complex.I * (w₂ : ℂ))) =
      2 * (twoQBallDen lam₁ lam₂ p : ℂ) := by
    have hprod : (r₁ : ℂ) * e₁ * star ((r₂ : ℂ) * e₂) + star ((r₁ : ℂ) * e₁) * ((r₂ : ℂ) * e₂) =
        (r₁ : ℂ) * (r₂ : ℂ) * (e₁ * star e₂ + star e₁ * e₂) := by
      have hr1 : star (r₁ : ℂ) = (r₁ : ℂ) := by simp
      have hr2 : star (r₂ : ℂ) = (r₂ : ℂ) := by simp
      simp only [star_mul, hr1, hr2]; ring
    rw [hprod, hcos]
    dsimp only [r₁, r₂, t₁, t₂, w₁, w₂]
    simp only [twoQBallDen, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination 2 * (Real.sqrt (1 - lam₁ ^ 2) : ℂ) * (Real.sqrt (1 - lam₂ ^ 2) : ℂ) * hI2
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num), twoQBall]

end TwoQBallDefinitions

/-! ### 3. Algebraic Discriminant Identity and Subluminal Disk Bound (Eq. 937) -/

section SubluminalAmplitudeBound

/-- Key exact algebraic identity controlling `D_{12}^2 - |N_{12}|^2` on the unit disk:
let `u_k = \lambda_k / \cosh(\lambda_k x)`, `v_k = \lambda_k \tanh(\lambda_k x)`, `w_k =
\sqrt{1 - \lambda_k^2}` satisfying `u_k^2 + v_k^2 + w_k^2 = 1`, and `c = \cos(t(w_1 - w_2))`.
Then:
`(1 - w_1 w_2 - v_1 v_2 - u_1 u_2 c)^2 - (w_1 - w_2)^2 (u_1^2 + u_2^2 - 2 u_1 u_2 c)
  = (u_1 u_2 c + v_1 v_2 + w_1^2 - w_1 w_2 + w_2^2 - 1)^2 + (v_1 - v_2)^2 (w_1 - w_2)^2`. -/
theorem twoQBall_discriminant_identity {u₁ u₂ v₁ v₂ w₁ w₂ c : ℝ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1) :
    (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) ^ 2 -
        (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c) =
      (u₁ * u₂ * c + v₁ * v₂ + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 +
        (v₁ - v₂) ^ 2 * (w₁ - w₂) ^ 2 := by
  have hu1 : u₁ ^ 2 = 1 - v₁ ^ 2 - w₁ ^ 2 := by linarith
  have hu2 : u₂ ^ 2 = 1 - v₂ ^ 2 - w₂ ^ 2 := by linarith
  rw [hu1, hu2]
  ring

/-- On the open disk `\lambda_1^2 + \lambda_2^2 < 1` with `|\lambda_1| \ne |\lambda_2|`,
`twoQBallDen lam₁ lam₂ p` is strictly positive everywhere on `ℝ^2` and
`‖twoQBall lam₁ lam₂ p‖ < 1` (the `\mathbb{C}`sG denominator `1 - |\Psi_{12}|^2` is positive). -/
theorem twoQBall_den_pos_and_norm_lt_one {lam₁ lam₂ : ℝ} (hdisk : lam₁ ^ 2 + lam₂ ^ 2 < 1)
    (hne : |lam₁| ≠ |lam₂|) (p : ℝ × ℝ) :
    0 < twoQBallDen lam₁ lam₂ p ∧ Complex.normSq (twoQBall lam₁ lam₂ p) < 1 := by
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  let u₁ := lam₁ * (Real.cosh (lam₁ * p.1))⁻¹
  let u₂ := lam₂ * (Real.cosh (lam₂ * p.1))⁻¹
  let v₁ := lam₁ * Real.tanh (lam₁ * p.1)
  let v₂ := lam₂ * Real.tanh (lam₂ * p.1)
  let c := Real.cos (p.2 * (w₁ - w₂))
  have hl1 : lam₁ ^ 2 < 1 := by nlinarith [sq_nonneg lam₂]
  have hl2 : lam₂ ^ 2 < 1 := by nlinarith [sq_nonneg lam₁]
  have hw1 : w₁ ^ 2 = 1 - lam₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hw2 : w₂ ^ 2 = 1 - lam₂ ^ 2 := Real.sq_sqrt (by linarith)
  have hw1pos : 0 < w₁ := Real.sqrt_pos.mpr (by linarith)
  have hw2pos : 0 < w₂ := Real.sqrt_pos.mpr (by linarith)
  have hw12_ne : w₁ ≠ w₂ := by
    intro hw
    have : w₁ ^ 2 = w₂ ^ 2 := by rw [hw]
    have hsq : lam₁ ^ 2 = lam₂ ^ 2 := by linarith
    have habs : |lam₁| = |lam₂| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
    exact hne habs
  have hid1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1 := by
    have ht := one_sub_tanh_sq' (lam₁ * p.1)
    have hcs : (Real.cosh (lam₁ * p.1))⁻¹ ^ 2 + Real.tanh (lam₁ * p.1) ^ 2 = 1 := by linarith
    calc
      u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2
        = lam₁ ^ 2 * ((Real.cosh (lam₁ * p.1))⁻¹ ^ 2 + Real.tanh (lam₁ * p.1) ^ 2) +
            (1 - lam₁ ^ 2) := by rw [hw1]; dsimp [u₁, v₁]; ring
      _ = lam₁ ^ 2 * 1 + (1 - lam₁ ^ 2) := by rw [hcs]
      _ = 1 := by ring
  have hid2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1 := by
    have ht := one_sub_tanh_sq' (lam₂ * p.1)
    have hcs : (Real.cosh (lam₂ * p.1))⁻¹ ^ 2 + Real.tanh (lam₂ * p.1) ^ 2 = 1 := by linarith
    calc
      u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2
        = lam₂ ^ 2 * ((Real.cosh (lam₂ * p.1))⁻¹ ^ 2 + Real.tanh (lam₂ * p.1) ^ 2) +
            (1 - lam₂ ^ 2) := by rw [hw2]; dsimp [u₂, v₂]; ring
      _ = lam₂ ^ 2 * 1 + (1 - lam₂ ^ 2) := by rw [hcs]
      _ = 1 := by ring
  have hden_eq : twoQBallDen lam₁ lam₂ p = 1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c := by
    simp only [twoQBallDen, w₁, w₂, u₁, u₂, v₁, v₂, c]; ring
  have habs_cs : |u₁ * u₂ * c + v₁ * v₂| ≤ |lam₁| * |lam₂| := by
    have hc1 : |c| ≤ 1 := Real.abs_cos_le_one _
    have hu₁v₁ : u₁ ^ 2 + v₁ ^ 2 = lam₁ ^ 2 := by linarith [hid1, hw1]
    have hu₂v₂ : u₂ ^ 2 + v₂ ^ 2 = lam₂ ^ 2 := by linarith [hid2, hw2]
    have htri : |u₁ * u₂ * c + v₁ * v₂| ≤ |u₁| * |u₂| + |v₁| * |v₂| := by
      have h1 := abs_add_le (u₁ * u₂ * c) (v₁ * v₂)
      rw [abs_mul (u₁ * u₂) c, abs_mul u₁ u₂, abs_mul v₁ v₂] at h1
      have hmc : |u₁| * |u₂| * |c| ≤ |u₁| * |u₂| := by
        calc |u₁| * |u₂| * |c| ≤ |u₁| * |u₂| * 1 := by gcongr
        _ = |u₁| * |u₂| := mul_one _
      linarith
    have hcau : (|u₁| * |u₂| + |v₁| * |v₂|) ^ 2 ≤ (|lam₁| * |lam₂|) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs, ← hu₁v₁, ← hu₂v₂]
      nlinarith [sq_nonneg (|u₁| * |v₂| - |v₁| * |u₂|), sq_abs u₁, sq_abs u₂, sq_abs v₁,
        sq_abs v₂]
    have hsq1 : |u₁ * u₂ * c + v₁ * v₂| ^ 2 ≤ (|lam₁| * |lam₂|) ^ 2 := by
      have hnn1 : 0 ≤ |u₁ * u₂ * c + v₁ * v₂| := abs_nonneg _
      have hnn2 : 0 ≤ |u₁| * |u₂| + |v₁| * |v₂| := by positivity
      have hle2 : |u₁ * u₂ * c + v₁ * v₂| ^ 2 ≤ (|u₁| * |u₂| + |v₁| * |v₂|) ^ 2 := by
        nlinarith
      exact hle2.trans hcau
    have hdiff_nn : 0 ≤ (|lam₁| * |lam₂| - |u₁ * u₂ * c + v₁ * v₂|) *
        (|lam₁| * |lam₂| + |u₁ * u₂ * c + v₁ * v₂|) := by linarith
    by_cases hsum0 : |lam₁| * |lam₂| + |u₁ * u₂ * c + v₁ * v₂| = 0
    · have hnn1 : 0 ≤ |u₁ * u₂ * c + v₁ * v₂| := abs_nonneg _
      have hnn2 : 0 ≤ |lam₁| * |lam₂| := by positivity
      linarith
    · have hsum_pos : 0 < |lam₁| * |lam₂| + |u₁ * u₂ * c + v₁ * v₂| := by
        have hnn1 : 0 ≤ |u₁ * u₂ * c + v₁ * v₂| := abs_nonneg _
        have hnn2 : 0 ≤ |lam₁| * |lam₂| := by positivity
        positivity
      have hsub_nn : 0 ≤ |lam₁| * |lam₂| - |u₁ * u₂ * c + v₁ * v₂| :=
        nonneg_of_mul_nonneg_left hdiff_nn hsum_pos
      linarith
  have hden_pos : 0 < twoQBallDen lam₁ lam₂ p := by
    have hprod_lt : |lam₁| * |lam₂| < 1 - w₁ * w₂ := by
      have heq_id : (|lam₁| * |lam₂| + w₁ * w₂) ^ 2 + (|lam₁| * w₂ - w₁ * |lam₂|) ^ 2 =
          (lam₁ ^ 2 + w₁ ^ 2) * (lam₂ ^ 2 + w₂ ^ 2) := by
        have h1 : |lam₁| ^ 2 = lam₁ ^ 2 := sq_abs lam₁
        have h2 : |lam₂| ^ 2 = lam₂ ^ 2 := sq_abs lam₂
        calc
          (|lam₁| * |lam₂| + w₁ * w₂) ^ 2 + (|lam₁| * w₂ - w₁ * |lam₂|) ^ 2
            = (|lam₁| ^ 2 + w₁ ^ 2) * (|lam₂| ^ 2 + w₂ ^ 2) := by ring
          _ = (lam₁ ^ 2 + w₁ ^ 2) * (lam₂ ^ 2 + w₂ ^ 2) := by rw [h1, h2]
      have hs1 : lam₁ ^ 2 + w₁ ^ 2 = 1 := by linarith [hw1]
      have hs2 : lam₂ ^ 2 + w₂ ^ 2 = 1 := by linarith [hw2]
      rw [hs1, hs2, one_mul] at heq_id
      have hdiff_ne : |lam₁| * w₂ ≠ w₁ * |lam₂| := by
        intro he
        have : (|lam₁| * w₂) ^ 2 = (w₁ * |lam₂|) ^ 2 := by rw [he]
        rw [mul_pow, mul_pow, sq_abs, sq_abs, hw1, hw2] at this
        have hsq : lam₁ ^ 2 = lam₂ ^ 2 := by linarith
        have habs : |lam₁| = |lam₂| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
        exact hne habs
      have hpos_diff : 0 < (|lam₁| * w₂ - w₁ * |lam₂|) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff_ne)
      have hstrict : (|lam₁| * |lam₂| + w₁ * w₂) ^ 2 < 1 := by linarith
      have hlt1 : |lam₁| * |lam₂| + w₁ * w₂ < 1 := by
        nlinarith [abs_nonneg lam₁, abs_nonneg lam₂, hw1pos, hw2pos]
      linarith
    have hle : u₁ * u₂ * c + v₁ * v₂ ≤ |u₁ * u₂ * c + v₁ * v₂| := le_abs_self _
    linarith [hden_eq, hle, habs_cs, hprod_lt]
  have hnum_sq : Complex.normSq (twoQBallNum lam₁ lam₂ p) =
      (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c) := by
    have he1 : Complex.exp (Complex.I * (w₁ * p.2 : ℂ)) =
        (Real.cos (w₁ * p.2) : ℂ) + (Real.sin (w₁ * p.2) : ℂ) * Complex.I := by
      rw [mul_comm, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have he2 : Complex.exp (Complex.I * (w₂ * p.2 : ℂ)) =
        (Real.cos (w₂ * p.2) : ℂ) + (Real.sin (w₂ * p.2) : ℂ) * Complex.I := by
      rw [mul_comm, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hns : Complex.normSq
        ((u₁ : ℂ) * Complex.exp (Complex.I * (w₁ * p.2 : ℂ)) -
          (u₂ : ℂ) * Complex.exp (Complex.I * (w₂ * p.2 : ℂ))) =
        u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c := by
      rw [he1, he2]
      simp only [Complex.normSq_apply]
      have hcos_sub : Real.cos (p.2 * (w₁ - w₂)) =
          Real.cos (w₁ * p.2) * Real.cos (w₂ * p.2) +
            Real.sin (w₁ * p.2) * Real.sin (w₂ * p.2) := by
        rw [show p.2 * (w₁ - w₂) = w₁ * p.2 - w₂ * p.2 by ring]
        exact Real.cos_sub _ _
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
      dsimp [c]
      rw [hcos_sub]
      set x₁ := Real.cos (w₁ * p.2)
      set y₁ := Real.sin (w₁ * p.2)
      set x₂ := Real.cos (w₂ * p.2)
      set y₂ := Real.sin (w₂ * p.2)
      have hcc1 : x₁ ^ 2 + y₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hcc2 : x₂ ^ 2 + y₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      calc
        (u₁ * x₁ - u₂ * x₂) * (u₁ * x₁ - u₂ * x₂) +
            (u₁ * y₁ - u₂ * y₂) * (u₁ * y₁ - u₂ * y₂)
          = u₁ ^ 2 * (x₁ ^ 2 + y₁ ^ 2) + u₂ ^ 2 * (x₂ ^ 2 + y₂ ^ 2) -
              2 * u₁ * u₂ * (x₁ * x₂ + y₁ * y₂) := by ring
        _ = u₁ ^ 2 * 1 + u₂ ^ 2 * 1 - 2 * u₁ * u₂ * (x₁ * x₂ + y₁ * y₂) := by
            rw [hcc1, hcc2]
        _ = u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * (x₁ * x₂ + y₁ * y₂) := by ring
    simp only [twoQBallNum, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
    change (1 * ((w₁ - w₂) * (w₁ - w₂))) *
        Complex.normSq ((u₁ : ℂ) * Complex.exp (Complex.I * (w₁ * p.2 : ℂ)) -
          (u₂ : ℂ) * Complex.exp (Complex.I * (w₂ * p.2 : ℂ))) = _
    rw [hns]
    ring
  have hc_sq : c ^ 2 ≤ 1 := by
    dsimp [c]
    nlinarith only [Real.cos_sq_le_one (p.2 * (w₁ - w₂))]
  have hdisc := twoQBall_discriminant_identity (c := c) hid1 hid2
  clear_value w₁ w₂ u₁ u₂ v₁ v₂ c
  have hstrict_term : 0 < (u₁ * u₂ * c + v₁ * v₂ + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 +
      (v₁ - v₂) ^ 2 * (w₁ - w₂) ^ 2 := by
    by_cases hv : v₁ = v₂
    · have hne0 : u₁ * u₂ * c + v₁ * v₂ + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1 ≠ 0 := by
        intro hzero
        have huc : u₁ * u₂ * c = -(v₁ ^ 2 + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) := by
          subst hv; linarith only [hzero]
        have hu1 : u₁ ^ 2 = 1 - v₁ ^ 2 - w₁ ^ 2 := by linarith only [hid1]
        have hu2 : u₂ ^ 2 = 1 - v₁ ^ 2 - w₂ ^ 2 := by subst hv; linarith only [hid2]
        have huc_sq : (u₁ * u₂ * c) ^ 2 ≤ u₁ ^ 2 * u₂ ^ 2 := by
          have : (u₁ * u₂ * c) ^ 2 = (u₁ ^ 2 * u₂ ^ 2) * c ^ 2 := by ring
          rw [this]
          simpa using mul_le_mul_of_nonneg_left hc_sq (mul_nonneg (sq_nonneg u₁) (sq_nonneg u₂))
        have hdiff : u₁ ^ 2 * u₂ ^ 2 - (v₁ ^ 2 + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 =
            (w₁ - w₂) ^ 2 * (lam₁ ^ 2 + lam₂ ^ 2 - 1 - v₁ ^ 2) := by
          rw [hu1, hu2]
          have hlam12 : w₁ ^ 2 + w₂ ^ 2 = 2 - (lam₁ ^ 2 + lam₂ ^ 2) := by linarith only [hw1, hw2]
          linear_combination -((w₁ - w₂) ^ 2) * hlam12
        have hw_sq_pos : 0 < (w₁ - w₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw12_ne)
        have hneg : (w₁ - w₂) ^ 2 * (lam₁ ^ 2 + lam₂ ^ 2 - 1 - v₁ ^ 2) < 0 := by
          nlinarith only [hw_sq_pos, hdisk, sq_nonneg v₁]
        have hsq_eq : (u₁ * u₂ * c) ^ 2 = (v₁ ^ 2 + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 := by
          rw [huc]; ring
        linarith only [huc_sq, hdiff, hneg, hsq_eq]
      have h1pos : 0 < (u₁ * u₂ * c + v₁ * v₂ + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 :=
        sq_pos_of_ne_zero hne0
      have h2nn : 0 ≤ (v₁ - v₂) ^ 2 * (w₁ - w₂) ^ 2 := by positivity
      linarith only [h1pos, h2nn]
    · have h2pos : 0 < (v₁ - v₂) ^ 2 * (w₁ - w₂) ^ 2 :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hw12_ne))
      have h1nn : 0 ≤ (u₁ * u₂ * c + v₁ * v₂ + w₁ ^ 2 - w₁ * w₂ + w₂ ^ 2 - 1) ^ 2 := sq_nonneg _
      linarith
  have hlt : Complex.normSq (twoQBallNum lam₁ lam₂ p) < (twoQBallDen lam₁ lam₂ p) ^ 2 := by
    rw [hnum_sq, hden_eq]
    linarith [hdisc, hstrict_term]
  refine ⟨hden_pos, ?_⟩
  simp only [twoQBall, Complex.normSq_div, Complex.normSq_ofReal]
  have hdsq : 0 < twoQBallDen lam₁ lam₂ p * twoQBallDen lam₁ lam₂ p := mul_pos hden_pos hden_pos
  rw [div_lt_one hdsq]
  simpa [sq] using hlt

/-- Boundary counterexample showing why `\lambda_1^2 + \lambda_2^2 < 1` is sharp for
`|\Psi_{12}| < 1`: on the boundary circle `\lambda_1 = 3/5, \lambda_2 = -4/5` (`\lambda_1^2 +
\lambda_2^2 = 1`), at `x = 0, t = 5\pi` we have `|\Psi_{12}(0, 5\pi)| = 1`! -/
theorem twoQBall_boundary_saturation :
    Complex.normSq (twoQBall (3 / 5) (-4 / 5) (0, 5 * Real.pi)) = 1 := by
  have hw1 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw2 : Real.sqrt (1 - (-4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (-4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden : twoQBallDen (3 / 5) (-4 / 5) (0, 5 * Real.pi) = 25 / 25 - 12 / 25 - 12 / 25 := by
    simp only [twoQBallDen, hw1, hw2, mul_zero, Real.tanh_zero, Real.cosh_zero, inv_one,
      mul_one, zero_add]
    have hpi : 5 * Real.pi * ((4 / 5 : ℝ) - (3 / 5 : ℝ)) = Real.pi := by ring
    rw [hpi, Real.cos_pi]
    norm_num
  have hnum : Complex.normSq (twoQBallNum (3 / 5) (-4 / 5) (0, 5 * Real.pi)) =
      (1 / 25 : ℝ) ^ 2 := by
    have he1 : Complex.exp (Complex.I * ((4 / 5 : ℂ) * (5 * (Real.pi : ℂ)))) = 1 := by
      rw [show Complex.I * ((4 / 5 : ℂ) * (5 * (Real.pi : ℂ))) =
          ((4 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos4 : Real.cos (4 * Real.pi) = 1 := by
        rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
          Real.cos_two_pi]
      have hsin4 : Real.sin (4 * Real.pi) = 0 := by
        rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
          Real.sin_two_pi]
      rw [hcos4, hsin4]
      simp
    have he2 : Complex.exp (Complex.I * ((3 / 5 : ℂ) * (5 * (Real.pi : ℂ)))) = -1 := by
      rw [show Complex.I * ((3 / 5 : ℂ) * (5 * (Real.pi : ℂ))) =
          ((3 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos3 : Real.cos (3 * Real.pi) = -1 := by
        rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
      have hsin3 : Real.sin (3 * Real.pi) = 0 := by
        rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
      rw [hcos3, hsin3]
      simp
    simp only [twoQBallNum, hw1, hw2, mul_zero, Real.cosh_zero, inv_one, mul_one]
    push_cast
    rw [he1, he2]
    simp [Complex.normSq_apply]
    norm_num
  simp only [twoQBall, Complex.normSq_div, Complex.normSq_ofReal]
  rw [hnum, hden]
  norm_num

end SubluminalAmplitudeBound

end Papers.arxiv_2502_09136
