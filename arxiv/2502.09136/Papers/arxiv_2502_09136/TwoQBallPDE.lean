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

public import Papers.arxiv_2502_09136.ComplexSineGordon
public import Papers.arxiv_2502_09136.DressedGenericOscillon

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 5 (Part 2): Integrable $\mathbb{C}$sG PDE and Modulated $\phi^3$ Oscillons

Completes the formalization of Section 5 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`,
Eqs. 907–969):
* Global $U(1)$ phase covariance of the integrable complex sine-Gordon ($\mathbb{C}$sG) PDE
  residual (Eq. 907), degenerate single-$Q$-ball limits `\lambda_2 = 0`, `\lambda_1 = 0`, and
  `\lambda_1 = \lambda_2` of the coincident two-$Q$-ball `\Psi_{12}` (Eq. 937), and continuous
  limit `twoQBall_tendsto_zero_right` as `\lambda_2 \to 0`.
* Regularity `contDiff_twoQBall` (`C^2` on `ℝ^2`), quotient-rule differential identities for
  `\Psi = N / D`, and full pointwise PDE verification `twoQBall_solves_csG`: on the open disk
  `\lambda_1^2 + \lambda_2^2 < 1` (`|\lambda_1| \ne |\lambda_2|`), `\Psi_{12}` solves
  `(1 - |\Psi|^2)(\partial^2 + 1)\Psi = (1 - |\Psi|^2)\Psi|\Psi|^2 -`
  `\bar{\Psi}(\partial_\mu\Psi\partial^\mu\Psi)` identically on `ℝ^2`.
* Modulated two-$Q$-ball `\phi^3` oscillon (Eq. 954) obtained by inserting `\Psi_{12}` into the
  universal dressing map `genericDressedOscillon 1 0`, together with the counterexample
  `erratum_eq954_phi3TwoQBall_counterexample` to the typographical `-1/2` coefficient on
  `\Psi_{12}^2` printed at Eq. (954) (where the dressing formula gives `-1/5`).

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 5, Eqs. (907), (937), (954).

## Formalization Notes

* Eq. (954): in `\phi_R = \sqrt{3/5}\,\Psi_{12} + c_2 \Psi_{12}^2 + (3/5)|\Psi_{12}|^2 +`
  `(1/20)\sqrt{3/5}\,\Psi_{12}^3 + \text{c.c.}`, the paper prints `c_2 = -1/2` whereas the
  universal dressing map (Eq. 474, `a_3 = 1, a_4 = 0, \kappa = \sqrt{5/3}`) gives
  `c_2 = -a_3 / (3\kappa^2) = -1/5`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma diffAt_fst' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (s, y)) x :=
  (hF (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma diffAt_snd' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (x, s)) y :=
  (hF (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)

/-! ### 1. Global $U(1)$ Covariance and Degenerate Single-$Q$-Ball Limits (Eqs. 907, 937) -/

section PhaseAndLimits

/-- Global $U(1)$ phase covariance of the $\mathbb{C}$sG PDE residual (Eq. 907): multiplying
`\Psi` by a unit-modulus constant `c \in \mathbb{C}` (`|c|^2 = 1`) multiplies `csGPdeResidual` by
`c`. -/
theorem csGPdeResidual_const_phase {c : ℂ} (hc : Complex.normSq c = 1)
    (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csGPdeResidual (fun q ↦ c * Ψ q) p = c * csGPdeResidual Ψ p := by
  have hns : Complex.normSq (c * Ψ p) = Complex.normSq (Ψ p) := by
    rw [Complex.normSq_mul, hc, one_mul]
  have hkg : kleinGordonOp (fun q ↦ c * Ψ q) p = c * kleinGordonOp Ψ p :=
    kleinGordonOp_const_mul c Ψ p
  have hpx : partialX (fun q ↦ c * Ψ q) p = c * partialX Ψ p :=
    partialX_const_mul c Ψ p
  have hpt : partialT (fun q ↦ c * Ψ q) p = c * partialT Ψ p :=
    partialT_const_mul c Ψ p
  have hgrad : minkowskiGradientSq (fun q ↦ c * Ψ q) p = c ^ 2 * minkowskiGradientSq Ψ p := by
    simp only [minkowskiGradientSq_apply, hpx, hpt]
    ring
  have hstar_c : star c * c = 1 := by
    have hmc : c * star c = (Complex.normSq c : ℂ) := by
      change c * starRingEnd ℂ c = _; exact Complex.mul_conj c
    rw [mul_comm, hmc, hc, Complex.ofReal_one]
  simp only [csGPdeResidual_apply, hns, hkg, hgrad, star_mul]
  calc
    ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * (c * kleinGordonOp Ψ p) -
        ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * (c * Ψ p) * (Complex.normSq (Ψ p) : ℂ) +
      star (Ψ p) * star c * (c ^ 2 * minkowskiGradientSq Ψ p)
      = c * (((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * kleinGordonOp Ψ p -
          ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * Ψ p * (Complex.normSq (Ψ p) : ℂ)) +
        (star c * c) * c * star (Ψ p) * minkowskiGradientSq Ψ p := by ring
    _ = c * (((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * kleinGordonOp Ψ p -
          ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * Ψ p * (Complex.normSq (Ψ p) : ℂ)) +
        1 * c * star (Ψ p) * minkowskiGradientSq Ψ p := by rw [hstar_c]
    _ = c * (((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * kleinGordonOp Ψ p -
          ((1 - Complex.normSq (Ψ p) : ℝ) : ℂ) * Ψ p * (Complex.normSq (Ψ p) : ℂ) +
        star (Ψ p) * minkowskiGradientSq Ψ p) := by ring

/-- Setting `\lambda_2 = 0` in the coincident two-$Q$-ball formula (Eq. 937) reduces `\Psi_{12}`
to `-i \Psi_{\lambda_1}` (single $Q$-ball rotated by `-i`). -/
theorem twoQBall_zero_right (lam₁ : ℝ) (p : ℝ × ℝ) :
    twoQBall lam₁ 0 p = -Complex.I * stationaryQBall lam₁ p := by
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  have hw2 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by simp
  have hnum : twoQBallNum lam₁ 0 p =
      Complex.I * ((w₁ : ℂ) - 1) * stationaryQBall lam₁ p := by
    simp only [twoQBallNum_apply, hw2, stationaryQBall_apply, w₁]
    push_cast
    ring
  have hden : (twoQBallDen lam₁ 0 p : ℂ) = 1 - (w₁ : ℂ) := by
    simp only [twoQBallDen_apply, hw2, w₁]
    push_cast
    ring
  simp only [twoQBall_apply, hnum, hden]
  by_cases hw : w₁ = 1
  · have hlam0 : lam₁ = 0 := by
      by_cases hle : lam₁ ^ 2 ≤ 1
      · have hsq : w₁ ^ 2 = 1 - lam₁ ^ 2 := Real.sq_sqrt (by linarith)
        rw [hw] at hsq
        have hl2 : lam₁ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hl2
      · have hneg : 1 - lam₁ ^ 2 < 0 := by linarith
        have hw0 : w₁ = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        linarith
    rw [hw, hlam0]
    simp [stationaryQBall_apply]
  · have hne : (1 : ℂ) - (w₁ : ℂ) ≠ 0 := by
      intro h
      apply hw
      have h1 : (w₁ : ℂ) = 1 := sub_eq_zero.mp h |>.symm
      exact Complex.ofReal_injective h1
    field_simp [hne]
    ring

/-- Setting `\lambda_1 = 0` in the coincident two-$Q$-ball formula (Eq. 937) reduces `\Psi_{12}`
to `-i \Psi_{\lambda_2}` (single $Q$-ball rotated by `-i`, demonstrating
`\lambda_1 \leftrightarrow \lambda_2` symmetry of Eq. 937). -/
theorem twoQBall_zero_left (lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBall 0 lam₂ p = -Complex.I * stationaryQBall lam₂ p := by
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  have hw1 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by simp
  have hnum : twoQBallNum 0 lam₂ p =
      Complex.I * (1 - (w₂ : ℂ)) * (-stationaryQBall lam₂ p) := by
    simp only [twoQBallNum_apply, hw1, stationaryQBall_apply, w₂]
    push_cast
    ring
  have hden : (twoQBallDen 0 lam₂ p : ℂ) = 1 - (w₂ : ℂ) := by
    simp only [twoQBallDen_apply, hw1, w₂]
    push_cast
    ring
  simp only [twoQBall_apply, hnum, hden]
  by_cases hw : w₂ = 1
  · have hlam0 : lam₂ = 0 := by
      by_cases hle : lam₂ ^ 2 ≤ 1
      · have hsq : w₂ ^ 2 = 1 - lam₂ ^ 2 := Real.sq_sqrt (by linarith)
        rw [hw] at hsq
        have hl2 : lam₂ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hl2
      · have hneg : 1 - lam₂ ^ 2 < 0 := by linarith
        have hw0 : w₂ = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        linarith
    rw [hw, hlam0]
    simp [stationaryQBall_apply]
  · have hne : (1 : ℂ) - (w₂ : ℂ) ≠ 0 := by
      intro h
      apply hw
      have h1 : (w₂ : ℂ) = 1 := sub_eq_zero.mp h |>.symm
      exact Complex.ofReal_injective h1
    field_simp [hne]

/-- On the diagonal `\lambda_1 = \lambda_2`, the coincident two-$Q$-ball numerator vanishes
identically (`\Psi_{\lambda,\lambda} = 0`). -/
theorem twoQBall_diag (lam : ℝ) (p : ℝ × ℝ) :
    twoQBall lam lam p = 0 := by
  simp [twoQBall_apply, twoQBallNum_apply]

/-- As `\lambda_2 \to 0`, the coincident two-$Q$-ball `\Psi_{12}(\lambda_1, \lambda_2)(p)`
converges pointwise to the single rotated $Q$-ball `-i \Psi_{\lambda_1}(p)` (Eq. 937). -/
theorem twoQBall_tendsto_zero_right (lam₁ : ℝ) (p : ℝ × ℝ) :
    Filter.Tendsto (fun lam₂ ↦ twoQBall lam₁ lam₂ p) (𝓝 0)
      (𝓝 (-Complex.I * stationaryQBall lam₁ p)) := by
  have hsq : Continuous (fun lam₂ : ℝ ↦ Real.sqrt (1 - lam₂ ^ 2)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hch : Continuous (fun lam₂ : ℝ ↦ (Real.cosh (lam₂ * p.1))⁻¹) :=
    (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).inv₀
      (fun _ ↦ (Real.cosh_pos _).ne')
  have hamp : Continuous (fun lam₂ : ℝ ↦ ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.mul hch)
  have hexp : Continuous (fun lam₂ : ℝ ↦
      Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul ((Complex.continuous_ofReal.comp hsq).mul continuous_const))
  by_cases h1 : lam₁ = 0
  · subst h1
    have heq : (fun lam₂ ↦ twoQBall 0 lam₂ p) =
        fun lam₂ ↦ -Complex.I * stationaryQBall lam₂ p :=
      funext fun lam₂ ↦ twoQBall_zero_left lam₂ p
    rw [heq]
    have hcont : Continuous (fun lam₂ ↦ -Complex.I * stationaryQBall lam₂ p) := by
      have h0 : Continuous (fun lam₂ ↦ -Complex.I *
          (((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ)))) :=
        Continuous.mul continuous_const (Continuous.mul hamp hexp)
      simpa only [stationaryQBall_apply] using h0
    exact hcont.continuousAt.tendsto
  · have hden0_real : twoQBallDen lam₁ 0 p ≠ 0 := by
      intro h0
      have hden_val : twoQBallDen lam₁ 0 p = 1 - Real.sqrt (1 - lam₁ ^ 2) := by
        simp [twoQBallDen_apply]
      rw [hden_val] at h0
      have hsqrt : Real.sqrt (1 - lam₁ ^ 2) = 1 := by linarith
      by_cases hnonneg : 0 ≤ 1 - lam₁ ^ 2
      · have hsq1 := Real.sq_sqrt hnonneg
        rw [hsqrt] at hsq1
        have hl2 : lam₁ ^ 2 = 0 := by linarith
        exact h1 (sq_eq_zero_iff.mp hl2)
      · have hz := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg)
        linarith
    have hden0 : (twoQBallDen lam₁ 0 p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden0_real
    have hth : Continuous (fun lam₂ : ℝ ↦ Real.tanh (lam₂ * p.1)) :=
      (Real.contDiff_tanh : ContDiff ℝ 0 Real.tanh).continuous.comp
        (continuous_id.mul continuous_const)
    have hnum_cont : Continuous (fun lam₂ ↦ twoQBallNum lam₁ lam₂ p) := by
      have hw : Continuous (fun lam₂ : ℝ ↦
          ((Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub hsq)
      have hsub : Continuous (fun lam₂ : ℝ ↦
          ((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ)) -
            ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))) :=
        continuous_const.sub (hamp.mul hexp)
      have h0 : Continuous (fun lam₂ ↦ Complex.I *
          ((Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2) : ℝ) : ℂ) *
            (((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ)) -
              ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ)))) :=
        (continuous_const.mul hw).mul hsub
      simpa only [twoQBallNum_apply] using h0
    have hden_cont : Continuous (fun lam₂ ↦ (twoQBallDen lam₁ lam₂ p : ℂ)) := by
      have hcos : Continuous (fun lam₂ : ℝ ↦
          Real.cos (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2)))) :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub hsq))
      have h0 : Continuous (fun lam₂ ↦
          1 - Real.sqrt (1 - lam₁ ^ 2) * Real.sqrt (1 - lam₂ ^ 2) - lam₁ * lam₂ *
            (Real.tanh (lam₁ * p.1) * Real.tanh (lam₂ * p.1) +
              Real.cos (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2))) *
                (Real.cosh (lam₁ * p.1))⁻¹ * (Real.cosh (lam₂ * p.1))⁻¹)) :=
        (continuous_const.sub (continuous_const.mul hsq)).sub
          ((continuous_const.mul continuous_id).mul
            ((continuous_const.mul hth).add ((hcos.mul continuous_const).mul hch)))
      have hreal : Continuous (fun lam₂ ↦ twoQBallDen lam₁ lam₂ p) := by
        simpa only [twoQBallDen_apply] using h0
      exact Complex.continuous_ofReal.comp hreal
    have hdiv : ContinuousAt (fun lam₂ ↦ twoQBall lam₁ lam₂ p) 0 := by
      have heq : (fun lam₂ ↦ twoQBall lam₁ lam₂ p) =
          fun lam₂ ↦ twoQBallNum lam₁ lam₂ p / (twoQBallDen lam₁ lam₂ p : ℂ) :=
        funext fun lam₂ ↦ twoQBall_apply lam₁ lam₂ p
      rw [heq]
      exact hnum_cont.continuousAt.div hden_cont.continuousAt hden0
    simpa only [twoQBall_zero_right] using hdiv.tendsto

end PhaseAndLimits

/-! ### 2. Quotient-Rule Differential Identities for `\Psi = N / D` -/

section QuotientPDE

private lemma partialX_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 1 N) (hD : ContDiff ℝ 1 D) {p : ℝ × ℝ} (hp : D p ≠ 0) :
    partialX (fun q ↦ N q / (D q : ℂ)) p =
      (partialX N p * (D p : ℂ) - N p * ((partialX D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2 := by
  have hN1 : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hD1 : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hNx : HasDerivAt (fun x ↦ N (x, p.2)) (partialX N p) p.1 :=
    (diffAt_fst' hN1 p.1 p.2).hasDerivAt
  have hDx : HasDerivAt (fun x ↦ (D (x, p.2) : ℂ)) ((partialX D p : ℝ) : ℂ) p.1 := by
    have h1 : HasDerivAt (fun x ↦ D (x, p.2)) (partialX D p) p.1 :=
      (diffAt_fst' hD1 p.1 p.2).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 h1).congr_deriv (by simp)
  have hDp : (D (p.1, p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hdiv : HasDerivAt (fun x ↦ N (x, p.2) / (D (x, p.2) : ℂ))
      ((partialX N p * (D p : ℂ) - N p * ((partialX D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2) p.1 :=
    hNx.div hDx hDp
  exact hdiv.deriv

private lemma partialT_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 1 N) (hD : ContDiff ℝ 1 D) {p : ℝ × ℝ} (hp : D p ≠ 0) :
    partialT (fun q ↦ N q / (D q : ℂ)) p =
      (partialT N p * (D p : ℂ) - N p * ((partialT D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2 := by
  have hN1 : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hD1 : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hNt : HasDerivAt (fun t ↦ N (p.1, t)) (partialT N p) p.2 :=
    (diffAt_snd' hN1 p.1 p.2).hasDerivAt
  have hDt : HasDerivAt (fun t ↦ (D (p.1, t) : ℂ)) ((partialT D p : ℝ) : ℂ) p.2 := by
    have h1 : HasDerivAt (fun t ↦ D (p.1, t)) (partialT D p) p.2 :=
      (diffAt_snd' hD1 p.1 p.2).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 h1).congr_deriv (by simp)
  have hDp : (D (p.1, p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hdiv : HasDerivAt (fun t ↦ N (p.1, t) / (D (p.1, t) : ℂ))
      ((partialT N p * (D p : ℂ) - N p * ((partialT D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2) p.2 :=
    hNt.div hDt hDp
  exact hdiv.deriv

private lemma partialXX_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hD : ContDiff ℝ 2 D) {p : ℝ × ℝ} (hp : D p ≠ 0) :
    partialX (partialX (fun q ↦ N q / (D q : ℂ))) p =
      ((partialX (partialX N) p * (D p : ℂ) -
          N p * ((partialX (partialX D) p : ℝ) : ℂ)) * (D p : ℂ) -
        2 * (partialX N p * (D p : ℂ) - N p * ((partialX D p : ℝ) : ℂ)) *
          ((partialX D p : ℝ) : ℂ)) /
        (D p : ℂ) ^ 3 := by
  have hN1 : ContDiff ℝ 1 N := hN.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by norm_num)
  have hN1d : Differentiable ℝ N := hN1.differentiable (by norm_num)
  have hD1d : Differentiable ℝ D := hD1.differentiable (by norm_num)
  have hNx_d : Differentiable ℝ (partialX N) :=
    (contDiff_partialX (n := 1) hN).differentiable (by norm_num)
  have hDx_d : Differentiable ℝ (partialX D) :=
    (contDiff_partialX (n := 1) hD).differentiable (by norm_num)
  let num : ℝ × ℝ → ℂ := fun q ↦ partialX N q * (D q : ℂ) - N q * ((partialX D q : ℝ) : ℂ)
  let den : ℝ × ℝ → ℂ := fun q ↦ (D q : ℂ) ^ 2
  have hnum_x : HasDerivAt (fun x ↦ num (x, p.2))
      (partialX (partialX N) p * (D p : ℂ) + partialX N p * ((partialX D p : ℝ) : ℂ) -
        (partialX N p * ((partialX D p : ℝ) : ℂ) +
          N p * ((partialX (partialX D) p : ℝ) : ℂ))) p.1 := by
    have h1 : HasDerivAt (fun x ↦ partialX N (x, p.2)) (partialX (partialX N) p) p.1 :=
      (diffAt_fst' hNx_d p.1 p.2).hasDerivAt
    have h2r : HasDerivAt (fun x ↦ D (x, p.2)) (partialX D p) p.1 :=
      (diffAt_fst' hD1d p.1 p.2).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ (D (x, p.2) : ℂ)) ((partialX D p : ℝ) : ℂ) p.1 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 h2r).congr_deriv (by simp)
    have h3 : HasDerivAt (fun x ↦ N (x, p.2)) (partialX N p) p.1 :=
      (diffAt_fst' hN1d p.1 p.2).hasDerivAt
    have h4r : HasDerivAt (fun x ↦ partialX D (x, p.2)) (partialX (partialX D) p) p.1 :=
      (diffAt_fst' hDx_d p.1 p.2).hasDerivAt
    have h4 : HasDerivAt (fun x ↦ ((partialX D (x, p.2) : ℝ) : ℂ))
        ((partialX (partialX D) p : ℝ) : ℂ) p.1 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 h4r).congr_deriv (by simp)
    exact (h1.mul h2).sub (h3.mul h4)
  have hden_x : HasDerivAt (fun x ↦ den (x, p.2))
      (2 * (D p : ℂ) * ((partialX D p : ℝ) : ℂ)) p.1 := by
    have h2r : HasDerivAt (fun x ↦ D (x, p.2)) (partialX D p) p.1 :=
      (diffAt_fst' hD1d p.1 p.2).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ (D (x, p.2) : ℂ)) ((partialX D p : ℝ) : ℂ) p.1 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 h2r).congr_deriv (by simp)
    refine (h2.pow 2).congr_deriv ?_
    change (2 : ℂ) * (D p : ℂ) ^ (2 - 1) * ((partialX D p : ℝ) : ℂ) =
      2 * (D p : ℂ) * ((partialX D p : ℝ) : ℂ)
    ring
  have hDp : (D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hden_ne : den (p.1, p.2) ≠ 0 := pow_ne_zero 2 hDp
  have hdiv := hnum_x.div hden_x hden_ne
  have hev : (fun x ↦ partialX (fun q ↦ N q / (D q : ℂ)) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ num (x, p.2) / den (x, p.2) := by
    have hopen : IsOpen {x : ℝ | D (x, p.2) ≠ 0} :=
      isOpen_ne.preimage (hD1d.continuous.comp (continuous_id.prodMk continuous_const))
    filter_upwards [hopen.mem_nhds hp] with x hx
    exact partialX_div_ofReal hN1 hD1 hx
  have hderiv : deriv (fun x ↦ partialX (fun q ↦ N q / (D q : ℂ)) (x, p.2)) p.1 =
      deriv (fun x ↦ num (x, p.2) / den (x, p.2)) p.1 := hev.deriv_eq
  have hdiv_eq : deriv (fun x ↦ num (x, p.2) / den (x, p.2)) p.1 =
      ((partialX (partialX N) p * (D p : ℂ) + partialX N p * ((partialX D p : ℝ) : ℂ) -
        (partialX N p * ((partialX D p : ℝ) : ℂ) +
          N p * ((partialX (partialX D) p : ℝ) : ℂ))) * den (p.1, p.2) -
        num (p.1, p.2) * (2 * (D p : ℂ) * ((partialX D p : ℝ) : ℂ))) /
      den (p.1, p.2) ^ 2 := hdiv.deriv
  change deriv (fun x ↦ partialX (fun q ↦ N q / (D q : ℂ)) (x, p.2)) p.1 = _
  rw [hderiv, hdiv_eq]
  dsimp [num, den]
  field_simp [hDp]
  ring

private lemma partialTT_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hD : ContDiff ℝ 2 D) {p : ℝ × ℝ} (hp : D p ≠ 0) :
    partialT (partialT (fun q ↦ N q / (D q : ℂ))) p =
      ((partialT (partialT N) p * (D p : ℂ) -
          N p * ((partialT (partialT D) p : ℝ) : ℂ)) * (D p : ℂ) -
        2 * (partialT N p * (D p : ℂ) - N p * ((partialT D p : ℝ) : ℂ)) *
          ((partialT D p : ℝ) : ℂ)) /
        (D p : ℂ) ^ 3 := by
  have hN1 : ContDiff ℝ 1 N := hN.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by norm_num)
  have hN1d : Differentiable ℝ N := hN1.differentiable (by norm_num)
  have hD1d : Differentiable ℝ D := hD1.differentiable (by norm_num)
  have hNt_d : Differentiable ℝ (partialT N) :=
    (contDiff_partialT (n := 1) hN).differentiable (by norm_num)
  have hDt_d : Differentiable ℝ (partialT D) :=
    (contDiff_partialT (n := 1) hD).differentiable (by norm_num)
  let num : ℝ × ℝ → ℂ := fun q ↦ partialT N q * (D q : ℂ) - N q * ((partialT D q : ℝ) : ℂ)
  let den : ℝ × ℝ → ℂ := fun q ↦ (D q : ℂ) ^ 2
  have hnum_t : HasDerivAt (fun t ↦ num (p.1, t))
      (partialT (partialT N) p * (D p : ℂ) + partialT N p * ((partialT D p : ℝ) : ℂ) -
        (partialT N p * ((partialT D p : ℝ) : ℂ) +
          N p * ((partialT (partialT D) p : ℝ) : ℂ))) p.2 := by
    have h1 : HasDerivAt (fun t ↦ partialT N (p.1, t)) (partialT (partialT N) p) p.2 :=
      (diffAt_snd' hNt_d p.1 p.2).hasDerivAt
    have h2r : HasDerivAt (fun t ↦ D (p.1, t)) (partialT D p) p.2 :=
      (diffAt_snd' hD1d p.1 p.2).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ (D (p.1, t) : ℂ)) ((partialT D p : ℝ) : ℂ) p.2 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 h2r).congr_deriv (by simp)
    have h3 : HasDerivAt (fun t ↦ N (p.1, t)) (partialT N p) p.2 :=
      (diffAt_snd' hN1d p.1 p.2).hasDerivAt
    have h4r : HasDerivAt (fun t ↦ partialT D (p.1, t)) (partialT (partialT D) p) p.2 :=
      (diffAt_snd' hDt_d p.1 p.2).hasDerivAt
    have h4 : HasDerivAt (fun t ↦ ((partialT D (p.1, t) : ℝ) : ℂ))
        ((partialT (partialT D) p : ℝ) : ℂ) p.2 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 h4r).congr_deriv (by simp)
    exact (h1.mul h2).sub (h3.mul h4)
  have hden_t : HasDerivAt (fun t ↦ den (p.1, t))
      (2 * (D p : ℂ) * ((partialT D p : ℝ) : ℂ)) p.2 := by
    have h2r : HasDerivAt (fun t ↦ D (p.1, t)) (partialT D p) p.2 :=
      (diffAt_snd' hD1d p.1 p.2).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ (D (p.1, t) : ℂ)) ((partialT D p : ℝ) : ℂ) p.2 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 h2r).congr_deriv (by simp)
    refine (h2.pow 2).congr_deriv ?_
    change (2 : ℂ) * (D p : ℂ) ^ (2 - 1) * ((partialT D p : ℝ) : ℂ) =
      2 * (D p : ℂ) * ((partialT D p : ℝ) : ℂ)
    ring
  have hDp : (D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hden_ne : den (p.1, p.2) ≠ 0 := pow_ne_zero 2 hDp
  have hdiv := hnum_t.div hden_t hden_ne
  have hev : (fun t ↦ partialT (fun q ↦ N q / (D q : ℂ)) (p.1, t)) =ᶠ[𝓝 p.2]
      fun t ↦ num (p.1, t) / den (p.1, t) := by
    have hopen : IsOpen {t : ℝ | D (p.1, t) ≠ 0} :=
      isOpen_ne.preimage (hD1d.continuous.comp (continuous_const.prodMk continuous_id))
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact partialT_div_ofReal hN1 hD1 ht
  have hderiv : deriv (fun t ↦ partialT (fun q ↦ N q / (D q : ℂ)) (p.1, t)) p.2 =
      deriv (fun t ↦ num (p.1, t) / den (p.1, t)) p.2 := hev.deriv_eq
  have hdiv_eq : deriv (fun t ↦ num (p.1, t) / den (p.1, t)) p.2 =
      ((partialT (partialT N) p * (D p : ℂ) + partialT N p * ((partialT D p : ℝ) : ℂ) -
        (partialT N p * ((partialT D p : ℝ) : ℂ) +
          N p * ((partialT (partialT D) p : ℝ) : ℂ))) * den (p.1, p.2) -
        num (p.1, p.2) * (2 * (D p : ℂ) * ((partialT D p : ℝ) : ℂ))) /
      den (p.1, p.2) ^ 2 := hdiv.deriv
  change deriv (fun t ↦ partialT (fun q ↦ N q / (D q : ℂ)) (p.1, t)) p.2 = _
  rw [hderiv, hdiv_eq]
  dsimp [num, den]
  field_simp [hDp]
  ring

/-- Cleared-denominator polynomial identity for `csGPdeResidual (N / D)` where `N : ℝ^2 → ℂ` and
`D : ℝ^2 → ℝ` (`D p ≠ 0`). -/
theorem csGPdeResidual_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hD : ContDiff ℝ 2 D) {p : ℝ × ℝ} (hp : D p ≠ 0) :
    (D p : ℂ) ^ 5 * csGPdeResidual (fun q ↦ N q / (D q : ℂ)) p =
      ((D p ^ 2 - Complex.normSq (N p) : ℝ) : ℂ) *
        ((dAlembertian N p + N p) * (D p : ℂ) ^ 2 -
            2 * (partialT N p * ((partialT D p : ℝ) : ℂ) -
              partialX N p * ((partialX D p : ℝ) : ℂ)) * (D p : ℂ) -
            N p * ((dAlembertian D p : ℝ) : ℂ) * (D p : ℂ) +
            2 * N p * (((partialT D p : ℝ) : ℂ) ^ 2 - ((partialX D p : ℝ) : ℂ) ^ 2)) -
      ((D p ^ 2 - Complex.normSq (N p) : ℝ) : ℂ) * N p * (Complex.normSq (N p) : ℂ) +
      star (N p) *
        ((partialT N p ^ 2 - partialX N p ^ 2) * (D p : ℂ) ^ 2 -
          2 * N p * (partialT N p * ((partialT D p : ℝ) : ℂ) -
            partialX N p * ((partialX D p : ℝ) : ℂ)) *
            (D p : ℂ) +
          N p ^ 2 * (((partialT D p : ℝ) : ℂ) ^ 2 - ((partialX D p : ℝ) : ℂ) ^ 2)) := by
  have hN1 : ContDiff ℝ 1 N := hN.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by norm_num)
  have hDp : (D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hpx := partialX_div_ofReal hN1 hD1 hp
  have hpt := partialT_div_ofReal hN1 hD1 hp
  have hpxx := partialXX_div_ofReal hN hD hp
  have hptt := partialTT_div_ofReal hN hD hp
  have hns_div : ((1 - Complex.normSq (N p / (D p : ℂ)) : ℝ) : ℂ) =
      ((D p ^ 2 - Complex.normSq (N p) : ℝ) : ℂ) / (D p : ℂ) ^ 2 := by
    simp only [Complex.normSq_div, Complex.normSq_ofReal]
    push_cast
    field_simp [hDp]
  have hns_val : (Complex.normSq (N p / (D p : ℂ)) : ℂ) =
      (Complex.normSq (N p) : ℂ) / (D p : ℂ) ^ 2 := by
    simp only [Complex.normSq_div, Complex.normSq_ofReal]
    push_cast
    ring
  have hstar_div : star (N p / (D p : ℂ)) = star (N p) / (D p : ℂ) := by
    have hDs : star (D p : ℂ) = (D p : ℂ) := by simp
    simp only [star_div₀, hDs]
  simp only [csGPdeResidual_apply, kleinGordonOp_apply, dAlembertian_apply,
    minkowskiGradientSq_apply, hpx, hpt, hpxx, hptt, hns_div, hns_val, hstar_div]
  push_cast
  field_simp [hDp]
  ring

end QuotientPDE

/-! ### 3. Exact Pointwise Verification of the Two-$Q$-Ball $\mathbb{C}$sG Solution (Eq. 937) -/

section TwoQBallPDEProof

/-- The two-$Q$-ball numerator `twoQBallNum lam₁ lam₂` is `C^2` smooth on `ℝ^2` (Eq. 937). -/
theorem contDiff_twoQBallNum (lam₁ lam₂ : ℝ) :
    ContDiff ℝ 2 (twoQBallNum lam₁ lam₂) := by
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (w₁ * p.2 : ℂ))) := by
    have hr : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).inv
          (fun p ↦ (Real.cosh_pos _).ne')))
    have harg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.I * ((w₁ : ℂ) * (p.2 : ℂ))) :=
      contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
    have he : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (w₁ * p.2 : ℂ))) :=
      harg.cexp
    exact hr.mul he
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (w₂ * p.2 : ℂ))) := by
    have hr : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).inv
          (fun p ↦ (Real.cosh_pos _).ne')))
    have harg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.I * ((w₂ : ℂ) * (p.2 : ℂ))) :=
      contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
    have he : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (w₂ * p.2 : ℂ))) :=
      harg.cexp
    exact hr.mul he
  exact contDiff_const.mul (h1.sub h2)

/-- The two-$Q$-ball denominator `twoQBallDen lam₁ lam₂` is `C^2` smooth on `ℝ^2` (Eq. 937). -/
theorem contDiff_twoQBallDen (lam₁ lam₂ : ℝ) :
    ContDiff ℝ 2 (twoQBallDen lam₁ lam₂) := by
  let w₁ := Real.sqrt (1 - lam₁ ^ 2)
  let w₂ := Real.sqrt (1 - lam₂ ^ 2)
  have ht1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.tanh (lam₁ * p.1)) :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_fst)
  have ht2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.tanh (lam₂ * p.1)) :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_fst)
  have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos (p.2 * (w₁ - w₂))) :=
    Real.contDiff_cos.comp (contDiff_snd.mul contDiff_const)
  have hch1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.cosh (lam₁ * p.1))⁻¹) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).inv (fun p ↦ (Real.cosh_pos _).ne')
  have hch2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.cosh (lam₂ * p.1))⁻¹) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).inv (fun p ↦ (Real.cosh_pos _).ne')
  exact contDiff_const.sub (contDiff_const.mul ((ht1.mul ht2).add ((hc.mul hch1).mul hch2)))

/-- On the open disk `\lambda_1^2 + \lambda_2^2 < 1` with `|\lambda_1| \ne |\lambda_2|`, the
coincident two-$Q$-ball `\Psi_{12}` is `C^2` smooth on `ℝ^2` (Eq. 937). -/
theorem contDiff_twoQBall {lam₁ lam₂ : ℝ} (hdisk : lam₁ ^ 2 + lam₂ ^ 2 < 1)
    (hne : |lam₁| ≠ |lam₂|) :
    ContDiff ℝ 2 (twoQBall lam₁ lam₂) := by
  have heq : twoQBall lam₁ lam₂ =
      fun p ↦ twoQBallNum lam₁ lam₂ p * ((twoQBallDen lam₁ lam₂ p : ℂ))⁻¹ := by
    ext p
    rw [twoQBall_apply, div_eq_mul_inv]
  rw [heq]
  exact (contDiff_twoQBallNum lam₁ lam₂).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_twoQBallDen lam₁ lam₂)).inv
      (fun p ↦ Complex.ofReal_ne_zero.mpr (twoQBall_den_pos_and_norm_lt_one hdisk hne p).1.ne'))

private lemma hasDerivAt_sech_mode (lam x : ℝ) :
    HasDerivAt (fun s ↦ lam * (Real.cosh (lam * s))⁻¹)
      (-(lam * (Real.cosh (lam * x))⁻¹) * (lam * Real.tanh (lam * x))) x := by
  have hd := (hasDerivAt_inv_cosh_mul lam x).const_mul lam
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_tanh_mode (lam x : ℝ) :
    HasDerivAt (fun s ↦ lam * Real.tanh (lam * s))
      ((lam * (Real.cosh (lam * x))⁻¹) ^ 2) x := by
  have h1 : HasDerivAt (fun s ↦ lam * s) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h2 := (Real.hasDerivAt_tanh (lam * x)).comp x h1
  have h3 := h2.const_mul lam
  refine h3.congr_deriv ?_
  ring

private lemma hasDerivAt_cexp_mode (w t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((w : ℂ) * (s : ℂ))))
      (Complex.I * (w : ℂ) * Complex.exp (Complex.I * ((w : ℂ) * (t : ℂ)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  have h2 : HasDerivAt (fun s : ℝ ↦ ((w * s : ℝ) : ℂ)) (w : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
  have h3 := (h2.const_mul Complex.I).cexp
  have heq : (fun s : ℝ ↦ Complex.exp (Complex.I * ((w * s : ℝ) : ℂ))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * ((w : ℂ) * (s : ℂ))) := by
    ext s; rw [Complex.ofReal_mul]
  rw [heq] at h3
  refine h3.congr_deriv ?_
  rw [Complex.ofReal_mul]; ring

private lemma twoQBallNum_partials (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    let w₁ : ℂ := (Real.sqrt (1 - lam₁ ^ 2) : ℝ)
    let w₂ : ℂ := (Real.sqrt (1 - lam₂ ^ 2) : ℝ)
    let u₁ : ℂ := (lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ)
    let u₂ : ℂ := (lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ)
    let v₁ : ℂ := (lam₁ * Real.tanh (lam₁ * p.1) : ℝ)
    let v₂ : ℂ := (lam₂ * Real.tanh (lam₂ * p.1) : ℝ)
    let e₁ : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ))
    let e₂ : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))
    twoQBallNum lam₁ lam₂ p = Complex.I * (w₁ - w₂) * (u₁ * e₁ - u₂ * e₂) ∧
    partialX (twoQBallNum lam₁ lam₂) p =
      Complex.I * (w₁ - w₂) * (-u₁ * v₁ * e₁ + u₂ * v₂ * e₂) ∧
    partialT (twoQBallNum lam₁ lam₂) p =
      -(w₁ - w₂) * (w₁ * u₁ * e₁ - w₂ * u₂ * e₂) ∧
    dAlembertian (twoQBallNum lam₁ lam₂) p =
      Complex.I * (w₁ - w₂) *
        ((-w₁ ^ 2 - (v₁ ^ 2 - u₁ ^ 2)) * u₁ * e₁ - (-w₂ ^ 2 - (v₂ ^ 2 - u₂ ^ 2)) * u₂ * e₂) := by
  intro w₁ w₂ u₁ u₂ v₁ v₂ e₁ e₂
  let r₁ (x : ℝ) : ℝ := lam₁ * (Real.cosh (lam₁ * x))⁻¹
  let r₂ (x : ℝ) : ℝ := lam₂ * (Real.cosh (lam₂ * x))⁻¹
  let q₁ (x : ℝ) : ℝ := lam₁ * Real.tanh (lam₁ * x)
  let q₂ (x : ℝ) : ℝ := lam₂ * Real.tanh (lam₂ * x)
  let exp₁ (t : ℝ) : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * t : ℂ))
  let exp₂ (t : ℝ) : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * t : ℂ))
  let c : ℂ := Complex.I * (w₁ - w₂)
  have hr₁C (x : ℝ) : HasDerivAt (fun s ↦ (r₁ s : ℂ)) (-(r₁ x : ℂ) * (q₁ x : ℂ)) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_sech_mode lam₁ x)
    refine h.congr_deriv ?_
    simp [r₁, q₁]
  have hr₂C (x : ℝ) : HasDerivAt (fun s ↦ (r₂ s : ℂ)) (-(r₂ x : ℂ) * (q₂ x : ℂ)) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_sech_mode lam₂ x)
    refine h.congr_deriv ?_
    simp [r₂, q₂]
  have hq₁C (x : ℝ) : HasDerivAt (fun s ↦ (q₁ s : ℂ)) ((r₁ x : ℂ) ^ 2) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_tanh_mode lam₁ x)
    refine h.congr_deriv ?_
    simp [r₁]
  have hq₂C (x : ℝ) : HasDerivAt (fun s ↦ (q₂ s : ℂ)) ((r₂ x : ℂ) ^ 2) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_tanh_mode lam₂ x)
    refine h.congr_deriv ?_
    simp [r₂]
  have hN_val : twoQBallNum lam₁ lam₂ p = c * (u₁ * e₁ - u₂ * e₂) := by
    simp only [twoQBallNum_apply, c, w₁, w₂, u₁, u₂, e₁, e₂]; push_cast; ring
  have hpx_fun (q : ℝ × ℝ) : partialX (twoQBallNum lam₁ lam₂) q =
      c * (-(r₁ q.1 : ℂ) * (q₁ q.1 : ℂ) * exp₁ q.2 +
        (r₂ q.1 : ℂ) * (q₂ q.1 : ℂ) * exp₂ q.2) := by
    simp only [partialX_apply, partialFst_def]
    have hd : HasDerivAt (fun x ↦ c * ((r₁ x : ℂ) * exp₁ q.2 - (r₂ x : ℂ) * exp₂ q.2))
        (c * (-(r₁ q.1 : ℂ) * (q₁ q.1 : ℂ) * exp₁ q.2 -
          -(r₂ q.1 : ℂ) * (q₂ q.1 : ℂ) * exp₂ q.2)) q.1 :=
      (((hr₁C q.1).mul_const (exp₁ q.2)).sub ((hr₂C q.1).mul_const (exp₂ q.2))).const_mul c
    have heq : (fun x ↦ twoQBallNum lam₁ lam₂ (x, q.2)) =
        fun x ↦ c * ((r₁ x : ℂ) * exp₁ q.2 - (r₂ x : ℂ) * exp₂ q.2) := by
      ext x; simp only [twoQBallNum_apply, c, w₁, w₂, r₁, r₂, exp₁, exp₂]; push_cast; ring
    rw [heq, hd.deriv]; ring
  have hpt_fun (q : ℝ × ℝ) : partialT (twoQBallNum lam₁ lam₂) q =
      -(w₁ - w₂) * (w₁ * (r₁ q.1 : ℂ) * exp₁ q.2 - w₂ * (r₂ q.1 : ℂ) * exp₂ q.2) := by
    simp only [partialT_apply, partialSnd_def]
    have hd : HasDerivAt (fun t ↦ c * ((r₁ q.1 : ℂ) * exp₁ t - (r₂ q.1 : ℂ) * exp₂ t))
        (c * ((r₁ q.1 : ℂ) * (Complex.I * w₁ * exp₁ q.2) -
          (r₂ q.1 : ℂ) * (Complex.I * w₂ * exp₂ q.2))) q.2 :=
      (((hasDerivAt_cexp_mode (Real.sqrt (1 - lam₁ ^ 2)) q.2).const_mul (r₁ q.1 : ℂ)).sub
        ((hasDerivAt_cexp_mode (Real.sqrt (1 - lam₂ ^ 2)) q.2).const_mul (r₂ q.1 : ℂ))).const_mul c
    have heq : (fun t ↦ twoQBallNum lam₁ lam₂ (q.1, t)) =
        fun t ↦ c * ((r₁ q.1 : ℂ) * exp₁ t - (r₂ q.1 : ℂ) * exp₂ t) := by
      ext t; simp only [twoQBallNum_apply, c, w₁, w₂, r₁, r₂, exp₁, exp₂]; push_cast; ring
    rw [heq, hd.deriv]
    dsimp [c]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (w₁ - w₂) * (w₁ * (r₁ q.1 : ℂ) * exp₁ q.2 - w₂ * (r₂ q.1 : ℂ) * exp₂ q.2) * hi2
  have hpxx : partialX (partialX (twoQBallNum lam₁ lam₂)) p =
      c * ((v₁ ^ 2 - u₁ ^ 2) * u₁ * e₁ - (v₂ ^ 2 - u₂ ^ 2) * u₂ * e₂) := by
    rw [show partialX (twoQBallNum lam₁ lam₂) = fun q ↦
      c * (-(r₁ q.1 : ℂ) * (q₁ q.1 : ℂ) * exp₁ q.2 +
        (r₂ q.1 : ℂ) * (q₂ q.1 : ℂ) * exp₂ q.2) from funext hpx_fun]
    simp only [partialX_apply, partialFst_def]
    have hd1 : HasDerivAt
        (fun x ↦ c * (-(r₁ x : ℂ) * (q₁ x : ℂ) * exp₁ p.2 +
          (r₂ x : ℂ) * (q₂ x : ℂ) * exp₂ p.2))
        (c * ((-(-(r₁ p.1 : ℂ) * (q₁ p.1 : ℂ)) * (q₁ p.1 : ℂ) +
            -(r₁ p.1 : ℂ) * (r₁ p.1 : ℂ) ^ 2) * exp₁ p.2 +
          ((-(r₂ p.1 : ℂ) * (q₂ p.1 : ℂ)) * (q₂ p.1 : ℂ) +
            (r₂ p.1 : ℂ) * (r₂ p.1 : ℂ) ^ 2) * exp₂ p.2)) p.1 :=
      ((((hr₁C p.1).neg.mul (hq₁C p.1)).mul_const (exp₁ p.2)).add
        (((hr₂C p.1).mul (hq₂C p.1)).mul_const (exp₂ p.2))).const_mul c
    rw [hd1.deriv]
    dsimp [u₁, u₂, v₁, v₂, e₁, e₂, r₁, r₂, q₁, q₂, exp₁, exp₂]
    ring
  have hptt : partialT (partialT (twoQBallNum lam₁ lam₂)) p =
      c * (-w₁ ^ 2 * u₁ * e₁ - -w₂ ^ 2 * u₂ * e₂) := by
    rw [show partialT (twoQBallNum lam₁ lam₂) = fun q ↦
      -(w₁ - w₂) * (w₁ * (r₁ q.1 : ℂ) * exp₁ q.2 - w₂ * (r₂ q.1 : ℂ) * exp₂ q.2) from
      funext hpt_fun]
    simp only [partialT_apply, partialSnd_def]
    have hd2 : HasDerivAt
        (fun y ↦ -(w₁ - w₂) * (w₁ * (r₁ p.1 : ℂ) * exp₁ y - w₂ * (r₂ p.1 : ℂ) * exp₂ y))
        (-(w₁ - w₂) * (w₁ * (r₁ p.1 : ℂ) * (Complex.I * w₁ * exp₁ p.2) -
          w₂ * (r₂ p.1 : ℂ) * (Complex.I * w₂ * exp₂ p.2))) p.2 :=
      (((hasDerivAt_cexp_mode (Real.sqrt (1 - lam₁ ^ 2)) p.2).const_mul
          (w₁ * (r₁ p.1 : ℂ))).sub
        ((hasDerivAt_cexp_mode (Real.sqrt (1 - lam₂ ^ 2)) p.2).const_mul
          (w₂ * (r₂ p.1 : ℂ)))).const_mul (-(w₁ - w₂))
    rw [hd2.deriv]
    dsimp [c, u₁, u₂, e₁, e₂, r₁, r₂, exp₁, exp₂]
    ring
  refine ⟨hN_val, hpx_fun p, hpt_fun p, ?_⟩
  rw [dAlembertian_apply, hptt, hpxx]
  ring

private lemma twoQBallDen_partials (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    let u₁ : ℂ := (lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ)
    let u₂ : ℂ := (lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ)
    let v₁ : ℂ := (lam₁ * Real.tanh (lam₁ * p.1) : ℝ)
    let v₂ : ℂ := (lam₂ * Real.tanh (lam₂ * p.1) : ℝ)
    let w₁ : ℂ := (Real.sqrt (1 - lam₁ ^ 2) : ℝ)
    let w₂ : ℂ := (Real.sqrt (1 - lam₂ ^ 2) : ℝ)
    let c : ℂ := (Real.cos (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2))) : ℝ)
    let s : ℂ := (Real.sin (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2))) : ℝ)
    (twoQBallDen lam₁ lam₂ p : ℂ) = 1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c ∧
    ((partialX (twoQBallDen lam₁ lam₂) p : ℝ) : ℂ) =
      -(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) + u₁ * u₂ * (v₁ + v₂) * c ∧
    ((partialT (twoQBallDen lam₁ lam₂) p : ℝ) : ℂ) =
      u₁ * u₂ * (w₁ - w₂) * s ∧
    ((dAlembertian (twoQBallDen lam₁ lam₂) p : ℝ) : ℂ) =
      (w₁ - w₂) ^ 2 * u₁ * u₂ * c -
        (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂ +
          u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) * c) := by
  intro u₁ u₂ v₁ v₂ w₁ w₂ c s
  let r₁ (x : ℝ) : ℝ := lam₁ * (Real.cosh (lam₁ * x))⁻¹
  let r₂ (x : ℝ) : ℝ := lam₂ * (Real.cosh (lam₂ * x))⁻¹
  let q₁ (x : ℝ) : ℝ := lam₁ * Real.tanh (lam₁ * x)
  let q₂ (x : ℝ) : ℝ := lam₂ * Real.tanh (lam₂ * x)
  let dw : ℝ := Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2)
  have hden_val : (twoQBallDen lam₁ lam₂ p : ℂ) = 1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c := by
    simp only [twoQBallDen_apply, w₁, w₂, u₁, u₂, v₁, v₂, c]; push_cast; ring
  have hpx_fun (q : ℝ × ℝ) : partialX (twoQBallDen lam₁ lam₂) q =
      -(r₁ q.1 ^ 2 * q₂ q.1 + q₁ q.1 * r₂ q.1 ^ 2) +
        r₁ q.1 * r₂ q.1 * (q₁ q.1 + q₂ q.1) * Real.cos (q.2 * dw) := by
    simp only [partialX_apply, partialFst_def]
    have hv := (hasDerivAt_tanh_mode lam₁ q.1).mul (hasDerivAt_tanh_mode lam₂ q.1)
    have hu := ((hasDerivAt_sech_mode lam₁ q.1).mul (hasDerivAt_sech_mode lam₂ q.1)).mul_const
      (Real.cos (q.2 * dw))
    have heq : (fun x ↦ twoQBallDen lam₁ lam₂ (x, q.2)) =
        fun x ↦ (1 - Real.sqrt (1 - lam₁ ^ 2) * Real.sqrt (1 - lam₂ ^ 2)) -
          (q₁ x * q₂ x + r₁ x * r₂ x * Real.cos (q.2 * dw)) := by
      ext x; simp only [twoQBallDen_apply, r₁, r₂, q₁, q₂, dw]; ring
    rw [heq]
    have hderiv := ((hv.add hu).const_sub
      (1 - Real.sqrt (1 - lam₁ ^ 2) * Real.sqrt (1 - lam₂ ^ 2))).deriv
    dsimp [r₁, r₂, q₁, q₂] at hderiv ⊢
    rw [hderiv]
    ring
  have hpt_fun (q : ℝ × ℝ) : partialT (twoQBallDen lam₁ lam₂) q =
      r₁ q.1 * r₂ q.1 * dw * Real.sin (q.2 * dw) := by
    simp only [partialT_apply, partialSnd_def]
    have harg : HasDerivAt (fun t : ℝ ↦ t * dw) dw q.2 := by
      simpa using (hasDerivAt_id q.2).mul_const dw
    have hcos : HasDerivAt (fun t : ℝ ↦ r₁ q.1 * r₂ q.1 * Real.cos (t * dw))
        (r₁ q.1 * r₂ q.1 * (-Real.sin (q.2 * dw) * dw)) q.2 :=
      ((Real.hasDerivAt_cos (q.2 * dw)).comp q.2 harg).const_mul (r₁ q.1 * r₂ q.1)
    have heq : (fun t ↦ twoQBallDen lam₁ lam₂ (q.1, t)) =
        fun t ↦ (1 - Real.sqrt (1 - lam₁ ^ 2) * Real.sqrt (1 - lam₂ ^ 2) - q₁ q.1 * q₂ q.1) -
          r₁ q.1 * r₂ q.1 * Real.cos (t * dw) := by
      ext t; simp only [twoQBallDen_apply, r₁, r₂, q₁, q₂, dw]; ring
    rw [heq, (hcos.const_sub _).deriv]
    ring
  have hpxx : partialX (partialX (twoQBallDen lam₁ lam₂)) p =
      2 * r₁ p.1 ^ 2 * q₁ p.1 * q₂ p.1 - 2 * r₁ p.1 ^ 2 * r₂ p.1 ^ 2 +
        2 * q₁ p.1 * r₂ p.1 ^ 2 * q₂ p.1 +
        r₁ p.1 * r₂ p.1 * (r₁ p.1 ^ 2 + r₂ p.1 ^ 2 - (q₁ p.1 + q₂ p.1) ^ 2) *
          Real.cos (p.2 * dw) := by
    rw [show partialX (twoQBallDen lam₁ lam₂) = fun q ↦
      -(r₁ q.1 ^ 2 * q₂ q.1 + q₁ q.1 * r₂ q.1 ^ 2) +
        r₁ q.1 * r₂ q.1 * (q₁ q.1 + q₂ q.1) * Real.cos (q.2 * dw) from funext hpx_fun]
    simp only [partialX_apply, partialFst_def]
    have hr1 : HasDerivAt r₁ (-r₁ p.1 * q₁ p.1) p.1 := hasDerivAt_sech_mode lam₁ p.1
    have hr2 : HasDerivAt r₂ (-r₂ p.1 * q₂ p.1) p.1 := hasDerivAt_sech_mode lam₂ p.1
    have hq1 : HasDerivAt q₁ (r₁ p.1 ^ 2) p.1 := hasDerivAt_tanh_mode lam₁ p.1
    have hq2 : HasDerivAt q₂ (r₂ p.1 ^ 2) p.1 := hasDerivAt_tanh_mode lam₂ p.1
    have hr1sq : HasDerivAt (fun x ↦ r₁ x ^ 2) (2 * r₁ p.1 * (-r₁ p.1 * q₁ p.1)) p.1 := by
      refine (hr1.pow 2).congr_deriv ?_
      change (2 : ℝ) * r₁ p.1 ^ (2 - 1) * (-r₁ p.1 * q₁ p.1) = _
      ring
    have hr2sq : HasDerivAt (fun x ↦ r₂ x ^ 2) (2 * r₂ p.1 * (-r₂ p.1 * q₂ p.1)) p.1 := by
      refine (hr2.pow 2).congr_deriv ?_
      change (2 : ℝ) * r₂ p.1 ^ (2 - 1) * (-r₂ p.1 * q₂ p.1) = _
      ring
    have ht1 : HasDerivAt (fun x ↦ -(r₁ x ^ 2 * q₂ x + q₁ x * r₂ x ^ 2))
        (-((2 * r₁ p.1 * (-r₁ p.1 * q₁ p.1)) * q₂ p.1 + r₁ p.1 ^ 2 * r₂ p.1 ^ 2 +
          (r₁ p.1 ^ 2 * r₂ p.1 ^ 2 + q₁ p.1 * (2 * r₂ p.1 * (-r₂ p.1 * q₂ p.1))))) p.1 :=
      ((hr1sq.mul hq2).add (hq1.mul hr2sq)).neg
    have ht2 : HasDerivAt (fun x ↦ r₁ x * r₂ x * (q₁ x + q₂ x) * Real.cos (p.2 * dw))
        ((((-r₁ p.1 * q₁ p.1) * r₂ p.1 + r₁ p.1 * (-r₂ p.1 * q₂ p.1)) * (q₁ p.1 + q₂ p.1) +
          r₁ p.1 * r₂ p.1 * (r₁ p.1 ^ 2 + r₂ p.1 ^ 2)) * Real.cos (p.2 * dw)) p.1 :=
      (((hr1.mul hr2).mul (hq1.add hq2)).mul_const (Real.cos (p.2 * dw)))
    have hsum : (fun x ↦ -(r₁ x ^ 2 * q₂ x + q₁ x * r₂ x ^ 2) +
          r₁ x * r₂ x * (q₁ x + q₂ x) * Real.cos (p.2 * dw)) =
        (fun x ↦ -(r₁ x ^ 2 * q₂ x + q₁ x * r₂ x ^ 2)) +
          (fun x ↦ r₁ x * r₂ x * (q₁ x + q₂ x) * Real.cos (p.2 * dw)) := rfl
    rw [hsum, (ht1.add ht2).deriv]
    ring
  have hptt : partialT (partialT (twoQBallDen lam₁ lam₂)) p =
      dw ^ 2 * r₁ p.1 * r₂ p.1 * Real.cos (p.2 * dw) := by
    rw [show partialT (twoQBallDen lam₁ lam₂) = fun q ↦
      r₁ q.1 * r₂ q.1 * dw * Real.sin (q.2 * dw) from funext hpt_fun]
    simp only [partialT_apply, partialSnd_def]
    have harg : HasDerivAt (fun t : ℝ ↦ t * dw) dw p.2 := by
      simpa using (hasDerivAt_id p.2).mul_const dw
    have hsin : HasDerivAt (fun t : ℝ ↦ r₁ p.1 * r₂ p.1 * dw * Real.sin (t * dw))
        (r₁ p.1 * r₂ p.1 * dw * (Real.cos (p.2 * dw) * dw)) p.2 :=
      ((Real.hasDerivAt_sin (p.2 * dw)).comp p.2 harg).const_mul (r₁ p.1 * r₂ p.1 * dw)
    rw [hsin.deriv]
    ring
  refine ⟨hden_val, ?_, ?_, ?_⟩
  · rw [hpx_fun p]; simp only [u₁, u₂, v₁, v₂, c, r₁, r₂, q₁, q₂, dw]; push_cast; ring
  · rw [hpt_fun p]; simp only [w₁, w₂, u₁, u₂, s, r₁, r₂, dw]; push_cast; ring
  · rw [dAlembertian_apply, hptt, hpxx]
    simp only [w₁, w₂, u₁, u₂, v₁, v₂, c, r₁, r₂, q₁, q₂, dw]; push_cast; ring

/-- First Hirota bilinear identity for the coincident two-$Q$-ball denominator `D`:
`D (\partial^2 D) - ((\partial_t D)^2 - (\partial_x D)^2) + |N|^2 = (u_1^2 + u_2^2) D^2`. -/
private lemma twoQBall_hirota_den {u₁ u₂ v₁ v₂ w₁ w₂ c s : ℂ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) *
        ((w₁ - w₂) ^ 2 * u₁ * u₂ * c -
          (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂ +
            u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) * c)) -
      ((u₁ * u₂ * (w₁ - w₂) * s) ^ 2 -
        (-(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) + u₁ * u₂ * (v₁ + v₂) * c) ^ 2) +
      (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c) =
      (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) ^ 2 := by
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hcs
  have hstep :
      (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) *
          ((w₁ - w₂) ^ 2 * u₁ * u₂ * c -
            (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂ +
              u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) * c)) -
        ((u₁ * u₂ * (w₁ - w₂) * s) ^ 2 -
          (-(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) + u₁ * u₂ * (v₁ + v₂) * c) ^ 2) +
        (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c) -
        (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) ^ 2 =
      ((1 - w₁ * w₂ - v₁ * v₂) * u₁ * u₂ *
            ((w₁ - w₂) ^ 2 - (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2)) +
          u₁ * u₂ * (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂) -
          2 * (u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) * u₁ * u₂ * (v₁ + v₂) -
          2 * (w₁ - w₂) ^ 2 * u₁ * u₂ +
          2 * (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂) * u₁ * u₂) * c +
        (-(1 - w₁ * w₂ - v₁ * v₂) *
            (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂) -
          u₁ ^ 2 * u₂ ^ 2 * (w₁ - w₂) ^ 2 +
          (u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) ^ 2 +
          (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) -
          (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂) ^ 2) := by
    linear_combination -u₁ ^ 2 * u₂ ^ 2 * (w₁ - w₂) ^ 2 * hs2
  rw [← sub_eq_zero, hstep]
  have hc1 :
      (1 - w₁ * w₂ - v₁ * v₂) * u₁ * u₂ *
          ((w₁ - w₂) ^ 2 - (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2)) +
        u₁ * u₂ * (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂) -
        2 * (u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) * u₁ * u₂ * (v₁ + v₂) -
        2 * (w₁ - w₂) ^ 2 * u₁ * u₂ +
        2 * (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂) * u₁ * u₂ = 0 := by
    have hu1 : u₁ ^ 2 = 1 - v₁ ^ 2 - w₁ ^ 2 := by linear_combination h1
    have hu2 : u₂ ^ 2 = 1 - v₂ ^ 2 - w₂ ^ 2 := by linear_combination h2
    calc _ = u₁ * u₂ * (
          (1 - w₁ * w₂ - v₁ * v₂) *
            ((w₁ - w₂) ^ 2 - (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) + 2 * (u₁ ^ 2 + u₂ ^ 2)) +
          (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂) -
          2 * (u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) * (v₁ + v₂) - 2 * (w₁ - w₂) ^ 2) := by ring
      _ = 0 := by rw [hu1, hu2]; ring
  have hc0 :
      -(1 - w₁ * w₂ - v₁ * v₂) *
          (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂) -
        u₁ ^ 2 * u₂ ^ 2 * (w₁ - w₂) ^ 2 +
        (u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) ^ 2 +
        (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) -
        (u₁ ^ 2 + u₂ ^ 2) * (1 - w₁ * w₂ - v₁ * v₂) ^ 2 = 0 := by
    have hu1 : u₁ ^ 2 = 1 - v₁ ^ 2 - w₁ ^ 2 := by linear_combination h1
    have hu2 : u₂ ^ 2 = 1 - v₂ ^ 2 - w₂ ^ 2 := by linear_combination h2
    rw [hu1, hu2]; ring
  rw [hc1, hc0]; ring

/-- Second Hirota bilinear identity (after cancelling `D^2` via `twoQBall_hirota_den`) for the
coincident two-$Q$-ball residual, split into its `c`-polynomial real and `i s`-imaginary parts. -/
private lemma twoQBall_hirota_num {u₁ u₂ v₁ v₂ w₁ w₂ c s : ℂ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let e₂ := c - Complex.I * s
    let em₂ := c + Complex.I * s
    let N := u₁ - u₂ * e₂
    let sN := u₁ - u₂ * em₂
    let normN2 := (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c)
    let boxNpN := 2 * u₁ ^ 3 - 2 * u₂ ^ 3 * e₂
    let D := 1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c
    let dx := -(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) + u₁ * u₂ * (v₁ + v₂) * c
    let dt := u₁ * u₂ * (w₁ - w₂) * s
    let boxD := (w₁ - w₂) ^ 2 * u₁ * u₂ * c -
      (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂ +
        u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) * c)
    let J := Complex.I * (w₁ * u₁ - w₂ * u₂ * e₂) * dt +
      (u₁ * v₁ - u₂ * v₂ * e₂) * dx
    let K := (w₁ - w₂) ^ 2 *
      ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ * e₂ +
        (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 2 * e₂ ^ 2)
    D ^ 2 * (boxNpN - 2 * (u₁ ^ 2 + u₂ ^ 2) * N) +
      normN2 * (-boxNpN + (u₁ ^ 2 + u₂ ^ 2 + 1) * N) +
      N * D * boxD - 2 * D * J - sN * K = 0 := by
  intro e₂ em₂ N sN normN2 boxNpN D dx dt boxD J K
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hcs
  have hu1 : u₁ ^ 2 = 1 - v₁ ^ 2 - w₁ ^ 2 := by linear_combination h1
  have hu2 : u₂ ^ 2 = 1 - v₂ ^ 2 - w₂ ^ 2 := by linear_combination h2
  -- Expand each piece as `Re + i s * Im` with `s^2 = 1 - c^2`.
  have hsK : sN * K =
      (w₁ - w₂) ^ 2 *
        (((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 3 + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ ^ 2 +
            (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 * (2 * c ^ 2 - 1) -
            ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 * u₂ + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 * u₂ +
              (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3) * c) +
          Complex.I * s *
            (-((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 * u₂ - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 * u₂ -
                (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3) -
              2 * (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 * c)) := by
    dsimp [sN, K, e₂, em₂]
    have hmod : (c + Complex.I * s) * (c - Complex.I * s) = 1 := by
      linear_combination hcs - s ^ 2 * hi2
    have hsq : (c - Complex.I * s) ^ 2 = (2 * c ^ 2 - 1) - 2 * Complex.I * s * c := by
      linear_combination s ^ 2 * hi2 - hs2
    linear_combination
      (w₁ - w₂) ^ 2 * (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 * hsq -
      (w₁ - w₂) ^ 2 * (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3 * (c - Complex.I * s) * hmod +
      2 * (w₁ - w₂) ^ 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ ^ 2 * hmod
  have hJ : J =
      (-(w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 * (1 - c ^ 2) + (u₁ * v₁ - u₂ * v₂ * c) * dx) +
        Complex.I * s *
          ((w₁ - w₂) * u₁ * u₂ * (w₁ * u₁ - w₂ * u₂ * c) + u₂ * v₂ * dx) := by
    dsimp [J, dt, e₂]
    linear_combination (w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 * (s ^ 2 * hi2 - hs2)
  -- Split the entire target into `Re + Complex.I * s * Im` and kill each `c`-coefficient
  -- separately.
  have hIm :
      D ^ 2 * (2 * u₂ ^ 3 - 2 * (u₁ ^ 2 + u₂ ^ 2) * u₂) +
        normN2 * (-2 * u₂ ^ 3 + (u₁ ^ 2 + u₂ ^ 2 + 1) * u₂) +
        u₂ * D * boxD -
        2 * D * ((w₁ - w₂) * u₁ * u₂ * (w₁ * u₁ - w₂ * u₂ * c) + u₂ * v₂ * dx) -
        (w₁ - w₂) ^ 2 *
          (-((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 * u₂ - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 * u₂ -
              (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3) -
            2 * (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 * c) = 0 := by
    let d0 := 1 - w₁ * w₂ - v₁ * v₂
    let b0 := -(2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂)
    let b1 := (w₁ - w₂) ^ 2 * u₁ * u₂ - u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2)
    let x0 := -(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2)
    let x1 := u₁ * u₂ * (v₁ + v₂)
    have hq2 : u₁ ^ 2 * u₂ ^ 2 * (2 * u₂ ^ 2 - 2 * (u₁ ^ 2 + u₂ ^ 2)) - u₁ * u₂ * b1 +
        2 * u₁ * u₂ * (-(w₁ - w₂) * w₂ * u₁ * u₂ + v₂ * x1) = 0 := by
      dsimp only [b1, x1]
      linear_combination
        (-u₁ ^ 2 * u₂ ^ 2 + u₂ ^ 4 + u₂ ^ 2 * v₂ ^ 2 + u₂ ^ 2 * w₂ ^ 2 - u₂ ^ 2) * h1 +
        (-u₂ ^ 2 * v₁ ^ 2 - u₂ ^ 2 * w₁ ^ 2 + u₂ ^ 2) * h2
    have hq1 : -2 * d0 * u₁ * u₂ * (2 * u₂ ^ 2 - 2 * (u₁ ^ 2 + u₂ ^ 2)) -
        2 * (w₁ - w₂) ^ 2 * u₁ * u₂ * (-2 * u₂ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + 1) +
        (d0 * b1 - u₁ * u₂ * b0) -
        2 * (d0 * (-(w₁ - w₂) * w₂ * u₁ * u₂ + v₂ * x1) -
          u₁ * u₂ * ((w₁ - w₂) * w₁ * u₁ ^ 2 + v₂ * x0)) +
        2 * (w₁ - w₂) ^ 2 * (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ = 0 := by
      dsimp only [d0, b0, b1, x0, x1]
      linear_combination
        (-2 * u₁ * u₂ ^ 3 - u₁ * u₂ * v₁ * v₂ - 2 * u₁ * u₂ * v₂ ^ 2 -
          u₁ * u₂ * w₁ * w₂ - 2 * u₁ * u₂ * w₂ ^ 2 + 3 * u₁ * u₂) * h1 +
        (2 * u₁ * u₂ * v₁ ^ 2 + u₁ * u₂ * v₁ * v₂ + 4 * u₁ * u₂ * w₁ ^ 2 -
          3 * u₁ * u₂ * w₁ * w₂ + 2 * u₁ * u₂ * w₂ ^ 2 - 3 * u₁ * u₂) * h2
    have hq0 : d0 ^ 2 * (2 * u₂ ^ 2 - 2 * (u₁ ^ 2 + u₂ ^ 2)) +
        (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) * (-2 * u₂ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + 1) +
        d0 * b0 -
        2 * d0 * ((w₁ - w₂) * w₁ * u₁ ^ 2 + v₂ * x0) +
        (w₁ - w₂) ^ 2 *
          ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 -
            (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 2) = 0 := by
      dsimp only [d0, b0, x0]
      rw [hu1, hu2]; ring
    dsimp only [D, normN2, boxD, dx, d0, b0, b1, x0, x1] at hq2 hq1 hq0 ⊢
    linear_combination u₂ * c ^ 2 * hq2 + u₂ * c * hq1 + u₂ * hq0
  have hRe :
      D ^ 2 * (2 * u₁ ^ 3 - 2 * u₂ ^ 3 * c - 2 * (u₁ ^ 2 + u₂ ^ 2) * (u₁ - u₂ * c)) +
        normN2 * (-(2 * u₁ ^ 3 - 2 * u₂ ^ 3 * c) + (u₁ ^ 2 + u₂ ^ 2 + 1) * (u₁ - u₂ * c)) +
        (u₁ - u₂ * c) * D * boxD -
        2 * D * (-(w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 * (1 - c ^ 2) + (u₁ * v₁ - u₂ * v₂ * c) * dx) -
        (w₁ - w₂) ^ 2 *
          ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 3 + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ ^ 2 +
            (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 * (2 * c ^ 2 - 1) -
            ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 * u₂ + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 * u₂ +
              (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3) * c) = 0 := by
    let d0 := 1 - w₁ * w₂ - v₁ * v₂
    let b0 := -(2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂)
    let b1 := (w₁ - w₂) ^ 2 * u₁ * u₂ - u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2)
    let x0 := -(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2)
    let x1 := u₁ * u₂ * (v₁ + v₂)
    have hA3 :
        u₁ ^ 2 * u₂ ^ 2 * (2 * u₁ ^ 2 * u₂) + u₂ * u₁ * u₂ * b1 +
          2 * u₁ * u₂ * ((w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 - u₂ * v₂ * x1) = 0 := by
      dsimp only [b1, x1]
      linear_combination
        (u₁ ^ 2 * u₂ ^ 3 - u₂ ^ 5 - u₂ ^ 3 * v₂ ^ 2 - u₂ ^ 3 * w₂ ^ 2 + u₂ ^ 3) * h1 +
        (u₂ ^ 3 * v₁ ^ 2 + u₂ ^ 3 * w₁ ^ 2 - u₂ ^ 3) * h2
    have hA2 :
        u₁ ^ 2 * u₂ ^ 2 * (-2 * u₁ * u₂ ^ 2) - 2 * d0 * u₁ * u₂ * (2 * u₁ ^ 2 * u₂) -
          2 * (w₁ - w₂) ^ 2 * u₁ * u₂ * (u₂ * (u₂ ^ 2 - u₁ ^ 2 - 1)) +
          (u₁ * (-u₁ * u₂ * b1) - u₂ * (d0 * b1 - u₁ * u₂ * b0)) -
          2 * (d0 * ((w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 - u₂ * v₂ * x1) -
            u₁ * u₂ * (u₁ * v₁ * x1 - u₂ * v₂ * x0)) -
          2 * (w₁ - w₂) ^ 2 * (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2 = 0 := by
      dsimp only [d0, b0, b1, x0, x1]
      linear_combination
        (u₁ ^ 3 * u₂ ^ 2 + u₁ * u₂ ^ 4 + u₁ * u₂ ^ 2 * v₁ * v₂ + u₁ * u₂ ^ 2 * v₂ ^ 2 +
          u₁ * u₂ ^ 2 * w₁ * w₂ + u₁ * u₂ ^ 2 * w₂ ^ 2 - 2 * u₁ * u₂ ^ 2) * h1 +
        (-u₁ * u₂ ^ 2 * v₁ ^ 2 - u₁ * u₂ ^ 2 * v₁ * v₂ - 3 * u₁ * u₂ ^ 2 * w₁ ^ 2 +
          3 * u₁ * u₂ ^ 2 * w₁ * w₂ - 2 * u₁ * u₂ ^ 2 * w₂ ^ 2 + 2 * u₁ * u₂ ^ 2) * h2
    have hA1 :
        -2 * d0 * u₁ * u₂ * (-2 * u₁ * u₂ ^ 2) + d0 ^ 2 * (2 * u₁ ^ 2 * u₂) +
          (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) * (u₂ * (u₂ ^ 2 - u₁ ^ 2 - 1)) -
          2 * (w₁ - w₂) ^ 2 * u₁ * u₂ * (u₁ * (u₂ ^ 2 - u₁ ^ 2 + 1)) +
          (u₁ * (d0 * b1 - u₁ * u₂ * b0) - u₂ * d0 * b0) -
          2 * (d0 * (u₁ * v₁ * x1 - u₂ * v₂ * x0) -
            u₁ * u₂ * (-(w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 + u₁ * v₁ * x0)) +
          (w₁ - w₂) ^ 2 *
            ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 * u₂ + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ ^ 2 * u₂ +
              (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 3) = 0 := by
      dsimp only [d0, b0, b1, x0, x1]
      linear_combination
        (-2 * u₁ ^ 2 * u₂ ^ 3 + u₁ ^ 2 * u₂ * v₁ * v₂ + u₁ ^ 2 * u₂ * w₁ ^ 2 -
          u₁ ^ 2 * u₂ * w₁ * w₂ + u₁ ^ 2 * u₂ * w₂ ^ 2 - u₁ ^ 2 * u₂ +
          u₂ ^ 3 * v₁ * v₂ + u₂ ^ 3 * w₁ * w₂ - u₂ ^ 3 + u₂ * v₁ * v₂ ^ 3 +
          u₂ * v₁ * v₂ * w₂ ^ 2 - u₂ * v₁ * v₂ + u₂ * v₂ ^ 2 * w₁ * w₂ - u₂ * v₂ ^ 2 +
          u₂ * w₁ * w₂ ^ 3 - u₂ * w₁ * w₂ - u₂ * w₂ ^ 2 + u₂) * h1 +
        (u₂ ^ 3 * w₁ ^ 2 - 2 * u₂ ^ 3 * w₁ * w₂ + u₂ ^ 3 * w₂ ^ 2 - u₂ * v₁ ^ 3 * v₂ -
          u₂ * v₁ ^ 2 * w₁ * w₂ + u₂ * v₁ ^ 2 - u₂ * v₁ * v₂ * w₁ ^ 2 + u₂ * v₁ * v₂ -
          u₂ * w₁ ^ 3 * w₂ + u₂ * w₁ ^ 2 + u₂ * w₁ * w₂ - u₂) * h2
    have hA0 :
        d0 ^ 2 * (-2 * u₁ * u₂ ^ 2) +
          (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) * (u₁ * (u₂ ^ 2 - u₁ ^ 2 + 1)) +
          u₁ * d0 * b0 -
          2 * d0 * (-(w₁ - w₂) * w₂ * u₁ * u₂ ^ 2 + u₁ * v₁ * x0) -
          (w₁ - w₂) ^ 2 *
            ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 3 + 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ ^ 2 -
              (w₂ ^ 2 + v₂ ^ 2) * u₁ * u₂ ^ 2) = 0 := by
      dsimp only [d0, b0, x0]
      linear_combination
        (-u₁ ^ 3 * w₁ ^ 2 + 2 * u₁ ^ 3 * w₁ * w₂ - u₁ ^ 3 * w₂ ^ 2 -
          2 * u₁ * u₂ ^ 2 * v₁ * v₂ - 2 * u₁ * u₂ ^ 2 * w₁ * w₂ + 2 * u₁ * u₂ ^ 2) * h1 +
        (u₁ * u₂ ^ 2 * w₁ ^ 2 - 2 * u₁ * u₂ ^ 2 * w₁ * w₂ + u₁ * u₂ ^ 2 * w₂ ^ 2) * h2
    dsimp only [D, normN2, boxD, dx, d0, b0, b1, x0, x1] at hA3 hA2 hA1 hA0 ⊢
    linear_combination c ^ 3 * hA3 + c ^ 2 * hA2 + c * hA1 + hA0
  rw [hsK, hJ]
  dsimp only [N, boxNpN, e₂]
  linear_combination hRe + Complex.I * s * hIm

/-- Full algebraic vanishing of the cleared-denominator $\mathbb{C}$sG residual for `twoQBall`,
assembled cleanly from the two Hirota bilinear identities `twoQBall_hirota_den` and
`twoQBall_hirota_num`. -/
private lemma twoQBall_poly_identity {u₁ u₂ v₁ v₂ w₁ w₂ e₁ em₁ e₂ em₂ c s : ℂ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1)
    (he1 : e₁ * em₁ = 1) (he2 : e₂ * em₂ = 1)
    (hc : c = (e₁ * em₂ + em₁ * e₂) / 2) (hs : s = (e₁ * em₂ - em₁ * e₂) / (2 * Complex.I)) :
    let N := Complex.I * (w₁ - w₂) * (u₁ * e₁ - u₂ * e₂)
    let starN := -Complex.I * (w₁ - w₂) * (u₁ * em₁ - u₂ * em₂)
    let normN2 := N * starN
    let nx := Complex.I * (w₁ - w₂) * (-u₁ * v₁ * e₁ + u₂ * v₂ * e₂)
    let nt := -(w₁ - w₂) * (w₁ * u₁ * e₁ - w₂ * u₂ * e₂)
    let boxN := Complex.I * (w₁ - w₂) *
      ((-w₁ ^ 2 - (v₁ ^ 2 - u₁ ^ 2)) * u₁ * e₁ - (-w₂ ^ 2 - (v₂ ^ 2 - u₂ ^ 2)) * u₂ * e₂)
    let D := 1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c
    let dx := -(u₁ ^ 2 * v₂ + v₁ * u₂ ^ 2) + u₁ * u₂ * (v₁ + v₂) * c
    let dt := u₁ * u₂ * (w₁ - w₂) * s
    let boxD := (w₁ - w₂) ^ 2 * u₁ * u₂ * c -
      (2 * u₁ ^ 2 * v₁ * v₂ - 2 * u₁ ^ 2 * u₂ ^ 2 + 2 * v₁ * u₂ ^ 2 * v₂ +
        u₁ * u₂ * (u₁ ^ 2 + u₂ ^ 2 - (v₁ + v₂) ^ 2) * c)
    (D ^ 2 - normN2) *
        ((boxN + N) * D ^ 2 - 2 * (nt * dt - nx * dx) * D - N * boxD * D +
          2 * N * (dt ^ 2 - dx ^ 2)) -
      (D ^ 2 - normN2) * N * normN2 +
      starN * ((nt ^ 2 - nx ^ 2) * D ^ 2 - 2 * N * (nt * dt - nx * dx) * D +
        N ^ 2 * (dt ^ 2 - dx ^ 2)) = 0 := by
  intro N starN normN2 nx nt boxN D dx dt boxD
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hinv_I : (2 * Complex.I : ℂ)⁻¹ = -Complex.I / 2 := by
    apply inv_eq_of_mul_eq_one_right
    calc (2 * Complex.I : ℂ) * (-Complex.I / 2) = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [hi2]; ring
  have hs' : s = -Complex.I * (e₁ * em₂ - em₁ * e₂) / 2 := by
    rw [hs, div_eq_mul_inv, hinv_I]; ring
  have he2_eq : e₂ = e₁ * (c - Complex.I * s) := by
    rw [hc, hs']
    linear_combination -e₂ * he1 - e₁ * (e₁ * em₂ - em₁ * e₂) / 2 * hi2
  have hem2_eq : em₂ = em₁ * (c + Complex.I * s) := by
    rw [hc, hs']
    linear_combination -em₂ * he1 + em₁ * (e₁ * em₂ - em₁ * e₂) / 2 * hi2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs']
    calc ((e₁ * em₂ + em₁ * e₂) / 2) ^ 2 + (-Complex.I * (e₁ * em₂ - em₁ * e₂) / 2) ^ 2
        = ((e₁ * em₂ + em₁ * e₂) ^ 2 + Complex.I ^ 2 * (e₁ * em₂ - em₁ * e₂) ^ 2) / 4 := by ring
      _ = (e₁ * em₁) * (e₂ * em₂) := by rw [hi2]; ring
      _ = 1 := by rw [he1, he2, mul_one]
  have hnorm_eq : normN2 = (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * c) := by
    dsimp only [normN2, N, starN]
    rw [hc]
    calc Complex.I * (w₁ - w₂) * (u₁ * e₁ - u₂ * e₂) *
          (-Complex.I * (w₁ - w₂) * (u₁ * em₁ - u₂ * em₂))
        = -(Complex.I ^ 2) * (w₁ - w₂) ^ 2 *
            (u₁ ^ 2 * (e₁ * em₁) + u₂ ^ 2 * (e₂ * em₂) -
              u₁ * u₂ * (e₁ * em₂ + em₁ * e₂)) := by ring
      _ = (w₁ - w₂) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 - 2 * u₁ * u₂ * ((e₁ * em₂ + em₁ * e₂) / 2)) := by
          rw [hi2, he1, he2]; ring
  have hboxNpN : boxN + N = Complex.I * (w₁ - w₂) * e₁ *
      (2 * u₁ ^ 3 - 2 * u₂ ^ 3 * (c - Complex.I * s)) := by
    dsimp only [boxN, N]
    rw [he2_eq]
    have hb1 : -w₁ ^ 2 - (v₁ ^ 2 - u₁ ^ 2) + 1 = 2 * u₁ ^ 2 := by linear_combination -h1
    have hb2 : -w₂ ^ 2 - (v₂ ^ 2 - u₂ ^ 2) + 1 = 2 * u₂ ^ 2 := by linear_combination -h2
    linear_combination Complex.I * (w₁ - w₂) * e₁ * u₁ * hb1 -
      Complex.I * (w₁ - w₂) * e₁ * (c - Complex.I * s) * u₂ * hb2
  have hN_fac : N = Complex.I * (w₁ - w₂) * e₁ * (u₁ - u₂ * (c - Complex.I * s)) := by
    dsimp only [N]; rw [he2_eq]; ring
  have hstarN_fac : starN = -Complex.I * (w₁ - w₂) * em₁ * (u₁ - u₂ * (c + Complex.I * s)) := by
    dsimp only [starN]; rw [hem2_eq]; ring
  have hJ_fac : nt * dt - nx * dx = Complex.I * (w₁ - w₂) * e₁ *
      (Complex.I * (w₁ * u₁ - w₂ * u₂ * (c - Complex.I * s)) * dt +
        (u₁ * v₁ - u₂ * v₂ * (c - Complex.I * s)) * dx) := by
    dsimp only [nt, nx]; rw [he2_eq]
    linear_combination -(w₁ - w₂) * (w₁ * u₁ - w₂ * u₂ * (c - Complex.I * s)) * e₁ * dt * hi2
  have hK_fac : nt ^ 2 - nx ^ 2 = (w₁ - w₂) ^ 2 * e₁ ^ 2 *
      ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ * (c - Complex.I * s) +
        (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 2 * (c - Complex.I * s) ^ 2) := by
    dsimp only [nt, nx]; rw [he2_eq]
    linear_combination -(w₁ - w₂) ^ 2 * e₁ ^ 2 *
      (-u₁ * v₁ + u₂ * v₂ * (c - Complex.I * s)) ^ 2 * hi2
  have hstarK_fac : starN * (nt ^ 2 - nx ^ 2) = -Complex.I * (w₁ - w₂) * e₁ *
      ((u₁ - u₂ * (c + Complex.I * s)) *
        ((w₁ - w₂) ^ 2 *
          ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ * (c - Complex.I * s) +
            (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 2 * (c - Complex.I * s) ^ 2))) := by
    rw [hstarN_fac, hK_fac]
    linear_combination -Complex.I * (w₁ - w₂) ^ 3 * e₁ * (u₁ - u₂ * (c + Complex.I * s)) *
      ((w₁ ^ 2 + v₁ ^ 2) * u₁ ^ 2 - 2 * (w₁ * w₂ + v₁ * v₂) * u₁ * u₂ * (c - Complex.I * s) +
        (w₂ ^ 2 + v₂ ^ 2) * u₂ ^ 2 * (c - Complex.I * s) ^ 2) * he1
  have hH1 : D * boxD - (dt ^ 2 - dx ^ 2) + normN2 = (u₁ ^ 2 + u₂ ^ 2) * D ^ 2 := by
    rw [hnorm_eq]; exact twoQBall_hirota_den h1 h2 hcs
  have hH2 := twoQBall_hirota_num h1 h2 hcs
  dsimp only at hH2
  have hstarN_N : starN * N = normN2 := by dsimp only [normN2]; ring
  have hdt2 : dt ^ 2 - dx ^ 2 = D * boxD + normN2 - (u₁ ^ 2 + u₂ ^ 2) * D ^ 2 := by
    linear_combination -hH1
  have hrew :
      starN * ((nt ^ 2 - nx ^ 2) * D ^ 2 - 2 * N * (nt * dt - nx * dx) * D +
        N ^ 2 * (dt ^ 2 - dx ^ 2)) =
      N * normN2 * (dt ^ 2 - dx ^ 2) - 2 * normN2 * (nt * dt - nx * dx) * D +
        D ^ 2 * (starN * (nt ^ 2 - nx ^ 2)) := by
    calc starN * ((nt ^ 2 - nx ^ 2) * D ^ 2 - 2 * N * (nt * dt - nx * dx) * D +
            N ^ 2 * (dt ^ 2 - dx ^ 2))
        = (starN * N) * N * (dt ^ 2 - dx ^ 2) - 2 * (starN * N) * (nt * dt - nx * dx) * D +
            D ^ 2 * (starN * (nt ^ 2 - nx ^ 2)) := by ring
      _ = _ := by rw [hstarN_N]; ring
  rw [hrew, hdt2]
  have hcomb :
      ∀ {d bn jd n nn bd u sk : ℂ},
        (d ^ 2 - nn) * (bn * d ^ 2 - 2 * jd * d - n * bd * d + 2 * n * (d * bd + nn - u * d ^ 2)) -
          (d ^ 2 - nn) * n * nn +
          (n * nn * (d * bd + nn - u * d ^ 2) - 2 * nn * jd * d + d ^ 2 * sk) =
        d ^ 2 * (d ^ 2 * (bn - 2 * u * n) + nn * (-bn + (u + 1) * n) + n * d * bd - 2 * d * jd +
          sk) := by intros; ring
  rw [hcomb, hboxNpN, hN_fac, hJ_fac, hstarK_fac, hnorm_eq]
  dsimp only [D, boxD, dt, dx]
  linear_combination (1 - w₁ * w₂ - v₁ * v₂ - u₁ * u₂ * c) ^ 2 *
    (Complex.I * (w₁ - w₂) * e₁) * hH2

/-- Main integrable PDE theorem (Eq. 937 solves Eq. 907): on the open disk
`\lambda_1^2 + \lambda_2^2 < 1` with `|\lambda_1| \ne |\lambda_2|`, the coincident stationary
two-$Q$-ball `\Psi_{12}` solves the integrable complex sine-Gordon PDE identically on `ℝ^2`. -/
theorem twoQBall_solves_csG {lam₁ lam₂ : ℝ} (hdisk : lam₁ ^ 2 + lam₂ ^ 2 < 1)
    (hne : |lam₁| ≠ |lam₂|) (p : ℝ × ℝ) :
    csGPdeResidual (twoQBall lam₁ lam₂) p = 0 := by
  have hden_pos : 0 < twoQBallDen lam₁ lam₂ p := (twoQBall_den_pos_and_norm_lt_one hdisk hne p).1
  have hDp_ne : (twoQBallDen lam₁ lam₂ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hDp5_ne : (twoQBallDen lam₁ lam₂ p : ℂ) ^ 5 ≠ 0 := pow_ne_zero 5 hDp_ne
  apply mul_left_cancel₀ hDp5_ne
  rw [mul_zero]
  change (twoQBallDen lam₁ lam₂ p : ℂ) ^ 5 *
    csGPdeResidual (fun q ↦ twoQBallNum lam₁ lam₂ q / (twoQBallDen lam₁ lam₂ q : ℂ)) p = 0
  rw [csGPdeResidual_div_ofReal (contDiff_twoQBallNum lam₁ lam₂)
    (contDiff_twoQBallDen lam₁ lam₂) hden_pos.ne']
  obtain ⟨hN_val, hNx, hNt, hBoxN⟩ := twoQBallNum_partials lam₁ lam₂ p
  obtain ⟨hD_val, hDx, hDt, hBoxD⟩ := twoQBallDen_partials lam₁ lam₂ p
  let w₁ : ℂ := (Real.sqrt (1 - lam₁ ^ 2) : ℝ)
  let w₂ : ℂ := (Real.sqrt (1 - lam₂ ^ 2) : ℝ)
  let u₁ : ℂ := (lam₁ * (Real.cosh (lam₁ * p.1))⁻¹ : ℝ)
  let u₂ : ℂ := (lam₂ * (Real.cosh (lam₂ * p.1))⁻¹ : ℝ)
  let v₁ : ℂ := (lam₁ * Real.tanh (lam₁ * p.1) : ℝ)
  let v₂ : ℂ := (lam₂ * Real.tanh (lam₂ * p.1) : ℝ)
  let e₁ : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ))
  let em₁ : ℂ := Complex.exp (-Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ))
  let e₂ : ℂ := Complex.exp (Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))
  let em₂ : ℂ := Complex.exp (-Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))
  let c : ℂ := (Real.cos (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2))) : ℝ)
  let s : ℂ := (Real.sin (p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2))) : ℝ)
  have hl1 : lam₁ ^ 2 < 1 := by nlinarith [sq_nonneg lam₂]
  have hl2 : lam₂ ^ 2 < 1 := by nlinarith [sq_nonneg lam₁]
  have hid1 : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1 := by
    have hcs : (Real.cosh (lam₁ * p.1))⁻¹ ^ 2 + Real.tanh (lam₁ * p.1) ^ 2 = 1 := by
      have hcosh : Real.cosh (lam₁ * p.1) ≠ 0 := (Real.cosh_pos _).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsub := Real.cosh_sq_sub_sinh_sq (lam₁ * p.1)
      field_simp [hcosh]; linarith
    have hw1 : Real.sqrt (1 - lam₁ ^ 2) ^ 2 = 1 - lam₁ ^ 2 := Real.sq_sqrt (by linarith)
    have hreal : (lam₁ * (Real.cosh (lam₁ * p.1))⁻¹) ^ 2 + (lam₁ * Real.tanh (lam₁ * p.1)) ^ 2 +
        Real.sqrt (1 - lam₁ ^ 2) ^ 2 = 1 := by
      rw [hw1]
      calc (lam₁ * (Real.cosh (lam₁ * p.1))⁻¹) ^ 2 + (lam₁ * Real.tanh (lam₁ * p.1)) ^ 2 +
            (1 - lam₁ ^ 2)
          = lam₁ ^ 2 * ((Real.cosh (lam₁ * p.1))⁻¹ ^ 2 + Real.tanh (lam₁ * p.1) ^ 2) +
              (1 - lam₁ ^ 2) := by ring
        _ = lam₁ ^ 2 * 1 + (1 - lam₁ ^ 2) := by rw [hcs]
        _ = 1 := by ring
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simpa only [u₁, v₁, w₁, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using hc
  have hid2 : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1 := by
    have hcs : (Real.cosh (lam₂ * p.1))⁻¹ ^ 2 + Real.tanh (lam₂ * p.1) ^ 2 = 1 := by
      have hcosh : Real.cosh (lam₂ * p.1) ≠ 0 := (Real.cosh_pos _).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsub := Real.cosh_sq_sub_sinh_sq (lam₂ * p.1)
      field_simp [hcosh]; linarith
    have hw2 : Real.sqrt (1 - lam₂ ^ 2) ^ 2 = 1 - lam₂ ^ 2 := Real.sq_sqrt (by linarith)
    have hreal : (lam₂ * (Real.cosh (lam₂ * p.1))⁻¹) ^ 2 + (lam₂ * Real.tanh (lam₂ * p.1)) ^ 2 +
        Real.sqrt (1 - lam₂ ^ 2) ^ 2 = 1 := by
      rw [hw2]
      calc (lam₂ * (Real.cosh (lam₂ * p.1))⁻¹) ^ 2 + (lam₂ * Real.tanh (lam₂ * p.1)) ^ 2 +
            (1 - lam₂ ^ 2)
          = lam₂ ^ 2 * ((Real.cosh (lam₂ * p.1))⁻¹ ^ 2 + Real.tanh (lam₂ * p.1) ^ 2) +
              (1 - lam₂ ^ 2) := by ring
        _ = lam₂ ^ 2 * 1 + (1 - lam₂ ^ 2) := by rw [hcs]
        _ = 1 := by ring
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simpa only [u₂, v₂, w₂, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using hc
  have he1 : e₁ * em₁ = 1 := by
    dsimp [e₁, em₁]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have he2 : e₂ * em₂ = 1 := by
    dsimp [e₂, em₂]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hcos_eq : c = (e₁ * em₂ + em₁ * e₂) / 2 := by
    have harg : ((p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2)) : ℝ) : ℂ) =
        (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) - (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ) := by
      push_cast; ring
    dsimp [c, e₁, em₁, e₂, em₂]
    rw [Complex.ofReal_cos, harg, Complex.cos]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> ring_nf
  have hsin_eq : s = (e₁ * em₂ - em₁ * e₂) / (2 * Complex.I) := by
    have harg : ((p.2 * (Real.sqrt (1 - lam₁ ^ 2) - Real.sqrt (1 - lam₂ ^ 2)) : ℝ) : ℂ) =
        (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) - (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ) := by
      push_cast; ring
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hinv_I : (2 * Complex.I : ℂ)⁻¹ = -Complex.I / 2 := by
      apply inv_eq_of_mul_eq_one_right
      calc (2 * Complex.I : ℂ) * (-Complex.I / 2) = -(Complex.I ^ 2) := by ring
        _ = 1 := by rw [hi2]; ring
    dsimp [s, e₁, em₁, e₂, em₂]
    rw [Complex.ofReal_sin, harg, Complex.sin, ← Complex.exp_add, ← Complex.exp_add]
    have hexp1 : (-((Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) -
          (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ))) * Complex.I =
        -Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) +
          Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ) := by ring
    have hexp2 : ((Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) -
          (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ)) * Complex.I =
        Complex.I * (Real.sqrt (1 - lam₁ ^ 2) * p.2 : ℂ) +
          -Complex.I * (Real.sqrt (1 - lam₂ ^ 2) * p.2 : ℂ) := by ring
    rw [hexp1, hexp2, div_eq_mul_inv, div_eq_mul_inv, hinv_I]
    ring
  have hstarN : star (twoQBallNum lam₁ lam₂ p) =
      -Complex.I * (w₁ - w₂) * (u₁ * em₁ - u₂ * em₂) := by
    rw [hN_val]
    have hws : (starRingEnd ℂ) (w₁ - w₂) = w₁ - w₂ := by
      dsimp [w₁, w₂]; rw [map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    have hu1s : (starRingEnd ℂ) u₁ = u₁ := Complex.conj_ofReal _
    have hu2s : (starRingEnd ℂ) u₂ = u₂ := Complex.conj_ofReal _
    have he1s : (starRingEnd ℂ) e₁ = em₁ := by
      dsimp [e₁, em₁]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal]
    have he2s : (starRingEnd ℂ) e₂ = em₂ := by
      dsimp [e₂, em₂]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal]
    change (starRingEnd ℂ) (Complex.I * (w₁ - w₂) * (u₁ * e₁ - u₂ * e₂)) =
      -Complex.I * (w₁ - w₂) * (u₁ * em₁ - u₂ * em₂)
    rw [map_mul, map_mul, Complex.conj_I, hws, map_sub, map_mul, map_mul, hu1s, hu2s, he1s, he2s]
  have hnormN : (Complex.normSq (twoQBallNum lam₁ lam₂ p) : ℂ) =
      twoQBallNum lam₁ lam₂ p * star (twoQBallNum lam₁ lam₂ p) := by
    change (Complex.normSq (twoQBallNum lam₁ lam₂ p) : ℂ) =
      twoQBallNum lam₁ lam₂ p * starRingEnd ℂ (twoQBallNum lam₁ lam₂ p)
    exact (Complex.mul_conj _).symm
  rw [Complex.ofReal_sub, Complex.ofReal_pow, hD_val, hDx, hDt, hBoxD, hnormN, hstarN, hN_val,
    hNx, hNt, hBoxN]
  exact twoQBall_poly_identity hid1 hid2 he1 he2 hcos_eq hsin_eq

end TwoQBallPDEProof

/-! ### 4. Modulated Two-$Q$-Ball $\phi^3$ Oscillon and Eq. (954) Erratum -/

section ModulatedPhi3Oscillon

/-- Modulated two-$Q$-ball `\phi^3` oscillon (Eq. 954) obtained by inserting `\Psi_{12}` into the
universal dressing formula `genericDressedOscillon 1 0`:
`\phi_R(x, t) = \sqrt{3/5}\,\Psi_{12} - (1/5)\Psi_{12}^2 +`
`(3/5)|\Psi_{12}|^2 + (1/20)\sqrt{3/5}\,\Psi_{12}^3 + \mathrm{c.c.}`.
Note: in the `\Psi + \text{c.c.}` notation of Eq. (954), the `\Psi_{12}^2` coefficient is `-1/5`
(whereas the paper prints `-1/2`). -/
theorem phi3TwoQBallDressed_formula (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    genericDressedOscillon 1 0 (twoQBall lam₁ lam₂) p =
      (((Real.sqrt (3 / 5) : ℝ) : ℂ) * twoQBall lam₁ lam₂ p -
        (1 / 5 : ℂ) * (twoQBall lam₁ lam₂ p) ^ 2 +
        (3 / 5 : ℂ) * (Complex.normSq (twoQBall lam₁ lam₂ p) : ℂ) +
        (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * (twoQBall lam₁ lam₂ p) ^ 3 +
        star (((Real.sqrt (3 / 5) : ℝ) : ℂ) * twoQBall lam₁ lam₂ p -
          (1 / 5 : ℂ) * (twoQBall lam₁ lam₂ p) ^ 2 +
          (3 / 5 : ℂ) * (Complex.normSq (twoQBall lam₁ lam₂ p) : ℂ) +
          (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * (twoQBall lam₁ lam₂ p) ^ 3)).re := by
  have hκ : genericQBallScale 1 0 = Real.sqrt (5 / 3) := by
    rw [genericQBallScale_def]
    norm_num
  have hκ2 : Real.sqrt (5 / 3) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
  have hκ_inv : (Real.sqrt (5 / 3))⁻¹ = Real.sqrt (3 / 5) := by
    rw [← Real.sqrt_inv (5 / 3)]
    norm_num
  have hκ2C : ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2 = (5 / 3 : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hκ2
    push_cast at this
    exact this
  have hκ_invC : (((Real.sqrt (5 / 3) : ℝ) : ℂ))⁻¹ = ((Real.sqrt (3 / 5) : ℝ) : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hκ_inv
    push_cast at this
    exact this
  simp only [genericDressedOscillon_apply, genericDressedOscillonC_apply, hκ]
  have hc2 : ((1 : ℝ) : ℂ) / (3 * ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2) = (1 / 5 : ℂ) := by
    rw [hκ2C]; norm_num
  have hc0 : ((1 : ℝ) : ℂ) / ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2 = (3 / 5 : ℂ) := by
    rw [hκ2C]; norm_num
  have hc3 : (((1 : ℝ) : ℂ) ^ 2 / 12 - ((0 : ℝ) : ℂ) / 8) / ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 3 =
      (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) := by
    have hκ3 : ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 3 =
        (5 / 3 : ℂ) * ((Real.sqrt (5 / 3) : ℝ) : ℂ) := by
      calc ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 3
          = ((Real.sqrt (5 / 3) : ℝ) : ℂ) ^ 2 * ((Real.sqrt (5 / 3) : ℝ) : ℂ) := by ring
        _ = (5 / 3 : ℂ) * ((Real.sqrt (5 / 3) : ℝ) : ℂ) := by rw [hκ2C]
    rw [hκ3]
    calc (((1 : ℝ) : ℂ) ^ 2 / 12 - ((0 : ℝ) : ℂ) / 8) /
          ((5 / 3 : ℂ) * ((Real.sqrt (5 / 3) : ℝ) : ℂ))
        = (1 / 20 : ℂ) * (((Real.sqrt (5 / 3) : ℝ) : ℂ))⁻¹ := by push_cast; ring
      _ = (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) := by rw [hκ_invC]
  rw [hκ_invC, hc2, hc0, hc3]

/-- Counterexample to Eq. (954): at `\lambda_1 = 3/5, \lambda_2 = 0` and `(x, t) = (0, 0)`,
`\Psi_{12}(0, 0) = -(3/5) i`, so the dressing formula (`c_2 = -1/5`) yields
`genericDressedOscillon 1 0 (twoQBall (3 / 5) 0) (0, 0) = 72 / 125`, whereas Eq. (954) with
`c_2 = -1/2` evaluates to `99 / 125` (`72 / 125 \ne 99 / 125`). -/
theorem erratum_eq954_phi3TwoQBall_counterexample :
    let Ψ := twoQBall (3 / 5) 0 (0, 0)
    let phiR_paper : ℝ :=
      (((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ -
        (1 / 2 : ℂ) * Ψ ^ 2 +
        (3 / 5 : ℂ) * (Complex.normSq Ψ : ℂ) +
        (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ ^ 3 +
        star (((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ -
          (1 / 2 : ℂ) * Ψ ^ 2 +
          (3 / 5 : ℂ) * (Complex.normSq Ψ : ℂ) +
          (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ ^ 3)).re
    genericDressedOscillon 1 0 (twoQBall (3 / 5) 0) (0, 0) ≠ phiR_paper := by
  intro Ψ phiR_paper
  have hΨ : Ψ = -(3 / 5 : ℂ) * Complex.I := by
    dsimp [Ψ]
    rw [twoQBall_zero_right]
    simp only [stationaryQBall_apply, mul_zero, Real.cosh_zero, inv_one, mul_one,
      Complex.ofReal_zero, Complex.exp_zero]
    push_cast
    ring
  rw [phi3TwoQBallDressed_formula]
  change (((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ -
      (1 / 5 : ℂ) * Ψ ^ 2 +
      (3 / 5 : ℂ) * (Complex.normSq Ψ : ℂ) +
      (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ ^ 3 +
      star (((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ -
        (1 / 5 : ℂ) * Ψ ^ 2 +
        (3 / 5 : ℂ) * (Complex.normSq Ψ : ℂ) +
        (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * Ψ ^ 3)).re ≠ phiR_paper
  dsimp [phiR_paper]
  rw [hΨ]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -1 * Complex.I := by rw [hi2]
    _ = -Complex.I := by ring
  have hns : Complex.normSq (-(3 / 5 : ℂ) * Complex.I) = 9 / 25 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [hns]
  have hpow2 : (-(3 / 5 : ℂ) * Complex.I) ^ 2 = -(9 / 25 : ℂ) := by
    calc (-(3 / 5 : ℂ) * Complex.I) ^ 2 = (9 / 25 : ℂ) * Complex.I ^ 2 := by ring
    _ = (9 / 25 : ℂ) * (-1) := by rw [hi2]
    _ = -(9 / 25 : ℂ) := by ring
  have hpow3 : (-(3 / 5 : ℂ) * Complex.I) ^ 3 = (27 / 125 : ℂ) * Complex.I := by
    calc (-(3 / 5 : ℂ) * Complex.I) ^ 3 = -(27 / 125 : ℂ) * Complex.I ^ 3 := by ring
    _ = -(27 / 125 : ℂ) * (-Complex.I) := by rw [hi3]
    _ = (27 / 125 : ℂ) * Complex.I := by ring
  rw [hpow2, hpow3]
  change ((((Real.sqrt (3 / 5) : ℝ) : ℂ) * (-(3 / 5 : ℂ) * Complex.I) -
        (1 / 5 : ℂ) * -(9 / 25 : ℂ) +
        (3 / 5 : ℂ) * ((9 / 25 : ℝ) : ℂ) +
        (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * ((27 / 125 : ℂ) * Complex.I) +
        starRingEnd ℂ (((Real.sqrt (3 / 5) : ℝ) : ℂ) * (-(3 / 5 : ℂ) * Complex.I) -
          (1 / 5 : ℂ) * -(9 / 25 : ℂ) +
          (3 / 5 : ℂ) * ((9 / 25 : ℝ) : ℂ) +
          (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * ((27 / 125 : ℂ) * Complex.I))).re ≠
      (((Real.sqrt (3 / 5) : ℝ) : ℂ) * (-(3 / 5 : ℂ) * Complex.I) -
        (1 / 2 : ℂ) * -(9 / 25 : ℂ) +
        (3 / 5 : ℂ) * ((9 / 25 : ℝ) : ℂ) +
        (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * ((27 / 125 : ℂ) * Complex.I) +
        starRingEnd ℂ (((Real.sqrt (3 / 5) : ℝ) : ℂ) * (-(3 / 5 : ℂ) * Complex.I) -
          (1 / 2 : ℂ) * -(9 / 25 : ℂ) +
          (3 / 5 : ℂ) * ((9 / 25 : ℝ) : ℂ) +
          (1 / 20 : ℂ) * ((Real.sqrt (3 / 5) : ℝ) : ℂ) * ((27 / 125 : ℂ) * Complex.I))).re)
  simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.I_re,
    Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im,
    Complex.ofReal_im, Complex.I_im]
  norm_num

end ModulatedPhi3Oscillon

end Papers.arxiv_2502_09136
