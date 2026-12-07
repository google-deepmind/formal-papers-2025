module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Luo, "PDESpectralRefiner: Achieving More
   Accurate Long Rollouts with Spectral Adjustment", arXiv:2506.10711 (v2),
   https://arxiv.org/abs/2506.10711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2506_10711.VPrediction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Counterexamples and Repairs for Compiled Formula Discrepancies

Provides machine-checked counterexamples and exact algebraic repairs for the three compiled
formula discrepancies in Li Luo, *PDESpectralRefiner: Achieving More Accurate Long Rollouts with
Spectral Adjustment* (`arXiv:2506.10711v2`, `aaai25.tex`):

1. **Proposition 1, Equation (14) (`aaai25.tex:529-530`)**: Differentiating
   $\tau_t = \frac{\sigma_B^2}{2}\sin^4(\frac{\pi t}{2})$ yields
   $\pi \sigma_B^2 \sin^3(\frac{t\pi}{2})\cos(\frac{t\pi}{2})$, whereas Equation (14) prints
   $\cos^3(\frac{t\pi}{2})\sin(\frac{t\pi}{2})$. Verified unequal at the intended-domain point
   $(\sigma_0, \sigma_B, \Lambda, t) = (1/2, 1, 1, 1/3)$.
2. **Proposition 2, Equation (15) (`aaai25.tex:569`)**: Inverting Equations (12)–(13) for
   $\mathbf{u}_{\mathbf{x}}$ requires the radial coefficient
   $\frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t} \sigma_t$ in the numerator, whereas
   Equation (15) prints $\frac{1}{2 r_t^2}\frac{\partial r_t^2}{\partial \phi_t} \sigma_t$.
   Verified unequal on the variance-preserving schedule $(\alpha, \sigma) = (3/5, 4/5)$ at
   $(\Lambda, \tau) = (1, 1)$.
3. **Inline after Equation (5) and Equation (9) (`aaai25.tex:393, 439`)**: The Gaussian Bayesian
   reverse posterior mean $\bm{\mu}_{t \to s}$ weights $\mathbf{z}_t$ and $\mathbf{x}$ by first
   powers $\alpha_{t|s} / \sigma_{t|s}^2$ and $\alpha_s / \sigma_s^2$, whereas the formulas inline
   after Equation (5) and in Equation (9) print $\alpha_{t|s}^2$ and $\alpha_s^2$. Verified unequal
   on the variance-preserving two-step chain
   $(\alpha_{t|s}, \sigma_{t|s}) = (\alpha_s, \sigma_s) = (1/2, \sqrt{3}/2)$.

## Main declarations

* `Papers.arxiv_2506_10711.printedBlurRadiusSqDerivPhi`,
  `Papers.arxiv_2506_10711.printedBlurRadiusSqDerivPhi_counterexample`: printed vs. exact
  derivative in Proposition 1, Equation (14).
* `Papers.arxiv_2506_10711.printedBlurSampleFromVelocity`,
  `Papers.arxiv_2506_10711.printedBlurSampleFromVelocity_counterexample`: printed vs. exact
  sample reconstruction in Proposition 2, Equation (15).
* `Papers.arxiv_2506_10711.printedDdpmPosteriorMean`,
  `Papers.arxiv_2506_10711.printedDdpmPosteriorMean_counterexample`: printed vs. exact
  Bayesian reverse posterior mean inline after Equation (5) and in Equation (9).

## Source correspondence

* `aaai25.tex` (Proposition 1, Equation (14), lines 529–530):
  `printedBlurRadiusSqDerivPhi`, `printedBlurRadiusSqDerivPhi_counterexample`.
* `aaai25.tex` (Proposition 2, Equation (15), line 569):
  `printedBlurSampleFromVelocity`, `printedBlurSampleFromVelocity_counterexample`.
* `aaai25.tex` (inline after Equation (5) and Equation (9), lines 393 and 439):
  `printedDdpmPosteriorMean`, `printedDdpmPosteriorMean_counterexample`.
-/

public section

namespace Papers.arxiv_2506_10711

open Real

/-! ### Erratum 1: Proposition 1, Equation (14) (`aaai25.tex:529-530`) -/

/-- Literal formula printed in Proposition 1, Equation (14) of `arXiv:2506.10711v2`
(`aaai25.tex:529-530`), with $\cos^3(\frac{t\pi}{2})\sin(\frac{t\pi}{2})$ in place of
$\sin^3(\frac{t\pi}{2})\cos(\frac{t\pi}{2})$. -/
noncomputable def printedBlurRadiusSqDerivPhi (σ₀ σB Λ t : ℝ) : ℝ :=
  let α := expNoiseAlpha σ₀ t
  let σ := expNoiseSigma σ₀ t
  let τ := blurTauSin4 σB t
  2 * α * σ * (1 - Real.exp (-2 * Λ * τ) +
    (α ^ 2 / σ ^ 2) * σB ^ 2 * Real.cos (t * Real.pi / 2) ^ 3 *
      Real.sin (t * Real.pi / 2) * (Real.pi / Real.log σ₀) * Λ * Real.exp (-2 * Λ * τ))

theorem printedBlurRadiusSqDerivPhi_def (σ₀ σB Λ t : ℝ) :
    printedBlurRadiusSqDerivPhi σ₀ σB Λ t =
      2 * expNoiseAlpha σ₀ t * expNoiseSigma σ₀ t *
        (1 - Real.exp (-2 * Λ * blurTauSin4 σB t) +
          (expNoiseAlpha σ₀ t ^ 2 / expNoiseSigma σ₀ t ^ 2) * σB ^ 2 *
            Real.cos (t * Real.pi / 2) ^ 3 * Real.sin (t * Real.pi / 2) *
            (Real.pi / Real.log σ₀) * Λ * Real.exp (-2 * Λ * blurTauSin4 σB t)) := by rfl

/-- **Counterexample to Proposition 1, Equation (14) (`arXiv:2506.10711v2`)**:
At the intended-domain parameters $\sigma_0 = 1/2 \in (0, 1)$, $\sigma_B = 1 > 0$,
$\Lambda = 1 > 0$, and $t = 1/3 \in (0, 1)$, $\sin(\pi/6) = 1/2$ and $\cos(\pi/6) = \sqrt{3}/2$,
so the printed formula differs from the exact derivative `blurRadiusSqDerivPhi`
(proved in `hasDerivAt_ellipticRadiusSq_phi`). -/
theorem printedBlurRadiusSqDerivPhi_counterexample :
    printedBlurRadiusSqDerivPhi (1 / 2) 1 1 (1 / 3) ≠
      blurRadiusSqDerivPhi (1 / 2) 1 1 (1 / 3) := by
  intro heq
  rw [printedBlurRadiusSqDerivPhi, blurRadiusSqDerivPhi_def] at heq
  have hσ : expNoiseSigma (1 / 2) (1 / 3) ≠ 0 :=
    (expNoiseSigma_pos (by norm_num) (1 / 3)).ne'
  have hα : expNoiseAlpha (1 / 2) (1 / 3) ≠ 0 :=
    (expNoiseAlpha_pos (by norm_num) (by norm_num) (by norm_num)).ne'
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (-2 * 1 * blurTauSin4 1 (1 / 3)) ≠ 0 := (Real.exp_pos _).ne'
  have hdiff :
      2 * expNoiseAlpha (1 / 2) (1 / 3) * expNoiseSigma (1 / 2) (1 / 3) *
        ((expNoiseAlpha (1 / 2) (1 / 3) ^ 2 / expNoiseSigma (1 / 2) (1 / 3) ^ 2) * 1 ^ 2 *
          (Real.cos ((1 / 3 : ℝ) * Real.pi / 2) ^ 3 * Real.sin ((1 / 3 : ℝ) * Real.pi / 2) -
            Real.sin ((1 / 3 : ℝ) * Real.pi / 2) ^ 3 * Real.cos ((1 / 3 : ℝ) * Real.pi / 2)) *
          (Real.pi / Real.log (1 / 2)) * 1 *
          Real.exp (-2 * 1 * blurTauSin4 1 (1 / 3))) = 0 := by
    linear_combination heq
  have harg : (1 / 3 : ℝ) * Real.pi / 2 = Real.pi / 6 := by ring
  rw [harg, Real.sin_pi_div_six, Real.cos_pi_div_six] at hdiff
  have htrig : (Real.sqrt 3 / 2) ^ 3 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 * (Real.sqrt 3 / 2) =
      Real.sqrt 3 / 8 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (Real.sqrt 3 / 2) ^ 3 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 * (Real.sqrt 3 / 2)
          = (Real.sqrt 3 ^ 2 * Real.sqrt 3 - Real.sqrt 3) / 16 := by ring
      _ = (3 * Real.sqrt 3 - Real.sqrt 3) / 16 := by rw [hsq3]
      _ = Real.sqrt 3 / 8 := by ring
  rw [htrig] at hdiff
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [mul_eq_zero, div_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, one_ne_zero, or_false] at hdiff
  tauto

/-! ### Erratum 2: Proposition 2, Equation (15) (`aaai25.tex:569`) -/

/-- Literal sample-recovery formula printed in Proposition 2, Equation (15) of
`arXiv:2506.10711v2` (`aaai25.tex:569`), with $\frac{1}{2 r_t^2}$ instead of $\frac{1}{2 r_t}$
in the radial numerator coefficient. -/
noncomputable def printedBlurSampleFromVelocity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) : V :=
  let r := ellipticRadius α σ Λ τ
  (downwardScale Λ τ)⁻¹ • ((α + (1 / (2 * r ^ 2) * drSqDphi) * σ) • uz - (r * σ) • vHat)

theorem printedBlurSampleFromVelocity_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) :
    printedBlurSampleFromVelocity α σ Λ τ drSqDphi uz vHat =
      (downwardScale Λ τ)⁻¹ •
        ((α + (1 / (2 * ellipticRadius α σ Λ τ ^ 2) * drSqDphi) * σ) • uz -
          (ellipticRadius α σ Λ τ * σ) • vHat) := by rfl

/-- **Counterexample to Proposition 2, Equation (15) (`arXiv:2506.10711v2`)**:
On the variance-preserving schedule $(\alpha, \sigma) = (3/5, 4/5)$ ($\alpha^2 + \sigma^2 = 1$),
$\Lambda = 1$, $\tau = 1$, $\frac{\partial r_t^2}{\partial \phi_t} = 1$, and unit clean signal
$\mathbf{u}_{\mathbf{x}} = 1 \in \mathbb{R}$ with $\mathbf{u}_{\boldsymbol{\epsilon}} = 0$,
the printed formula fails to recover $\mathbf{u}_{\mathbf{x}} = 1$ (whereas
`blurSampleFromVelocity_eq_ux` proves exact recovery with $\frac{1}{2 r_t}$). -/
theorem printedBlurSampleFromVelocity_counterexample :
    printedBlurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
      ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
      (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) ≠ (1 : ℝ) := by
  have hvp : IsVariancePreserving (3 / 5) (4 / 5) := by
    rw [isVariancePreserving_def]
    norm_num
  have hexact := blurSampleFromVelocity_eq_ux hvp 1 1 1 (1 : ℝ) (0 : ℝ)
  intro hprinted
  have hdiff :
      printedBlurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
        ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
        (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) -
      blurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
        ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
        (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) = 0 := by
    have h1 :
        1 - blurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
          ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
          (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) = 0 := by
      simpa using congrArg (fun z : ℝ ↦ 1 - z) hexact
    calc
      printedBlurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
          ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
          (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) -
        blurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
          ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
          (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ))
          = 1 - blurSampleFromVelocity (3 / 5) (4 / 5) 1 1 1
              ((3 / 5 * downwardScale 1 1) • (1 : ℝ) + (4 / 5) • (0 : ℝ))
              (blurVelocity (3 / 5) (4 / 5) 1 1 1 (1 : ℝ) (0 : ℝ)) := by rw [hprinted]
      _ = 0 := h1
  rw [printedBlurSampleFromVelocity, blurSampleFromVelocity_def] at hdiff
  set r := ellipticRadius (3 / 5) (4 / 5) 1 1
  set d := downwardScale 1 1
  have hr_pos : 0 < r := ellipticRadius_pos hvp 1 1
  have hd_pos : 0 < d := downwardScale_pos 1 1
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    have hsq : r ^ 2 = 1 := by rw [hr1]; norm_num
    rw [ellipticRadius_sq] at hsq
    have hexp_lt : Real.exp (-2) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    norm_num at hsq
    linarith
  have hfactor :
      d⁻¹ * ((1 / (2 * r ^ 2) - 1 / (2 * r)) * (4 / 5) * (3 / 5 * d)) = 0 := by
    simp only [smul_eq_mul, mul_one] at hdiff
    linear_combination hdiff
  have hsub : 1 / (2 * r ^ 2) - 1 / (2 * r) = 0 := by
    have h1 : d⁻¹ ≠ 0 := inv_ne_zero hd_pos.ne'
    have h2 : (4 / 5 : ℝ) ≠ 0 := by norm_num
    have h3 : (3 / 5 : ℝ) ≠ 0 := by norm_num
    have h4 : d ≠ 0 := hd_pos.ne'
    simp only [mul_eq_zero] at hfactor
    tauto
  have hr_eq_one : r = 1 := by
    field_simp [hr_pos.ne'] at hsub
    linarith
  exact hr_ne_one hr_eq_one

/-! ### Erratum 3: Inline after Equation (5) and Equation (9) (`aaai25.tex:393, 439`) -/

/-- Literal reverse posterior mean formula printed inline after Equation (5) and in Equation (9) of
`arXiv:2506.10711v2` (`aaai25.tex:393, 439`), squaring $\alpha_{t|s}$ and $\alpha_s$ in the
linear combination weights. -/
noncomputable def printedDdpmPosteriorMean {V : Type*} [AddCommGroup V] [Module ℝ V]
    (αts σts αs σs : ℝ) (zt x : V) : V :=
  ddpmPosteriorVar αts σts σs • ((αts ^ 2 / σts ^ 2) • zt + (αs ^ 2 / σs ^ 2) • x)

theorem printedDdpmPosteriorMean_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (αts σts αs σs : ℝ) (zt x : V) :
    printedDdpmPosteriorMean αts σts αs σs zt x =
      ddpmPosteriorVar αts σts σs • ((αts ^ 2 / σts ^ 2) • zt + (αs ^ 2 / σs ^ 2) • x) := by rfl

/-- **Counterexample to inline after Equation (5) and Equation (9) (`arXiv:2506.10711v2`)**:
For the variance-preserving transition $(\alpha_{t|s}, \sigma_{t|s}) = (1/2, \sqrt{3}/2)$ and
$(\alpha_s, \sigma_s) = (1/2, \sqrt{3}/2)$ on $\mathbf{x} = 1 \in \mathbb{R}$ and
$\mathbf{z}_t = \alpha_{t|s} \alpha_s \mathbf{x} = 1/4$, the exact Bayesian posterior mean
`ddpmPosteriorMean` equals $\alpha_s \mathbf{x} = 1/2$ (`ddpmPosteriorMean_self`), whereas
the printed formula evaluates to $1/4 \neq 1/2$. -/
theorem printedDdpmPosteriorMean_counterexample :
    printedDdpmPosteriorMean (1 / 2) (Real.sqrt 3 / 2) (1 / 2) (Real.sqrt 3 / 2)
      ((1 / 2 * (1 / 2)) • (1 : ℝ)) (1 : ℝ) ≠
    ddpmPosteriorMean (1 / 2) (Real.sqrt 3 / 2) (1 / 2) (Real.sqrt 3 / 2)
      ((1 / 2 * (1 / 2)) • (1 : ℝ)) (1 : ℝ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ_ne : Real.sqrt 3 / 2 ≠ 0 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  simp only [printedDdpmPosteriorMean, ddpmPosteriorMean_def,
    ddpmPosteriorVar_eq_div hσ_ne hσ_ne, smul_eq_mul, mul_one]
  intro h
  have hden : (Real.sqrt 3 / 2) ^ 2 + (1 / 2) ^ 2 * (Real.sqrt 3 / 2) ^ 2 = 15 / 16 := by
    calc
      (Real.sqrt 3 / 2) ^ 2 + (1 / 2) ^ 2 * (Real.sqrt 3 / 2) ^ 2
          = (5 / 16 : ℝ) * Real.sqrt 3 ^ 2 := by ring
      _ = (5 / 16 : ℝ) * 3 := by rw [hsq3]
      _ = 15 / 16 := by ring
  rw [hden] at h
  have hsq3_ne : Real.sqrt 3 ^ 2 ≠ 0 := by rw [hsq3]; norm_num
  field_simp [hsq3_ne] at h
  have hlin : (12 : ℝ) * Real.sqrt 3 ^ 2 = 60 * Real.sqrt 3 ^ 2 := by linarith
  rw [hsq3] at hlin
  norm_num at hlin

end Papers.arxiv_2506_10711
