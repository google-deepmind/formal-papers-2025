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

public import Papers.arxiv_2506_10711.Schedules
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Blurring v-Prediction, Elliptic Trajectory Geometry, and Sample Recovery

Formalizes the elliptic trajectory decomposition (Figure 1), blurring v-prediction velocity
(Proposition 1), chain-rule derivative of the squared elliptic radius, initial-step MSE
training objective recovery, and exact sample/noise reconstruction (Proposition 2) from
Sections 3.2 and 4.1 of Li Luo, *PDESpectralRefiner: Achieving More Accurate Long Rollouts with
Spectral Adjustment* (`arXiv:2506.10711v2`).

## Main declarations

* `Papers.arxiv_2506_10711.ddpmVelocity`, `Papers.arxiv_2506_10711.ddpmVelocity_recover_sample`,
  `Papers.arxiv_2506_10711.ddpmVelocity_recover_noise`,
  `Papers.arxiv_2506_10711.ddpmVelocity_inner_eq_zero`: standard DDPM circular v-prediction,
  orthogonality, and exact inversion.
* `Papers.arxiv_2506_10711.blurTangentialVelocity`, `Papers.arxiv_2506_10711.blurRadialUnit`,
  `Papers.arxiv_2506_10711.blurRadialVelocity`, `Papers.arxiv_2506_10711.blurVelocity`:
  elliptic-tangential and radial decomposition of the blurring v-prediction velocity
  (Proposition 1, Equations (12)–(13), and Figure 1).
* `Papers.arxiv_2506_10711.blurTangentialVelocity_inner_eq`: inner product of the
  tangential component with the corrupted spectral state $\mathbf{u}_{\mathbf{z}}$ on the
  elliptic trajectory.
* `Papers.arxiv_2506_10711.blurRadiusSqDerivPhi`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_phi`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadius_phi`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_cos2_phi`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_sin2_phi`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_cos2_at_pi_div_two`,
  `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_sin2_at_pi_div_two`: exact chain-rule
  derivatives $\frac{\partial r_t^2}{\partial \phi_t}$ and radial rate
  $\frac{\partial r_t}{\partial \phi_t}$ for the $\sin^4$, $\cos^2$, and $\sin^2$ schedules.
* `Papers.arxiv_2506_10711.blurVelocity_initial_cos2_eq_neg_ux`,
  `Papers.arxiv_2506_10711.oneStepMseLoss_blurVelocity_initial_cos2`,
  `Papers.arxiv_2506_10711.blurVelocity_initial_sin2`: initial-step MSE training objective
  recovery under the cosine-squared schedule ($\mathbf{v}_1 = -\mathbf{u}_{\mathbf{x}}$) and
  low-frequency damped initial velocity under the sine-squared schedule, with
  $\frac{\partial r_t^2}{\partial \phi_t}$ evaluated via `deriv` at $\phi = \pi/2$.
* `Papers.arxiv_2506_10711.blurSampleFromVelocity`,
  `Papers.arxiv_2506_10711.blurSampleFromVelocity_eq_ux`,
  `Papers.arxiv_2506_10711.blurNoiseFromVelocity`,
  `Papers.arxiv_2506_10711.blurNoiseFromVelocity_eq_uε`: exact sample and noise recovery in
  the sampling step (Proposition 2, Equation (15)).

## Source correspondence

* `aaai25.tex` (Section 3.2, lines 401–408, and lines
  501–506): `ddpmVelocity`, `ddpmVelocity_recover_sample`, `ddpmVelocity_recover_noise`,
  `ddpmVelocity_inner_eq_zero`, `ddpmVelocity_norm_sq_add`, `ddpmVelocity_initial_step`.
* `aaai25.tex` (Proposition 1, lines 520–544, and Figure 1,
  `vprediction.pdf`): `blurTangentialVelocity`, `blurRadialUnit`,
  `blurRadialVelocity`, `blurVelocity`, `blurTangentialVelocity_inner_eq`,
  `blurRadialVelocity_eq_smul_radialUnit`, `blurRadiusSqDerivPhi`,
  `hasDerivAt_ellipticRadiusSq_phi`, `hasDerivAt_ellipticRadius_phi`, `blurVelocity_ddpm`.
* `aaai25.tex` (lines 547–559):
  `hasDerivAt_ellipticRadiusSq_cos2_phi`, `hasDerivAt_ellipticRadiusSq_sin2_phi`,
  `hasDerivAt_ellipticRadiusSq_cos2_at_pi_div_two`,
  `hasDerivAt_ellipticRadiusSq_sin2_at_pi_div_two`,
  `blurVelocity_initial_cos2_eq_neg_ux`, `oneStepMseLoss_blurVelocity_initial_cos2`,
  `blurVelocity_initial_sin2`.
* `aaai25.tex` (Proposition 2, lines 566–572):
  `blurSampleFromVelocity`, `blurSampleFromVelocity_eq_ux`, `blurNoiseFromVelocity`,
  `blurNoiseFromVelocity_eq_uε`, `blurSampleFromVelocity_ddpm`.

## Formalization Notes

* In `aaai25.tex:404`, the preliminary DDPM velocity formula prints $\mathbf{z}_t$ in place of
  $\mathbf{x}$ ($\mathbf{v}_t = \alpha_t \boldsymbol{\epsilon} - \sigma_t \mathbf{z}_t$),
  whereas `aaai25.tex:504` prints the clean state $\mathbf{u}(t)$. `ddpmVelocity` uses the clean
  state $\mathbf{x}$.
* In `aaai25.tex:529-530` (Proposition 1, Equation (14)), differentiating
  $\tau_t = \frac{\sigma_B^2}{2}\sin^4(\frac{\pi t}{2})$ yields
  $\pi \sigma_B^2 \sin^3(\frac{t\pi}{2})\cos(\frac{t\pi}{2})$, whereas the printed equation
  writes $\cos^3(\frac{t\pi}{2})\sin(\frac{t\pi}{2})$. `blurRadiusSqDerivPhi` uses the exact
  derivative $\sin^3(\frac{t\pi}{2})\cos(\frac{t\pi}{2})$.
* In `aaai25.tex:539`, the tangential velocity $\mathbf{v}_{\perp, t} = \frac{1}{r_t}(\alpha_t
  \mathbf{u}_{\boldsymbol{\epsilon}} - \sigma_t d_t \mathbf{u}_{\mathbf{x}})$ is inaccurately
  called perpendicular to $\mathbf{u}_{\mathbf{z}}$. In fact it is tangent to the fixed-$d_t$
  ellipse, and `blurTangentialVelocity_inner_eq` shows
  $\langle \mathbf{u}_{\mathbf{z}}, \mathbf{v}_{\perp, t} \rangle =
  r_t^{-1}\alpha_t\sigma_t(1 - d_t^2)\|\mathbf{u}_{\boldsymbol{\epsilon}}\|^2$,
  which vanishes iff $d_t = 1$, $\alpha_t \sigma_t = 0$, or
  $\mathbf{u}_{\boldsymbol{\epsilon}} = 0$.
* In `aaai25.tex:569` (Proposition 2, Equation (15)), the radial compensation coefficient in
  the numerator is $\frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t} \sigma_t$, whereas
  the printed equation writes $\frac{1}{2 r_t^2}\frac{\partial r_t^2}{\partial \phi_t} \sigma_t$.
  `blurSampleFromVelocity` uses the exact $\frac{1}{2 r_t}$ factor (see
  `Papers/arxiv_2506_10711/Errata.lean`).
-/

public section

namespace Papers.arxiv_2506_10711

open Real InnerProductSpace

/-! ### Standard DDPM Circular v-Prediction (Section 3.2) -/

section StandardDDPM

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Standard DDPM velocity target
$\mathbf{v}_t = \alpha_t \boldsymbol{\epsilon} - \sigma_t \mathbf{x}$
(Section 3.2, `aaai25.tex:404, 504`; line 404 prints $\mathbf{z}_t$ in place of $\mathbf{x}$,
while line 504 prints $\mathbf{u}(t)$). -/
def ddpmVelocity (α σ : ℝ) (x ε : V) : V :=
  α • ε - σ • x

theorem ddpmVelocity_def (α σ : ℝ) (x ε : V) :
    ddpmVelocity α σ x ε = α • ε - σ • x := by rfl

/-- Exact sample recovery $\mathbf{x} = \alpha_t \mathbf{z}_t - \sigma_t \mathbf{v}_t$ for
$\mathbf{z}_t = \alpha_t \mathbf{x} + \sigma_t \boldsymbol{\epsilon}$ when
$\alpha_t^2 + \sigma_t^2 = 1$ (`aaai25.tex:405`). -/
theorem ddpmVelocity_recover_sample {α σ : ℝ} (hvp : IsVariancePreserving α σ) (x ε : V) :
    α • (α • x + σ • ε) - σ • ddpmVelocity α σ x ε = x := by
  have hvp' : α ^ 2 + σ ^ 2 = 1 := hvp
  rw [ddpmVelocity_def, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : α * α + σ * σ = 1 := by linarith
  calc
    (α * α) • x + (α * σ) • ε - ((σ * α) • ε - (σ * σ) • x)
        = (α * α + σ * σ) • x := by module
    _ = (1 : ℝ) • x := by rw [h1]
    _ = x := one_smul ℝ x

/-- Exact noise recovery $\boldsymbol{\epsilon} = \sigma_t \mathbf{z}_t + \alpha_t \mathbf{v}_t$
when $\alpha_t^2 + \sigma_t^2 = 1$. -/
theorem ddpmVelocity_recover_noise {α σ : ℝ} (hvp : IsVariancePreserving α σ) (x ε : V) :
    σ • (α • x + σ • ε) + α • ddpmVelocity α σ x ε = ε := by
  have hvp' : α ^ 2 + σ ^ 2 = 1 := hvp
  rw [ddpmVelocity_def, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : σ * σ + α * α = 1 := by linarith
  calc
    (σ * α) • x + (σ * σ) • ε + ((α * α) • ε - (α * σ) • x)
        = (σ * σ + α * α) • ε := by module
    _ = (1 : ℝ) • ε := by rw [h1]
    _ = ε := one_smul ℝ ε

/-- At $\alpha = 0, \sigma = 1$, DDPM velocity reduces to $\mathbf{v} = -\mathbf{x}$ and
velocity MSE loss recovers standard data MSE loss (`aaai25.tex:505`). -/
@[simp]
theorem ddpmVelocity_initial_step (x ε : V) :
    ddpmVelocity 0 1 x ε = -x := by
  simp [ddpmVelocity]

theorem oneStepMseLoss_ddpmVelocity_initial {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (vHat x ε : E) :
    oneStepMseLoss vHat (ddpmVelocity 0 1 x ε) = oneStepMseLoss (-vHat) x := by
  rw [ddpmVelocity_initial_step, oneStepMseLoss_def, oneStepMseLoss_def, sub_neg_eq_add,
    sub_eq_add_neg (-vHat) x, ← neg_add, norm_neg]

/-- On orthogonal equal-norm signal and noise ($\|\mathbf{x}\| = \|\boldsymbol{\epsilon}\|$,
$\langle \mathbf{x}, \boldsymbol{\epsilon} \rangle = 0$), $\mathbf{v}_t$ is orthogonal to
$\mathbf{z}_t = \alpha_t \mathbf{x} + \sigma_t \boldsymbol{\epsilon}$
(`aaai25.tex:404`, `vprediction.pdf`). -/
theorem ddpmVelocity_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α σ : ℝ) {x ε : E} (hnorm : ‖x‖ = ‖ε‖) (horth : ⟪x, ε⟫_ℝ = 0) :
    ⟪α • x + σ • ε, ddpmVelocity α σ x ε⟫_ℝ = 0 := by
  simp only [ddpmVelocity_def, inner_add_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← real_inner_comm ε x, hnorm, horth]
  ring

theorem ddpmVelocity_norm_sq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α σ : ℝ} (hvp : IsVariancePreserving α σ) (x ε : E) :
    ‖α • x + σ • ε‖ ^ 2 + ‖ddpmVelocity α σ x ε‖ ^ 2 = ‖x‖ ^ 2 + ‖ε‖ ^ 2 := by
  simp only [ddpmVelocity_def, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, conj_trivial]
  have h1 : α ^ 2 + σ ^ 2 = 1 := hvp
  rw [← real_inner_comm ε x]
  calc
    (|α| * ‖x‖) ^ 2 + 2 * (σ * (α * ⟪x, ε⟫_ℝ)) + (|σ| * ‖ε‖) ^ 2 +
        ((|α| * ‖ε‖) ^ 2 - 2 * (σ * (α * ⟪x, ε⟫_ℝ)) + (|σ| * ‖x‖) ^ 2)
        = (α ^ 2 + σ ^ 2) * ‖x‖ ^ 2 + (α ^ 2 + σ ^ 2) * ‖ε‖ ^ 2 := by
          simp only [mul_pow, sq_abs]
          ring
    _ = 1 * ‖x‖ ^ 2 + 1 * ‖ε‖ ^ 2 := by rw [h1]
    _ = ‖x‖ ^ 2 + ‖ε‖ ^ 2 := by ring

end StandardDDPM

/-! ### Blurring v-Prediction & Elliptic Trajectory Decomposition (Proposition 1) -/

section BlurringVPrediction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Elliptic-tangential velocity component
$\mathbf{v}_{\perp, t} = \frac{1}{r_t}(\alpha_t \mathbf{u}_{\boldsymbol{\epsilon}} -
\sigma_t \exp(-\Lambda \tau_t) \mathbf{u}_{\mathbf{x}})$
tangent to the fixed-$d_t$ elliptic trajectory (Proposition 1, Equations (12)–(13), and
`vprediction.pdf`). By `blurTangentialVelocity_inner_eq`, its inner product with
$\mathbf{u}_{\mathbf{z}}$ vanishes iff $d_t = 1$ or $\alpha_t \sigma_t = 0$ (or
$\mathbf{u}_{\boldsymbol{\epsilon}} = 0$). -/
noncomputable def blurTangentialVelocity (α σ Λ τ : ℝ) (ux uε : V) : V :=
  (ellipticRadius α σ Λ τ)⁻¹ • (α • uε - (σ * downwardScale Λ τ) • ux)

theorem blurTangentialVelocity_def (α σ Λ τ : ℝ) (ux uε : V) :
    blurTangentialVelocity α σ Λ τ ux uε =
      (ellipticRadius α σ Λ τ)⁻¹ • (α • uε - (σ * downwardScale Λ τ) • ux) := by rfl

/-- Radial unit vector $\mathbf{e}_{r_t} = \frac{\mathbf{u}_{\mathbf{z}}}{r_t}$ pointing in
the direction of the corrupted spectral state
$\mathbf{u}_{\mathbf{z}} = \alpha_t \exp(-\Lambda \tau_t)\mathbf{u}_{\mathbf{x}} +
\sigma_t \mathbf{u}_{\boldsymbol{\epsilon}}$ (`aaai25.tex:541`). -/
noncomputable def blurRadialUnit (α σ Λ τ : ℝ) (ux uε : V) : V :=
  (ellipticRadius α σ Λ τ)⁻¹ • ((α * downwardScale Λ τ) • ux + σ • uε)

theorem blurRadialUnit_def (α σ Λ τ : ℝ) (ux uε : V) :
    blurRadialUnit α σ Λ τ ux uε =
      (ellipticRadius α σ Λ τ)⁻¹ • ((α * downwardScale Λ τ) • ux + σ • uε) := by rfl

/-- Radial velocity component
$\mathbf{v}_{\parallel, t} = \frac{1}{2 r_t^2} \frac{\partial r_t^2}{\partial \phi_t}
(\alpha_t \exp(-\Lambda \tau_t) \mathbf{u}_{\mathbf{x}} +
\sigma_t \mathbf{u}_{\boldsymbol{\epsilon}})$
accounting for the time-varying elliptic radius $r_t$ (Proposition 1, Equations (12)–(13)). -/
noncomputable def blurRadialVelocity (α σ Λ τ drSqDphi : ℝ) (ux uε : V) : V :=
  (1 / (2 * ellipticRadius α σ Λ τ ^ 2) * drSqDphi) •
    ((α * downwardScale Λ τ) • ux + σ • uε)

theorem blurRadialVelocity_def (α σ Λ τ drSqDphi : ℝ) (ux uε : V) :
    blurRadialVelocity α σ Λ τ drSqDphi ux uε =
      (1 / (2 * ellipticRadius α σ Λ τ ^ 2) * drSqDphi) •
        ((α * downwardScale Λ τ) • ux + σ • uε) := by rfl

/-- Geometric radial decomposition
$\mathbf{v}_{\parallel, t} =
\left(\frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t}\right) \mathbf{e}_{r_t}$
(`aaai25.tex:541`, `vprediction.pdf`). -/
theorem blurRadialVelocity_eq_smul_radialUnit (α σ Λ τ drSqDphi : ℝ) (ux uε : V) :
    blurRadialVelocity α σ Λ τ drSqDphi ux uε =
      (1 / (2 * ellipticRadius α σ Λ τ) * drSqDphi) • blurRadialUnit α σ Λ τ ux uε := by
  rw [blurRadialVelocity_def, blurRadialUnit_def, smul_smul]
  congr 1
  ring

/-- Blurring v-prediction velocity (Proposition 1, Equations (12)–(13), `aaai25.tex:522-525`):
$$\mathbf{v}_t =
\frac{1}{r_t}(\alpha_t \mathbf{u}_{\boldsymbol{\epsilon}} -
\sigma_t \exp(-\Lambda \tau_t)\mathbf{u}_{\mathbf{x}}) +
\frac{1}{2 r_t^2}\frac{\partial r_t^2}{\partial \phi_t}
(\alpha_t \exp(-\Lambda \tau_t)\mathbf{u}_{\mathbf{x}} +
\sigma_t \mathbf{u}_{\boldsymbol{\epsilon}}).$$ -/
noncomputable def blurVelocity (α σ Λ τ drSqDphi : ℝ) (ux uε : V) : V :=
  blurTangentialVelocity α σ Λ τ ux uε + blurRadialVelocity α σ Λ τ drSqDphi ux uε

theorem blurVelocity_def (α σ Λ τ drSqDphi : ℝ) (ux uε : V) :
    blurVelocity α σ Λ τ drSqDphi ux uε =
      blurTangentialVelocity α σ Λ τ ux uε + blurRadialVelocity α σ Λ τ drSqDphi ux uε := by rfl

/-- Inner product of the corrupted spectral state
$\mathbf{u}_{\mathbf{z}} =
\alpha d \, \mathbf{u}_{\mathbf{x}} + \sigma \, \mathbf{u}_{\boldsymbol{\epsilon}}$
with the elliptic-tangent velocity $\mathbf{v}_{\perp, t}$ (`aaai25.tex:539`, `vprediction.pdf`),
measuring the radial drift component $\frac{\alpha \sigma (1 - d^2)}{r_t}$ on the ellipse
(vanishing when $d = 1$). -/
theorem blurTangentialVelocity_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α σ Λ τ : ℝ) {ux uε : E}
    (hnorm : ‖ux‖ = ‖uε‖) (horth : ⟪ux, uε⟫_ℝ = 0) :
    ⟪(α * downwardScale Λ τ) • ux + σ • uε,
      blurTangentialVelocity α σ Λ τ ux uε⟫_ℝ =
      (ellipticRadius α σ Λ τ)⁻¹ *
        (α * σ * (1 - downwardScale Λ τ ^ 2) * ‖uε‖ ^ 2) := by
  simp only [blurTangentialVelocity_def, inner_smul_right, inner_add_left, inner_sub_right,
    inner_smul_left, conj_trivial]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← real_inner_comm uε ux, hnorm, horth]
  ring

/-- Generality check (`aaai25.tex:490`): when $\Lambda = 0$ and
$\frac{\partial r_t^2}{\partial \phi_t} = 0$, the blurring velocity reduces identically to
standard DDPM v-prediction. -/
@[simp]
theorem blurVelocity_ddpm {α σ : ℝ} (hvp : IsVariancePreserving α σ) (τ : ℝ) (ux uε : V) :
    blurVelocity α σ 0 τ 0 ux uε = ddpmVelocity α σ ux uε := by
  simp [blurVelocity, blurTangentialVelocity, blurRadialVelocity, ellipticRadius_zero_lambda hvp,
    ddpmVelocity]

/-! ### Exact Chain-Rule Derivative $\frac{\partial r_t^2}{\partial \phi_t}$ (Proposition 1) -/

/-- Exact derivative $\frac{\partial r_t^2}{\partial \phi_t}$ of the squared elliptic radius
$r_t^2 = \alpha_t^2 \exp(-2\Lambda \tau_t) + \sigma_t^2$ with respect to the diffusion angle
$\phi_t$ under the exponential noise schedule $\sigma_t = \sigma_0^{1-t}$,
$\alpha_t = \sqrt{1 - \sigma_t^2}$, and $\tau_t = \frac{\sigma_B^2}{2}\sin^4(\frac{\pi t}{2})$:
$$2\alpha_t\sigma_t\left[1 - \exp(-2\Lambda \tau_t) + \frac{\alpha_t^2}{\sigma_t^2}\sigma_B^2
\sin^3\left(\frac{t\pi}{2}\right)\cos\left(\frac{t\pi}{2}\right)\frac{\pi}{\ln \sigma_0}
\Lambda \exp(-2\Lambda \tau_t)\right].$$ -/
noncomputable def blurRadiusSqDerivPhi (σ₀ σB Λ t : ℝ) : ℝ :=
  let α := expNoiseAlpha σ₀ t
  let σ := expNoiseSigma σ₀ t
  let τ := blurTauSin4 σB t
  2 * α * σ * (1 - Real.exp (-2 * Λ * τ) +
    (α ^ 2 / σ ^ 2) * σB ^ 2 * Real.sin (t * Real.pi / 2) ^ 3 *
      Real.cos (t * Real.pi / 2) * (Real.pi / Real.log σ₀) * Λ * Real.exp (-2 * Λ * τ))

theorem blurRadiusSqDerivPhi_def (σ₀ σB Λ t : ℝ) :
    blurRadiusSqDerivPhi σ₀ σB Λ t =
      2 * expNoiseAlpha σ₀ t * expNoiseSigma σ₀ t *
        (1 - Real.exp (-2 * Λ * blurTauSin4 σB t) +
          (expNoiseAlpha σ₀ t ^ 2 / expNoiseSigma σ₀ t ^ 2) * σB ^ 2 *
            Real.sin (t * Real.pi / 2) ^ 3 * Real.cos (t * Real.pi / 2) *
            (Real.pi / Real.log σ₀) * Λ * Real.exp (-2 * Λ * blurTauSin4 σB t)) := by rfl

@[simp]
theorem blurRadiusSqDerivPhi_zero_lambda (σ₀ σB t : ℝ) :
    blurRadiusSqDerivPhi σ₀ σB 0 t = 0 := by
  simp [blurRadiusSqDerivPhi]

@[simp]
theorem blurRadiusSqDerivPhi_at_one (σ₀ σB Λ : ℝ) :
    blurRadiusSqDerivPhi σ₀ σB Λ 1 = 0 := by
  simp [blurRadiusSqDerivPhi]

/-- Time parameter $t(\phi) = 1 - \frac{\ln(\sin \phi)}{\ln \sigma_0}$ as a function of the
diffusion angle $\phi \in (0, \pi/2)$ inverting $\sigma_t = \sigma_0^{1-t} = \sin \phi$. -/
noncomputable def timeOfAngle (σ₀ φ : ℝ) : ℝ :=
  1 - Real.log (Real.sin φ) / Real.log σ₀

theorem timeOfAngle_def (σ₀ φ : ℝ) :
    timeOfAngle σ₀ φ = 1 - Real.log (Real.sin φ) / Real.log σ₀ := by rfl

theorem expNoiseSigma_timeOfAngle {σ₀ φ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1)
    (hsin : 0 < Real.sin φ) :
    expNoiseSigma σ₀ (timeOfAngle σ₀ φ) = Real.sin φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  rw [expNoiseSigma_def, timeOfAngle, Real.rpow_def_of_pos hσ₀]
  have hexp_arg : Real.log σ₀ * (1 - (1 - Real.log (Real.sin φ) / Real.log σ₀)) =
      Real.log (Real.sin φ) := by
    field_simp [hlog]
    ring
  rw [hexp_arg, Real.exp_log hsin]

theorem expNoiseAlpha_timeOfAngle {σ₀ φ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1)
    (hsin : 0 < Real.sin φ) (hcos : 0 ≤ Real.cos φ) :
    expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) = Real.cos φ := by
  rw [expNoiseAlpha_def, expNoiseSigma_timeOfAngle hσ₀ hσ₀_ne hsin]
  have h1 : 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq φ]
  rw [h1, Real.sqrt_sq hcos]

/-- Chain-rule proof of Proposition 1 (`aaai25.tex:527-532`): for $\phi \in (0, \pi/2)$ and
$\sigma_0 \in (0, 1)$, differentiating
$r^2(\phi) = \cos^2 \phi \exp(-2\Lambda \tau_{t(\phi)}) + \sin^2 \phi$
with respect to $\phi$ yields `blurRadiusSqDerivPhi σ₀ σB Λ (timeOfAngle σ₀ φ)`. -/
theorem hasDerivAt_ellipticRadiusSq_phi {σ₀ φ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (hsin : 0 < Real.sin φ) (hcos : 0 < Real.cos φ) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      (blurRadiusSqDerivPhi σ₀ σB Λ (timeOfAngle σ₀ φ)) φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  have hsin_ne : Real.sin φ ≠ 0 := hsin.ne'
  set t := timeOfAngle σ₀ φ
  have ht : HasDerivAt (timeOfAngle σ₀) (-Real.cos φ / (Real.sin φ * Real.log σ₀)) φ := by
    have h1 : HasDerivAt (fun ψ ↦ Real.log (Real.sin ψ)) (Real.cos φ / Real.sin φ) φ :=
      (Real.hasDerivAt_sin φ).log hsin_ne
    have h2 : HasDerivAt (fun ψ ↦ Real.log (Real.sin ψ) / Real.log σ₀)
        ((Real.cos φ / Real.sin φ) / Real.log σ₀) φ :=
      h1.div_const (Real.log σ₀)
    have h3 : HasDerivAt (timeOfAngle σ₀) (0 - (Real.cos φ / Real.sin φ) / Real.log σ₀) φ :=
      (hasDerivAt_const φ (1 : ℝ)).sub h2
    have hval : 0 - (Real.cos φ / Real.sin φ) / Real.log σ₀ =
        -Real.cos φ / (Real.sin φ * Real.log σ₀) := by
      field_simp [hsin_ne, hlog]
      ring
    rwa [hval] at h3
  have htau : HasDerivAt (blurTauSin4 σB)
      (σB ^ 2 / 2 * (4 * Real.sin (Real.pi * t / 2) ^ 3 *
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) t := by
    have harg : HasDerivAt (fun u ↦ Real.pi * u / 2) (Real.pi / 2) t := by
      have h0 := ((hasDerivAt_id t).const_mul Real.pi).div_const 2
      have hv : Real.pi * 1 / 2 = Real.pi / 2 := by ring
      rwa [hv] at h0
    have hs : HasDerivAt (Real.sin ∘ fun u ↦ Real.pi * u / 2)
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) t :=
      (Real.hasDerivAt_sin (Real.pi * t / 2)).comp t harg
    have hsin4 : HasDerivAt (fun u ↦ Real.sin (Real.pi * u / 2) ^ 4)
        (4 * Real.sin (Real.pi * t / 2) ^ 3 * (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) t := by
      have hp : HasDerivAt (fun u ↦ (Real.sin ∘ fun v ↦ Real.pi * v / 2) u ^ 4)
          ((4 : ℕ) * Real.sin (Real.pi * t / 2) ^ (4 - 1) *
            (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) t :=
        hs.pow 4
      have hv : (4 : ℕ) * Real.sin (Real.pi * t / 2) ^ (4 - 1) *
          (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) =
          4 * Real.sin (Real.pi * t / 2) ^ 3 * (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) := by
        norm_num
      rwa [hv] at hp
    simpa only [show blurTauSin4 σB = fun u ↦ σB ^ 2 / 2 * Real.sin (Real.pi * u / 2) ^ 4 from
      funext (blurTauSin4_def σB)] using hsin4.const_mul (σB ^ 2 / 2)
  have htau_chain : HasDerivAt (blurTauSin4 σB ∘ timeOfAngle σ₀)
      ((σB ^ 2 / 2 * (4 * Real.sin (Real.pi * t / 2) ^ 3 *
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) *
        (-Real.cos φ / (Real.sin φ * Real.log σ₀))) φ :=
    htau.comp φ ht
  have hexp_chain : HasDerivAt
      (fun ψ ↦ Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ ψ)))
      (Real.exp (-2 * Λ * blurTauSin4 σB t) *
        (-2 * Λ * ((σB ^ 2 / 2 * (4 * Real.sin (Real.pi * t / 2) ^ 3 *
          (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) *
          (-Real.cos φ / (Real.sin φ * Real.log σ₀))))) φ :=
    (htau_chain.const_mul (-2 * Λ)).exp
  have hcos2 : HasDerivAt (fun ψ ↦ Real.cos ψ ^ 2) (2 * Real.cos φ ^ 1 * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).pow 2
  have hsin2 : HasDerivAt (fun ψ ↦ Real.sin ψ ^ 2) (2 * Real.sin φ ^ 1 * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).pow 2
  have hfull : HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      ((2 * Real.cos φ ^ 1 * (-Real.sin φ)) * Real.exp (-2 * Λ * blurTauSin4 σB t) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * blurTauSin4 σB t) *
          (-2 * Λ * ((σB ^ 2 / 2 * (4 * Real.sin (Real.pi * t / 2) ^ 3 *
            (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) *
            (-Real.cos φ / (Real.sin φ * Real.log σ₀))))) +
        2 * Real.sin φ ^ 1 * Real.cos φ) φ :=
    (hcos2.mul hexp_chain).add hsin2
  have hderiv_eq :
      (2 * Real.cos φ ^ 1 * (-Real.sin φ)) * Real.exp (-2 * Λ * blurTauSin4 σB t) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * blurTauSin4 σB t) *
          (-2 * Λ * ((σB ^ 2 / 2 * (4 * Real.sin (Real.pi * t / 2) ^ 3 *
            (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) *
            (-Real.cos φ / (Real.sin φ * Real.log σ₀))))) +
        2 * Real.sin φ ^ 1 * Real.cos φ =
      blurRadiusSqDerivPhi σ₀ σB Λ t := by
    rw [blurRadiusSqDerivPhi_def, expNoiseSigma_timeOfAngle hσ₀ hσ₀_ne hsin,
      expNoiseAlpha_timeOfAngle hσ₀ hσ₀_ne hsin hcos.le]
    have hpi : t * Real.pi / 2 = Real.pi * t / 2 := by ring
    rw [hpi]
    field_simp [hsin_ne, hlog]
    ring
  rwa [hderiv_eq] at hfull

/-- Radial derivative identity
$\frac{\partial r_t}{\partial \phi_t} = \frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t}$
(`aaai25.tex:541`). -/
theorem hasDerivAt_ellipticRadius_phi {σ₀ φ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (hsin : 0 < Real.sin φ) (hcos : 0 < Real.cos φ) :
    HasDerivAt
      (fun ψ ↦ Real.sqrt (Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2))
      (1 / (2 * ellipticRadius (Real.cos φ) (Real.sin φ) Λ (blurTauSin4 σB (timeOfAngle σ₀ φ))) *
        blurRadiusSqDerivPhi σ₀ σB Λ (timeOfAngle σ₀ φ)) φ := by
  have hsq := hasDerivAt_ellipticRadiusSq_phi σB Λ hσ₀ hσ₀_ne hsin hcos
  have hpos : Real.cos φ ^ 2 * Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ φ)) +
      Real.sin φ ^ 2 ≠ 0 := by
    have hr := ellipticRadius_pos (isVariancePreserving_cos_sin φ) Λ
      (blurTauSin4 σB (timeOfAngle σ₀ φ))
    rw [ellipticRadius_def, Real.sqrt_pos] at hr
    exact hr.ne'
  have hsqrt := hsq.sqrt hpos
  have hval :
      blurRadiusSqDerivPhi σ₀ σB Λ (timeOfAngle σ₀ φ) /
        (2 * Real.sqrt (Real.cos φ ^ 2 *
          Real.exp (-2 * Λ * blurTauSin4 σB (timeOfAngle σ₀ φ)) + Real.sin φ ^ 2)) =
      1 / (2 * ellipticRadius (Real.cos φ) (Real.sin φ) Λ
          (blurTauSin4 σB (timeOfAngle σ₀ φ))) *
        blurRadiusSqDerivPhi σ₀ σB Λ (timeOfAngle σ₀ φ) := by
    rw [ellipticRadius_def]
    ring
  rwa [hval] at hsqrt

/-! ### Resuming MSE Training Objective on Initial Step (`aaai25.tex:547-559`) -/

@[simp]
theorem timeOfAngle_pi_div_two (σ₀ : ℝ) : timeOfAngle σ₀ (Real.pi / 2) = 1 := by
  simp [timeOfAngle]

private lemma hasDerivAt_timeOfAngle {σ₀ φ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1)
    (hsin : Real.sin φ ≠ 0) :
    HasDerivAt (timeOfAngle σ₀) (-Real.cos φ / (Real.sin φ * Real.log σ₀)) φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  have h1 : HasDerivAt (fun ψ ↦ Real.log (Real.sin ψ)) (Real.cos φ / Real.sin φ) φ :=
    (Real.hasDerivAt_sin φ).log hsin
  have h2 : HasDerivAt (fun ψ ↦ Real.log (Real.sin ψ) / Real.log σ₀)
      ((Real.cos φ / Real.sin φ) / Real.log σ₀) φ :=
    h1.div_const (Real.log σ₀)
  have h3 : HasDerivAt (timeOfAngle σ₀) (0 - (Real.cos φ / Real.sin φ) / Real.log σ₀) φ :=
    (hasDerivAt_const φ (1 : ℝ)).sub h2
  have hval : 0 - (Real.cos φ / Real.sin φ) / Real.log σ₀ =
      -Real.cos φ / (Real.sin φ * Real.log σ₀) := by
    field_simp [hsin, hlog]
    ring
  rwa [hval] at h3

private lemma hasDerivAt_ellipticRadiusSq_phi_of_hasDerivAt {σ₀ φ : ℝ} (Λ : ℝ) (τ : ℝ → ℝ)
    {dτ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (hsin : Real.sin φ ≠ 0)
    (hτ : HasDerivAt τ dτ (timeOfAngle σ₀ φ)) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * τ (timeOfAngle σ₀ ψ)) + Real.sin ψ ^ 2)
      (2 * Real.cos φ * Real.sin φ * (1 - Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ))) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ)) *
          (2 * Λ * dτ * Real.cos φ / (Real.sin φ * Real.log σ₀))))
      φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  have ht := hasDerivAt_timeOfAngle hσ₀ hσ₀_ne hsin
  have hτ_chain : HasDerivAt (τ ∘ timeOfAngle σ₀)
      (dτ * (-Real.cos φ / (Real.sin φ * Real.log σ₀))) φ :=
    hτ.comp φ ht
  have hexp : HasDerivAt
      (fun ψ ↦ Real.exp (-2 * Λ * τ (timeOfAngle σ₀ ψ)))
      (Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ)) *
        (-2 * Λ * (dτ * (-Real.cos φ / (Real.sin φ * Real.log σ₀))))) φ :=
    (hτ_chain.const_mul (-2 * Λ)).exp
  have hcos2 : HasDerivAt (fun ψ ↦ Real.cos ψ ^ 2) (2 * Real.cos φ ^ 1 * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).pow 2
  have hsin2 : HasDerivAt (fun ψ ↦ Real.sin ψ ^ 2) (2 * Real.sin φ ^ 1 * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).pow 2
  have hfull := (hcos2.mul hexp).add hsin2
  have hval :
      (2 * Real.cos φ ^ 1 * (-Real.sin φ)) * Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ)) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ)) *
          (-2 * Λ * (dτ * (-Real.cos φ / (Real.sin φ * Real.log σ₀))))) +
        2 * Real.sin φ ^ 1 * Real.cos φ =
      2 * Real.cos φ * Real.sin φ * (1 - Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ))) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * τ (timeOfAngle σ₀ φ)) *
          (2 * Λ * dτ * Real.cos φ / (Real.sin φ * Real.log σ₀))) := by
    field_simp [hsin, hlog]
    ring
  rwa [hval] at hfull

private lemma hasDerivAt_blurTauCos2 (σB t : ℝ) :
    HasDerivAt (blurTauCos2 σB)
      (-(σB ^ 2 * Real.pi / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t / 2)) t := by
  have harg : HasDerivAt (fun u ↦ Real.pi * u / 2) (Real.pi / 2) t := by
    have h0 := ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    rwa [show Real.pi * 1 / 2 = Real.pi / 2 by ring] at h0
  have hc : HasDerivAt (Real.cos ∘ fun u ↦ Real.pi * u / 2)
      (-Real.sin (Real.pi * t / 2) * (Real.pi / 2)) t :=
    (Real.hasDerivAt_cos (Real.pi * t / 2)).comp t harg
  have hcos2 : HasDerivAt (fun u ↦ (Real.cos ∘ fun v ↦ Real.pi * v / 2) u ^ 2)
      ((2 : ℕ) * Real.cos (Real.pi * t / 2) ^ (2 - 1) *
        (-Real.sin (Real.pi * t / 2) * (Real.pi / 2))) t :=
    hc.pow 2
  have hfull := hcos2.const_mul (σB ^ 2 / 2)
  have hval :
      σB ^ 2 / 2 * ((2 : ℕ) * Real.cos (Real.pi * t / 2) ^ (2 - 1) *
        (-Real.sin (Real.pi * t / 2) * (Real.pi / 2))) =
      -(σB ^ 2 * Real.pi / 2) * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t / 2) := by
    norm_num
    ring
  have hfn : blurTauCos2 σB = fun u ↦ σB ^ 2 / 2 * (Real.cos ∘ fun v ↦ Real.pi * v / 2) u ^ 2 :=
    funext (blurTauCos2_def σB)
  simpa only [hfn, hval] using hfull

private lemma hasDerivAt_blurTauSin2 (σB t : ℝ) :
    HasDerivAt (blurTauSin2 σB)
      ((σB ^ 2 * Real.pi / 2) * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2)) t := by
  have harg : HasDerivAt (fun u ↦ Real.pi * u / 2) (Real.pi / 2) t := by
    have h0 := ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    rwa [show Real.pi * 1 / 2 = Real.pi / 2 by ring] at h0
  have hs : HasDerivAt (Real.sin ∘ fun u ↦ Real.pi * u / 2)
      (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) t :=
    (Real.hasDerivAt_sin (Real.pi * t / 2)).comp t harg
  have hsin2 : HasDerivAt (fun u ↦ (Real.sin ∘ fun v ↦ Real.pi * v / 2) u ^ 2)
      ((2 : ℕ) * Real.sin (Real.pi * t / 2) ^ (2 - 1) *
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) t :=
    hs.pow 2
  have hfull := hsin2.const_mul (σB ^ 2 / 2)
  have hval :
      σB ^ 2 / 2 * ((2 : ℕ) * Real.sin (Real.pi * t / 2) ^ (2 - 1) *
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) =
      (σB ^ 2 * Real.pi / 2) * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) := by
    norm_num
    ring
  have hfn : blurTauSin2 σB = fun u ↦ σB ^ 2 / 2 * (Real.sin ∘ fun v ↦ Real.pi * v / 2) u ^ 2 :=
    funext (blurTauSin2_def σB)
  simpa only [hfn, hval] using hfull

/-- Chain-rule derivative $\frac{\partial r_t^2}{\partial \phi_t}$ for the cosine-squared
blurring schedule $\tau_t = \frac{\sigma_B^2}{2}\cos^2(\frac{\pi t}{2})$ (`aaai25.tex:552`). -/
theorem hasDerivAt_ellipticRadiusSq_cos2_phi {σ₀ φ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (hsin : 0 < Real.sin φ) (hcos : 0 ≤ Real.cos φ) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      (2 * expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) * expNoiseSigma σ₀ (timeOfAngle σ₀ φ) *
        (1 - Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ)) -
          (expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) ^ 2 / expNoiseSigma σ₀ (timeOfAngle σ₀ φ) ^ 2) *
            σB ^ 2 * Real.cos (timeOfAngle σ₀ φ * Real.pi / 2) *
            Real.sin (timeOfAngle σ₀ φ * Real.pi / 2) * (Real.pi / (2 * Real.log σ₀)) * Λ *
            Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ))))
      φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  have hfull := hasDerivAt_ellipticRadiusSq_phi_of_hasDerivAt Λ (blurTauCos2 σB) hσ₀ hσ₀_ne
    hsin.ne' (hasDerivAt_blurTauCos2 σB (timeOfAngle σ₀ φ))
  have hval :
      2 * Real.cos φ * Real.sin φ *
          (1 - Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ))) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ)) *
          (2 * Λ * (-(σB ^ 2 * Real.pi / 2) * Real.cos (Real.pi * timeOfAngle σ₀ φ / 2) *
            Real.sin (Real.pi * timeOfAngle σ₀ φ / 2)) * Real.cos φ /
            (Real.sin φ * Real.log σ₀))) =
      2 * expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) * expNoiseSigma σ₀ (timeOfAngle σ₀ φ) *
        (1 - Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ)) -
          (expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) ^ 2 / expNoiseSigma σ₀ (timeOfAngle σ₀ φ) ^ 2) *
            σB ^ 2 * Real.cos (timeOfAngle σ₀ φ * Real.pi / 2) *
            Real.sin (timeOfAngle σ₀ φ * Real.pi / 2) * (Real.pi / (2 * Real.log σ₀)) * Λ *
            Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ φ))) := by
    rw [expNoiseSigma_timeOfAngle hσ₀ hσ₀_ne hsin,
      expNoiseAlpha_timeOfAngle hσ₀ hσ₀_ne hsin hcos,
      show Real.pi * timeOfAngle σ₀ φ / 2 = timeOfAngle σ₀ φ * Real.pi / 2 by ring]
    field_simp [hsin.ne', hlog]
    ring
  rwa [hval] at hfull

/-- Chain-rule derivative $\frac{\partial r_t^2}{\partial \phi_t}$ for the sine-squared
blurring schedule $\tau_t = \frac{\sigma_B^2}{2}\sin^2(\frac{\pi t}{2})$ (`aaai25.tex:556-557`). -/
theorem hasDerivAt_ellipticRadiusSq_sin2_phi {σ₀ φ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (hsin : 0 < Real.sin φ) (hcos : 0 ≤ Real.cos φ) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      (2 * expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) * expNoiseSigma σ₀ (timeOfAngle σ₀ φ) *
        (1 - Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ)) +
          (expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) ^ 2 / expNoiseSigma σ₀ (timeOfAngle σ₀ φ) ^ 2) *
            σB ^ 2 * Real.sin (timeOfAngle σ₀ φ * Real.pi / 2) *
            Real.cos (timeOfAngle σ₀ φ * Real.pi / 2) * (Real.pi / (2 * Real.log σ₀)) * Λ *
            Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ))))
      φ := by
  have hlog : Real.log σ₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ₀ hσ₀_ne
  have hfull := hasDerivAt_ellipticRadiusSq_phi_of_hasDerivAt Λ (blurTauSin2 σB) hσ₀ hσ₀_ne
    hsin.ne' (hasDerivAt_blurTauSin2 σB (timeOfAngle σ₀ φ))
  have hval :
      2 * Real.cos φ * Real.sin φ *
          (1 - Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ))) +
        Real.cos φ ^ 2 * (Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ)) *
          (2 * Λ * ((σB ^ 2 * Real.pi / 2) * Real.sin (Real.pi * timeOfAngle σ₀ φ / 2) *
            Real.cos (Real.pi * timeOfAngle σ₀ φ / 2)) * Real.cos φ /
            (Real.sin φ * Real.log σ₀))) =
      2 * expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) * expNoiseSigma σ₀ (timeOfAngle σ₀ φ) *
        (1 - Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ)) +
          (expNoiseAlpha σ₀ (timeOfAngle σ₀ φ) ^ 2 / expNoiseSigma σ₀ (timeOfAngle σ₀ φ) ^ 2) *
            σB ^ 2 * Real.sin (timeOfAngle σ₀ φ * Real.pi / 2) *
            Real.cos (timeOfAngle σ₀ φ * Real.pi / 2) * (Real.pi / (2 * Real.log σ₀)) * Λ *
            Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ φ))) := by
    rw [expNoiseSigma_timeOfAngle hσ₀ hσ₀_ne hsin,
      expNoiseAlpha_timeOfAngle hσ₀ hσ₀_ne hsin hcos,
      show Real.pi * timeOfAngle σ₀ φ / 2 = timeOfAngle σ₀ φ * Real.pi / 2 by ring]
    field_simp [hsin.ne', hlog]
  rwa [hval] at hfull

/-- At $\phi = \pi / 2$ ($t = 1$), the $\cos^2$ squared elliptic radius has zero derivative
$\frac{\partial r_t^2}{\partial \phi_t}\big|_{\phi=\pi/2} = 0$ (`aaai25.tex:552`). -/
theorem hasDerivAt_ellipticRadiusSq_cos2_at_pi_div_two {σ₀ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      0 (Real.pi / 2) := by
  have h := hasDerivAt_ellipticRadiusSq_cos2_phi σB Λ hσ₀ hσ₀_ne
    (Real.sin_pi_div_two ▸ zero_lt_one) (Real.cos_pi_div_two ▸ le_rfl)
  simpa [expNoiseAlpha_one] using h

/-- At $\phi = \pi / 2$ ($t = 1$), the $\sin^2$ squared elliptic radius has zero derivative
$\frac{\partial r_t^2}{\partial \phi_t}\big|_{\phi=\pi/2} = 0$ (`aaai25.tex:556-557`). -/
theorem hasDerivAt_ellipticRadiusSq_sin2_at_pi_div_two {σ₀ : ℝ} (σB Λ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) :
    HasDerivAt
      (fun ψ ↦ Real.cos ψ ^ 2 * Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ ψ)) +
        Real.sin ψ ^ 2)
      0 (Real.pi / 2) := by
  have h := hasDerivAt_ellipticRadiusSq_sin2_phi σB Λ hσ₀ hσ₀_ne
    (Real.sin_pi_div_two ▸ zero_lt_one) (Real.cos_pi_div_two ▸ le_rfl)
  simpa [expNoiseAlpha_one] using h

/-- Under the cosine-squared blurring schedule
$\tau_t = \frac{\sigma_B^2}{2}\cos^2(\frac{\pi t}{2})$, at $t = 1$ ($\phi = \pi / 2$),
computing $\frac{\partial r_t^2}{\partial \phi_t}$ via `deriv` yields
$\mathbf{v}_1 = -\mathbf{u}_{\mathbf{x}}$ across every frequency mode (`aaai25.tex:552`). -/
theorem blurVelocity_initial_cos2_eq_neg_ux {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1)
    (σB Λ : ℝ) (ux uε : V) :
    blurVelocity (expNoiseAlpha σ₀ 1) (expNoiseSigma σ₀ 1) Λ (blurTauCos2 σB 1)
      (deriv (fun ψ ↦ Real.cos ψ ^ 2 *
        Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ ψ)) + Real.sin ψ ^ 2)
        (Real.pi / 2))
      ux uε = -ux := by
  rw [(hasDerivAt_ellipticRadiusSq_cos2_at_pi_div_two σB Λ hσ₀ hσ₀_ne).deriv]
  simp [blurVelocity, blurTangentialVelocity, blurRadialVelocity, ellipticRadius_def]

/-- Consequently, the squared-error velocity loss $\|\hat{\mathbf{v}}_1 - \mathbf{v}_1\|^2$ at
$t = 1$ recovers the standard MSE data-prediction objective
$\|\hat{\mathbf{v}}_1 + \mathbf{u}_{\mathbf{x}}\|^2$ (`aaai25.tex:552-553`). -/
theorem oneStepMseLoss_blurVelocity_initial_cos2 {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1) (σB Λ : ℝ) (vHat ux uε : E) :
    oneStepMseLoss vHat
      (blurVelocity (expNoiseAlpha σ₀ 1) (expNoiseSigma σ₀ 1) Λ (blurTauCos2 σB 1)
        (deriv (fun ψ ↦ Real.cos ψ ^ 2 *
          Real.exp (-2 * Λ * blurTauCos2 σB (timeOfAngle σ₀ ψ)) + Real.sin ψ ^ 2)
          (Real.pi / 2))
        ux uε) =
      oneStepMseLoss (-vHat) ux := by
  rw [blurVelocity_initial_cos2_eq_neg_ux hσ₀ hσ₀_ne, oneStepMseLoss_def, oneStepMseLoss_def,
    sub_neg_eq_add, sub_eq_add_neg (-vHat) ux, ← neg_add, norm_neg]

/-- Under the sine-squared blurring schedule $\tau_t = \frac{\sigma_B^2}{2}\sin^2(\frac{\pi t}{2})$,
at $t = 1$ ($\phi = \pi / 2$), computing $\frac{\partial r_t^2}{\partial \phi_t}$ via `deriv`
yields $\mathbf{v}_1 = -\exp(-\Lambda \frac{\sigma_B^2}{2}) \mathbf{u}_{\mathbf{x}}$, prioritizing
low-frequency reconstruction first (`aaai25.tex:556-558`). -/
theorem blurVelocity_initial_sin2 {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_ne : σ₀ ≠ 1)
    (σB Λ : ℝ) (ux uε : V) :
    blurVelocity (expNoiseAlpha σ₀ 1) (expNoiseSigma σ₀ 1) Λ (blurTauSin2 σB 1)
      (deriv (fun ψ ↦ Real.cos ψ ^ 2 *
        Real.exp (-2 * Λ * blurTauSin2 σB (timeOfAngle σ₀ ψ)) + Real.sin ψ ^ 2)
        (Real.pi / 2))
      ux uε = -(downwardScale Λ (σB ^ 2 / 2)) • ux := by
  rw [(hasDerivAt_ellipticRadiusSq_sin2_at_pi_div_two σB Λ hσ₀ hσ₀_ne).deriv]
  simp [blurVelocity, blurTangentialVelocity, blurRadialVelocity, ellipticRadius_def, neg_smul]

/-! ### Exact Sample & Noise Recovery in Sampling (Proposition 2, Eq. 15) -/

/-- Sample reconstruction formula recovering $\mathbf{u}_{\mathbf{x}}$ from the corrupted
spectral state $\mathbf{u}_{\mathbf{z}}$ and predicted velocity $\hat{\mathbf{v}}_t$
(Proposition 2, Equation (15), `aaai25.tex:569` with the exact radial denominator $2 r_t$):
$$\mathbf{u}_{\mathbf{x}} = \left(\alpha_t \mathbf{u}_{\mathbf{z}} +
\frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t}\sigma_t \mathbf{u}_{\mathbf{z}} -
r_t \sigma_t \hat{\mathbf{v}}_t\right) / \exp(-\Lambda \tau_t).$$ -/
noncomputable def blurSampleFromVelocity (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) : V :=
  let r := ellipticRadius α σ Λ τ
  (downwardScale Λ τ)⁻¹ • ((α + (1 / (2 * r) * drSqDphi) * σ) • uz - (r * σ) • vHat)

theorem blurSampleFromVelocity_def (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) :
    blurSampleFromVelocity α σ Λ τ drSqDphi uz vHat =
      (downwardScale Λ τ)⁻¹ •
        ((α + (1 / (2 * ellipticRadius α σ Λ τ) * drSqDphi) * σ) • uz -
          (ellipticRadius α σ Λ τ * σ) • vHat) := by rfl

/-- Exact sample reconstruction theorem (Proposition 2, `aaai25.tex:566-572`): for every
variance-preserving $(\alpha, \sigma)$ ($\alpha^2 + \sigma^2 = 1$) and arbitrary spectral
parameters $\Lambda, \tau, \frac{\partial r_t^2}{\partial \phi_t} \in \mathbb{R}$, substituting
$\mathbf{u}_{\mathbf{z}} =
\alpha \exp(-\Lambda \tau) \mathbf{u}_{\mathbf{x}} + \sigma \mathbf{u}_{\boldsymbol{\epsilon}}$
and the exact velocity $\mathbf{v}_t$ recovers $\mathbf{u}_{\mathbf{x}}$ identically. -/
theorem blurSampleFromVelocity_eq_ux {α σ : ℝ} (hvp : IsVariancePreserving α σ)
    (Λ τ drSqDphi : ℝ) (ux uε : V) :
    blurSampleFromVelocity α σ Λ τ drSqDphi
      ((α * downwardScale Λ τ) • ux + σ • uε)
      (blurVelocity α σ Λ τ drSqDphi ux uε) = ux := by
  have hvp0 : α ^ 2 + σ ^ 2 = 1 := hvp
  set d := downwardScale Λ τ
  set r := ellipticRadius α σ Λ τ
  have hd_ne : d ≠ 0 := (downwardScale_pos Λ τ).ne'
  have hr_ne : r ≠ 0 := (ellipticRadius_pos hvp Λ τ).ne'
  have hvp' : α * α + σ * σ = 1 := by linarith
  rw [blurSampleFromVelocity_def, blurVelocity_def, blurTangentialVelocity_def,
    blurRadialVelocity_def]
  change d⁻¹ • ((α + (1 / (2 * r) * drSqDphi) * σ) • ((α * d) • ux + σ • uε) -
    (r * σ) • (r⁻¹ • (α • uε - (σ * d) • ux) +
      (1 / (2 * r ^ 2) * drSqDphi) • ((α * d) • ux + σ • uε))) = ux
  have hinner :
      (α + (1 / (2 * r) * drSqDphi) * σ) • ((α * d) • ux + σ • uε) -
        (r * σ) • (r⁻¹ • (α • uε - (σ * d) • ux) +
          (1 / (2 * r ^ 2) * drSqDphi) • ((α * d) • ux + σ • uε)) =
        d • ux := by
    have hcoeff_ux :
        (α + (1 / (2 * r) * drSqDphi) * σ) * (α * d) -
          (r * σ) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d)) = d := by
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
      have hrr2 : r * (1 / (2 * r ^ 2)) = 1 / (2 * r) := by
        field_simp [hr_ne]
      calc
        (α + (1 / (2 * r) * drSqDphi) * σ) * (α * d) -
            (r * σ) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d))
            = (α * α + σ * σ) * d * (r * r⁻¹) +
                (1 / (2 * r) - r * (1 / (2 * r ^ 2))) * drSqDphi * σ * α * d +
                (α * α * d) * (1 - r * r⁻¹) := by ring
        _ = 1 * d * 1 + 0 * drSqDphi * σ * α * d + (α * α * d) * (1 - 1) := by
              rw [hvp', hrr, hrr2, sub_self]
        _ = d := by ring
    have hcoeff_uε :
        (α + (1 / (2 * r) * drSqDphi) * σ) * σ -
          (r * σ) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ) = 0 := by
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
      have hrr2 : r * (1 / (2 * r ^ 2)) = 1 / (2 * r) := by
        field_simp [hr_ne]
      calc
        (α + (1 / (2 * r) * drSqDphi) * σ) * σ -
            (r * σ) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ)
            = α * σ * (1 - r * r⁻¹) +
                (1 / (2 * r) - r * (1 / (2 * r ^ 2))) * drSqDphi * σ * σ := by ring
        _ = α * σ * (1 - 1) + (1 / (2 * r) - 1 / (2 * r)) * drSqDphi * σ * σ := by
              rw [hrr, hrr2]
        _ = 0 := by ring
    calc
      (α + (1 / (2 * r) * drSqDphi) * σ) • ((α * d) • ux + σ • uε) -
          (r * σ) • (r⁻¹ • (α • uε - (σ * d) • ux) +
            (1 / (2 * r ^ 2) * drSqDphi) • ((α * d) • ux + σ • uε))
          = ((α + (1 / (2 * r) * drSqDphi) * σ) * (α * d) -
              (r * σ) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d))) • ux +
            ((α + (1 / (2 * r) * drSqDphi) * σ) * σ -
              (r * σ) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ)) • uε := by
            simp only [smul_add, smul_sub, smul_smul]
            module
      _ = d • ux + (0 : ℝ) • uε := by rw [hcoeff_ux, hcoeff_uε]
      _ = d • ux := by simp
  rw [hinner, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]

/-- Companion noise reconstruction formula recovering $\mathbf{u}_{\boldsymbol{\epsilon}}$ from
$(\mathbf{u}_{\mathbf{z}}, \hat{\mathbf{v}}_t)$. -/
noncomputable def blurNoiseFromVelocity (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) : V :=
  let r := ellipticRadius α σ Λ τ
  (σ - (1 / (2 * r) * drSqDphi) * α) • uz + (r * α) • vHat

theorem blurNoiseFromVelocity_def (α σ Λ τ drSqDphi : ℝ) (uz vHat : V) :
    blurNoiseFromVelocity α σ Λ τ drSqDphi uz vHat =
      (σ - (1 / (2 * ellipticRadius α σ Λ τ) * drSqDphi) * α) • uz +
        (ellipticRadius α σ Λ τ * α) • vHat := by rfl

theorem blurNoiseFromVelocity_eq_uε {α σ : ℝ} (hvp : IsVariancePreserving α σ)
    (Λ τ drSqDphi : ℝ) (ux uε : V) :
    blurNoiseFromVelocity α σ Λ τ drSqDphi
      ((α * downwardScale Λ τ) • ux + σ • uε)
      (blurVelocity α σ Λ τ drSqDphi ux uε) = uε := by
  have hvp0 : α ^ 2 + σ ^ 2 = 1 := hvp
  set d := downwardScale Λ τ
  set r := ellipticRadius α σ Λ τ
  have hr_ne : r ≠ 0 := (ellipticRadius_pos hvp Λ τ).ne'
  have hvp' : σ * σ + α * α = 1 := by linarith
  rw [blurNoiseFromVelocity, blurVelocity_def, blurTangentialVelocity_def,
    blurRadialVelocity_def]
  change (σ - (1 / (2 * r) * drSqDphi) * α) • ((α * d) • ux + σ • uε) +
    (r * α) • (r⁻¹ • (α • uε - (σ * d) • ux) +
      (1 / (2 * r ^ 2) * drSqDphi) • ((α * d) • ux + σ • uε)) = uε
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
  have hrr2 : r * (1 / (2 * r ^ 2)) = 1 / (2 * r) := by field_simp [hr_ne]
  have hcoeff_ux :
      (σ - (1 / (2 * r) * drSqDphi) * α) * (α * d) +
        (r * α) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d)) = 0 := by
    calc
      (σ - (1 / (2 * r) * drSqDphi) * α) * (α * d) +
          (r * α) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d))
          = σ * α * d * (1 - r * r⁻¹) +
              (r * (1 / (2 * r ^ 2)) - 1 / (2 * r)) * drSqDphi * α * α * d := by ring
      _ = σ * α * d * (1 - 1) + (1 / (2 * r) - 1 / (2 * r)) * drSqDphi * α * α * d := by
            rw [hrr, hrr2]
      _ = 0 := by ring
  have hcoeff_uε :
      (σ - (1 / (2 * r) * drSqDphi) * α) * σ +
        (r * α) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ) = 1 := by
    calc
      (σ - (1 / (2 * r) * drSqDphi) * α) * σ +
          (r * α) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ)
          = (σ * σ + α * α) * (r * r⁻¹) +
              (r * (1 / (2 * r ^ 2)) - 1 / (2 * r)) * drSqDphi * α * σ +
              (σ * σ) * (1 - r * r⁻¹) := by ring
      _ = 1 * 1 + 0 * drSqDphi * α * σ + (σ * σ) * (1 - 1) := by rw [hvp', hrr, hrr2, sub_self]
      _ = 1 := by ring
  calc
    (σ - (1 / (2 * r) * drSqDphi) * α) • ((α * d) • ux + σ • uε) +
        (r * α) • (r⁻¹ • (α • uε - (σ * d) • ux) +
          (1 / (2 * r ^ 2) * drSqDphi) • ((α * d) • ux + σ • uε))
        = ((σ - (1 / (2 * r) * drSqDphi) * α) * (α * d) +
            (r * α) * (r⁻¹ * (-(σ * d)) + (1 / (2 * r ^ 2) * drSqDphi) * (α * d))) • ux +
          ((σ - (1 / (2 * r) * drSqDphi) * α) * σ +
            (r * α) * (r⁻¹ * α + (1 / (2 * r ^ 2) * drSqDphi) * σ)) • uε := by
          simp only [smul_add, smul_sub, smul_smul]
          module
    _ = (0 : ℝ) • ux + (1 : ℝ) • uε := by rw [hcoeff_ux, hcoeff_uε]
    _ = uε := by simp

/-- Generality check (`aaai25.tex:490`): when $\Lambda = 0$ and
$\frac{\partial r_t^2}{\partial \phi_t} = 0$, `blurSampleFromVelocity` reduces to standard
DDPM sample recovery $\alpha \mathbf{u}_{\mathbf{z}} - \sigma \hat{\mathbf{v}}$. -/
@[simp]
theorem blurSampleFromVelocity_ddpm {α σ : ℝ} (hvp : IsVariancePreserving α σ) (τ : ℝ)
    (uz vHat : V) :
    blurSampleFromVelocity α σ 0 τ 0 uz vHat = α • uz - σ • vHat := by
  simp [blurSampleFromVelocity, ellipticRadius_zero_lambda hvp]

end BlurringVPrediction

end Papers.arxiv_2506_10711
