module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Rotating Nonlinear Shallow-Water Equations in Spherical Coordinates

Continuous spherical shallow-water PDE system, dimensionless balance-law formulation, rotational
invariance-like structure, linearization, and spherical geostrophic balance from Sections 2 and 4.1
of González del Pino, Castro Díaz, and Macías Sánchez (`arXiv:2510.16002v1`), under standard Lean
axioms.

## Main declarations

- Parameters & coordinates: `SphericalParams`, `earthParams`, `dimensionlessParams`,
  `coriolisParam`, `sigmaCoord`, `augState4`, `augState4Proj`, `tildeEtaSigma`, `tildeHSigma`.
- Fluxes, sources, conservative splitting & PDE equivalences: `fluxTheta`, `fluxPhi`,
  `pressureTheta`, `pressurePhi`, `dimPressureTheta`, `dimPressurePhi`, `sourcePhi1`, `sourcePhi2`,
  `dimSourcePhi2`, `sourcePhi`, `consFluxTheta`, `consFluxPhi`, `consSourcePhi2`,
  `pressure_splitting_identity`, `consSplitting_eq_noncons`, `IsDimScalarSphericalSWESolution`,
  `IsCompactScalarSphericalSWESolution`, `IsVectorSphericalSWESolution`,
  `vectorSystem_eq_expandedSystem`, `dimScalarSystem_iff_vectorSystem`,
  `dimScalarSystem_nondimensionalize`.
- Rotational invariance-like operators: `normalDelta`, `unitNormalNu`, `unitNormalNuPerp`,
  `rotMatrix`, `normalFlux`, `normalPressure`, `flux1D`, `pressure1D`, `unitNormalNu_norm_sq`,
  `rotMatrix_transpose`, `rotMatrix_mul_transpose`, `rotMatrix_transpose_mul`,
  `rotMatrix_inv_eq_transpose`, `rotMatrix_inv_mulVec_mulVec`, `det_rotMatrix`,
  `rotMatrix_mulVec_normalFlux`, `rotMatrix_mulVec_normalPressure`.
- Linearization & geostrophic equilibrium: `IsSphericalGeostrophicBalanceAt`,
  `IsSphericalGeostrophicBalance`, `IsLinearSphericalSWESolutionAt`,
  `IsLinearSphericalSWESolution`, `dimScalarResidual_sub_linear_isBigO`,
  `linearizedSphericalSWE_asymptotic`, `linearSphericalSWE_stationary_iff_geostrophic`,
  `sphericalGeostrophic_meridional_compatibility`, `sphericalGeostrophic_meridional_eq_zero`,
  `sphericalGeostrophic_not_steady_nonlinear`.

## Source correspondence

- `review1_ex_article.tex`:
  - Section 2: `(2.1)`–`(2.7)`.
  - Section 4.1: `(4.1)`–`(4.2)`, and cross-derivative meridional
    compatibility.
  - Section 4.2.4: conservative-pressure flux and source splitting.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16002

/-! ### Physical Parameters, Coordinates, and Augmented State -/

section ParametersAndCoordinates

/-- Physical parameters for the 2D rotating nonlinear shallow-water equations in spherical
coordinates: Earth radius `R > 0`, gravitational acceleration `g > 0`, water density `ρ > 0`,
and angular rotation rate `Ω`. -/
@[ext]
structure SphericalParams where
  /-- Earth radius $R > 0$. -/
  R : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  g : ℝ
  /-- Water density $\rho > 0$. -/
  ρ : ℝ
  /-- Angular rotation rate $\Omega$. -/
  Ω : ℝ
  /-- Positivity of the radius $R$. -/
  hR : 0 < R
  /-- Positivity of gravitational acceleration $g$. -/
  hg : 0 < g
  /-- Positivity of water density $\rho$. -/
  hρ : 0 < ρ

theorem SphericalParams.R_ne_zero (P : SphericalParams) : P.R ≠ 0 := P.hR.ne'
theorem SphericalParams.g_ne_zero (P : SphericalParams) : P.g ≠ 0 := P.hg.ne'
theorem SphericalParams.ρ_ne_zero (P : SphericalParams) : P.ρ ≠ 0 := P.hρ.ne'

/-- Representative geophysical parameters for Earth: $R = 6371220\,\mathrm{m}$,
$g = 9.80616\,\mathrm{m/s^2}$, $\rho = 1025\,\mathrm{kg/m^3}$, and
$\Omega = 7.295 \times 10^{-5}\,\mathrm{s^{-1}}$. -/
@[expose] noncomputable def earthParams : SphericalParams :=
  ⟨6371220, 980616 / 100000, 1025, 7295 / 100000000, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem earthParams_R : earthParams.R = 6371220 := rfl
@[simp] theorem earthParams_g : earthParams.g = 980616 / 100000 := rfl
@[simp] theorem earthParams_ρ : earthParams.ρ = 1025 := rfl
@[simp] theorem earthParams_Ω : earthParams.Ω = 7295 / 100000000 := rfl

/-- Dimensionless spherical shallow-water parameters with $R = 1$, $g = 1$, $\rho = 1$, and
$\Omega = 1$. -/
@[expose] def dimensionlessParams : SphericalParams :=
  ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem dimensionlessParams_R : dimensionlessParams.R = 1 := rfl
@[simp] theorem dimensionlessParams_g : dimensionlessParams.g = 1 := rfl
@[simp] theorem dimensionlessParams_ρ : dimensionlessParams.ρ = 1 := rfl
@[simp] theorem dimensionlessParams_Ω : dimensionlessParams.Ω = 1 := rfl

/-- Latitude-dependent Coriolis parameter $f(\varphi) = 2\Omega \sin(\varphi)$. -/
@[expose] noncomputable def coriolisParam (Ω φ : ℝ) : ℝ := 2 * Ω * Real.sin φ

theorem coriolisParam_def (Ω φ : ℝ) : coriolisParam Ω φ = 2 * Ω * Real.sin φ := rfl
@[simp] theorem coriolisParam_zero_omega (φ : ℝ) : coriolisParam 0 φ = 0 := by
  simp [coriolisParam_def]
@[simp] theorem coriolisParam_zero_lat (Ω : ℝ) : coriolisParam Ω 0 = 0 := by
  simp [coriolisParam_def]

/-- Metric factor $\sigma(\varphi) = \cos(\varphi)$ in spherical longitude-latitude coordinates. -/
@[expose] noncomputable def sigmaCoord (φ : ℝ) : ℝ := Real.cos φ

theorem sigmaCoord_def (φ : ℝ) : sigmaCoord φ = Real.cos φ := rfl
@[simp] theorem sigmaCoord_zero : sigmaCoord 0 = 1 := by simp [sigmaCoord_def]
theorem sigmaCoord_pos_of_mem_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < sigmaCoord φ :=
  Real.cos_pos_of_mem_Ioo hφ
theorem sigmaCoord_ne_zero_of_mem_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : sigmaCoord φ ≠ 0 :=
  (sigmaCoord_pos_of_mem_Ioo hφ).ne'
@[simp] theorem deriv_sigmaCoord (φ : ℝ) : deriv sigmaCoord φ = -Real.sin φ := Real.deriv_cos
theorem coriolisParam_eq_neg_two_mul_deriv_cos (Ω φ : ℝ) :
    coriolisParam Ω φ = -2 * Ω * deriv Real.cos φ := by
  rw [coriolisParam_def, Real.deriv_cos]; ring
theorem coriolisParam_eq_neg_two_mul_deriv_sigmaCoord (Ω φ : ℝ) :
    coriolisParam Ω φ = -2 * Ω * deriv sigmaCoord φ := by
  rw [coriolisParam_def, deriv_sigmaCoord]; ring
theorem deriv_coriolisParam (Ω φ : ℝ) :
    deriv (coriolisParam Ω) φ = 2 * Ω * sigmaCoord φ := by
  have hfun : coriolisParam Ω = fun y ↦ (2 * Ω) * Real.sin y := rfl
  rw [hfun, deriv_const_mul _ Real.differentiableAt_sin, Real.deriv_sin, sigmaCoord_def]

/-- Augmented 4-component state $W = (h_\sigma, Q_\theta, Q_\varphi, \sigma)^T$ built from the
3-component conserved state $w = (h_\sigma, Q_\theta, Q_\varphi)^T$ and $\sigma$. -/
@[expose] def augState4 (w : Fin 3 → ℝ) (σ : ℝ) : Fin 4 → ℝ := ![w 0, w 1, w 2, σ]

theorem augState4_def (w : Fin 3 → ℝ) (σ : ℝ) : augState4 w σ = ![w 0, w 1, w 2, σ] := rfl
theorem augState4_apply (w : Fin 3 → ℝ) (σ : ℝ) (i : Fin 4) :
    augState4 w σ i = (![w 0, w 1, w 2, σ] : Fin 4 → ℝ) i := rfl
@[simp] theorem augState4_zero (w : Fin 3 → ℝ) (σ : ℝ) : augState4 w σ 0 = w 0 := rfl
@[simp] theorem augState4_one (w : Fin 3 → ℝ) (σ : ℝ) : augState4 w σ 1 = w 1 := rfl
@[simp] theorem augState4_two (w : Fin 3 → ℝ) (σ : ℝ) : augState4 w σ 2 = w 2 := rfl
@[simp] theorem augState4_three (w : Fin 3 → ℝ) (σ : ℝ) : augState4 w σ 3 = σ := rfl

/-- Projection of the augmented 4-component state $W = (h_\sigma, Q_\theta, Q_\varphi, \sigma)^T$
onto the 3-component conserved vector $w = (h_\sigma, Q_\theta, Q_\varphi)^T$. -/
@[expose] def augState4Proj (W : Fin 4 → ℝ) : Fin 3 → ℝ := ![W 0, W 1, W 2]

theorem augState4_proj_def (W : Fin 4 → ℝ) : augState4Proj W = ![W 0, W 1, W 2] := rfl
theorem augState4_proj_apply (W : Fin 4 → ℝ) (i : Fin 3) :
    augState4Proj W i = (![W 0, W 1, W 2] : Fin 3 → ℝ) i := rfl
@[simp] theorem augState4_proj_zero (W : Fin 4 → ℝ) : augState4Proj W 0 = W 0 := rfl
@[simp] theorem augState4_proj_one (W : Fin 4 → ℝ) : augState4Proj W 1 = W 1 := rfl
@[simp] theorem augState4_proj_two (W : Fin 4 → ℝ) : augState4Proj W 2 = W 2 := rfl
@[simp] theorem augState4_proj_augState4 (w : Fin 3 → ℝ) (σ : ℝ) :
    augState4Proj (augState4 w σ) = w := by ext i; fin_cases i <;> rfl
@[simp] theorem augState4_augState4_proj (W : Fin 4 → ℝ) :
    augState4 (augState4Proj W) (W 3) = W := by ext i; fin_cases i <;> rfl

/-- Modified $\sigma$-weighted free surface
$\widetilde{\eta_\sigma} := h_\sigma - H_\sigma + p_\sigma^a$. -/
@[expose] def tildeEtaSigma (hσ Hσ pσa : ℝ) : ℝ := hσ - Hσ + pσa
theorem tildeEtaSigma_def (hσ Hσ pσa : ℝ) : tildeEtaSigma hσ Hσ pσa = hσ - Hσ + pσa := rfl

/-- Modified $\sigma$-weighted bottom topography $\widetilde{H_\sigma} := H_\sigma - p_\sigma^a$. -/
@[expose] def tildeHSigma (Hσ pσa : ℝ) : ℝ := Hσ - pσa
theorem tildeHSigma_def (Hσ pσa : ℝ) : tildeHSigma Hσ pσa = Hσ - pσa := rfl
theorem sub_tildeHSigma_eq_tildeEtaSigma (hσ Hσ pσa : ℝ) :
    hσ - tildeHSigma Hσ pσa = tildeEtaSigma hσ Hσ pσa := by
  rw [tildeHSigma_def, tildeEtaSigma_def]; ring

end ParametersAndCoordinates

/-! ### Fluxes, Pressure Terms, Geometric Source Terms, and PDE Formulations -/

section FluxesAndSources

/-- Advective flux in the longitude ($\theta$) direction:
$F_\theta(W) =
(Q_\theta/\sigma,\; Q_\theta^2/(h_\sigma\sigma),\; Q_\theta Q_\varphi/(h_\sigma\sigma))^T$. -/
@[expose] noncomputable def fluxTheta (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![W 1 / W 3, W 1 ^ 2 / (W 0 * W 3), W 1 * W 2 / (W 0 * W 3)]

theorem fluxTheta_def (W : Fin 4 → ℝ) :
    fluxTheta W = ![W 1 / W 3, W 1 ^ 2 / (W 0 * W 3), W 1 * W 2 / (W 0 * W 3)] := rfl
theorem fluxTheta_apply (W : Fin 4 → ℝ) (i : Fin 3) :
    fluxTheta W i = (![W 1 / W 3, W 1 ^ 2 / (W 0 * W 3), W 1 * W 2 / (W 0 * W 3)] : Fin 3 → ℝ) i :=
  rfl
@[simp] theorem fluxTheta_zero (W : Fin 4 → ℝ) : fluxTheta W 0 = W 1 / W 3 := rfl
@[simp] theorem fluxTheta_one (W : Fin 4 → ℝ) : fluxTheta W 1 = W 1 ^ 2 / (W 0 * W 3) := rfl
@[simp] theorem fluxTheta_two (W : Fin 4 → ℝ) : fluxTheta W 2 = W 1 * W 2 / (W 0 * W 3) := rfl

/-- Advective flux in the latitude ($\varphi$) direction:
$F_\varphi(W) = (Q_\varphi,\; Q_\theta Q_\varphi / h_\sigma,\; Q_\varphi^2 / h_\sigma)^T$. -/
@[expose] noncomputable def fluxPhi (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0]

theorem fluxPhi_def (W : Fin 4 → ℝ) : fluxPhi W = ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0] := rfl
theorem fluxPhi_apply (W : Fin 4 → ℝ) (i : Fin 3) :
    fluxPhi W i = (![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0] : Fin 3 → ℝ) i := rfl
@[simp] theorem fluxPhi_zero (W : Fin 4 → ℝ) : fluxPhi W 0 = W 2 := rfl
@[simp] theorem fluxPhi_one (W : Fin 4 → ℝ) : fluxPhi W 1 = W 1 * W 2 / W 0 := rfl
@[simp] theorem fluxPhi_two (W : Fin 4 → ℝ) : fluxPhi W 2 = W 2 ^ 2 / W 0 := rfl

/-- Dimensionless non-conservative pressure vector in the $\theta$-direction:
$T_\theta^p(W) = (0,\; h_\sigma / \sigma^2,\; 0)^T$. -/
@[expose] noncomputable def pressureTheta (W : Fin 4 → ℝ) : Fin 3 → ℝ := ![0, W 0 / W 3 ^ 2, 0]

theorem pressureTheta_def (W : Fin 4 → ℝ) : pressureTheta W = ![0, W 0 / W 3 ^ 2, 0] := rfl
theorem pressureTheta_apply (W : Fin 4 → ℝ) (i : Fin 3) :
    pressureTheta W i = (![0, W 0 / W 3 ^ 2, 0] : Fin 3 → ℝ) i := rfl
@[simp] theorem pressureTheta_zero (W : Fin 4 → ℝ) : pressureTheta W 0 = 0 := rfl
@[simp] theorem pressureTheta_one (W : Fin 4 → ℝ) : pressureTheta W 1 = W 0 / W 3 ^ 2 := rfl
@[simp] theorem pressureTheta_two (W : Fin 4 → ℝ) : pressureTheta W 2 = 0 := rfl

/-- Dimensionless non-conservative pressure vector in the $\varphi$-direction:
$T_\varphi^p(W) = (0,\; 0,\; h_\sigma / \sigma)^T$. -/
@[expose] noncomputable def pressurePhi (W : Fin 4 → ℝ) : Fin 3 → ℝ := ![0, 0, W 0 / W 3]

theorem pressurePhi_def (W : Fin 4 → ℝ) : pressurePhi W = ![0, 0, W 0 / W 3] := rfl
theorem pressurePhi_apply (W : Fin 4 → ℝ) (i : Fin 3) :
    pressurePhi W i = (![0, 0, W 0 / W 3] : Fin 3 → ℝ) i := rfl
@[simp] theorem pressurePhi_zero (W : Fin 4 → ℝ) : pressurePhi W 0 = 0 := rfl
@[simp] theorem pressurePhi_one (W : Fin 4 → ℝ) : pressurePhi W 1 = 0 := rfl
@[simp] theorem pressurePhi_two (W : Fin 4 → ℝ) : pressurePhi W 2 = W 0 / W 3 := rfl

/-- Dimensional non-conservative pressure vector in the $\theta$-direction:
$T_\theta^{p,\mathrm{dim}}(g, W) = (0,\; g h_\sigma / \sigma^2,\; 0)^T$. -/
@[expose] noncomputable def dimPressureTheta (g : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, g * W 0 / W 3 ^ 2, 0]

theorem dimPressureTheta_def (g : ℝ) (W : Fin 4 → ℝ) :
    dimPressureTheta g W = ![0, g * W 0 / W 3 ^ 2, 0] := rfl
@[simp] theorem dimPressureTheta_zero (g : ℝ) (W : Fin 4 → ℝ) : dimPressureTheta g W 0 = 0 := rfl
@[simp] theorem dimPressureTheta_one (g : ℝ) (W : Fin 4 → ℝ) :
    dimPressureTheta g W 1 = g * W 0 / W 3 ^ 2 := rfl
@[simp] theorem dimPressureTheta_two (g : ℝ) (W : Fin 4 → ℝ) : dimPressureTheta g W 2 = 0 := rfl
@[simp] theorem dimPressureTheta_one_g (W : Fin 4 → ℝ) :
    dimPressureTheta 1 W = pressureTheta W := by ext i; fin_cases i <;> simp

/-- Dimensional non-conservative pressure vector in the $\varphi$-direction:
$T_\varphi^{p,\mathrm{dim}}(g, W) = (0,\; 0,\; g h_\sigma / \sigma)^T$. -/
@[expose] noncomputable def dimPressurePhi (g : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, g * W 0 / W 3]

theorem dimPressurePhi_def (g : ℝ) (W : Fin 4 → ℝ) :
    dimPressurePhi g W = ![0, 0, g * W 0 / W 3] := rfl
@[simp] theorem dimPressurePhi_zero (g : ℝ) (W : Fin 4 → ℝ) : dimPressurePhi g W 0 = 0 := rfl
@[simp] theorem dimPressurePhi_one (g : ℝ) (W : Fin 4 → ℝ) : dimPressurePhi g W 1 = 0 := rfl
@[simp] theorem dimPressurePhi_two (g : ℝ) (W : Fin 4 → ℝ) :
    dimPressurePhi g W 2 = g * W 0 / W 3 := rfl
@[simp] theorem dimPressurePhi_one_g (W : Fin 4 → ℝ) :
    dimPressurePhi 1 W = pressurePhi W := by ext i; fin_cases i <;> simp

/-- First geometric/Coriolis source vector $G_\varphi^1(W)$ multiplying $\partial_\varphi \sigma$:
$G_\varphi^1(W) = (0,\; Q_\theta Q_\varphi / (h_\sigma \sigma) + 2\Omega Q_\varphi R,\;
-Q_\theta^2 / (h_\sigma \sigma) - 2\Omega Q_\theta R)^T$. -/
@[expose] noncomputable def sourcePhi1 (R Ω : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, W 1 * W 2 / (W 0 * W 3) + 2 * Ω * W 2 * R, -(W 1 ^ 2) / (W 0 * W 3) - 2 * Ω * W 1 * R]

theorem sourcePhi1_def (R Ω : ℝ) (W : Fin 4 → ℝ) :
    sourcePhi1 R Ω W = ![0, W 1 * W 2 / (W 0 * W 3) + 2 * Ω * W 2 * R,
      -(W 1 ^ 2) / (W 0 * W 3) - 2 * Ω * W 1 * R] := rfl
@[simp] theorem sourcePhi1_zero (R Ω : ℝ) (W : Fin 4 → ℝ) : sourcePhi1 R Ω W 0 = 0 := rfl
@[simp] theorem sourcePhi1_one (R Ω : ℝ) (W : Fin 4 → ℝ) :
    sourcePhi1 R Ω W 1 = W 1 * W 2 / (W 0 * W 3) + 2 * Ω * W 2 * R := rfl
@[simp] theorem sourcePhi1_two (R Ω : ℝ) (W : Fin 4 → ℝ) :
    sourcePhi1 R Ω W 2 = -(W 1 ^ 2) / (W 0 * W 3) - 2 * Ω * W 1 * R := rfl

/-- Dimensionless second geometric pressure-metric source vector:
$G_\varphi^2(h_\sigma, \widetilde{\eta_\sigma}, \sigma) =
(0,\; 0,\; -h_\sigma \widetilde{\eta_\sigma} / \sigma^2)^T$. -/
@[expose] noncomputable def sourcePhi2 (hσ tildeEtaσ σ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, -(hσ * tildeEtaσ) / σ ^ 2]

theorem sourcePhi2_def (hσ tildeEtaσ σ : ℝ) :
    sourcePhi2 hσ tildeEtaσ σ = ![0, 0, -(hσ * tildeEtaσ) / σ ^ 2] := rfl
@[simp] theorem sourcePhi2_zero (hσ tildeEtaσ σ : ℝ) : sourcePhi2 hσ tildeEtaσ σ 0 = 0 := rfl
@[simp] theorem sourcePhi2_one (hσ tildeEtaσ σ : ℝ) : sourcePhi2 hσ tildeEtaσ σ 1 = 0 := rfl
@[simp] theorem sourcePhi2_two (hσ tildeEtaσ σ : ℝ) :
    sourcePhi2 hσ tildeEtaσ σ 2 = -(hσ * tildeEtaσ) / σ ^ 2 := rfl

/-- Dimensional second geometric pressure-metric source vector:
$G_\varphi^{2,\mathrm{dim}}(g, h_\sigma, \widetilde{\eta_\sigma}, \sigma) =
(0,\; 0,\; -g h_\sigma \widetilde{\eta_\sigma} / \sigma^2)^T$. -/
@[expose] noncomputable def dimSourcePhi2 (g hσ tildeEtaσ σ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, -(g * hσ * tildeEtaσ) / σ ^ 2]

theorem dimSourcePhi2_def (g hσ tildeEtaσ σ : ℝ) :
    dimSourcePhi2 g hσ tildeEtaσ σ = ![0, 0, -(g * hσ * tildeEtaσ) / σ ^ 2] := rfl
@[simp] theorem dimSourcePhi2_zero (g hσ tildeEtaσ σ : ℝ) :
    dimSourcePhi2 g hσ tildeEtaσ σ 0 = 0 := rfl
@[simp] theorem dimSourcePhi2_one (g hσ tildeEtaσ σ : ℝ) :
    dimSourcePhi2 g hσ tildeEtaσ σ 1 = 0 := rfl
@[simp] theorem dimSourcePhi2_two (g hσ tildeEtaσ σ : ℝ) :
    dimSourcePhi2 g hσ tildeEtaσ σ 2 = -(g * hσ * tildeEtaσ) / σ ^ 2 := rfl
@[simp] theorem dimSourcePhi2_one_g (hσ tildeEtaσ σ : ℝ) :
    dimSourcePhi2 1 hσ tildeEtaσ σ = sourcePhi2 hσ tildeEtaσ σ := by
  ext i; fin_cases i <;> simp

/-- Total dimensionless geometric/Coriolis source vector
$G_\varphi(W) = G_\varphi^1(W) + G_\varphi^2(h_\sigma, \widetilde{\eta_\sigma}, \sigma)$. -/
@[expose] noncomputable def sourcePhi (R Ω : ℝ) (W : Fin 4 → ℝ) (tildeEtaσ : ℝ) : Fin 3 → ℝ :=
  sourcePhi1 R Ω W + sourcePhi2 (W 0) tildeEtaσ (W 3)
theorem sourcePhi_def (R Ω : ℝ) (W : Fin 4 → ℝ) (tildeEtaσ : ℝ) :
    sourcePhi R Ω W tildeEtaσ = sourcePhi1 R Ω W + sourcePhi2 (W 0) tildeEtaσ (W 3) := rfl
@[simp] theorem sourcePhi_zero (R Ω : ℝ) (W : Fin 4 → ℝ) (tildeEtaσ : ℝ) :
    sourcePhi R Ω W tildeEtaσ 0 = 0 := by simp [sourcePhi_def]
@[simp] theorem sourcePhi_one (R Ω : ℝ) (W : Fin 4 → ℝ) (tildeEtaσ : ℝ) :
    sourcePhi R Ω W tildeEtaσ 1 = W 1 * W 2 / (W 0 * W 3) + 2 * Ω * W 2 * R := by
  simp [sourcePhi_def]
@[simp] theorem sourcePhi_two (R Ω : ℝ) (W : Fin 4 → ℝ) (tildeEtaσ : ℝ) :
    sourcePhi R Ω W tildeEtaσ 2 =
      -(W 1 ^ 2) / (W 0 * W 3) - 2 * Ω * W 1 * R - W 0 * tildeEtaσ / W 3 ^ 2 := by
  simp [sourcePhi_def]; ring

/-- Conservative-pressure longitudinal flux in the flat-bottom constant-pressure splitting:
$F_\theta^{\mathrm{cons}}(g, W) =
(Q_\theta/\sigma,\; Q_\theta^2/(h_\sigma\sigma) + g h_\sigma^2/(2\sigma^2),\;
Q_\theta Q_\varphi/(h_\sigma\sigma))^T$. -/
@[expose] noncomputable def consFluxTheta (g : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![W 1 / W 3, W 1 ^ 2 / (W 0 * W 3) + g * W 0 ^ 2 / (2 * W 3 ^ 2), W 1 * W 2 / (W 0 * W 3)]
theorem consFluxTheta_def (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxTheta g W = ![W 1 / W 3, W 1 ^ 2 / (W 0 * W 3) + g * W 0 ^ 2 / (2 * W 3 ^ 2),
      W 1 * W 2 / (W 0 * W 3)] := rfl
@[simp] theorem consFluxTheta_zero (g : ℝ) (W : Fin 4 → ℝ) : consFluxTheta g W 0 = W 1 / W 3 := rfl
@[simp] theorem consFluxTheta_one (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxTheta g W 1 = W 1 ^ 2 / (W 0 * W 3) + g * W 0 ^ 2 / (2 * W 3 ^ 2) := rfl
@[simp] theorem consFluxTheta_two (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxTheta g W 2 = W 1 * W 2 / (W 0 * W 3) := rfl

/-- Conservative-pressure meridional flux in the flat-bottom constant-pressure splitting:
$F_\varphi^{\mathrm{cons}}(g, W) =
(Q_\varphi,\; Q_\theta Q_\varphi / h_\sigma,\;
Q_\varphi^2 / h_\sigma + g h_\sigma^2 / (2\sigma))^T$. -/
@[expose] noncomputable def consFluxPhi (g : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0 + g * W 0 ^ 2 / (2 * W 3)]
theorem consFluxPhi_def (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxPhi g W = ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0 + g * W 0 ^ 2 / (2 * W 3)] := rfl
@[simp] theorem consFluxPhi_zero (g : ℝ) (W : Fin 4 → ℝ) : consFluxPhi g W 0 = W 2 := rfl
@[simp] theorem consFluxPhi_one (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxPhi g W 1 = W 1 * W 2 / W 0 := rfl
@[simp] theorem consFluxPhi_two (g : ℝ) (W : Fin 4 → ℝ) :
    consFluxPhi g W 2 = W 2 ^ 2 / W 0 + g * W 0 ^ 2 / (2 * W 3) := rfl

/-- Conservative-pressure geometric source term in the flat-bottom constant-pressure splitting:
$G_\varphi^{2,\mathrm{cons}}(g, W) = (0,\; 0,\; g h_\sigma^2 / (2\sigma^2))^T$. -/
@[expose] noncomputable def consSourcePhi2 (g : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, g * W 0 ^ 2 / (2 * W 3 ^ 2)]
theorem consSourcePhi2_def (g : ℝ) (W : Fin 4 → ℝ) :
    consSourcePhi2 g W = ![0, 0, g * W 0 ^ 2 / (2 * W 3 ^ 2)] := rfl
@[simp] theorem consSourcePhi2_zero (g : ℝ) (W : Fin 4 → ℝ) : consSourcePhi2 g W 0 = 0 := rfl
@[simp] theorem consSourcePhi2_one (g : ℝ) (W : Fin 4 → ℝ) : consSourcePhi2 g W 1 = 0 := rfl
@[simp] theorem consSourcePhi2_two (g : ℝ) (W : Fin 4 → ℝ) :
    consSourcePhi2 g W 2 = g * W 0 ^ 2 / (2 * W 3 ^ 2) := rfl

/-- Product-rule pressure splitting identity in latitude:
$\frac{g h_\sigma}{\sigma}\partial_\varphi h_\sigma =
\frac{g}{2}\partial_\varphi\left(\frac{h_\sigma^2}{\sigma}\right) +
\frac{g h_\sigma^2}{2\sigma^2}\partial_\varphi\sigma$. -/
theorem pressure_splitting_identity (g : ℝ) {hσ σ : ℝ → ℝ} {φ : ℝ}
    (hhσ : DifferentiableAt ℝ hσ φ) (hσ_diff : DifferentiableAt ℝ σ φ) (hσ_ne : σ φ ≠ 0) :
    g * hσ φ / σ φ * deriv hσ φ =
      deriv (fun y ↦ g * (hσ y) ^ 2 / (2 * σ y)) φ +
        g * (hσ φ) ^ 2 / (2 * (σ φ) ^ 2) * deriv σ φ := by
  have hnum : HasDerivAt (fun y ↦ g * (hσ y) ^ 2) (g * (2 * hσ φ * deriv hσ φ)) φ := by
    simpa [mul_assoc] using (hhσ.hasDerivAt.pow 2).const_mul g
  have hden : HasDerivAt (fun y ↦ 2 * σ y) (2 * deriv σ φ) φ := hσ_diff.hasDerivAt.const_mul 2
  have hdiv : HasDerivAt (fun y ↦ g * (hσ y) ^ 2 / (2 * σ y))
      ((g * (2 * hσ φ * deriv hσ φ) * (2 * σ φ) - g * (hσ φ) ^ 2 * (2 * deriv σ φ)) /
        (2 * σ φ) ^ 2) φ := hnum.div hden (mul_ne_zero two_ne_zero hσ_ne)
  rw [hdiv.deriv]; field_simp; ring

end FluxesAndSources

/-! ### Rotational Invariance-Like Structure -/

section RotationalInvariance

/-- Metric-weighted normal length $\delta = \sqrt{(n_\theta / \sigma)^2 + n_\varphi^2}$. -/
noncomputable def normalDelta (nθ nφ σ : ℝ) : ℝ := Real.sqrt ((nθ / σ) ^ 2 + nφ ^ 2)
theorem normalDelta_def (nθ nφ σ : ℝ) :
    normalDelta nθ nφ σ = Real.sqrt ((nθ / σ) ^ 2 + nφ ^ 2) := by
  unfold normalDelta; rfl
theorem normalDelta_nonneg (nθ nφ σ : ℝ) : 0 ≤ normalDelta nθ nφ σ := by
  rw [normalDelta_def]; exact Real.sqrt_nonneg _
theorem normalDelta_sq (nθ nφ σ : ℝ) : normalDelta nθ nφ σ ^ 2 = (nθ / σ) ^ 2 + nφ ^ 2 := by
  rw [normalDelta_def]; exact Real.sq_sqrt (by positivity)
theorem normalDelta_pos {nθ nφ σ : ℝ} (hσ : σ ≠ 0) (hn : nθ ≠ 0 ∨ nφ ≠ 0) :
    0 < normalDelta nθ nφ σ := by
  rw [normalDelta_def, Real.sqrt_pos]
  rcases hn with hnθ | hnφ
  · linarith [sq_pos_of_ne_zero (div_ne_zero hnθ hσ), sq_nonneg nφ]
  · linarith [sq_pos_of_ne_zero hnφ, sq_nonneg (nθ / σ)]
theorem normalDelta_ne_zero {nθ nφ σ : ℝ} (hσ : σ ≠ 0) (hn : nθ ≠ 0 ∨ nφ ≠ 0) :
    normalDelta nθ nφ σ ≠ 0 := (normalDelta_pos hσ hn).ne'

/-- Metric-normalized unit normal vector
$\vec{\nu} = (n_\theta / (\sigma \delta),\; n_\varphi / \delta)^T$. -/
@[expose] noncomputable def unitNormalNu (nθ nφ σ : ℝ) : Fin 2 → ℝ :=
  ![nθ / (σ * normalDelta nθ nφ σ), nφ / normalDelta nθ nφ σ]
theorem unitNormalNu_def (nθ nφ σ : ℝ) :
    unitNormalNu nθ nφ σ = ![nθ / (σ * normalDelta nθ nφ σ), nφ / normalDelta nθ nφ σ] := rfl
@[simp] theorem unitNormalNu_zero (nθ nφ σ : ℝ) :
    unitNormalNu nθ nφ σ 0 = nθ / (σ * normalDelta nθ nφ σ) := rfl
@[simp] theorem unitNormalNu_one (nθ nφ σ : ℝ) :
    unitNormalNu nθ nφ σ 1 = nφ / normalDelta nθ nφ σ := rfl
theorem unitNormalNu_norm_sq {nθ nφ σ : ℝ} (hσ : σ ≠ 0) (hn : nθ ≠ 0 ∨ nφ ≠ 0) :
    unitNormalNu nθ nφ σ 0 ^ 2 + unitNormalNu nθ nφ σ 1 ^ 2 = 1 := by
  have hδ : normalDelta nθ nφ σ ≠ 0 := normalDelta_ne_zero hσ hn
  have hsq : normalDelta nθ nφ σ ^ 2 = (nθ / σ) ^ 2 + nφ ^ 2 := normalDelta_sq nθ nφ σ
  simp only [unitNormalNu_zero, unitNormalNu_one]
  field_simp; rw [hsq]; field_simp

/-- Orthogonal unit normal vector $\vec{\nu}^\perp = (-\nu_\varphi, \nu_\theta)^T$. -/
@[expose] def unitNormalNuPerp (ν : Fin 2 → ℝ) : Fin 2 → ℝ := ![-ν 1, ν 0]
theorem unitNormalNuPerp_def (ν : Fin 2 → ℝ) : unitNormalNuPerp ν = ![-ν 1, ν 0] := rfl
@[simp] theorem unitNormalNuPerp_zero (ν : Fin 2 → ℝ) : unitNormalNuPerp ν 0 = -ν 1 := rfl
@[simp] theorem unitNormalNuPerp_one (ν : Fin 2 → ℝ) : unitNormalNuPerp ν 1 = ν 0 := rfl

/-- Rotation matrix $R_{\vec{\nu}}$ acting on $(h_\sigma, Q_\theta, Q_\varphi)^T$. -/
@[expose] def rotMatrix (ν : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, ν 0, ν 1; 0, -ν 1, ν 0]
theorem rotMatrix_def (ν : Fin 2 → ℝ) :
    rotMatrix ν = !![1, 0, 0; 0, ν 0, ν 1; 0, -ν 1, ν 0] := rfl
@[simp] theorem rotMatrix_mulVec_zero (ν : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    (rotMatrix ν).mulVec w 0 = w 0 := by
  simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem rotMatrix_mulVec_one (ν : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    (rotMatrix ν).mulVec w 1 = ν 0 * w 1 + ν 1 * w 2 := by
  simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem rotMatrix_mulVec_two (ν : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    (rotMatrix ν).mulVec w 2 = -ν 1 * w 1 + ν 0 * w 2 := by
  simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The transpose of the rotation matrix $R_{\vec{\nu}}$ negates the second component
$\nu_\varphi$ of $\vec{\nu}$. -/
theorem rotMatrix_transpose (ν : Fin 2 → ℝ) :
    Matrix.transpose (rotMatrix ν) = rotMatrix ![ν 0, -ν 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def]
theorem rotMatrix_mul_transpose {ν : Fin 2 → ℝ} (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) :
    rotMatrix ν * Matrix.transpose (rotMatrix ν) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
theorem rotMatrix_transpose_mul {ν : Fin 2 → ℝ} (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) :
    Matrix.transpose (rotMatrix ν) * rotMatrix ν = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

/-- For any unit vector $\vec{\nu}$ ($\nu_\theta^2 + \nu_\varphi^2 = 1$), the rotation matrix
$R_{\vec{\nu}}$ is orthogonal: $R_{\vec{\nu}}^{-1} = R_{\vec{\nu}}^T$. -/
theorem rotMatrix_inv_eq_transpose {ν : Fin 2 → ℝ} (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) :
    (rotMatrix ν)⁻¹ = Matrix.transpose (rotMatrix ν) :=
  Matrix.inv_eq_right_inv (rotMatrix_mul_transpose hν)

/-- Left-inverse action of $R_{\vec{\nu}}^{-1}$ on $R_{\vec{\nu}} w$ for any unit vector
$\vec{\nu}$ ($\nu_\theta^2 + \nu_\varphi^2 = 1$). -/
theorem rotMatrix_inv_mulVec_mulVec {ν : Fin 2 → ℝ} (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1)
    (w : Fin 3 → ℝ) :
    (rotMatrix ν)⁻¹.mulVec ((rotMatrix ν).mulVec w) = w := by
  rw [rotMatrix_inv_eq_transpose hν, Matrix.mulVec_mulVec, rotMatrix_transpose_mul hν,
    Matrix.one_mulVec]
theorem det_rotMatrix_eq (ν : Fin 2 → ℝ) : (rotMatrix ν).det = ν 0 ^ 2 + ν 1 ^ 2 := by
  rw [rotMatrix_def, Matrix.det_fin_three]; simp; ring
theorem det_rotMatrix {ν : Fin 2 → ℝ} (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) : (rotMatrix ν).det = 1 := by
  rw [det_rotMatrix_eq, hν]

/-- Normal advective flux $F_{\vec{n}}(W) = n_\theta F_\theta(W) + n_\varphi F_\varphi(W)$. -/
@[expose] noncomputable def normalFlux (nθ nφ : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  nθ • fluxTheta W + nφ • fluxPhi W
theorem normalFlux_def (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalFlux nθ nφ W = nθ • fluxTheta W + nφ • fluxPhi W := rfl
@[simp] theorem normalFlux_zero (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalFlux nθ nφ W 0 = nθ * (W 1 / W 3) + nφ * W 2 := by simp [normalFlux_def]
@[simp] theorem normalFlux_one (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalFlux nθ nφ W 1 = nθ * (W 1 ^ 2 / (W 0 * W 3)) + nφ * (W 1 * W 2 / W 0) := by
  simp [normalFlux_def]
@[simp] theorem normalFlux_two (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalFlux nθ nφ W 2 = nθ * (W 1 * W 2 / (W 0 * W 3)) + nφ * (W 2 ^ 2 / W 0) := by
  simp [normalFlux_def]

/-- Normal non-conservative pressure term
$T_{\vec{n}}^p(W) = n_\theta T_\theta^p(W) + n_\varphi T_\varphi^p(W)$. -/
@[expose] noncomputable def normalPressure (nθ nφ : ℝ) (W : Fin 4 → ℝ) : Fin 3 → ℝ :=
  nθ • pressureTheta W + nφ • pressurePhi W
theorem normalPressure_def (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalPressure nθ nφ W = nθ • pressureTheta W + nφ • pressurePhi W := rfl
@[simp] theorem normalPressure_zero (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalPressure nθ nφ W 0 = 0 := by simp [normalPressure_def]
@[simp] theorem normalPressure_one (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalPressure nθ nφ W 1 = nθ * (W 0 / W 3 ^ 2) := by simp [normalPressure_def]
@[simp] theorem normalPressure_two (nθ nφ : ℝ) (W : Fin 4 → ℝ) :
    normalPressure nθ nφ W 2 = nφ * (W 0 / W 3) := by simp [normalPressure_def]

/-- 1D associated advective flux
$F(U_\sigma) =
(Q_{\vec{\nu}},\; Q_{\vec{\nu}}^2 / h_\sigma,\;
Q_{\vec{\nu}} Q_{\vec{\nu}^\perp} / h_\sigma)^T$. -/
@[expose] noncomputable def flux1D (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0, U 1 * U 2 / U 0]
theorem flux1D_def (U : Fin 3 → ℝ) : flux1D U = ![U 1, U 1 ^ 2 / U 0, U 1 * U 2 / U 0] := rfl
@[simp] theorem flux1D_zero (U : Fin 3 → ℝ) : flux1D U 0 = U 1 := rfl
@[simp] theorem flux1D_one (U : Fin 3 → ℝ) : flux1D U 1 = U 1 ^ 2 / U 0 := rfl
@[simp] theorem flux1D_two (U : Fin 3 → ℝ) : flux1D U 2 = U 1 * U 2 / U 0 := rfl

/-- 1D associated pressure vector $T^p(h) = (0, h, 0)^T$. -/
@[expose] def pressure1D (h : ℝ) : Fin 3 → ℝ := ![0, h, 0]
theorem pressure1D_def (h : ℝ) : pressure1D h = ![0, h, 0] := rfl
@[simp] theorem pressure1D_zero (h : ℝ) : pressure1D h 0 = 0 := rfl
@[simp] theorem pressure1D_one (h : ℝ) : pressure1D h 1 = h := rfl
@[simp] theorem pressure1D_two (h : ℝ) : pressure1D h 2 = 0 := rfl

/-- Rotational invariance-like property for the advective flux:
$R_{\vec{\nu}} F_{\vec{n}}(W) = \delta F(R_{\vec{\nu}} w)$. -/
theorem rotMatrix_mulVec_normalFlux (nθ nφ : ℝ) (W : Fin 4 → ℝ)
    (hσ : W 3 ≠ 0) (hn : nθ ≠ 0 ∨ nφ ≠ 0) :
    (rotMatrix (unitNormalNu nθ nφ (W 3))).mulVec (normalFlux nθ nφ W) =
      normalDelta nθ nφ (W 3) •
        flux1D ((rotMatrix (unitNormalNu nθ nφ (W 3))).mulVec (augState4Proj W)) := by
  have hδ : normalDelta nθ nφ (W 3) ≠ 0 := normalDelta_ne_zero hσ hn
  ext i; fin_cases i <;> simp <;> field_simp

/-- Rotational invariance-like property for the non-conservative pressure term:
$R_{\vec{\nu}} T_{\vec{n}}^p(W) = \delta T^p(h_\sigma / \sigma)$. -/
theorem rotMatrix_mulVec_normalPressure (nθ nφ : ℝ) (W : Fin 4 → ℝ)
    (hσ : W 3 ≠ 0) (hn : nθ ≠ 0 ∨ nφ ≠ 0) :
    (rotMatrix (unitNormalNu nθ nφ (W 3))).mulVec (normalPressure nθ nφ W) =
      normalDelta nθ nφ (W 3) • pressure1D (W 0 / W 3) := by
  have hδ : normalDelta nθ nφ (W 3) ≠ 0 := normalDelta_ne_zero hσ hn
  have hsq := normalDelta_sq nθ nφ (W 3)
  ext i; fin_cases i <;> simp <;> field_simp
  · rw [hsq]; field_simp
  · ring

end RotationalInvariance

/-! ### PDE Systems and Equivalences -/

section PDESystemsAndEquivalences

private lemma deriv_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h0 : DifferentiableAt ℝ f₀ x) (h1 : DifferentiableAt ℝ f₁ x)
    (h2 : DifferentiableAt ℝ f₂ x) :
    deriv (fun y ↦ ![f₀ y, f₁ y, f₂ y]) x = ![deriv f₀ x, deriv f₁ x, deriv f₂ x] := by
  have hpi : HasFDerivAt (fun y ↦ ![f₀ y, f₁ y, f₂ y])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => fderiv ℝ f₀ x
        | 1 => fderiv ℝ f₁ x
        | 2 => fderiv ℝ f₂ x) x :=
    hasFDerivAt_pi.2 fun i ↦ by
      fin_cases i <;> [exact h0.hasFDerivAt; exact h1.hasFDerivAt; exact h2.hasFDerivAt]
  rw [hpi.hasDerivAt.deriv]; ext i; fin_cases i <;> rfl

/-- First-order partial differentiability of a time-and-space field $F(t, \theta, \varphi)$ at
$(t, \theta, \varphi)$. -/
def HasPartialDerivsAt (F : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ F t' θ φ) t ∧
    DifferentiableAt ℝ (fun θ' ↦ F t θ' φ) θ ∧
    DifferentiableAt ℝ (fun φ' ↦ F t θ φ') φ
theorem hasPartialDerivsAt_def (F : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) :
    HasPartialDerivsAt F t θ φ ↔
      DifferentiableAt ℝ (fun t' ↦ F t' θ φ) t ∧
        DifferentiableAt ℝ (fun θ' ↦ F t θ' φ) θ ∧
        DifferentiableAt ℝ (fun φ' ↦ F t θ φ') φ := Iff.rfl

/-- First-order spatial partial differentiability of a field $F(\theta, \varphi)$ at
$(\theta, \varphi)$. -/
def HasSpatialDerivsAt (F : ℝ → ℝ → ℝ) (θ φ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun θ' ↦ F θ' φ) θ ∧ DifferentiableAt ℝ (fun φ' ↦ F θ φ') φ
theorem hasSpatialDerivsAt_def (F : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    HasSpatialDerivsAt F θ φ ↔
      DifferentiableAt ℝ (fun θ' ↦ F θ' φ) θ ∧ DifferentiableAt ℝ (fun φ' ↦ F θ φ') φ := Iff.rfl

/-- Equivalence between the conservative-pressure flux/source splitting and the non-conservative
pressure formulation for flat-bottom, constant-pressure states
($\widetilde{\eta_\sigma} = h_\sigma$). -/
theorem consSplitting_eq_noncons (g R Ω : ℝ) (hσ Qθ Qφ : ℝ → ℝ → ℝ) (θ φ : ℝ)
    (hhσ_ne : hσ θ φ ≠ 0) (hcos_ne : sigmaCoord φ ≠ 0)
    (hhσ : HasSpatialDerivsAt hσ θ φ) (hQθ : HasSpatialDerivsAt Qθ θ φ)
    (hQφ : HasSpatialDerivsAt Qφ θ φ) :
    let W := fun θ' φ' ↦ augState4 ![hσ θ' φ', Qθ θ' φ', Qφ θ' φ'] (sigmaCoord φ')
    deriv (fun θ' ↦ consFluxTheta g (W θ' φ)) θ +
        deriv (fun φ' ↦ consFluxPhi g (W θ φ')) φ +
        deriv sigmaCoord φ • (sourcePhi1 R Ω (W θ φ) - consSourcePhi2 g (W θ φ)) =
      deriv (fun θ' ↦ fluxTheta (W θ' φ)) θ +
        deriv (fun φ' ↦ fluxPhi (W θ φ')) φ +
        deriv (fun θ' ↦ hσ θ' φ) θ • dimPressureTheta g (W θ φ) +
        deriv (fun φ' ↦ hσ θ φ') φ • dimPressurePhi g (W θ φ) +
        deriv sigmaCoord φ •
          (sourcePhi1 R Ω (W θ φ) + dimSourcePhi2 g (hσ θ φ) (hσ θ φ) (sigmaCoord φ)) := by
  intro W
  have hden : hσ θ φ * sigmaCoord φ ≠ 0 := mul_ne_zero hhσ_ne hcos_ne
  have hcos_d : DifferentiableAt ℝ sigmaCoord φ := Real.differentiableAt_cos
  have hfθ0 := hQθ.1.div_const (sigmaCoord φ)
  have hfθ1 := (hQθ.1.fun_pow 2).fun_div (hhσ.1.mul_const (sigmaCoord φ)) hden
  have hfθ2 := (hQθ.1.fun_mul hQφ.1).fun_div (hhσ.1.mul_const (sigmaCoord φ)) hden
  have hpθd := ((hhσ.1.fun_pow 2).const_mul g).div_const (2 * sigmaCoord φ ^ 2)
  have hfφ0 := hQφ.2
  have hfφ1 := (hQθ.2.fun_mul hQφ.2).fun_div hhσ.2 hhσ_ne
  have hfφ2 := (hQφ.2.fun_pow 2).fun_div hhσ.2 hhσ_ne
  have hpφd := ((hhσ.2.fun_pow 2).const_mul g).fun_div (hcos_d.const_mul 2)
    (mul_ne_zero two_ne_zero hcos_ne)
  have hsplit := pressure_splitting_identity g hhσ.2 Real.differentiableAt_cos hcos_ne
  have hpθ : HasDerivAt (fun θ' ↦ g * hσ θ' φ ^ 2 / (2 * sigmaCoord φ ^ 2))
      (g * (2 * hσ θ φ * deriv (fun θ' ↦ hσ θ' φ) θ) / (2 * sigmaCoord φ ^ 2)) θ := by
    simpa using ((hhσ.1.hasDerivAt.pow 2).const_mul g).div_const (2 * sigmaCoord φ ^ 2)
  have hd_fθ := deriv_vec3 hfθ0 hfθ1 hfθ2
  have hd_cfθ := deriv_vec3 hfθ0 (hfθ1.fun_add hpθd) hfθ2
  have hd_fφ := deriv_vec3 hfφ0 hfφ1 hfφ2
  have hd_cfφ := deriv_vec3 hfφ0 hfφ1 (hfφ2.fun_add hpφd)
  dsimp [W, consFluxTheta, consFluxPhi, fluxTheta, fluxPhi, augState4]
  rw [hd_fθ, hd_cfθ, hd_fφ, hd_cfφ]
  simp only [dimPressureTheta_def, dimPressurePhi_def, dimSourcePhi2_def,
    sourcePhi1_def, consSourcePhi2_def]
  ext i; fin_cases i <;> dsimp
  · ring
  · set d1θ := deriv (fun i ↦ Qθ i φ ^ 2 / (hσ i φ * sigmaCoord φ)) θ
    rw [(hfθ1.hasDerivAt.fun_add hpθd.hasDerivAt).deriv, hpθ.deriv]; field_simp; ring
  · have h2 : deriv (fun y ↦ g * hσ θ y ^ 2 / (2 * sigmaCoord y)) φ =
        g * hσ θ φ / sigmaCoord φ * deriv (fun φ' ↦ hσ θ φ') φ -
          g * hσ θ φ ^ 2 / (2 * sigmaCoord φ ^ 2) * deriv sigmaCoord φ := by
      change g * hσ θ φ / sigmaCoord φ * deriv (fun φ' ↦ hσ θ φ') φ =
        deriv (fun y ↦ g * hσ θ y ^ 2 / (2 * sigmaCoord y)) φ +
          g * hσ θ φ ^ 2 / (2 * sigmaCoord φ ^ 2) * deriv sigmaCoord φ at hsplit
      linarith [hsplit]
    rw [(hfφ2.hasDerivAt.fun_add hpφd.hasDerivAt).deriv, h2]; ring

/-- Pointwise PDE residual of the dimensional 2D rotating spherical shallow-water system. -/
noncomputable def dimScalarResidual (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) : Fin 3 → ℝ :=
  let σ := sigmaCoord φ
  ![deriv (fun t' ↦ hσ t' θ φ) t +
      (1 / P.R) * (deriv (fun θ' ↦ Qθ t θ' φ / σ) θ + deriv (fun φ' ↦ Qφ t θ φ') φ),
    deriv (fun t' ↦ Qθ t' θ φ) t +
      (1 / P.R) * deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * σ)) θ +
      (1 / P.R) * deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ +
      (Qθ t θ φ * Qφ t θ φ / (P.R * hσ t θ φ * σ)) * deriv sigmaCoord φ +
      (P.g * hσ t θ φ / (P.R * σ ^ 2)) * deriv (fun θ' ↦ ησ t θ' φ) θ -
      coriolisParam P.Ω φ * Qφ t θ φ +
      (hσ t θ φ / (P.ρ * P.R * σ)) * deriv (fun θ' ↦ pa t θ' φ) θ,
    deriv (fun t' ↦ Qφ t' θ φ) t +
      (1 / P.R) * deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * σ)) θ +
      (1 / P.R) * deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ -
      (Qθ t θ φ ^ 2 / (P.R * hσ t θ φ * σ) +
        P.g * hσ t θ φ * ησ t θ φ / (P.R * σ ^ 2)) * deriv sigmaCoord φ +
      (P.g * hσ t θ φ / (P.R * σ)) * deriv (fun φ' ↦ ησ t θ φ') φ +
      coriolisParam P.Ω φ * Qθ t θ φ +
      (hσ t θ φ / (P.ρ * P.R)) * deriv (fun φ' ↦ pa t θ φ') φ]
@[simp] theorem dimScalarResidual_zero (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) :
    dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 0 =
      deriv (fun t' ↦ hσ t' θ φ) t + (1 / P.R) *
        (deriv (fun θ' ↦ Qθ t θ' φ / sigmaCoord φ) θ + deriv (fun φ' ↦ Qφ t θ φ') φ) := by
  unfold dimScalarResidual; rfl
@[simp] theorem dimScalarResidual_one (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) :
    dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 1 =
      deriv (fun t' ↦ Qθ t' θ φ) t +
        (1 / P.R) * deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * sigmaCoord φ)) θ +
        (1 / P.R) * deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ +
        (Qθ t θ φ * Qφ t θ φ / (P.R * hσ t θ φ * sigmaCoord φ)) * deriv sigmaCoord φ +
        (P.g * hσ t θ φ / (P.R * sigmaCoord φ ^ 2)) * deriv (fun θ' ↦ ησ t θ' φ) θ -
        coriolisParam P.Ω φ * Qφ t θ φ +
        (hσ t θ φ / (P.ρ * P.R * sigmaCoord φ)) * deriv (fun θ' ↦ pa t θ' φ) θ := by
  unfold dimScalarResidual; rfl
@[simp] theorem dimScalarResidual_two (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) :
    dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 =
      deriv (fun t' ↦ Qφ t' θ φ) t +
        (1 / P.R) * deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * sigmaCoord φ)) θ +
        (1 / P.R) * deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ -
        (Qθ t θ φ ^ 2 / (P.R * hσ t θ φ * sigmaCoord φ) +
          P.g * hσ t θ φ * ησ t θ φ / (P.R * sigmaCoord φ ^ 2)) * deriv sigmaCoord φ +
        (P.g * hσ t θ φ / (P.R * sigmaCoord φ)) * deriv (fun φ' ↦ ησ t θ φ') φ +
        coriolisParam P.Ω φ * Qθ t θ φ +
        (hσ t θ φ / (P.ρ * P.R)) * deriv (fun φ' ↦ pa t θ φ') φ := by
  unfold dimScalarResidual; rfl

/-- Solution predicate for the dimensional 2D rotating spherical shallow-water system. -/
def IsDimScalarSphericalSWESolution (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 →
    dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ = 0
theorem isDimScalarSphericalSWESolution_def (P : SphericalParams)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) :
    IsDimScalarSphericalSWESolution P hσ Qθ Qφ ησ pa ↔
      ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 →
        dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ = 0 := by cases P; exact Iff.rfl

/-- Pointwise PDE residual of the compact dimensionless spherical shallow-water system. -/
noncomputable def compactScalarResidual (R Ω : ℝ)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) : Fin 3 → ℝ :=
  let σ := sigmaCoord φ
  ![deriv (fun t' ↦ hσ t' θ φ) t +
      (1 / R) * (deriv (fun θ' ↦ Qθ t θ' φ / σ) θ + deriv (fun φ' ↦ Qφ t θ φ') φ),
    deriv (fun t' ↦ Qθ t' θ φ) t +
      (1 / R) * deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * σ)) θ +
      (1 / R) * deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ +
      (Qθ t θ φ * Qφ t θ φ / (R * hσ t θ φ * σ)) * deriv sigmaCoord φ +
      (hσ t θ φ / (R * σ ^ 2)) * deriv (fun θ' ↦ tildeEtaσ t θ' φ) θ -
      coriolisParam Ω φ * Qφ t θ φ,
    deriv (fun t' ↦ Qφ t' θ φ) t +
      (1 / R) * deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * σ)) θ +
      (1 / R) * deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ -
      (Qθ t θ φ ^ 2 / (R * hσ t θ φ * σ) +
        hσ t θ φ * tildeEtaσ t θ φ / (R * σ ^ 2)) * deriv sigmaCoord φ +
      (hσ t θ φ / (R * σ)) * deriv (fun φ' ↦ tildeEtaσ t θ φ') φ +
      coriolisParam Ω φ * Qθ t θ φ]

/-- Solution predicate for the compact dimensionless spherical shallow-water system. -/
def IsCompactScalarSphericalSWESolution (R Ω : ℝ)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 →
    compactScalarResidual R Ω hσ Qθ Qφ tildeEtaσ t θ φ = 0

/-- Pointwise PDE residual of the vector balance-law formulation of the dimensionless spherical
shallow-water system. -/
noncomputable def vectorResidual (R Ω : ℝ)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ) : Fin 3 → ℝ :=
  let w := fun t' θ' φ' ↦ ![hσ t' θ' φ', Qθ t' θ' φ', Qφ t' θ' φ']
  let W := fun t' θ' φ' ↦ augState4 (w t' θ' φ') (sigmaCoord φ')
  deriv (fun t' ↦ w t' θ φ) t +
    (1 / R) • (deriv (fun θ' ↦ fluxTheta (W t θ' φ)) θ +
      deriv (fun φ' ↦ fluxPhi (W t θ φ')) φ +
      deriv (fun θ' ↦ tildeEtaσ t θ' φ) θ • pressureTheta (W t θ φ) +
      deriv (fun φ' ↦ tildeEtaσ t θ φ') φ • pressurePhi (W t θ φ) +
      deriv sigmaCoord φ • sourcePhi R Ω (W t θ φ) (tildeEtaσ t θ φ))

/-- Solution predicate for the vector balance-law formulation of the dimensionless spherical
shallow-water system. -/
def IsVectorSphericalSWESolution (R Ω : ℝ)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 →
    vectorResidual R Ω hσ Qθ Qφ tildeEtaσ t θ φ = 0

theorem vectorResidual_eq_compactScalarResidual (R Ω : ℝ) (hR : R ≠ 0)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ) (t θ φ : ℝ)
    (hhσ_ne : hσ t θ φ ≠ 0) (hcos_ne : sigmaCoord φ ≠ 0)
    (hhσ : HasPartialDerivsAt hσ t θ φ) (hQθ : HasPartialDerivsAt Qθ t θ φ)
    (hQφ : HasPartialDerivsAt Qφ t θ φ) :
    vectorResidual R Ω hσ Qθ Qφ tildeEtaσ t θ φ =
      compactScalarResidual R Ω hσ Qθ Qφ tildeEtaσ t θ φ := by
  have hden : hσ t θ φ * sigmaCoord φ ≠ 0 := mul_ne_zero hhσ_ne hcos_ne
  have hd_w := deriv_vec3 hhσ.1 hQθ.1 hQφ.1
  have hd_fθ : deriv (fun θ' ↦
      fluxTheta (augState4 ![hσ t θ' φ, Qθ t θ' φ, Qφ t θ' φ] (sigmaCoord φ))) θ =
      ![deriv (fun θ' ↦ Qθ t θ' φ / sigmaCoord φ) θ,
        deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * sigmaCoord φ)) θ,
        deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * sigmaCoord φ)) θ] :=
    deriv_vec3 (hQθ.2.1.div_const _) ((hQθ.2.1.pow 2).div (hhσ.2.1.mul_const _) hden)
      ((hQθ.2.1.mul hQφ.2.1).div (hhσ.2.1.mul_const _) hden)
  have hd_fφ : deriv (fun φ' ↦
      fluxPhi (augState4 ![hσ t θ φ', Qθ t θ φ', Qφ t θ φ'] (sigmaCoord φ'))) φ =
      ![deriv (fun φ' ↦ Qφ t θ φ') φ,
        deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ,
        deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ] :=
    deriv_vec3 hQφ.2.2 ((hQθ.2.2.mul hQφ.2.2).div hhσ.2.2 hhσ_ne)
      ((hQφ.2.2.pow 2).div hhσ.2.2 hhσ_ne)
  have hcor : coriolisParam Ω φ = -2 * Ω * deriv sigmaCoord φ :=
    coriolisParam_eq_neg_two_mul_deriv_sigmaCoord Ω φ
  rw [vectorResidual, compactScalarResidual, hd_w, hd_fθ, hd_fφ]
  simp only [pressureTheta_def, pressurePhi_def, sourcePhi_def, sourcePhi1_def, sourcePhi2_def,
    augState4_def, hcor]
  set d0θ := deriv (fun θ' ↦ Qθ t θ' φ / sigmaCoord φ) θ
  set d1θ := deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * sigmaCoord φ)) θ
  set d2θ := deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * sigmaCoord φ)) θ
  set d1φ := deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ
  set d2φ := deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ
  ext i
  fin_cases i <;> dsimp <;> field_simp <;> ring

/-- Equivalence between the vector balance-law formulation and the expanded compact scalar
system for smooth solutions with $h_\sigma \neq 0$ and $\cos\varphi \neq 0$. -/
theorem vectorSystem_eq_expandedSystem (R Ω : ℝ) (hR : R ≠ 0)
    (hσ Qθ Qφ tildeEtaσ : ℝ → ℝ → ℝ → ℝ)
    (hhσ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt hσ t θ φ)
    (hQθ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qθ t θ φ)
    (hQφ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qφ t θ φ) :
    IsVectorSphericalSWESolution R Ω hσ Qθ Qφ tildeEtaσ ↔
      IsCompactScalarSphericalSWESolution R Ω hσ Qθ Qφ tildeEtaσ := by
  constructor <;> intro h t θ φ hcos hh
  · rw [← vectorResidual_eq_compactScalarResidual R Ω hR hσ Qθ Qφ tildeEtaσ t θ φ hh hcos
      (hhσ t θ φ hcos hh) (hQθ t θ φ hcos hh) (hQφ t θ φ hcos hh)]; exact h t θ φ hcos hh
  · rw [vectorResidual_eq_compactScalarResidual R Ω hR hσ Qθ Qφ tildeEtaσ t θ φ hh hcos
      (hhσ t θ φ hcos hh) (hQθ t θ φ hcos hh) (hQφ t θ φ hcos hh)]; exact h t θ φ hcos hh

/-- Equivalence between the dimensional scalar system at $g = 1, \rho = 1$ and the vector
balance-law system for smooth solutions with $h_\sigma \neq 0$ and $\cos\varphi \neq 0$. -/
theorem dimScalarSystem_iff_vectorSystem (P : SphericalParams) (hg : P.g = 1) (hρ : P.ρ = 1)
    (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ)
    (hhσ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt hσ t θ φ)
    (hQθ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qθ t θ φ)
    (hQφ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qφ t θ φ)
    (hησ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt ησ t θ φ)
    (hpa : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt pa t θ φ) :
    IsDimScalarSphericalSWESolution P hσ Qθ Qφ ησ pa ↔
      IsVectorSphericalSWESolution P.R P.Ω hσ Qθ Qφ
        (fun t θ φ ↦ ησ t θ φ + pa t θ φ * sigmaCoord φ) := by
  rw [vectorSystem_eq_expandedSystem P.R P.Ω P.R_ne_zero _ _ _ _ hhσ hQθ hQφ]
  have hres : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 →
      dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ =
        compactScalarResidual P.R P.Ω hσ Qθ Qφ
          (fun t' θ' φ' ↦ ησ t' θ' φ' + pa t' θ' φ' * sigmaCoord φ') t θ φ := by
    intro t θ φ hcos hh
    have hη := hησ t θ φ hcos hh
    have hp := hpa t θ φ hcos hh
    have hcos_d : HasDerivAt sigmaCoord (deriv sigmaCoord φ) φ := by
      rw [deriv_sigmaCoord]; exact Real.hasDerivAt_cos φ
    have hdθ : deriv (fun θ' ↦ ησ t θ' φ + pa t θ' φ * sigmaCoord φ) θ =
        deriv (fun θ' ↦ ησ t θ' φ) θ + deriv (fun θ' ↦ pa t θ' φ) θ * sigmaCoord φ :=
      (hη.2.1.hasDerivAt.fun_add (hp.2.1.hasDerivAt.mul_const _)).deriv
    have hdφ : deriv (fun φ' ↦ ησ t θ φ' + pa t θ φ' * sigmaCoord φ') φ =
        deriv (fun φ' ↦ ησ t θ φ') φ +
          (deriv (fun φ' ↦ pa t θ φ') φ * sigmaCoord φ + pa t θ φ * deriv sigmaCoord φ) :=
      (hη.2.2.hasDerivAt.fun_add (hp.2.2.hasDerivAt.fun_mul hcos_d)).deriv
    simp only [dimScalarResidual, compactScalarResidual, hg, hρ, hdθ, hdφ]
    set d0θ := deriv (fun θ' ↦ Qθ t θ' φ / sigmaCoord φ) θ
    set d1θ := deriv (fun θ' ↦ Qθ t θ' φ ^ 2 / (hσ t θ' φ * sigmaCoord φ)) θ
    set d2θ := deriv (fun θ' ↦ Qθ t θ' φ * Qφ t θ' φ / (hσ t θ' φ * sigmaCoord φ)) θ
    set d1φ := deriv (fun φ' ↦ Qθ t θ φ' * Qφ t θ φ' / hσ t θ φ') φ
    set d2φ := deriv (fun φ' ↦ Qφ t θ φ' ^ 2 / hσ t θ φ') φ
    ext i
    fin_cases i <;> dsimp <;> field_simp [P.R_ne_zero] <;> ring
  constructor <;> intro h t θ φ hcos hh
  · rw [← hres t θ φ hcos hh]; exact h t θ φ hcos hh
  · rw [hres t θ φ hcos hh]; exact h t θ φ hcos hh

private lemma deriv_mul_const_eq {f g : ℝ → ℝ} {x c : ℝ}
    (heq : f = fun y ↦ c * g y) (hg : DifferentiableAt ℝ g x) :
    deriv f x = c * deriv g x := by rw [heq]; exact deriv_const_mul c hg

private lemma deriv_scale_div {f : ℝ → ℝ} {T τ B : ℝ} (hf : DifferentiableAt ℝ f (T * τ)) :
    deriv (fun t' ↦ f (T * t') / B) τ = deriv f (T * τ) * T / B := by
  have ht : HasDerivAt (fun t' ↦ T * t') T τ := by simpa using (hasDerivAt_id τ).const_mul T
  simpa [Function.comp_def] using ((hf.hasDerivAt.comp τ ht).div_const B).deriv

private lemma compactScalarResidual_nondimensionalize (P : SphericalParams) {L B : ℝ}
    (hL : 0 < L) (hB : 0 < B) (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ) (τ θ φ : ℝ)
    (hcos : sigmaCoord φ ≠ 0) (hh_ne : hσ (L / Real.sqrt (P.g * B) * τ) θ φ ≠ 0)
    (hh : HasPartialDerivsAt hσ (L / Real.sqrt (P.g * B) * τ) θ φ)
    (hQθ : HasPartialDerivsAt Qθ (L / Real.sqrt (P.g * B) * τ) θ φ)
    (hQφ : HasPartialDerivsAt Qφ (L / Real.sqrt (P.g * B) * τ) θ φ)
    (hησ : HasPartialDerivsAt ησ (L / Real.sqrt (P.g * B) * τ) θ φ)
    (hpa : HasPartialDerivsAt pa (L / Real.sqrt (P.g * B) * τ) θ φ) :
    let U := Real.sqrt (P.g * B)
    let T := L / U
    compactScalarResidual (P.R / L) (P.Ω * T)
      (fun t' θ' φ' ↦ hσ (T * t') θ' φ' / B)
      (fun t' θ' φ' ↦ Qθ (T * t') θ' φ' / (B * U))
      (fun t' θ' φ' ↦ Qφ (T * t') θ' φ' / (B * U))
      (fun t' θ' φ' ↦
        ησ (T * t') θ' φ' / B + pa (T * t') θ' φ' / (P.ρ * P.g * B) * sigmaCoord φ') τ θ φ =
    ![(L / (B * U)) * dimScalarResidual P hσ Qθ Qφ ησ pa (T * τ) θ φ 0,
      (L / (B * U ^ 2)) * dimScalarResidual P hσ Qθ Qφ ησ pa (T * τ) θ φ 1,
      (L / (B * U ^ 2)) * dimScalarResidual P hσ Qθ Qφ ησ pa (T * τ) θ φ 2] := by
  intro U T
  have hU_pos : 0 < U := Real.sqrt_pos.2 (mul_pos P.hg hB)
  have hU : U ≠ 0 := hU_pos.ne'
  have hU2 : U ^ 2 = P.g * B := Real.sq_sqrt (mul_pos P.hg hB).le
  have hB_ne : B ≠ 0 := hB.ne'
  have hdt_h := deriv_scale_div (T := T) (B := B) hh.1
  have hdt_Qθ := deriv_scale_div (T := T) (B := B * U) hQθ.1
  have hdt_Qφ := deriv_scale_div (T := T) (B := B * U) hQφ.1
  have hdθ_Qθ : deriv (fun θ' ↦ (Qθ (T * τ) θ' φ / (B * U)) / sigmaCoord φ) θ =
      (1 / (B * U)) * deriv (fun θ' ↦ Qθ (T * τ) θ' φ / sigmaCoord φ) θ :=
    deriv_mul_const_eq (by ext θ'; ring) (hQθ.2.1.div_const _)
  have hdφ_Qφ : deriv (fun φ' ↦ Qφ (T * τ) θ φ' / (B * U)) φ =
      deriv (fun φ' ↦ Qφ (T * τ) θ φ') φ / (B * U) :=
    (hQφ.2.2.hasDerivAt.div_const (B * U)).deriv
  have hdθ_Qθ2 : deriv (fun θ' ↦
      (Qθ (T * τ) θ' φ / (B * U)) ^ 2 / ((hσ (T * τ) θ' φ / B) * sigmaCoord φ)) θ =
      (1 / (B * U ^ 2)) *
        deriv (fun θ' ↦ Qθ (T * τ) θ' φ ^ 2 / (hσ (T * τ) θ' φ * sigmaCoord φ)) θ :=
    deriv_mul_const_eq (by ext θ'; field_simp)
      ((hQθ.2.1.pow 2).div (hh.2.1.mul_const _) (mul_ne_zero hh_ne hcos))
  have hdφ_QθQφ : deriv (fun φ' ↦
      (Qθ (T * τ) θ φ' / (B * U)) * (Qφ (T * τ) θ φ' / (B * U)) / (hσ (T * τ) θ φ' / B)) φ =
      (1 / (B * U ^ 2)) * deriv (fun φ' ↦ Qθ (T * τ) θ φ' * Qφ (T * τ) θ φ' / hσ (T * τ) θ φ') φ :=
    deriv_mul_const_eq (by ext φ'; field_simp) ((hQθ.2.2.mul hQφ.2.2).div hh.2.2 hh_ne)
  have hdθ_QθQφ : deriv (fun θ' ↦ (Qθ (T * τ) θ' φ / (B * U)) * (Qφ (T * τ) θ' φ / (B * U)) /
      ((hσ (T * τ) θ' φ / B) * sigmaCoord φ)) θ = (1 / (B * U ^ 2)) *
        deriv (fun θ' ↦ Qθ (T * τ) θ' φ * Qφ (T * τ) θ' φ / (hσ (T * τ) θ' φ * sigmaCoord φ)) θ :=
    deriv_mul_const_eq (by ext θ'; field_simp)
      ((hQθ.2.1.mul hQφ.2.1).div (hh.2.1.mul_const _) (mul_ne_zero hh_ne hcos))
  have hdφ_Qφ2 : deriv (fun φ' ↦ (Qφ (T * τ) θ φ' / (B * U)) ^ 2 / (hσ (T * τ) θ φ' / B)) φ =
      (1 / (B * U ^ 2)) * deriv (fun φ' ↦ Qφ (T * τ) θ φ' ^ 2 / hσ (T * τ) θ φ') φ :=
    deriv_mul_const_eq (by ext φ'; field_simp) ((hQφ.2.2.pow 2).div hh.2.2 hh_ne)
  have hdθ_η :
      deriv (fun θ' ↦ ησ (T * τ) θ' φ / B + pa (T * τ) θ' φ / (P.ρ * P.g * B) * sigmaCoord φ) θ =
      deriv (fun θ' ↦ ησ (T * τ) θ' φ) θ / B +
        deriv (fun θ' ↦ pa (T * τ) θ' φ) θ / (P.ρ * P.g * B) * sigmaCoord φ :=
    ((hησ.2.1.hasDerivAt.div_const B).fun_add
      ((hpa.2.1.hasDerivAt.div_const (P.ρ * P.g * B)).mul_const (sigmaCoord φ))).deriv
  have hcos_d : HasDerivAt sigmaCoord (deriv sigmaCoord φ) φ := by
    rw [deriv_sigmaCoord]; exact Real.hasDerivAt_cos φ
  have hdφ_η :
      deriv (fun φ' ↦ ησ (T * τ) θ φ' / B + pa (T * τ) θ φ' / (P.ρ * P.g * B) * sigmaCoord φ') φ =
      deriv (fun φ' ↦ ησ (T * τ) θ φ') φ / B +
        (deriv (fun φ' ↦ pa (T * τ) θ φ') φ / (P.ρ * P.g * B) * sigmaCoord φ +
          pa (T * τ) θ φ / (P.ρ * P.g * B) * deriv sigmaCoord φ) :=
    ((hησ.2.2.hasDerivAt.div_const B).fun_add
      ((hpa.2.2.hasDerivAt.div_const (P.ρ * P.g * B)).fun_mul hcos_d)).deriv
  have hcor : coriolisParam (P.Ω * T) φ = T * coriolisParam P.Ω φ := by
    simp only [coriolisParam_def]; ring
  have hg_eq : P.g = U ^ 2 / B := by rw [hU2]; field_simp
  dsimp only [T] at *
  simp only [compactScalarResidual, dimScalarResidual, hdt_h, hdt_Qθ, hdt_Qφ, hdθ_Qθ, hdφ_Qφ,
    hdθ_Qθ2, hdφ_QθQφ, hdθ_QθQφ, hdφ_Qφ2, hdθ_η, hdφ_η, hcor]
  set d0θ := deriv (fun θ' ↦ Qθ (L / U * τ) θ' φ / sigmaCoord φ) θ
  set d1θ := deriv (fun θ' ↦ Qθ (L / U * τ) θ' φ ^ 2 / (hσ (L / U * τ) θ' φ * sigmaCoord φ)) θ
  set d2θ := deriv (fun θ' ↦ Qθ (L / U * τ) θ' φ * Qφ (L / U * τ) θ' φ /
    (hσ (L / U * τ) θ' φ * sigmaCoord φ)) θ
  set d1φ := deriv (fun φ' ↦ Qθ (L / U * τ) θ φ' * Qφ (L / U * τ) θ φ' / hσ (L / U * τ) θ φ') φ
  set d2φ := deriv (fun φ' ↦ Qφ (L / U * τ) θ φ' ^ 2 / hσ (L / U * τ) θ φ') φ
  set hval := hσ (L / U * τ) θ φ
  have hh_ne' : hval ≠ 0 := hh_ne
  ext i
  fin_cases i <;> dsimp <;> (try rw [hg_eq]) <;>
    field_simp [P.R_ne_zero, P.ρ_ne_zero, hL.ne', hB_ne, hU, hcos, hh_ne'] <;> ring

/-- Nondimensionalization equivalence between the dimensional spherical shallow-water system and
the compact dimensionless system with scaled parameters $\hat{R} = R / L$,
$\hat{\Omega} = \Omega T$, and modified free surface
$\widetilde{\eta_\sigma} = \eta_\sigma / B + p^a \sigma / (\rho g B)$ where $U = \sqrt{g B}$ and
$T = L / U$. -/
theorem dimScalarSystem_nondimensionalize (P : SphericalParams) (L B : ℝ)
    (hL : 0 < L) (hB : 0 < B) (hσ Qθ Qφ ησ pa : ℝ → ℝ → ℝ → ℝ)
    (hhσ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt hσ t θ φ)
    (hQθ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qθ t θ φ)
    (hQφ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt Qφ t θ φ)
    (hησ : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt ησ t θ φ)
    (hpa : ∀ t θ φ, sigmaCoord φ ≠ 0 → hσ t θ φ ≠ 0 → HasPartialDerivsAt pa t θ φ) :
    let U := Real.sqrt (P.g * B)
    let T := L / U
    IsDimScalarSphericalSWESolution P hσ Qθ Qφ ησ pa ↔
      IsCompactScalarSphericalSWESolution (P.R / L) (P.Ω * T)
        (fun τ θ φ ↦ hσ (T * τ) θ φ / B)
        (fun τ θ φ ↦ Qθ (T * τ) θ φ / (B * U))
        (fun τ θ φ ↦ Qφ (T * τ) θ φ / (B * U))
        (fun τ θ φ ↦ ησ (T * τ) θ φ / B +
          pa (T * τ) θ φ / (P.ρ * P.g * B) * sigmaCoord φ) := by
  intro U T
  have hU_pos : 0 < U := Real.sqrt_pos.2 (mul_pos P.hg hB)
  have hU : U ≠ 0 := hU_pos.ne'
  have hT : T ≠ 0 := (div_pos hL hU_pos).ne'
  have hB_ne : B ≠ 0 := hB.ne'
  have hc0 : L / (B * U) ≠ 0 := div_ne_zero hL.ne' (mul_ne_zero hB_ne hU)
  have hc1 : L / (B * U ^ 2) ≠ 0 := div_ne_zero hL.ne' (mul_ne_zero hB_ne (pow_ne_zero 2 hU))
  constructor
  · intro hdim τ θ φ hcos hh_hat
    have hh_ne : hσ (T * τ) θ φ ≠ 0 := fun h0 ↦ hh_hat (by simp [h0])
    rw [compactScalarResidual_nondimensionalize P hL hB hσ Qθ Qφ ησ pa τ θ φ hcos hh_ne
      (hhσ _ θ φ hcos hh_ne) (hQθ _ θ φ hcos hh_ne) (hQφ _ θ φ hcos hh_ne)
      (hησ _ θ φ hcos hh_ne) (hpa _ θ φ hcos hh_ne)]
    have hzero := hdim (T * τ) θ φ hcos hh_ne
    rw [congrFun hzero 0, congrFun hzero 1, congrFun hzero 2]; simp
  · intro hcomp t θ φ hcos hh_ne
    have ht : T * (t / T) = t := mul_div_cancel₀ t hT
    have hh_hat : hσ (T * (t / T)) θ φ / B ≠ 0 := by rw [ht]; exact div_ne_zero hh_ne hB_ne
    have hzero := hcomp (t / T) θ φ hcos hh_hat
    have hh_ne' : hσ (T * (t / T)) θ φ ≠ 0 := by rw [ht]; exact hh_ne
    rw [compactScalarResidual_nondimensionalize P hL hB hσ Qθ Qφ ησ pa (t / T) θ φ hcos hh_ne'
      (hhσ _ θ φ hcos hh_ne') (hQθ _ θ φ hcos hh_ne') (hQφ _ θ φ hcos hh_ne')
      (hησ _ θ φ hcos hh_ne') (hpa _ θ φ hcos hh_ne')] at hzero
    rw [← ht]
    ext i; fin_cases i
    · exact (mul_eq_zero.mp (congrFun hzero 0)).resolve_left hc0
    · exact (mul_eq_zero.mp (congrFun hzero 1)).resolve_left hc1
    · exact (mul_eq_zero.mp (congrFun hzero 2)).resolve_left hc1

end PDESystemsAndEquivalences

/-! ### Section 4.1: Linearization and Spherical Geostrophic Equilibrium -/

section LinearizationAndGeostrophic

/-- Pointwise spherical geostrophic equilibrium equations at $(\theta, \varphi)$:
$\partial_\theta u_\theta + \partial_\varphi(\sigma u_\varphi) = 0$,
$g \partial_\theta \eta = R f \sigma u_\varphi$, and
$g \partial_\varphi \eta = -R f u_\theta$. -/
def IsSphericalGeostrophicBalanceAt (P : SphericalParams)
    (η uθ uφ : ℝ → ℝ → ℝ) (θ φ : ℝ) : Prop :=
  deriv (fun θ' ↦ uθ θ' φ) θ + deriv (fun φ' ↦ sigmaCoord φ' * uφ θ φ') φ = 0 ∧
    P.g * deriv (fun θ' ↦ η θ' φ) θ =
      P.R * coriolisParam P.Ω φ * sigmaCoord φ * uφ θ φ ∧
    P.g * deriv (fun φ' ↦ η θ φ') φ = -P.R * coriolisParam P.Ω φ * uθ θ φ
theorem isSphericalGeostrophicBalanceAt_def (P : SphericalParams)
    (η uθ uφ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    IsSphericalGeostrophicBalanceAt P η uθ uφ θ φ ↔
      deriv (fun θ' ↦ uθ θ' φ) θ + deriv (fun φ' ↦ sigmaCoord φ' * uφ θ φ') φ = 0 ∧
        P.g * deriv (fun θ' ↦ η θ' φ) θ =
          P.R * coriolisParam P.Ω φ * sigmaCoord φ * uφ θ φ ∧
        P.g * deriv (fun φ' ↦ η θ φ') φ = -P.R * coriolisParam P.Ω φ * uθ θ φ := by
  cases P; exact Iff.rfl

/-- Global spherical geostrophic equilibrium for $(\eta, u_\theta, u_\varphi)$. -/
def IsSphericalGeostrophicBalance (P : SphericalParams) (η uθ uφ : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ φ, IsSphericalGeostrophicBalanceAt P η uθ uφ θ φ
theorem isSphericalGeostrophicBalance_def (P : SphericalParams) (η uθ uφ : ℝ → ℝ → ℝ) :
    IsSphericalGeostrophicBalance P η uθ uφ ↔
      ∀ θ φ, IsSphericalGeostrophicBalanceAt P η uθ uφ θ φ := by cases P; exact Iff.rfl

/-- Pointwise residual of the linearized 2D rotating spherical shallow-water system around
$(h_0, 0, 0)$ with bottom perturbation $\epsilon \widetilde{H}$. -/
noncomputable def linearScalarResidual (P : SphericalParams) (h0 ε : ℝ)
    (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) : Fin 3 → ℝ :=
  let σ := sigmaCoord φ; let h0σ := h0 * σ; let f := coriolisParam P.Ω φ
  ![deriv (fun t' ↦ ε * (htilde t' θ φ * σ)) t +
      (h0 / P.R) * (deriv (fun θ' ↦ ε * utildeTheta t θ' φ) θ +
        deriv (fun φ' ↦ sigmaCoord φ' * (ε * utildePhi t θ φ')) φ),
    h0σ * deriv (fun t' ↦ ε * utildeTheta t' θ φ) t +
      (P.g * h0σ / (P.R * σ)) * deriv (fun θ' ↦ ε * htilde t θ' φ) θ -
      ((P.g * h0σ / (P.R * σ)) * deriv (fun θ' ↦ ε * Htilde θ' φ) θ +
        h0σ * f * (ε * utildePhi t θ φ)),
    h0σ * deriv (fun t' ↦ ε * utildePhi t' θ φ) t +
      (P.g * h0σ / P.R) * deriv (fun φ' ↦ ε * htilde t θ φ') φ -
      ((P.g * h0σ / P.R) * deriv (fun φ' ↦ ε * Htilde θ φ') φ -
        h0σ * f * (ε * utildeTheta t θ φ))]

/-- Pointwise solution predicate for the linearized 2D rotating spherical shallow-water
equations at $(t, \theta, \varphi)$. -/
def IsLinearSphericalSWESolutionAt (P : SphericalParams) (h0 ε : ℝ)
    (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) : Prop :=
  linearScalarResidual P h0 ε htilde utildeTheta utildePhi Htilde t θ φ = 0

/-- Solution predicate for the linearized 2D rotating spherical shallow-water equations away
from the poles ($\cos\varphi \neq 0$). -/
def IsLinearSphericalSWESolution (P : SphericalParams) (h0 ε : ℝ)
    (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ φ, sigmaCoord φ ≠ 0 →
    IsLinearSphericalSWESolutionAt P h0 ε htilde utildeTheta utildePhi Htilde t θ φ
theorem isLinearSphericalSWESolutionAt_iff (P : SphericalParams) (h0 ε : ℝ)
    (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) :
    IsLinearSphericalSWESolutionAt P h0 ε htilde utildeTheta utildePhi Htilde t θ φ ↔
      let σ := sigmaCoord φ; let h0σ := h0 * σ; let f := coriolisParam P.Ω φ
      deriv (fun t' ↦ ε * (htilde t' θ φ * σ)) t +
          (h0 / P.R) * (deriv (fun θ' ↦ ε * utildeTheta t θ' φ) θ +
            deriv (fun φ' ↦ sigmaCoord φ' * (ε * utildePhi t θ φ')) φ) = 0 ∧
        h0σ * deriv (fun t' ↦ ε * utildeTheta t' θ φ) t +
          (P.g * h0σ / (P.R * σ)) * deriv (fun θ' ↦ ε * htilde t θ' φ) θ =
          (P.g * h0σ / (P.R * σ)) * deriv (fun θ' ↦ ε * Htilde θ' φ) θ +
            h0σ * f * (ε * utildePhi t θ φ) ∧
        h0σ * deriv (fun t' ↦ ε * utildePhi t' θ φ) t +
          (P.g * h0σ / P.R) * deriv (fun φ' ↦ ε * htilde t θ φ') φ =
          (P.g * h0σ / P.R) * deriv (fun φ' ↦ ε * Htilde θ φ') φ -
            h0σ * f * (ε * utildeTheta t θ φ) := by
  simp only [IsLinearSphericalSWESolutionAt, linearScalarResidual, funext_iff,
    Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff,
    and_true, Pi.zero_apply, sub_eq_zero]
private lemma isBigO_sq_add_cube (A B : ℝ) :
    (fun ε : ℝ ↦ ε ^ 2 * A + ε ^ 3 * B) =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨|A| + |B|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
  have hε3 : |ε ^ 3| ≤ |ε ^ 2| := by
    rw [show ε ^ 3 = ε ^ 2 * ε by ring, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hε.le
  calc ‖ε ^ 2 * A + ε ^ 3 * B‖ ≤ ‖ε ^ 2 * A‖ + ‖ε ^ 3 * B‖ := norm_add_le _ _
    _ = |ε ^ 2| * |A| + |ε ^ 3| * |B| := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ |ε ^ 2| * |A| + |ε ^ 2| * |B| := by gcongr
    _ = (|A| + |B|) * ‖ε ^ 2‖ := by rw [Real.norm_eq_abs]; ring
private lemma dt_pert_deriv {h0 σ ε : ℝ} {h u : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hu : DifferentiableAt ℝ u t) :
    deriv (fun t' ↦ (h0 + ε * h t') * σ * (ε * u t')) t =
      h0 * σ * deriv (fun t' ↦ ε * u t') t + ε ^ 2 * σ * deriv (fun t' ↦ h t' * u t') t := by
  rw [show (fun t' ↦ (h0 + ε * h t') * σ * (ε * u t')) =
    (fun t' ↦ h0 * σ * (ε * u t') + ε ^ 2 * σ * (h t' * u t')) by ext t'; ring,
    deriv_fun_add ((hu.const_mul ε).const_mul (h0 * σ)) ((hh.fun_mul hu).const_mul (ε ^ 2 * σ)),
    deriv_const_mul _ (hu.const_mul ε), deriv_const_mul _ (hh.fun_mul hu)]
private lemma dtheta_eta_pert_deriv {h0 H0 σ ε : ℝ} {h H : ℝ → ℝ} {θ : ℝ}
    (hh : DifferentiableAt ℝ h θ) (hH : DifferentiableAt ℝ H θ) :
    deriv (fun θ' ↦ ((h0 + ε * h θ') - (H0 + ε * H θ')) * σ) θ =
      (deriv (fun θ' ↦ ε * h θ') θ - deriv (fun θ' ↦ ε * H θ') θ) * σ := by
  rw [show (fun θ' ↦ ((h0 + ε * h θ') - (H0 + ε * H θ')) * σ) =
    (fun θ' ↦ (h0 - H0) * σ + (ε * h θ' - ε * H θ') * σ) by ext θ'; ring,
    deriv_const_add, deriv_mul_const ((hh.const_mul ε).fun_sub (hH.const_mul ε)),
    deriv_fun_sub (hh.const_mul ε) (hH.const_mul ε)]
private lemma dphi_eta_pert_deriv {h0 H0 ε : ℝ} {h H σ : ℝ → ℝ} {φ : ℝ}
    (hh : DifferentiableAt ℝ h φ) (hH : DifferentiableAt ℝ H φ) (hσ : DifferentiableAt ℝ σ φ) :
    deriv (fun φ' ↦ ((h0 + ε * h φ') - (H0 + ε * H φ')) * σ φ') φ =
      (h0 - H0) * deriv σ φ +
        ε * ((deriv h φ - deriv H φ) * σ φ + (h φ - H φ) * deriv σ φ) := by
  rw [show (fun φ' ↦ ((h0 + ε * h φ') - (H0 + ε * H φ')) * σ φ') =
    (fun φ' ↦ (h0 - H0) * σ φ' + ε * ((h φ' - H φ') * σ φ')) by ext φ'; ring]
  exact ((hσ.hasDerivAt.const_mul (h0 - H0)).fun_add
    (((hh.hasDerivAt.fun_sub hH.hasDerivAt).fun_mul hσ.hasDerivAt).const_mul ε)).deriv
private lemma pert_quot_deriv_eventually {h0 d : ℝ} (hh0 : 0 < h0) (hd : d ≠ 0)
    (σ : ℝ → ℝ) {h u v : ℝ → ℝ} {x : ℝ} (hσ_ne : σ x ≠ 0)
    (hh : DifferentiableAt ℝ h x) (hσ : DifferentiableAt ℝ σ x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun y ↦ ((h0 + ε * h y) * σ y * (ε * u y)) * ((h0 + ε * h y) * σ y * (ε * v y)) /
          ((h0 + ε * h y) * σ y * d)) x =
        ε ^ 2 * (h0 * deriv (fun y ↦ σ y * (u y * v y) / d) x) +
          ε ^ 3 * deriv (fun y ↦ h y * (σ y * (u y * v y) / d)) x := by
  have hcont0 : ContinuousAt (fun ε : ℝ ↦ |ε| * |h x|) 0 :=
    continuousAt_id.abs.mul continuousAt_const
  filter_upwards [hcont0.eventually (gt_mem_nhds (by simp [hh0] : |0| * |h x| < h0 / 2))]
    with ε hε
  have hconty : ContinuousAt (fun y ↦ |ε| * |h y|) x := continuousAt_const.mul hh.continuousAt.abs
  have hev : (fun y ↦ ((h0 + ε * h y) * σ y * (ε * u y)) * ((h0 + ε * h y) * σ y * (ε * v y)) /
      ((h0 + ε * h y) * σ y * d)) =ᶠ[nhds x]
      (fun y ↦ ε ^ 2 * (h0 * (σ y * (u y * v y) / d)) +
        ε ^ 3 * (h y * (σ y * (u y * v y) / d))) := by
    filter_upwards [hconty.eventually (gt_mem_nhds (lt_trans hε (half_lt_self hh0))),
      hσ.continuousAt.eventually_ne hσ_ne] with y hy _
    have hne : h0 + ε * h y ≠ 0 := by
      have habs : -(ε * h y) ≤ |ε| * |h y| := by rw [← abs_mul]; exact neg_le_abs _
      linarith
    field_simp
  have hq : DifferentiableAt ℝ (fun y ↦ σ y * (u y * v y) / d) x :=
    (hσ.fun_mul (hu.fun_mul hv)).div_const d
  rw [hev.deriv_eq,
    deriv_fun_add ((hq.const_mul h0).const_mul (ε ^ 2)) ((hh.fun_mul hq).const_mul (ε ^ 3)),
    deriv_const_mul _ (hq.const_mul h0), deriv_const_mul _ hq, deriv_const_mul _ (hh.fun_mul hq)]

/-- Second-order asymptotic approximation of the nonlinear spherical shallow-water residual by
the linearized residual around $(h_0, 0, 0)$ with flat bottom perturbation
$H = H_0 + \epsilon \widetilde{H}$ and constant atmospheric pressure $p_0^a$. -/
theorem dimScalarResidual_sub_linear_isBigO (P : SphericalParams) (h0 H0 p0a : ℝ)
    (hh0 : 0 < h0) (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) (hcos : sigmaCoord φ ≠ 0)
    (hh : HasPartialDerivsAt htilde t θ φ) (huθ : HasPartialDerivsAt utildeTheta t θ φ)
    (huφ : HasPartialDerivsAt utildePhi t θ φ) (hH : HasSpatialDerivsAt Htilde θ φ) :
    (fun ε : ℝ ↦
      dimScalarResidual P
        (fun t' θ' φ' ↦ (h0 + ε * htilde t' θ' φ') * sigmaCoord φ')
        (fun t' θ' φ' ↦
          (h0 + ε * htilde t' θ' φ') * sigmaCoord φ' * (ε * utildeTheta t' θ' φ'))
        (fun t' θ' φ' ↦
          (h0 + ε * htilde t' θ' φ') * sigmaCoord φ' * (ε * utildePhi t' θ' φ'))
        (fun t' θ' φ' ↦
          ((h0 + ε * htilde t' θ' φ') - (H0 + ε * Htilde θ' φ')) * sigmaCoord φ')
        (fun _ _ _ ↦ p0a) t θ φ -
      linearScalarResidual P h0 ε htilde utildeTheta utildePhi Htilde t θ φ)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  rw [Asymptotics.isBigO_pi]
  have hq1 := pert_quot_deriv_eventually hh0 hcos (fun _ ↦ sigmaCoord φ) hcos hh.2.1
    (differentiableAt_const _) huθ.2.1 huθ.2.1
  have hq2 := pert_quot_deriv_eventually hh0 hcos (fun _ ↦ sigmaCoord φ) hcos hh.2.1
    (differentiableAt_const _) huθ.2.1 huφ.2.1
  have hq3 := pert_quot_deriv_eventually hh0 one_ne_zero sigmaCoord hcos hh.2.2
    Real.differentiableAt_cos huθ.2.2 huφ.2.2
  have hq4 := pert_quot_deriv_eventually hh0 one_ne_zero sigmaCoord hcos hh.2.2
    Real.differentiableAt_cos huφ.2.2 huφ.2.2
  simp only [mul_div_cancel_left₀ _ hcos, div_one, mul_one, ← sq] at hq1 hq2 hq3 hq4
  intro i; fin_cases i
  · set A₀ := (1 / P.R) * (deriv (fun θ' ↦ htilde t θ' φ * utildeTheta t θ' φ) θ +
        deriv (fun φ' ↦ htilde t θ φ' * (sigmaCoord φ' * utildePhi t θ φ')) φ)
    refine (isBigO_sq_add_cube A₀ 0).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with ε
    have hdt : deriv (fun t' ↦ (h0 + ε * htilde t' θ φ) * sigmaCoord φ) t =
        deriv (fun t' ↦ ε * (htilde t' θ φ * sigmaCoord φ)) t := by
      have hd1 := ((hh.1.hasDerivAt.mul_const (sigmaCoord φ)).const_mul ε).const_add
        (h0 * sigmaCoord φ)
      rw [show (fun t' ↦ (h0 + ε * htilde t' θ φ) * sigmaCoord φ) =
        (fun t' ↦ h0 * sigmaCoord φ + ε * (htilde t' θ φ * sigmaCoord φ)) by ext t'; ring,
        hd1.deriv, ((hh.1.hasDerivAt.mul_const (sigmaCoord φ)).const_mul ε).deriv]
    have hdθ : deriv (fun θ' ↦
        (h0 + ε * htilde t θ' φ) * sigmaCoord φ * (ε * utildeTheta t θ' φ) / sigmaCoord φ) θ =
        deriv (fun θ' ↦ ε * utildeTheta t θ' φ) θ * h0 +
          ε ^ 2 * deriv (fun θ' ↦ htilde t θ' φ * utildeTheta t θ' φ) θ := by
      have h1 := (huθ.2.1.const_mul ε).const_mul h0
      have h2 := (hh.2.1.fun_mul huθ.2.1).const_mul (ε ^ 2)
      rw [show (fun θ' ↦ (h0 + ε * htilde t θ' φ) * sigmaCoord φ *
        (ε * utildeTheta t θ' φ) / sigmaCoord φ) = (fun θ' ↦ h0 * (ε * utildeTheta t θ' φ) +
          ε ^ 2 * (htilde t θ' φ * utildeTheta t θ' φ)) by ext θ'; field_simp,
        deriv_fun_add h1 h2, deriv_const_mul _ (huθ.2.1.const_mul ε),
        deriv_const_mul _ (hh.2.1.fun_mul huθ.2.1)]; ring
    have hdφ : deriv (fun φ' ↦
        (h0 + ε * htilde t θ φ') * sigmaCoord φ' * (ε * utildePhi t θ φ')) φ =
        h0 * deriv (fun φ' ↦ sigmaCoord φ' * (ε * utildePhi t θ φ')) φ +
          ε ^ 2 * deriv (fun φ' ↦ htilde t θ φ' * (sigmaCoord φ' * utildePhi t θ φ')) φ := by
      have hcos_d : DifferentiableAt ℝ sigmaCoord φ := Real.differentiableAt_cos
      have hsu := hcos_d.fun_mul (huφ.2.2.const_mul ε)
      have hsu' := hcos_d.fun_mul huφ.2.2
      rw [show (fun φ' ↦ (h0 + ε * htilde t θ φ') * sigmaCoord φ' * (ε * utildePhi t θ φ')) =
        (fun φ' ↦ h0 * (sigmaCoord φ' * (ε * utildePhi t θ φ')) +
          ε ^ 2 * (htilde t θ φ' * (sigmaCoord φ' * utildePhi t θ φ'))) by ext φ'; ring,
        deriv_fun_add (hsu.const_mul h0) ((hh.2.2.fun_mul hsu').const_mul (ε ^ 2)),
        deriv_const_mul _ hsu, deriv_const_mul _ (hh.2.2.fun_mul hsu')]
    simp only [Pi.sub_apply, dimScalarResidual, linearScalarResidual, hdt, hdθ, hdφ, A₀]
    dsimp; ring
  · set A₁ := sigmaCoord φ * deriv (fun t' ↦ htilde t' θ φ * utildeTheta t' θ φ) t +
        (1 / P.R) * (h0 * deriv (fun θ' ↦ utildeTheta t θ' φ ^ 2) θ) +
        (1 / P.R) *
          (h0 * deriv (fun φ' ↦ sigmaCoord φ' * (utildeTheta t θ φ' * utildePhi t θ φ')) φ) +
        (h0 * utildeTheta t θ φ * utildePhi t θ φ / P.R) * deriv sigmaCoord φ +
        (P.g * htilde t θ φ / P.R) * deriv (fun θ' ↦ htilde t θ' φ - Htilde θ' φ) θ -
        coriolisParam P.Ω φ * htilde t θ φ * sigmaCoord φ * utildePhi t θ φ
    set B₁ := (1 / P.R) * deriv (fun θ' ↦ htilde t θ' φ * utildeTheta t θ' φ ^ 2) θ +
        (1 / P.R) * deriv (fun φ' ↦
          htilde t θ φ' * (sigmaCoord φ' * (utildeTheta t θ φ' * utildePhi t θ φ'))) φ +
        (htilde t θ φ * utildeTheta t θ φ * utildePhi t θ φ / P.R) * deriv sigmaCoord φ
    refine (isBigO_sq_add_cube A₁ B₁).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hq1, hq3] with ε h1 h3
    simp only [Pi.sub_apply, dimScalarResidual, linearScalarResidual,
      dt_pert_deriv (h0 := h0) (σ := sigmaCoord φ) (ε := ε) hh.1 huθ.1,
      dtheta_eta_pert_deriv (h0 := h0) (H0 := H0) (σ := sigmaCoord φ) (ε := ε) hh.2.1 hH.1,
      h1, h3, deriv_const, mul_zero, add_zero]
    dsimp [A₁, B₁]
    rw [deriv_const_mul _ hh.2.1, deriv_const_mul _ hH.1,
      (hh.2.1.hasDerivAt.fun_sub hH.1.hasDerivAt).deriv]
    field_simp [P.R_ne_zero, hcos]; ring
  · set A₂ := sigmaCoord φ * deriv (fun t' ↦ htilde t' θ φ * utildePhi t' θ φ) t +
        (1 / P.R) * (h0 * deriv (fun θ' ↦ utildeTheta t θ' φ * utildePhi t θ' φ) θ) +
        (1 / P.R) * (h0 * deriv (fun φ' ↦ sigmaCoord φ' * utildePhi t θ φ' ^ 2) φ) -
        (h0 * utildeTheta t θ φ ^ 2 / P.R) * deriv sigmaCoord φ +
        (P.g * htilde t θ φ * sigmaCoord φ / P.R) *
          deriv (fun φ' ↦ htilde t θ φ' - Htilde θ φ') φ +
        coriolisParam P.Ω φ * htilde t θ φ * sigmaCoord φ * utildeTheta t θ φ
    set B₂ := (1 / P.R) *
          deriv (fun θ' ↦ htilde t θ' φ * (utildeTheta t θ' φ * utildePhi t θ' φ)) θ +
        (1 / P.R) *
          deriv (fun φ' ↦ htilde t θ φ' * (sigmaCoord φ' * utildePhi t θ φ' ^ 2)) φ -
        (htilde t θ φ * utildeTheta t θ φ ^ 2 / P.R) * deriv sigmaCoord φ
    refine (isBigO_sq_add_cube A₂ B₂).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hq2, hq4] with ε h2 h4
    simp only [Pi.sub_apply, dimScalarResidual, linearScalarResidual,
      dt_pert_deriv (h0 := h0) (σ := sigmaCoord φ) (ε := ε) hh.1 huφ.1,
      dphi_eta_pert_deriv (h0 := h0) (H0 := H0) (σ := sigmaCoord) (ε := ε)
        hh.2.2 hH.2 Real.differentiableAt_cos,
      h2, h4, deriv_const, mul_zero, add_zero]
    dsimp [A₂, B₂]
    rw [deriv_const_mul _ hh.2.2, deriv_const_mul _ hH.2,
      (hh.2.2.hasDerivAt.fun_sub hH.2.hasDerivAt).deriv]
    field_simp [P.R_ne_zero, hcos]; ring

/-- Any solution of the linearized 2D rotating spherical shallow-water system solves the full
nonlinear dimensional system up to $\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem linearizedSphericalSWE_asymptotic (P : SphericalParams) (h0 H0 p0a : ℝ)
    (hh0 : 0 < h0) (htilde utildeTheta utildePhi : ℝ → ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) (hcos : sigmaCoord φ ≠ 0)
    (hh : HasPartialDerivsAt htilde t θ φ) (huθ : HasPartialDerivsAt utildeTheta t θ φ)
    (huφ : HasPartialDerivsAt utildePhi t θ φ) (hH : HasSpatialDerivsAt Htilde θ φ)
    (hlin : ∀ ε, IsLinearSphericalSWESolutionAt P h0 ε htilde utildeTheta utildePhi Htilde t θ φ) :
    (fun ε : ℝ ↦
      dimScalarResidual P
        (fun t' θ' φ' ↦ (h0 + ε * htilde t' θ' φ') * sigmaCoord φ')
        (fun t' θ' φ' ↦
          (h0 + ε * htilde t' θ' φ') * sigmaCoord φ' * (ε * utildeTheta t' θ' φ'))
        (fun t' θ' φ' ↦
          (h0 + ε * htilde t' θ' φ') * sigmaCoord φ' * (ε * utildePhi t' θ' φ'))
        (fun t' θ' φ' ↦
          ((h0 + ε * htilde t' θ' φ') - (H0 + ε * Htilde θ' φ')) * sigmaCoord φ')
        (fun _ _ _ ↦ p0a) t θ φ)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hsub := dimScalarResidual_sub_linear_isBigO P h0 H0 p0a hh0 htilde utildeTheta utildePhi
    Htilde t θ φ hcos hh huθ huφ hH
  simpa [show ∀ ε, linearScalarResidual P h0 ε htilde utildeTheta utildePhi Htilde t θ φ = 0
    from hlin] using hsub

/-- Stationary solutions of the linearized 2D rotating spherical shallow-water equations are
equivalent to solutions of the spherical geostrophic balance system (away from the poles). -/
theorem linearSphericalSWE_stationary_iff_geostrophic (P : SphericalParams) (h0 ε : ℝ)
    (hh0 : h0 ≠ 0) (hε : ε ≠ 0) (htilde utildeTheta utildePhi Htilde : ℝ → ℝ → ℝ)
    (t θ φ : ℝ) (hcos : sigmaCoord φ ≠ 0)
    (hh : HasSpatialDerivsAt htilde θ φ) (hH : HasSpatialDerivsAt Htilde θ φ)
    (huθ : HasSpatialDerivsAt utildeTheta θ φ) (huφ : HasSpatialDerivsAt utildePhi θ φ) :
    IsLinearSphericalSWESolutionAt P h0 ε
        (fun _ ↦ htilde) (fun _ ↦ utildeTheta) (fun _ ↦ utildePhi) Htilde t θ φ ↔
      IsSphericalGeostrophicBalanceAt P (fun θ' φ' ↦ htilde θ' φ' - Htilde θ' φ')
        utildeTheta utildePhi θ φ := by
  rw [isLinearSphericalSWESolutionAt_iff, isSphericalGeostrophicBalanceAt_def]
  have hcos_d : HasDerivAt sigmaCoord (deriv sigmaCoord φ) φ := by
    rw [deriv_sigmaCoord]; exact Real.hasDerivAt_cos φ
  have hd_suφ : deriv (fun φ' ↦ sigmaCoord φ' * (ε * utildePhi θ φ')) φ =
      ε * deriv (fun φ' ↦ sigmaCoord φ' * utildePhi θ φ') φ := by
    rw [show (fun φ' ↦ sigmaCoord φ' * (ε * utildePhi θ φ')) =
      (fun φ' ↦ ε * (sigmaCoord φ' * utildePhi θ φ')) by ext φ'; ring,
      ((hcos_d.fun_mul huφ.2.hasDerivAt).const_mul ε).deriv,
      (hcos_d.fun_mul huφ.2.hasDerivAt).deriv]
  have hd_ηθ : deriv (fun θ' ↦ htilde θ' φ - Htilde θ' φ) θ =
      deriv (fun θ' ↦ htilde θ' φ) θ - deriv (fun θ' ↦ Htilde θ' φ) θ :=
    (hh.1.hasDerivAt.fun_sub hH.1.hasDerivAt).deriv
  have hd_ηφ : deriv (fun φ' ↦ htilde θ φ' - Htilde θ φ') φ =
      deriv (fun φ' ↦ htilde θ φ') φ - deriv (fun φ' ↦ Htilde θ φ') φ :=
    (hh.2.hasDerivAt.fun_sub hH.2.hasDerivAt).deriv
  simp only [deriv_const, zero_add, mul_zero, hd_suφ, deriv_const_mul _ huθ.1,
    deriv_const_mul _ hh.1, deriv_const_mul _ hH.1, deriv_const_mul _ hh.2,
    deriv_const_mul _ hH.2]
  rw [hd_ηθ, hd_ηφ]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro h
    · have h1 : (h0 / P.R) * ε * (deriv (fun θ' ↦ utildeTheta θ' φ) θ +
          deriv (fun φ' ↦ sigmaCoord φ' * utildePhi θ φ') φ) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (div_ne_zero hh0 P.R_ne_zero) hε)
    · rw [← mul_add, h, mul_zero, mul_zero]
  · constructor <;> intro h
    · field_simp [P.R_ne_zero] at h ⊢
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hh0 hcos) hε) (by
        rw [mul_sub, h]; ring : h0 * sigmaCoord φ * ε *
          (P.g * (deriv (fun θ' ↦ htilde θ' φ) θ - deriv (fun θ' ↦ Htilde θ' φ) θ)) =
          h0 * sigmaCoord φ * ε * (sigmaCoord φ * P.R * coriolisParam P.Ω φ * utildePhi θ φ))
    · field_simp [P.R_ne_zero]
      rw [← sub_add_cancel (P.g * deriv (fun θ' ↦ htilde θ' φ) θ)
        (P.g * deriv (fun θ' ↦ Htilde θ' φ) θ), ← mul_sub, h]; ring
  · constructor <;> intro h
    · field_simp [P.R_ne_zero] at h ⊢
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hh0 hcos) hε) (by
        rw [mul_sub, h]; ring : h0 * sigmaCoord φ * ε *
          (P.g * (deriv (fun φ' ↦ htilde θ φ') φ - deriv (fun φ' ↦ Htilde θ φ') φ)) =
          h0 * sigmaCoord φ * ε * -(P.R * coriolisParam P.Ω φ * utildeTheta θ φ))
    · field_simp [P.R_ne_zero]
      rw [← sub_add_cancel (P.g * deriv (fun φ' ↦ htilde θ φ') φ)
        (P.g * deriv (fun φ' ↦ Htilde θ φ') φ), ← mul_sub, h]; ring

/-- Cross-derivative meridional compatibility on the sphere: for any $C^2$ geostrophic state
$(\eta, u_\theta, u_\varphi)$, Schwarz symmetry $\partial_\theta\partial_\varphi \eta =
\partial_\varphi\partial_\theta \eta$ together with latitude-dependent Coriolis parameter
$f(\varphi) = 2\Omega\sin\varphi$ forces
$\Omega \cos^2\varphi \, u_\varphi(\theta, \varphi) = 0$. -/
theorem sphericalGeostrophic_meridional_compatibility (P : SphericalParams)
    (η uθ uφ : ℝ → ℝ → ℝ) (hbal : IsSphericalGeostrophicBalance P η uθ uφ)
    (θ φ : ℝ) (hη : ContDiffAt ℝ 2 (Function.uncurry η) (θ, φ))
    (huθ : DifferentiableAt ℝ (fun s ↦ uθ s φ) θ)
    (huφ : DifferentiableAt ℝ (uφ θ) φ) :
    P.Ω * sigmaCoord φ ^ 2 * uφ θ φ = 0 := by
  let f : ℝ × ℝ → ℝ := Function.uncurry η
  obtain ⟨u, hu, hcont⟩ := hη.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, hv⟩
  have hdiff_v : ∀ y ∈ v, DifferentiableAt ℝ f y := fun y hy ↦
    ((hcont.mono vu y hy).contDiffAt (v_open.mem_nhds hy)).differentiableAt two_ne_zero
  have hpt : ∀ t', deriv (fun s' ↦ η s' t') θ =
      (P.R / P.g) * (coriolisParam P.Ω t' * sigmaCoord t' * uφ θ t') := by
    intro t'; have h2 := (hbal θ t').2.1; field_simp [P.g_ne_zero]; linarith
  have hps : ∀ s', deriv (fun t' ↦ η s' t') φ = -(P.R / P.g) * coriolisParam P.Ω φ * uθ s' φ :=
    fun s' ↦ by have h3 := (hbal s' φ).2.2; field_simp [P.g_ne_zero]; linarith
  have hev_t : (fun t' ↦ deriv (fun s' ↦ η s' t') θ) =ᶠ[nhds φ]
      (fun t' ↦ fderiv ℝ f (θ, t') (1, 0)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (v_open.mem_nhds hv)] with t' ht'
    exact ((hdiff_v (θ, t') ht').hasFDerivAt.comp_hasDerivAt θ
      (HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ t'))).deriv
  have hev_s : (fun s' ↦ deriv (fun t' ↦ η s' t') φ) =ᶠ[nhds θ]
      (fun s' ↦ fderiv ℝ f (s', φ) (0, 1)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (v_open.mem_nhds hv)] with s' hs'
    exact ((hdiff_v (s', φ) hs').hasFDerivAt.comp_hasDerivAt φ
      (HasDerivAt.prodMk (hasDerivAt_const φ s') (hasDerivAt_id φ))).deriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (θ, φ) :=
    (hη.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hd_t : deriv (fun t' ↦ deriv (fun s' ↦ η s' t') θ) φ =
      fderiv ℝ (fderiv ℝ f) (θ, φ) (0, 1) (1, 0) := by
    rw [hev_t.deriv_eq]
    simpa [Function.comp_def] using
      ((hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (θ, φ))).comp_hasDerivAt φ
        (HasDerivAt.prodMk (hasDerivAt_const φ θ) (hasDerivAt_id φ))).deriv
  have hd_s : deriv (fun s' ↦ deriv (fun t' ↦ η s' t') φ) θ =
      fderiv ℝ (fderiv ℝ f) (θ, φ) (1, 0) (0, 1) := by
    rw [hev_s.deriv_eq]
    simpa [Function.comp_def] using
      ((hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (θ, φ))).comp_hasDerivAt θ
        (HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ φ))).deriv
  have hsymm : deriv (fun t' ↦ deriv (fun s' ↦ η s' t') θ) φ =
      deriv (fun s' ↦ deriv (fun t' ↦ η s' t') φ) θ := by
    rw [hd_t, hd_s]
    exact hη.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le (0, 1) (1, 0)
  have hcor_diff : DifferentiableAt ℝ (coriolisParam P.Ω) φ := Real.differentiableAt_sin.const_mul _
  have hsuφ_diff : DifferentiableAt ℝ (fun t' ↦ sigmaCoord t' * uφ θ t') φ :=
    Real.differentiableAt_cos.mul huφ
  have h_lhs : deriv (fun t' ↦ deriv (fun s' ↦ η s' t') θ) φ = (P.R / P.g) *
      (2 * P.Ω * sigmaCoord φ ^ 2 * uφ θ φ +
        coriolisParam P.Ω φ * deriv (fun t' ↦ sigmaCoord t' * uφ θ t') φ) := by
    rw [show (fun t' ↦ deriv (fun s' ↦ η s' t') θ) =
      (fun t' ↦ (P.R / P.g) * (coriolisParam P.Ω t' * (sigmaCoord t' * uφ θ t'))) by
      ext t'; rw [hpt t']; ring, deriv_const_mul _ (hcor_diff.fun_mul hsuφ_diff),
      deriv_fun_mul hcor_diff hsuφ_diff, deriv_coriolisParam]; ring
  have h_rhs : deriv (fun s' ↦ deriv (fun t' ↦ η s' t') φ) θ =
      -(P.R / P.g) * coriolisParam P.Ω φ * deriv (fun s' ↦ uθ s' φ) θ := by
    rw [show (fun s' ↦ deriv (fun t' ↦ η s' t') φ) =
      (fun s' ↦ (-(P.R / P.g) * coriolisParam P.Ω φ) * uθ s' φ) by ext s'; rw [hps s'],
      deriv_const_mul _ huθ]
  exact (mul_eq_zero.mp (by
    rw [show 2 * (P.R / P.g) * (P.Ω * sigmaCoord φ ^ 2 * uφ θ φ) =
      deriv (fun t' ↦ deriv (fun s' ↦ η s' t') θ) φ -
        deriv (fun s' ↦ deriv (fun t' ↦ η s' t') φ) θ - (P.R / P.g) * coriolisParam P.Ω φ *
          (deriv (fun s' ↦ uθ s' φ) θ + deriv (fun t' ↦ sigmaCoord t' * uφ θ t') φ) by
      rw [h_lhs, h_rhs]; ring, hsymm, (hbal θ φ).1]; ring :
      2 * (P.R / P.g) * (P.Ω * sigmaCoord φ ^ 2 * uφ θ φ) = 0)).resolve_left
    (mul_ne_zero two_ne_zero (div_ne_zero P.R_ne_zero P.g_ne_zero))

/-- Any $C^2$ rotating spherical geostrophic equilibrium ($\Omega \neq 0$) has vanishing
meridional velocity $u_\varphi(\theta, \varphi) = 0$ away from the poles ($\cos\varphi \neq 0$). -/
theorem sphericalGeostrophic_meridional_eq_zero (P : SphericalParams)
    (hΩ : P.Ω ≠ 0) (η uθ uφ : ℝ → ℝ → ℝ) (hbal : IsSphericalGeostrophicBalance P η uθ uφ)
    (θ φ : ℝ) (hcos : sigmaCoord φ ≠ 0) (hη : ContDiffAt ℝ 2 (Function.uncurry η) (θ, φ))
    (huθ : DifferentiableAt ℝ (fun s ↦ uθ s φ) θ)
    (huφ : DifferentiableAt ℝ (uφ θ) φ) :
    uφ θ φ = 0 :=
  (mul_eq_zero.mp (sphericalGeostrophic_meridional_compatibility P η uθ uφ hbal θ φ hη huθ huφ)
    ).resolve_left (mul_ne_zero hΩ (pow_ne_zero 2 hcos))

/-- A nontrivial steady zonal geostrophic equilibrium on the sphere ($u_\theta = u_0 \neq 0$,
$u_\varphi = 0$, $\eta(\theta, \varphi) = \frac{2 R \Omega u_0}{g} \cos\varphi$, flat zero
topography $H = 0$, $h = \eta > 0$, $p^a = 0$) satisfies `IsSphericalGeostrophicBalance`
everywhere, yet fails to be a steady solution of the full nonlinear dimensional spherical
shallow-water system: at $\varphi = \pi/4$, the meridional momentum residual equals
$h(\pi/4) u_0^2 \sin(\pi/4) / R \neq 0$. -/
theorem sphericalGeostrophic_not_steady_nonlinear (P : SphericalParams) (u0 : ℝ)
    (hpos : 0 < P.Ω * u0) :
    let h : ℝ → ℝ := fun φ ↦ (P.R * 2 * P.Ω * u0 / P.g) * Real.cos φ
    let η : ℝ → ℝ → ℝ := fun _ φ ↦ h φ
    let uθ : ℝ → ℝ → ℝ := fun _ _ ↦ u0
    let uφ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let hσ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ ↦ h φ * sigmaCoord φ
    let Qθ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ ↦ h φ * sigmaCoord φ * u0
    let Qφ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let pa : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    IsSphericalGeostrophicBalance P η uθ uφ ∧
      0 < h (Real.pi / 4) ∧
      (∀ t θ, dimScalarResidual P hσ Qθ Qφ hσ pa t θ (Real.pi / 4) 2 =
        h (Real.pi / 4) * u0 ^ 2 * Real.sin (Real.pi / 4) / P.R) ∧
      (∀ t θ, dimScalarResidual P hσ Qθ Qφ hσ pa t θ (Real.pi / 4) 2 ≠ 0) ∧
      ¬ IsDimScalarSphericalSWESolution P hσ Qθ Qφ hσ pa := by
  intro h η uθ uφ hσ Qθ Qφ pa
  have hu0 : u0 ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hbal : IsSphericalGeostrophicBalance P η uθ uφ := by
    intro θ φ
    rw [isSphericalGeostrophicBalanceAt_def]
    have hd_ηφ : deriv (fun φ' ↦ η θ φ') φ = -(P.R * 2 * P.Ω * u0 / P.g) * Real.sin φ := by
      have hd := ((Real.hasDerivAt_cos φ).const_mul (P.R * 2 * P.Ω * u0 / P.g)).deriv
      simp only [η, h, neg_mul, mul_neg] at hd ⊢; exact hd
    refine ⟨by simp [uθ, uφ], by simp [η, h, uφ], ?_⟩
    rw [hd_ηφ, coriolisParam_def]; dsimp only [uθ]; field_simp [P.g_ne_zero]
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hh_pos : 0 < h (Real.pi / 4) := by
    dsimp only [h]; rw [show P.R * 2 * P.Ω * u0 = 2 * P.R * (P.Ω * u0) by ring]
    exact mul_pos (div_pos (mul_pos (mul_pos two_pos P.hR) hpos) P.hg) hcos_pos
  have hres2 : ∀ t θ, dimScalarResidual P hσ Qθ Qφ hσ pa t θ (Real.pi / 4) 2 =
      h (Real.pi / 4) * u0 ^ 2 * Real.sin (Real.pi / 4) / P.R := by
    intro t θ
    set φ₀ := Real.pi / 4
    have hcos_d : HasDerivAt sigmaCoord (-Real.sin φ₀) φ₀ := Real.hasDerivAt_cos φ₀
    have hd_η : deriv (fun φ' ↦ hσ t θ φ') φ₀ =
        -2 * (P.R * 2 * P.Ω * u0 / P.g) * sigmaCoord φ₀ * Real.sin φ₀ := by
      have hd := ((hcos_d.const_mul (P.R * 2 * P.Ω * u0 / P.g)).fun_mul hcos_d).deriv
      change deriv (fun φ' ↦ (P.R * 2 * P.Ω * u0 / P.g) * sigmaCoord φ' * sigmaCoord φ') φ₀ = _
      rw [hd]; ring
    simp only [dimScalarResidual, Qφ, pa, mul_zero, zero_mul, zero_div, zero_pow two_ne_zero,
      deriv_const, hd_η, deriv_sigmaCoord, coriolisParam_def]
    dsimp; dsimp only [hσ, Qθ, h, sigmaCoord]
    field_simp [P.g_ne_zero, P.R_ne_zero, hcos_pos.ne']; ring
  have hres2_ne : ∀ t θ, dimScalarResidual P hσ Qθ Qφ hσ pa t θ (Real.pi / 4) 2 ≠ 0 := fun t θ ↦ by
    rw [hres2 t θ]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hh_pos.ne' (pow_ne_zero 2 hu0)) hsin_pos.ne') P.R_ne_zero
  exact ⟨hbal, hh_pos, hres2, hres2_ne, fun hsol ↦ hres2_ne 0 0
    (congrFun (hsol 0 0 (Real.pi / 4) hcos_pos.ne' (mul_ne_zero hh_pos.ne' hcos_pos.ne')) 2)⟩

end LinearizationAndGeostrophic

end Papers.arxiv_2510_16002
