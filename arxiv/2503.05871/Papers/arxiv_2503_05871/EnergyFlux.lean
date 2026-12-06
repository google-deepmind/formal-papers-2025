module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v1), https://arxiv.org/abs/2503.05871v1, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_05871.EnergyAndCharge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperboloidal Hamiltonian, Local Conservation, and Energy Flux

This module formalizes the $2 \times 2$ non-normal hyperboloidal Hamiltonian operator
$\mathcal{H}$, the radial $U(1)$ charge flux $J_z^{\mathrm{dens}} = \sqrt{-g} J^z$
and energy Poynting flux $S_E$, their pole-free regular continuations across $[0, 1]$ along any
subextremal Cauchy horizon root ($\mu^2 < 12$), the pointwise and integrated charge and energy
balance identities, and an explicit closed-form smooth counterexample
disproving the unshifted integration-by-parts claim in Line 2 of `\label{eq:Epsi_flux}`, all
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05871.hamiltonianL1Action`,
  `Papers.arxiv_2503_05871.hamiltonianL2Action`,
  `Papers.arxiv_2503_05871.hamiltonianAction`: the $\mathbb{C}$-linear hyperboloidal Hamiltonian
  operator $\mathcal{H}$.
- `Papers.arxiv_2503_05871.chargeFluxDensity`,
  `Papers.arxiv_2503_05871.chargeFluxRegular`,
  `Papers.arxiv_2503_05871.energyPoyntingFlux`,
  `Papers.arxiv_2503_05871.energyPoyntingFluxRegular`,
  `Papers.arxiv_2503_05871.canonicalEnergyPoyntingFlux`,
  `Papers.arxiv_2503_05871.canonicalEnergyPoyntingFluxRegular`: charge and energy Poynting fluxes
  with pole-free regular continuations across $z \in [0, 1]$ and endpoint values at $z = 0, 1$.
- `Papers.arxiv_2503_05871.hasDerivAt_chargeFluxRegular`,
  `Papers.arxiv_2503_05871.hasDerivAt_energyPoyntingFluxRegular`,
  `Papers.arxiv_2503_05871.hasDerivAt_canonicalEnergyPoyntingFluxRegular`: pointwise conservation
  laws on $(0, 1)$ for solutions of `\label{eq:Hamiltonian}`.
- `Papers.arxiv_2503_05871.hasDerivAt_scalarCharge`,
  `Papers.arxiv_2503_05871.hasDerivAt_scalarEnergy`,
  `Papers.arxiv_2503_05871.hasDerivAt_canonicalScalarEnergy`: parametric time-differentiation
  and integrated flux theorems for $Q_\psi$, $E_\psi$, and $\tilde{E}_\psi$.
- `Papers.arxiv_2503_05871.unshifted_energy_flux_counterexample`: closed-form solution at
  $\mu = \sqrt{7/2}, z_c = 2, q = 1, \vec{k}^2 = 0$ disproving Line 2 of `\label{eq:Epsi_flux}`
  for unshifted $E_\psi$.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v1`), Sections 3.2, 3.3, and 4:
  - `\label{eq:Hamiltonian}`: `hamiltonianL1Action`, `hamiltonianL2Action`, `hamiltonianAction`.
  - `\label{Epsicons}`, `\label{eq:Epsi_flux}`: `chargeFluxDensity`, `energyPoyntingFlux`,
    `canonicalEnergyPoyntingFlux`, `hasDerivAt_scalarCharge`, `hasDerivAt_scalarEnergy`,
    `hasDerivAt_canonicalScalarEnergy`.

## Formalization Notes

See `README.md#formalization-notes` regarding Line 2 of `\label{eq:Epsi_flux}`: integrating
$\int_0^1 J_z^{\mathrm{dens}}\, dz$ by parts via $\partial_z J_z^{\mathrm{dens}} =
\partial_\tau \rho_Q$ yields $\partial_\tau Q_\psi - \partial_\tau \int_0^1 z \rho_Q\, dz$
rather than $\partial_\tau Q_\psi$, so Line 2 holds for $\tilde{E}_\psi$ (`canonicalScalarEnergy`)
and fails for unshifted $E_\psi$ (`unshifted_energy_flux_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral

/-! ### Hyperboloidal Hamiltonian Operator and Linearity -/

/-- Action of the differential operator $\mathcal{L}_1$ on a scalar
profile $\chi(z)$ with first and second radial derivatives $\chi_z, \chi_{zz}$:
$\mathcal{L}_1 \chi = \frac{-i}{-1 + z^4 \tilde{f}^2 h'^2} [q^2 (-1 + z)^2 \mu^2 \chi + 2 z^2
\tilde{f}^2 \chi + \tilde{f}(2 - \vec{k}^2 z^2 + 2 z^3 \tilde{f}') \chi + z^3 \tilde{f}(z
\tilde{f}' \chi_z + \tilde{f}(4 \chi_z + z \chi_{zz}))]$. -/
def hamiltonianL1Action (μ q kSq z ft dft hp : ℝ) (χ χ_z χ_zz : ℂ) : ℂ :=
  let denom : ℂ := ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2) : ℝ)
  (-Complex.I / denom) *
    (((q ^ 2 * (-1 + z) ^ 2 * μ ^ 2 + 2 * z ^ 2 * ft ^ 2 +
      ft * (2 - kSq * z ^ 2 + 2 * z ^ 3 * dft)) : ℝ) * χ +
      ((z ^ 3 * ft) : ℝ) * (((z * dft) : ℝ) * χ_z + (ft : ℝ) * ((4 : ℂ) * χ_z + (z : ℝ) * χ_zz)))

theorem hamiltonianL1Action_def (μ q kSq z ft dft hp : ℝ) (χ χ_z χ_zz : ℂ) :
    hamiltonianL1Action μ q kSq z ft dft hp χ χ_z χ_zz =
      (-Complex.I / ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ)) *
        (((q ^ 2 * (-1 + z) ^ 2 * μ ^ 2 + 2 * z ^ 2 * ft ^ 2 +
          ft * (2 - kSq * z ^ 2 + 2 * z ^ 3 * dft)) : ℝ) * χ +
          ((z ^ 3 * ft) : ℝ) *
            (((z * dft) : ℝ) * χ_z + (ft : ℝ) * ((4 : ℂ) * χ_z + (z : ℝ) * χ_zz))) := by
  unfold hamiltonianL1Action; rfl

/-- Action of the differential operator $\mathcal{L}_2$ on a time
derivative profile $\pi = \partial_\tau \chi$ with radial derivative $\pi_z$:
$\mathcal{L}_2 \pi = \frac{-i}{-1 + z^4 \tilde{f}^2 h'^2} [-2 i q (-1 + z) \mu \pi + z^4 \tilde{f}
\tilde{f}' h' \pi + z^3 \tilde{f}^2 (4 h' + z h'') \pi + 2 z^4 \tilde{f}^2 h' \pi_z]$. -/
def hamiltonianL2Action (μ q z ft dft hp hpp : ℝ) (π π_z : ℂ) : ℂ :=
  let denom : ℂ := ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2) : ℝ)
  (-Complex.I / denom) *
    (-2 * Complex.I * ((q * (-1 + z) * μ) : ℝ) * π +
      ((z ^ 4 * ft * dft * hp + z ^ 3 * ft ^ 2 * (4 * hp + z * hpp)) : ℝ) * π +
      ((2 * z ^ 4 * ft ^ 2 * hp) : ℝ) * π_z)

theorem hamiltonianL2Action_def (μ q z ft dft hp hpp : ℝ) (π π_z : ℂ) :
    hamiltonianL2Action μ q z ft dft hp hpp π π_z =
      (-Complex.I / ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ)) *
        (-2 * Complex.I * ((q * (-1 + z) * μ) : ℝ) * π +
          ((z ^ 4 * ft * dft * hp + z ^ 3 * ft ^ 2 * (4 * hp + z * hpp)) : ℝ) * π +
          ((2 * z ^ 4 * ft ^ 2 * hp) : ℝ) * π_z) := by
  unfold hamiltonianL2Action; rfl

/-- Action of the $2 \times 2$ non-normal Hamiltonian operator
$\mathcal{H} = \begin{pmatrix} 0 & i \\ \mathcal{L}_1 & \mathcal{L}_2 \end{pmatrix}$
on $(\chi, \pi)^T$. -/
def hamiltonianAction (μ q kSq z ft dft hp hpp : ℝ) (χ χ_z χ_zz π π_z : ℂ) : ℂ × ℂ :=
  (Complex.I * π,
    hamiltonianL1Action μ q kSq z ft dft hp χ χ_z χ_zz +
      hamiltonianL2Action μ q z ft dft hp hpp π π_z)

theorem hamiltonianAction_def (μ q kSq z ft dft hp hpp : ℝ) (χ χ_z χ_zz π π_z : ℂ) :
    hamiltonianAction μ q kSq z ft dft hp hpp χ χ_z χ_zz π π_z =
      (Complex.I * π,
        hamiltonianL1Action μ q kSq z ft dft hp χ χ_z χ_zz +
          hamiltonianL2Action μ q z ft dft hp hpp π π_z) := by
  unfold hamiltonianAction; rfl

/-- Complex homogeneity of `hamiltonianL1Action`. -/
theorem hamiltonianL1Action_smul (μ q kSq z ft dft hp : ℝ) (c χ χ_z χ_zz : ℂ) :
    hamiltonianL1Action μ q kSq z ft dft hp (c * χ) (c * χ_z) (c * χ_zz) =
      c * hamiltonianL1Action μ q kSq z ft dft hp χ χ_z χ_zz := by
  rw [hamiltonianL1Action_def, hamiltonianL1Action_def]; ring

/-- Additivity of `hamiltonianL1Action`. -/
theorem hamiltonianL1Action_add (μ q kSq z ft dft hp : ℝ)
    (χ₁ χ₂ χ_z₁ χ_z₂ χ_zz₁ χ_zz₂ : ℂ) :
    hamiltonianL1Action μ q kSq z ft dft hp (χ₁ + χ₂) (χ_z₁ + χ_z₂) (χ_zz₁ + χ_zz₂) =
      hamiltonianL1Action μ q kSq z ft dft hp χ₁ χ_z₁ χ_zz₁ +
        hamiltonianL1Action μ q kSq z ft dft hp χ₂ χ_z₂ χ_zz₂ := by
  rw [hamiltonianL1Action_def, hamiltonianL1Action_def, hamiltonianL1Action_def]; ring

/-- Complex homogeneity of `hamiltonianL2Action`. -/
theorem hamiltonianL2Action_smul (μ q z ft dft hp hpp : ℝ) (c π π_z : ℂ) :
    hamiltonianL2Action μ q z ft dft hp hpp (c * π) (c * π_z) =
      c * hamiltonianL2Action μ q z ft dft hp hpp π π_z := by
  rw [hamiltonianL2Action_def, hamiltonianL2Action_def]; ring

/-- Additivity of `hamiltonianL2Action`. -/
theorem hamiltonianL2Action_add (μ q z ft dft hp hpp : ℝ) (π₁ π₂ π_z₁ π_z₂ : ℂ) :
    hamiltonianL2Action μ q z ft dft hp hpp (π₁ + π₂) (π_z₁ + π_z₂) =
      hamiltonianL2Action μ q z ft dft hp hpp π₁ π_z₁ +
        hamiltonianL2Action μ q z ft dft hp hpp π₂ π_z₂ := by
  rw [hamiltonianL2Action_def, hamiltonianL2Action_def, hamiltonianL2Action_def]; ring

/-- Complex homogeneity of `hamiltonianAction`. -/
theorem hamiltonianAction_smul (μ q kSq z ft dft hp hpp : ℝ) (c χ χ_z χ_zz π π_z : ℂ) :
    hamiltonianAction μ q kSq z ft dft hp hpp
        (c * χ) (c * χ_z) (c * χ_zz) (c * π) (c * π_z) =
      c • hamiltonianAction μ q kSq z ft dft hp hpp χ χ_z χ_zz π π_z := by
  ext
  · simp [hamiltonianAction_def]; ring
  · simp [hamiltonianAction_def, hamiltonianL1Action_smul, hamiltonianL2Action_smul]; ring

/-- Additivity of `hamiltonianAction`. -/
theorem hamiltonianAction_add (μ q kSq z ft dft hp hpp : ℝ)
    (χ₁ χ₂ χ_z₁ χ_z₂ χ_zz₁ χ_zz₂ π₁ π₂ π_z₁ π_z₂ : ℂ) :
    hamiltonianAction μ q kSq z ft dft hp hpp
        (χ₁ + χ₂) (χ_z₁ + χ_z₂) (χ_zz₁ + χ_zz₂) (π₁ + π₂) (π_z₁ + π_z₂) =
      hamiltonianAction μ q kSq z ft dft hp hpp χ₁ χ_z₁ χ_zz₁ π₁ π_z₁ +
        hamiltonianAction μ q kSq z ft dft hp hpp χ₂ χ_z₂ χ_zz₂ π₂ π_z₂ := by
  ext
  · simp [hamiltonianAction_def]; ring
  · simp [hamiltonianAction_def, hamiltonianL1Action_add, hamiltonianL2Action_add]; ring

/-! ### Charge and Energy Poynting Fluxes and Pole-Free Continuations -/

/-- Radial $U(1)$ charge flux density $J_z^{\mathrm{dens}} = \sqrt{-g} J^z$ for a single plane-wave
mode $\psi = z^2 \chi e^{i\vec{k}\cdot\vec{x}}$:
$J_z^{\mathrm{dens}} = 2 q z^4 \tilde{f} h' \mathrm{Re}(i \overline{\chi} \pi) +
2 q z^4 \tilde{f} \mathrm{Re}(i \overline{\chi} \chi_z)$. -/
def chargeFluxDensity (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  2 * q * z ^ 4 * hyperboloidalBlackening μ z * hp * (Complex.I * starRingEnd ℂ χ * π).re +
    2 * q * z ^ 4 * hyperboloidalBlackening μ z * (Complex.I * starRingEnd ℂ χ * χ_z).re

theorem chargeFluxDensity_def (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    chargeFluxDensity μ q hp χ χ_z π z =
      2 * q * z ^ 4 * hyperboloidalBlackening μ z * hp * (Complex.I * starRingEnd ℂ χ * π).re +
        2 * q * z ^ 4 * hyperboloidalBlackening μ z * (Complex.I * starRingEnd ℂ χ * χ_z).re := by
  unfold chargeFluxDensity; rfl

/-- Pole-free regular continuation $J_z^{\mathrm{reg}}$ of `chargeFluxDensity` on $[0, 1]$ along a
Cauchy horizon root $z_c$, using $z^2 \tilde{f} h' = \gamma$ and $z^4 \tilde{f} =
p_{E,\mathrm{reg}}$. -/
def chargeFluxRegular (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  2 * q * z ^ 2 * hyperboloidalShiftPoly zc z * (Complex.I * starRingEnd ℂ χ * π).re +
    2 * q * pERegular μ z * (Complex.I * starRingEnd ℂ χ * χ_z).re

theorem chargeFluxRegular_def (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    chargeFluxRegular μ q zc χ χ_z π z =
      2 * q * z ^ 2 * hyperboloidalShiftPoly zc z * (Complex.I * starRingEnd ℂ χ * π).re +
        2 * q * pERegular μ z * (Complex.I * starRingEnd ℂ χ * χ_z).re := by
  unfold chargeFluxRegular; rfl

/-- Agreement of `chargeFluxDensity` and `chargeFluxRegular` on $(0, 1)$ along a subextremal
Cauchy horizon root ($\mu^2 < 12$). -/
theorem chargeFluxDensity_eq_regular {μ q zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (χ χ_z π : ℂ) :
    chargeFluxDensity μ q (hyperboloidalHeightDeriv μ zc z) χ χ_z π z =
      chargeFluxRegular μ q zc χ χ_z π z := by
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hp : z ^ 4 * hyperboloidalBlackening μ z = pERegular μ z := by
    rw [← pE_eq_mul_hyperboloidalBlackening μ hz0.ne', pE_eq_pERegular]
  rw [chargeFluxDensity_def, chargeFluxRegular_def]
  linear_combination 2 * q * z ^ 2 * (Complex.I * starRingEnd ℂ χ * π).re * hgam +
    2 * q * (Complex.I * starRingEnd ℂ χ * χ_z).re * hp

@[simp]
theorem chargeFluxRegular_zero (μ q zc : ℝ) (χ χ_z π : ℂ) :
    chargeFluxRegular μ q zc χ χ_z π 0 = 0 := by
  rw [chargeFluxRegular_def, pERegular_def]; ring

private lemma hyperboloidalShiftPoly_one_all (zc : ℝ) : hyperboloidalShiftPoly zc 1 = -1 := by
  rw [hyperboloidalShiftPoly_def]
  have hd1 : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by nlinarith [sq_nonneg (3 * zc + 1)]
  have hd2 : zc ^ 2 + 2 * zc + 3 ≠ 0 := by nlinarith [sq_nonneg (zc + 1)]
  rw [div_eq_iff (mul_ne_zero hd1 hd2)]; ring

@[simp]
theorem chargeFluxRegular_one (μ q zc : ℝ) (χ χ_z π : ℂ) :
    chargeFluxRegular μ q zc χ χ_z π 1 = -2 * q * (Complex.I * starRingEnd ℂ χ * π).re := by
  rw [chargeFluxRegular_def, hyperboloidalShiftPoly_one_all, pERegular_def]; ring

/-- Scalar energy Poynting flux
$S_E = \mu (1 - z) J_z^{\mathrm{dens}} + 2 z^4 \tilde{f} h' |\pi|^2 +
z^4 \tilde{f} (\pi \overline{\chi}_z + \overline{\pi} \chi_z)$ after removing the boundary term
$\partial_z (2 z^3 \tilde{p}_E |\chi|^2)$ from `\label{energyintegral}`. -/
def energyPoyntingFlux (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  μ * (1 - z) * chargeFluxDensity μ q hp χ χ_z π z +
    2 * z ^ 4 * hyperboloidalBlackening μ z * hp * Complex.normSq π +
    z ^ 4 * hyperboloidalBlackening μ z * (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re

theorem energyPoyntingFlux_def (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    energyPoyntingFlux μ q hp χ χ_z π z =
      μ * (1 - z) * chargeFluxDensity μ q hp χ χ_z π z +
        2 * z ^ 4 * hyperboloidalBlackening μ z * hp * Complex.normSq π +
        z ^ 4 * hyperboloidalBlackening μ z * (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re :=
  by unfold energyPoyntingFlux; rfl

/-- Pole-free regular continuation $S_E^{\mathrm{reg}}$ of `energyPoyntingFlux` on $[0, 1]$ along
a Cauchy horizon root $z_c$. -/
def energyPoyntingFluxRegular (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  μ * (1 - z) * chargeFluxRegular μ q zc χ χ_z π z +
    2 * z ^ 2 * hyperboloidalShiftPoly zc z * Complex.normSq π +
    pERegular μ z * (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re

theorem energyPoyntingFluxRegular_def (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    energyPoyntingFluxRegular μ q zc χ χ_z π z =
      μ * (1 - z) * chargeFluxRegular μ q zc χ χ_z π z +
        2 * z ^ 2 * hyperboloidalShiftPoly zc z * Complex.normSq π +
        pERegular μ z * (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re := by
  unfold energyPoyntingFluxRegular; rfl

/-- Agreement of `energyPoyntingFlux` and `energyPoyntingFluxRegular` on $(0, 1)$ along a
subextremal Cauchy horizon root ($\mu^2 < 12$). -/
theorem energyPoyntingFlux_eq_regular {μ q zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (χ χ_z π : ℂ) :
    energyPoyntingFlux μ q (hyperboloidalHeightDeriv μ zc z) χ χ_z π z =
      energyPoyntingFluxRegular μ q zc χ χ_z π z := by
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hp : z ^ 4 * hyperboloidalBlackening μ z = pERegular μ z := by
    rw [← pE_eq_mul_hyperboloidalBlackening μ hz0.ne', pE_eq_pERegular]
  have hJ := chargeFluxDensity_eq_regular (q := q) hμ12 hroot hz0 hz1 χ χ_z π
  rw [energyPoyntingFlux_def, energyPoyntingFluxRegular_def]
  linear_combination μ * (1 - z) * hJ + 2 * z ^ 2 * Complex.normSq π * hgam +
    (π * starRingEnd ℂ χ_z + starRingEnd ℂ π * χ_z).re * hp

@[simp]
theorem energyPoyntingFluxRegular_zero (μ q zc : ℝ) (χ χ_z π : ℂ) :
    energyPoyntingFluxRegular μ q zc χ χ_z π 0 = 0 := by
  rw [energyPoyntingFluxRegular_def, chargeFluxRegular_zero, pERegular_def]; ring

@[simp]
theorem energyPoyntingFluxRegular_one (μ q zc : ℝ) (χ χ_z π : ℂ) :
    energyPoyntingFluxRegular μ q zc χ χ_z π 1 = -2 * Complex.normSq π := by
  rw [energyPoyntingFluxRegular_def, hyperboloidalShiftPoly_one_all, pERegular_def]; ring

/-- Canonical boundary-gauge Poynting flux $\tilde{S}_E = S_E + \mu z J_z^{\mathrm{dens}}$. -/
def canonicalEnergyPoyntingFlux (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  energyPoyntingFlux μ q hp χ χ_z π z + μ * z * chargeFluxDensity μ q hp χ χ_z π z

theorem canonicalEnergyPoyntingFlux_def (μ q hp : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    canonicalEnergyPoyntingFlux μ q hp χ χ_z π z =
      energyPoyntingFlux μ q hp χ χ_z π z + μ * z * chargeFluxDensity μ q hp χ χ_z π z := by
  unfold canonicalEnergyPoyntingFlux; rfl

/-- Pole-free regular continuation $\tilde{S}_E^{\mathrm{reg}} = S_E^{\mathrm{reg}} +
\mu z J_z^{\mathrm{reg}}$ on $[0, 1]$ along a Cauchy horizon root $z_c$. -/
def canonicalEnergyPoyntingFluxRegular (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  energyPoyntingFluxRegular μ q zc χ χ_z π z + μ * z * chargeFluxRegular μ q zc χ χ_z π z

theorem canonicalEnergyPoyntingFluxRegular_def (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    canonicalEnergyPoyntingFluxRegular μ q zc χ χ_z π z =
      energyPoyntingFluxRegular μ q zc χ χ_z π z +
        μ * z * chargeFluxRegular μ q zc χ χ_z π z := by
  unfold canonicalEnergyPoyntingFluxRegular; rfl

/-- Agreement of `canonicalEnergyPoyntingFlux` and `canonicalEnergyPoyntingFluxRegular` on
$(0, 1)$ along a subextremal Cauchy horizon root ($\mu^2 < 12$). -/
theorem canonicalEnergyPoyntingFlux_eq_regular {μ q zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (χ χ_z π : ℂ) :
    canonicalEnergyPoyntingFlux μ q (hyperboloidalHeightDeriv μ zc z) χ χ_z π z =
      canonicalEnergyPoyntingFluxRegular μ q zc χ χ_z π z := by
  rw [canonicalEnergyPoyntingFlux_def, canonicalEnergyPoyntingFluxRegular_def,
    energyPoyntingFlux_eq_regular hμ12 hroot hz0 hz1,
    chargeFluxDensity_eq_regular hμ12 hroot hz0 hz1]

@[simp]
theorem canonicalEnergyPoyntingFluxRegular_zero (μ q zc : ℝ) (χ χ_z π : ℂ) :
    canonicalEnergyPoyntingFluxRegular μ q zc χ χ_z π 0 = 0 := by
  rw [canonicalEnergyPoyntingFluxRegular_def, energyPoyntingFluxRegular_zero,
    chargeFluxRegular_zero]; ring

theorem canonicalEnergyPoyntingFluxRegular_one (μ q zc : ℝ) (χ χ_z π : ℂ) :
    canonicalEnergyPoyntingFluxRegular μ q zc χ χ_z π 1 =
      -2 * Complex.normSq π + μ * chargeFluxRegular μ q zc χ χ_z π 1 := by
  rw [canonicalEnergyPoyntingFluxRegular_def, energyPoyntingFluxRegular_one]; ring

/-! ### Pointwise Local Conservation Identities on $(0, 1)$ -/

/-- Instantaneous time-derivative density $\partial_\tau \rho_{Q,\mathrm{reg}}$ expressed
explicitly in terms of $(\chi, \chi_z, \pi, \pi_z, \pi_t)$. -/
def dtChargeRegular (μ q zc : ℝ) (χ χ_z π π_z π_t : ℂ) (z : ℝ) : ℝ :=
  2 * ((Complex.I * ((q * wERegular μ zc z) : ℝ)) * (starRingEnd ℂ χ * π_t) +
    (-Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
      (starRingEnd ℂ π * χ_z + starRingEnd ℂ χ * π_z)).re +
    (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) * (2 * (starRingEnd ℂ χ * π).re)

theorem dtChargeRegular_def (μ q zc : ℝ) (χ χ_z π π_z π_t : ℂ) (z : ℝ) :
    dtChargeRegular μ q zc χ χ_z π π_z π_t z =
      2 * ((Complex.I * ((q * wERegular μ zc z) : ℝ)) * (starRingEnd ℂ χ * π_t) +
        (-Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
          (starRingEnd ℂ π * χ_z + starRingEnd ℂ χ * π_z)).re +
        (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) *
          (2 * (starRingEnd ℂ χ * π).re) := by
  unfold dtChargeRegular; rfl

/-- Instantaneous time-derivative density $\partial_\tau \rho_{E,\mathrm{reg}}$ expressed
explicitly in terms of $(\chi, \chi_z, \pi, \pi_z, \pi_t)$. -/
def dtEnergyRegular (μ q kSq zc : ℝ) (χ χ_z π π_z π_t : ℂ) (z : ℝ) : ℝ :=
  2 * wERegular μ zc z * (starRingEnd ℂ π * π_t).re +
    2 * pERegular μ z * (starRingEnd ℂ χ_z * π_z).re +
    2 * qERegular μ q kSq z * (starRingEnd ℂ χ * π).re +
    2 * ((Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) *
      (starRingEnd ℂ χ * π_t)).re +
    2 * ((-Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
      (starRingEnd ℂ π * χ_z + starRingEnd ℂ χ * π_z)).re

theorem dtEnergyRegular_def (μ q kSq zc : ℝ) (χ χ_z π π_z π_t : ℂ) (z : ℝ) :
    dtEnergyRegular μ q kSq zc χ χ_z π π_z π_t z =
      2 * wERegular μ zc z * (starRingEnd ℂ π * π_t).re +
        2 * pERegular μ z * (starRingEnd ℂ χ_z * π_z).re +
        2 * qERegular μ q kSq z * (starRingEnd ℂ χ * π).re +
        2 * ((Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) *
          (starRingEnd ℂ χ * π_t)).re +
        2 * ((-Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
          (starRingEnd ℂ π * χ_z + starRingEnd ℂ χ * π_z)).re := by
  unfold dtEnergyRegular; rfl

private lemma blackening_deriv_combo (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    4 * z ^ 3 * hyperboloidalBlackeningDeriv μ z + 4 * z ^ 2 * hyperboloidalBlackening μ z =
      3 * μ ^ 2 * z ^ 4 - 2 * μ ^ 2 * z ^ 3 - 8 * z ^ 3 - 4 := by
  rw [hyperboloidalBlackeningDeriv_def, hyperboloidalBlackening_eq_div μ hz]
  field_simp [hz]; ring

private lemma hasDerivAt_pERegular (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (pERegular μ)
      (z ^ 4 * hyperboloidalBlackeningDeriv μ z + 4 * z ^ 3 * hyperboloidalBlackening μ z) z := by
  have hfun : ∀ᶠ x in nhds z, pERegular μ x = x ^ 4 * hyperboloidalBlackening μ x := by
    filter_upwards [eventually_ne_nhds hz] with x hx
    rw [← pE_eq_pERegular, pE_eq_mul_hyperboloidalBlackening μ hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
  have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * z ^ 3) z :=
    (hasDerivAt_pow 4 z).congr_deriv (by norm_num)
  exact (hd4.fun_mul (hasDerivAt_hyperboloidalBlackening (μ := μ) hz)).congr_deriv (by ring)

private lemma hasDerivAt_mul_sq_shiftPoly {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * hyperboloidalShiftPoly zc x)
      (z ^ 4 * hyperboloidalBlackeningDeriv μ z * hyperboloidalHeightDeriv μ zc z +
        z ^ 3 * hyperboloidalBlackening μ z *
          (4 * hyperboloidalHeightDeriv μ zc z + z * hyperboloidalHeightSecondDeriv μ zc z)) z := by
  have hfun : ∀ᶠ x in nhds z,
      x ^ 2 * hyperboloidalShiftPoly zc x =
        x ^ 4 * hyperboloidalBlackening μ x * hyperboloidalHeightDeriv μ zc x := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩] with x hx
    linear_combination -(x ^ 2) *
      mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hx.1.ne' hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
  have hzc1 : 1 < zc := one_lt_of_isCauchyHorizonRoot hμ12 hroot
  have hκ : eventSurfaceGravity μ ≠ 0 := (eventSurfaceGravity_pos hμ12).ne'
  have hκc : cauchySurfaceGravity μ zc ≠ 0 :=
    (cauchySurfaceGravity_pos_of_isCauchyHorizonRoot hμ12 hroot).ne'
  have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * z ^ 3) z :=
    (hasDerivAt_pow 4 z).congr_deriv (by norm_num)
  exact ((hd4.fun_mul (hasDerivAt_hyperboloidalBlackening (μ := μ) hz0.ne')).fun_mul
    (hasDerivAt_hyperboloidalHeightDeriv hz1 (hz1.trans hzc1) hκ hκc)).congr_deriv (by ring)

private lemma wERegular_mul_pi_t_eq {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1)
    {χ χ_z χ_zz π π_z π_t : ℂ}
    (hpde : hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) χ χ_z χ_zz π π_z =
      (Complex.I * π, Complex.I * π_t)) :
    (wERegular μ zc z : ℂ) * π_t =
      (((μ ^ 2 * q ^ 2 * (1 - z) ^ 2 : ℝ) : ℂ) * χ +
          2 * Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * π) /
          (hyperboloidalBlackening μ z : ℂ) +
        (((3 / 2 * μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 - z ^ 2 * kSq : ℝ) : ℂ) * χ +
          ((z ^ 4 * hyperboloidalBlackeningDeriv μ z +
            4 * z ^ 3 * hyperboloidalBlackening μ z : ℝ) : ℂ) * χ_z +
          (pERegular μ z : ℂ) * χ_zz +
          ((z ^ 4 * hyperboloidalBlackeningDeriv μ z * hyperboloidalHeightDeriv μ zc z +
            z ^ 3 * hyperboloidalBlackening μ z *
              (4 * hyperboloidalHeightDeriv μ zc z +
                z * hyperboloidalHeightSecondDeriv μ zc z) : ℝ) : ℂ) * π +
          ((2 * z ^ 2 * hyperboloidalShiftPoly zc z : ℝ) : ℂ) * π_z) := by
  set ft := hyperboloidalBlackening μ z
  set dft := hyperboloidalBlackeningDeriv μ z
  set hp := hyperboloidalHeightDeriv μ zc z
  set hpp := hyperboloidalHeightSecondDeriv μ zc z
  have hf_pos : 0 < ft := hyperboloidalBlackening_pos hμ12.le hz0 hz1
  have hsl : z ^ 4 * ft ^ 2 * hp ^ 2 < 1 := hyperboloidal_spacelike_bound hμ12 hroot hz0 hz1
  have hden_ne : ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : -1 + z ^ 4 * ft ^ 2 * hp ^ 2 ≠ 0)
  have hf_neC : (ft : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hw : wERegular μ zc z = (1 - z ^ 4 * ft ^ 2 * hp ^ 2) / ft := by
    rw [← wE_eq_wERegular hμ12 hroot hz0 hz1, wE_eq_div_hyperboloidalBlackening hz0.ne' hf_pos.ne']
  have hgam : z ^ 2 * ft * hp = hyperboloidalShiftPoly zc z :=
    mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hp_reg : pERegular μ z = z ^ 4 * ft := by
    rw [← pE_eq_pERegular, pE_eq_mul_hyperboloidalBlackening μ hz0.ne']
  have hcomb : 2 * z ^ 2 * ft + 2 - kSq * z ^ 2 + 2 * z ^ 3 * dft =
      3 / 2 * μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 - z ^ 2 * kSq := by
    linear_combination 1 / 2 * blackening_deriv_combo μ hz0.ne'
  have hpde2 := congrArg Prod.snd hpde
  rw [hamiltonianAction_def, hamiltonianL1Action_def, hamiltonianL2Action_def] at hpde2
  dsimp only at hpde2
  have hI_pi : ((1 - z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) * π_t =
      Complex.I * ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) * (Complex.I * π_t) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hw, Complex.ofReal_div, div_mul_eq_mul_div, hI_pi, ← hpde2, hp_reg, ← hgam]
  have hcombC : (2 * (z : ℂ) ^ 2 * (ft : ℂ) + 2 - (kSq : ℂ) * (z : ℂ) ^ 2 +
      2 * (z : ℂ) ^ 3 * (dft : ℂ)) =
      3 / 2 * (μ : ℂ) ^ 2 * (z : ℂ) ^ 4 - ((μ : ℂ) ^ 2 + 4) * (z : ℂ) ^ 3 -
        (z : ℂ) ^ 2 * (kSq : ℂ) := by
    calc
      (2 * (z : ℂ) ^ 2 * (ft : ℂ) + 2 - (kSq : ℂ) * (z : ℂ) ^ 2 +
          2 * (z : ℂ) ^ 3 * (dft : ℂ)) =
          ((2 * z ^ 2 * ft + 2 - kSq * z ^ 2 + 2 * z ^ 3 * dft : ℝ) : ℂ) := by
        push_cast; ring
      _ = ((3 / 2 * μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 - z ^ 2 * kSq : ℝ) : ℂ) := by
        rw [hcomb]
      _ = 3 / 2 * (μ : ℂ) ^ 2 * (z : ℂ) ^ 4 - ((μ : ℂ) ^ 2 + 4) * (z : ℂ) ^ 3 -
          (z : ℂ) ^ 2 * (kSq : ℂ) := by
        push_cast; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  field_simp [hden_ne, hf_neC]
  push_cast
  ring_nf
  simp only [Complex.I_sq, hI3]
  linear_combination ((ft : ℂ) * χ) * hcombC

private lemma re_div_ofReal (w : ℂ) (r : ℝ) : (w / (r : ℂ)).re = w.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]

private lemma dt_Q_gauged_eq_zero {μ q z : ℝ} (hz : z ≠ 0)
    (hQ : blackeningCubicFactor μ z ≠ 0) (hf : hyperboloidalBlackening μ z ≠ 0) (χ π : ℂ) :
    2 * (Complex.I * (q : ℂ) * starRingEnd ℂ χ *
      ((((μ ^ 2 * q ^ 2 * (1 - z) ^ 2 : ℝ) : ℂ) * χ +
        2 * Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * π) /
        (hyperboloidalBlackening μ z : ℂ))).re +
      (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) *
        (2 * (starRingEnd ℂ χ * π).re) = 0 := by
  have h1mz : 1 - z ≠ 0 := fun h0 ↦ hf (by rw [hyperboloidalBlackening_eq_factor μ hz, h0]; ring)
  have hdiv : 8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z =
      2 * μ * q ^ 2 * (1 - z) / hyperboloidalBlackening μ z := by
    rw [hyperboloidalBlackening_eq_factor μ hz]; field_simp [hz, hQ, h1mz]; ring
  rw [hdiv, mul_div_assoc', re_div_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp [hf]; ring

private lemma dt_E_gauged_eq_zero {μ q z : ℝ} (hz : z ≠ 0)
    (hQ : blackeningCubicFactor μ z ≠ 0) (hf : hyperboloidalBlackening μ z ≠ 0) (χ π : ℂ) :
    2 * (starRingEnd ℂ π *
      ((((μ ^ 2 * q ^ 2 * (1 - z) ^ 2 : ℝ) : ℂ) * χ +
        2 * Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * π) /
        (hyperboloidalBlackening μ z : ℂ))).re +
      2 * (Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * starRingEnd ℂ χ *
        ((((μ ^ 2 * q ^ 2 * (1 - z) ^ 2 : ℝ) : ℂ) * χ +
          2 * Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * π) /
          (hyperboloidalBlackening μ z : ℂ))).re +
      2 * (4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z) *
        (starRingEnd ℂ χ * π).re = 0 := by
  have h1mz : 1 - z ≠ 0 := fun h0 ↦ hf (by rw [hyperboloidalBlackening_eq_factor μ hz, h0]; ring)
  have hfac : 4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z =
      μ ^ 2 * q ^ 2 * (1 - z) ^ 2 / hyperboloidalBlackening μ z := by
    rw [hyperboloidalBlackening_eq_factor μ hz]; field_simp [hz, hQ, h1mz]
  rw [hfac, mul_div_assoc', mul_div_assoc', re_div_ofReal, re_div_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp [hf]; ring

private lemma hasDerivAt_re_conj_mul {χ π : ℝ → ℂ} {χ' π' : ℂ} {z : ℝ}
    (hχ : HasDerivAt χ χ' z) (hπ : HasDerivAt π π' z) :
    HasDerivAt (fun x : ℝ ↦ (starRingEnd ℂ (χ x) * π x).re)
      (starRingEnd ℂ χ' * π z + starRingEnd ℂ (χ z) * π').re z :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hχ).fun_mul hπ)

private lemma hasDerivAt_re_I_conj_mul {χ π : ℝ → ℂ} {χ' π' : ℂ} {z : ℝ}
    (hχ : HasDerivAt χ χ' z) (hπ : HasDerivAt π π' z) :
    HasDerivAt (fun x : ℝ ↦ (Complex.I * starRingEnd ℂ (χ x) * π x).re)
      (Complex.I * (starRingEnd ℂ χ' * π z + starRingEnd ℂ (χ z) * π')).re z := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
    (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hχ).fun_mul hπ).const_mul Complex.I)
  have hfun : (fun x : ℝ ↦ (Complex.I * starRingEnd ℂ (χ x) * π x).re) =
      fun x ↦ (Complex.I * (starRingEnd ℂ (χ x) * π x)).re := by ext x; rw [mul_assoc]
  rw [hfun]; exact hd

private lemma hasDerivAt_normSq_real {π : ℝ → ℂ} {π' : ℂ} {z : ℝ}
    (hπ : HasDerivAt π π' z) :
    HasDerivAt (fun x : ℝ ↦ Complex.normSq (π x)) (2 * (starRingEnd ℂ (π z) * π').re) z := by
  have h : (fun x : ℝ ↦ Complex.normSq (π x)) = fun x ↦ (starRingEnd ℂ (π x) * π x).re := by
    ext x; simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [h]
  refine (hasDerivAt_re_conj_mul hπ hπ).congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- **Local $U(1)$ Charge Conservation Law** on $(0, 1)$ along a subextremal Cauchy horizon root
($\mu^2 < 12$): $\partial_z J_z^{\mathrm{reg}} = \partial_\tau \rho_{Q,\mathrm{reg}}$ whenever
$(\chi, \chi_z, \chi_{zz}, \pi, \pi_z, \pi_t)$ satisfies `\label{eq:Hamiltonian}`. -/
theorem hasDerivAt_chargeFluxRegular {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1)
    {χ χ_z π : ℝ → ℂ} {χ_zz π_z π_t : ℂ}
    (hχ : HasDerivAt χ (χ_z z) z) (hχz : HasDerivAt χ_z χ_zz z) (hπ : HasDerivAt π π_z z)
    (hpde : hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ z) (χ_z z) χ_zz (π z) π_z =
      (Complex.I * π z, Complex.I * π_t)) :
    HasDerivAt (fun x ↦ chargeFluxRegular μ q zc (χ x) (χ_z x) (π x) x)
      (dtChargeRegular μ q zc (χ z) (χ_z z) (π z) π_z π_t z) z := by
  have hd1 := ((hasDerivAt_mul_sq_shiftPoly hμ12 hroot hz0 hz1).const_mul (2 * q)).fun_mul
    (hasDerivAt_re_I_conj_mul hχ hπ)
  have hd2 := ((hasDerivAt_pERegular μ hz0.ne').const_mul (2 * q)).fun_mul
    (hasDerivAt_re_I_conj_mul hχ hχz)
  have hfun : (fun x ↦ chargeFluxRegular μ q zc (χ x) (χ_z x) (π x) x) =
      fun x ↦ 2 * q * (x ^ 2 * hyperboloidalShiftPoly zc x) *
          (Complex.I * starRingEnd ℂ (χ x) * π x).re +
        2 * q * pERegular μ x * (Complex.I * starRingEnd ℂ (χ x) * χ_z x).re := by
    ext x; rw [chargeFluxRegular_def]; ring
  rw [hfun]
  refine (hd1.fun_add hd2).congr_deriv ?_
  have hw_pt := wERegular_mul_pi_t_eq hμ12 hroot hz0 hz1 hpde
  have hf_pos := hyperboloidalBlackening_pos hμ12.le hz0 hz1
  have hQ_ne := (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).ne'
  have hgauge := dt_Q_gauged_eq_zero (q := q) hz0.ne' hQ_ne hf_pos.ne' (χ z) (π z)
  have hrew : (Complex.I * ((q * wERegular μ zc z) : ℝ)) * (starRingEnd ℂ (χ z) * π_t) =
      Complex.I * (q : ℂ) * starRingEnd ℂ (χ z) * ((wERegular μ zc z : ℂ) * π_t) := by
    push_cast; ring
  have h_im_χz : (Complex.I * (starRingEnd ℂ (χ_z z) * χ_z z)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]; ring
  rw [dtChargeRegular_def, hrew, hw_pt]
  simp only [mul_add, Complex.add_re] at hgauge ⊢
  rw [h_im_χz]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im] at hgauge ⊢
  linarith

/-- **Local Energy Poynting Conservation Law** on $(0, 1)$ along a subextremal Cauchy horizon root
($\mu^2 < 12$): $\partial_z S_E^{\mathrm{reg}} = \partial_\tau \rho_{E,\mathrm{reg}} -
\mu J_z^{\mathrm{reg}}$ whenever $(\chi, \chi_z, \chi_{zz}, \pi, \pi_z, \pi_t)$ satisfies
`\label{eq:Hamiltonian}`. -/
theorem hasDerivAt_energyPoyntingFluxRegular {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1)
    {χ χ_z π : ℝ → ℂ} {χ_zz π_z π_t : ℂ}
    (hχ : HasDerivAt χ (χ_z z) z) (hχz : HasDerivAt χ_z χ_zz z) (hπ : HasDerivAt π π_z z)
    (hpde : hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ z) (χ_z z) χ_zz (π z) π_z =
      (Complex.I * π z, Complex.I * π_t)) :
    HasDerivAt (fun x ↦ energyPoyntingFluxRegular μ q zc (χ x) (χ_z x) (π x) x)
      (dtEnergyRegular μ q kSq zc (χ z) (χ_z z) (π z) π_z π_t z -
        μ * chargeFluxRegular μ q zc (χ z) (χ_z z) (π z) z) z := by
  have hJ_d := hasDerivAt_chargeFluxRegular hμ12 hroot hz0 hz1 hχ hχz hπ hpde
  have h1mz_d : HasDerivAt (fun x : ℝ ↦ μ * (1 - x)) (-μ) z :=
    (((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)).const_mul μ).congr_deriv (by ring)
  have hterm1 := h1mz_d.fun_mul hJ_d
  have hterm2 := ((hasDerivAt_mul_sq_shiftPoly hμ12 hroot hz0 hz1).const_mul 2).fun_mul
    (hasDerivAt_normSq_real hπ)
  have hcross_eq : ∀ f g : ℂ, (f * starRingEnd ℂ g + starRingEnd ℂ f * g).re =
      2 * (starRingEnd ℂ g * f).re := fun f g ↦ by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hcross_d : HasDerivAt
      (fun x : ℝ ↦ (π x * starRingEnd ℂ (χ_z x) + starRingEnd ℂ (π x) * χ_z x).re)
      (2 * (starRingEnd ℂ (χ_z z) * π_z + starRingEnd ℂ (π z) * χ_zz).re) z := by
    have h : (fun x : ℝ ↦ (π x * starRingEnd ℂ (χ_z x) + starRingEnd ℂ (π x) * χ_z x).re) =
        fun x ↦ 2 * (starRingEnd ℂ (χ_z x) * π x).re := funext fun x ↦ hcross_eq (π x) (χ_z x)
    rw [h]
    refine ((hasDerivAt_re_conj_mul hχz hπ).const_mul 2).congr_deriv ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hterm3 := (hasDerivAt_pERegular μ hz0.ne').fun_mul hcross_d
  have hfun : (fun x ↦ energyPoyntingFluxRegular μ q zc (χ x) (χ_z x) (π x) x) =
      fun x ↦ (μ * (1 - x)) * chargeFluxRegular μ q zc (χ x) (χ_z x) (π x) x +
        (2 * (x ^ 2 * hyperboloidalShiftPoly zc x)) * Complex.normSq (π x) +
        pERegular μ x * (π x * starRingEnd ℂ (χ_z x) + starRingEnd ℂ (π x) * χ_z x).re := by
    ext x; rw [energyPoyntingFluxRegular_def]; ring
  rw [hfun]
  refine ((hterm1.fun_add hterm2).fun_add hterm3).congr_deriv ?_
  have hw_pt := wERegular_mul_pi_t_eq hμ12 hroot hz0 hz1 hpde
  have hf_pos := hyperboloidalBlackening_pos hμ12.le hz0 hz1
  have hQ_ne := (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).ne'
  have hQ_gauge := dt_Q_gauged_eq_zero (q := q) hz0.ne' hQ_ne hf_pos.ne' (χ z) (π z)
  have hE_gauge := dt_E_gauged_eq_zero (q := q) hz0.ne' hQ_ne hf_pos.ne' (χ z) (π z)
  have hq_rew : qERegular μ q kSq z =
      4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z +
        (-(3 / 2 * μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 - z ^ 2 * kSq)) := by
    rw [qERegular_def]; ring
  have hw_c1 : 2 * wERegular μ zc z * (starRingEnd ℂ (π z) * π_t).re =
      2 * (starRingEnd ℂ (π z) * ((wERegular μ zc z : ℂ) * π_t)).re := by
    have h : starRingEnd ℂ (π z) * ((wERegular μ zc z : ℂ) * π_t) =
        (wERegular μ zc z : ℂ) * (starRingEnd ℂ (π z) * π_t) := by ring
    rw [h, Complex.re_ofReal_mul]; ring
  have hw_c2 : 2 * ((Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) *
      (starRingEnd ℂ (χ z) * π_t)).re =
      2 * (Complex.I * ((μ * q * (1 - z) : ℝ) : ℂ) * starRingEnd ℂ (χ z) *
        ((wERegular μ zc z : ℂ) * π_t)).re := by congr 2; push_cast; ring
  have h_Q_rew : (Complex.I * ((q * wERegular μ zc z) : ℝ)) * (starRingEnd ℂ (χ z) * π_t) =
      Complex.I * (q : ℂ) * starRingEnd ℂ (χ z) * ((wERegular μ zc z : ℂ) * π_t) := by
    push_cast; ring
  rw [dtEnergyRegular_def, dtChargeRegular_def, hq_rew, hw_c1, hw_c2, h_Q_rew, hw_pt,
    hcross_eq (π z) (χ_z z), Complex.normSq_apply]
  simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im] at hQ_gauge hE_gauge ⊢
  linear_combination -hE_gauge + (μ * (1 - z)) * hQ_gauge

/-- **Canonical Local Energy Conservation Law** on $(0, 1)$ along a subextremal Cauchy horizon
root ($\mu^2 < 12$): $\partial_z \tilde{S}_E^{\mathrm{reg}} = \partial_\tau \rho_{E,\mathrm{reg}}
+ \mu z \partial_\tau \rho_{Q,\mathrm{reg}}$ whenever $(\chi, \chi_z, \chi_{zz}, \pi, \pi_z,
\pi_t)$ satisfies `\label{eq:Hamiltonian}`. -/
theorem hasDerivAt_canonicalEnergyPoyntingFluxRegular {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1)
    {χ χ_z π : ℝ → ℂ} {χ_zz π_z π_t : ℂ}
    (hχ : HasDerivAt χ (χ_z z) z) (hχz : HasDerivAt χ_z χ_zz z) (hπ : HasDerivAt π π_z z)
    (hpde : hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ z) (χ_z z) χ_zz (π z) π_z =
      (Complex.I * π z, Complex.I * π_t)) :
    HasDerivAt (fun x ↦ canonicalEnergyPoyntingFluxRegular μ q zc (χ x) (χ_z x) (π x) x)
      (dtEnergyRegular μ q kSq zc (χ z) (χ_z z) (π z) π_z π_t z +
        μ * z * dtChargeRegular μ q zc (χ z) (χ_z z) (π z) π_z π_t z) z := by
  have hS := hasDerivAt_energyPoyntingFluxRegular hμ12 hroot hz0 hz1 hχ hχz hπ hpde
  have hJ := hasDerivAt_chargeFluxRegular hμ12 hroot hz0 hz1 hχ hχz hπ hpde
  have hfun : (fun x ↦ canonicalEnergyPoyntingFluxRegular μ q zc (χ x) (χ_z x) (π x) x) =
      fun x ↦ energyPoyntingFluxRegular μ q zc (χ x) (χ_z x) (π x) x +
        (μ * x) * chargeFluxRegular μ q zc (χ x) (χ_z x) (π x) x := by
    ext x; rw [canonicalEnergyPoyntingFluxRegular_def]
  rw [hfun]
  exact (hS.fun_add ((hasDerivAt_const_mul μ (x := z)).fun_mul hJ)).congr_deriv (by ring)

/-! ### Parametric Time-Differentiation and Integrated Flux Theorems -/

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {f f' : ℝ → ℝ → ℝ} {τ₀ : ℝ} {u : Set ℝ} (hu : u ∈ nhds τ₀)
    (hf_cont : ContinuousOn f.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn f'.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f t z) (f' τ z) τ) :
    HasDerivAt (fun τ ↦ ∫ z in (0 : ℝ)..1, f τ z) (∫ z in (0 : ℝ)..1, f' τ₀ z) τ₀ := by
  set v : Set ℝ := interior u
  have hv_nhds : v ∈ nhds τ₀ := interior_mem_nhds.mpr hu
  have hv_sub : v ⊆ u := interior_subset
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hv_prod : v ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ u ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [hIcc]; exact Set.prod_mono_left hv_sub
  have hF₂ : ∀ z ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℝ (fun τ ↦ f τ z) v := by
    intro z hz; rw [hIcc] at hz
    exact fun τ hτ ↦ (hderiv τ (hv_sub hτ) z hz).differentiableAt.differentiableWithinAt
  have hfderiv_eq : ∀ τ ∈ v, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ f y z) τ = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' τ z) :=
    fun τ hτ z hz ↦ (hderiv τ (hv_sub hτ) z hz).hasFDerivAt.fderiv
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1)
      (v ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      (hf'_cont.mono hv_prod)).congr fun p hp ↦ ?_
    rw [hIcc] at hp; exact hfderiv_eq p.1 hp.1 p.2 hp.2
  have hderiv_raw := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) hv_nhds (hf_cont.mono hv_prod) hF₂ hF₃).hasDerivAt
  have hint_clm : IntervalIntegrable (fun z ↦ fderiv ℝ (fun x ↦ f x z) τ₀) volume 0 1 :=
    (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨mem_of_mem_nhds hv_nhds, hz⟩).intervalIntegrable
  have happly : (∫ z in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x z) τ₀) (1 : ℝ) =
      ∫ z in (0 : ℝ)..1, f' τ₀ z := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ z in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x z) τ₀) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_clm]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [hIcc] at hz
    simp [hfderiv_eq τ₀ (mem_of_mem_nhds hv_nhds) z hz]
  rwa [happly] at hderiv_raw

private lemma continuousOn_regularWeights {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12) (hzc : 0 < zc) :
    ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) ∧
      ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) ∧
      ContinuousOn (wERegular μ zc) (Set.Icc 0 1) ∧
      ContinuousOn (pERegular μ) (Set.Icc 0 1) ∧
      ContinuousOn (qERegular μ q kSq) (Set.Icc 0 1) := by
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 :=
    fun z hz ↦ (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hd_ne : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  have hQ_c : ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) := by
    rw [funext (blackeningCubicFactor_def μ)]; fun_prop
  have hg_c : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  have hw_c : ContinuousOn (wERegular μ zc) (Set.Icc 0 1) := by
    rw [funext (wERegular_def μ zc)]; simp only [shiftOneAddFactor_def]
    fun_prop (disch := intro z hz; exact mul_ne_zero hd_ne (hQ_ne z hz))
  have hp_c : ContinuousOn (pERegular μ) (Set.Icc 0 1) := by
    rw [funext (pERegular_def μ)]; fun_prop
  have hq_c : ContinuousOn (qERegular μ q kSq) (Set.Icc 0 1) := by
    rw [funext (qERegular_def μ q kSq)]; fun_prop (disch := intro z hz; exact hQ_ne z hz)
  exact ⟨hQ_c, hg_c, hw_c, hp_c, hq_c⟩

private lemma chargeIntegrand_smooth {μ q zc : ℝ} (hμ12 : μ ^ 2 < 12) (hzc : 0 < zc)
    {u : Set ℝ} {χ χ_z χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ) :
    ContinuousOn (Function.uncurry fun τ z ↦
        scalarChargeRegularIntegrand μ q zc ⟨χ τ, χ_z τ, χ_t τ⟩ z) (u ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry fun τ z ↦
        dtChargeRegular μ q zc (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z)
        (u ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ scalarChargeRegularIntegrand μ q zc ⟨χ t, χ_z t, χ_t t⟩ z)
          (dtChargeRegular μ q zc (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z) τ) := by
  obtain ⟨hQ_c, hg_c, hw_c, _, _⟩ := continuousOn_regularWeights (q := q) (kSq := 0) hμ12 hzc
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 :=
    fun z hz ↦ (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hsnd : ∀ p ∈ u ×ˢ Set.Icc (0 : ℝ) 1, p.2 ∈ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.2
  have hQ_u := hQ_c.comp continuous_snd.continuousOn hsnd
  have hg_u := hg_c.comp continuous_snd.continuousOn hsnd
  have hw_u := hw_c.comp continuous_snd.continuousOn hsnd
  have hcont1 : ContinuousOn (Function.uncurry fun τ z ↦
      scalarChargeRegularIntegrand μ q zc ⟨χ τ, χ_z τ, χ_t τ⟩ z) (u ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦
      scalarChargeRegularIntegrand μ q zc ⟨χ p.1, χ_z p.1, χ_t p.1⟩ p.2) (u ×ˢ Set.Icc 0 1)
    simp_rw [scalarChargeRegularIntegrand_def]; fun_prop (disch := intro p hp; exact hQ_ne p.2 hp.2)
  have hcont2 : ContinuousOn (Function.uncurry fun τ z ↦
      dtChargeRegular μ q zc (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z)
      (u ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦
      dtChargeRegular μ q zc (χ p.1 p.2) (χ_z p.1 p.2) (χ_t p.1 p.2)
        (χ_tz p.1 p.2) (χ_tt p.1 p.2) p.2) (u ×ˢ Set.Icc 0 1)
    simp_rw [dtChargeRegular_def]; fun_prop (disch := intro p hp; exact hQ_ne p.2 hp.2)
  refine ⟨hcont1, hcont2, fun τ hτ z hz ↦ ?_⟩
  have hd1 := (hasDerivAt_re_I_conj_mul (hχ_dt τ hτ z hz) (hχt_dt τ hτ z hz)).const_mul
    (2 * (q * wERegular μ zc z))
  have hd2 := (hasDerivAt_re_I_conj_mul (hχ_dt τ hτ z hz) (hχz_dt τ hτ z hz)).const_mul
    (-2 * (q * z ^ 2 * hyperboloidalShiftPoly zc z))
  have hd_q := (hasDerivAt_normSq_real (hχ_dt τ hτ z hz)).const_mul
    (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z)
  have hfun : (fun t ↦ scalarChargeRegularIntegrand μ q zc ⟨χ t, χ_z t, χ_t t⟩ z) = fun t ↦
      (2 * (q * wERegular μ zc z)) * (Complex.I * starRingEnd ℂ (χ t z) * χ_t t z).re +
        (-2 * (q * z ^ 2 * hyperboloidalShiftPoly zc z)) *
          (Complex.I * starRingEnd ℂ (χ t z) * χ_z t z).re +
        (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) * Complex.normSq (χ t z) := by
    ext t; rw [scalarChargeRegularIntegrand_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hfun]
  refine ((hd1.fun_add hd2).fun_add hd_q).congr_deriv ?_
  rw [dtChargeRegular_def]
  simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_scalarEnergy_timeDeriv {μ q kSq zc τ₀ : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {u : Set ℝ} (hu : u ∈ nhds τ₀)
    {χ χ_z χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ) :
    HasDerivAt
      (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩)
      (∫ z in (0 : ℝ)..1, dtEnergyRegular μ q kSq zc
        (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
  have hzc := pos_of_isCauchyHorizonRoot hroot
  obtain ⟨_, hg_c, hw_c, hp_c, hq_c⟩ := continuousOn_regularWeights (q := q) (kSq := kSq) hμ12 hzc
  have hsnd : ∀ p ∈ u ×ˢ Set.Icc (0 : ℝ) 1, p.2 ∈ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.2
  have hg_u := hg_c.comp continuous_snd.continuousOn hsnd
  have hw_u := hw_c.comp continuous_snd.continuousOn hsnd
  have hp_u := hp_c.comp continuous_snd.continuousOn hsnd
  have hq_u := hq_c.comp continuous_snd.continuousOn hsnd
  let f : ℝ → ℝ → ℝ :=
    fun τ z ↦ (energyInnerRegularIntegrand μ q kSq zc ⟨χ τ, χ_z τ, χ_t τ⟩ ⟨χ τ, χ_z τ, χ_t τ⟩ z).re
  let f' : ℝ → ℝ → ℝ :=
    fun τ z ↦ dtEnergyRegular μ q kSq zc (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z
  have hf_cont : ContinuousOn f.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ (energyInnerRegularIntegrand μ q kSq zc
      ⟨χ p.1, χ_z p.1, χ_t p.1⟩ ⟨χ p.1, χ_z p.1, χ_t p.1⟩ p.2).re) (u ×ˢ Set.Icc 0 1)
    simp_rw [energyInnerRegularIntegrand_def]; fun_prop
  have hf'_cont : ContinuousOn f'.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ dtEnergyRegular μ q kSq zc
      (χ p.1 p.2) (χ_z p.1 p.2) (χ_t p.1 p.2) (χ_tz p.1 p.2) (χ_tt p.1 p.2) p.2) (u ×ˢ Set.Icc 0 1)
    simp_rw [dtEnergyRegular_def]; fun_prop
  have hderiv : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f t z) (f' τ z) τ := by
    intro τ hτ z hz
    have dχ := hχ_dt τ hτ z hz; have dχz := hχz_dt τ hτ z hz; have dχt := hχt_dt τ hτ z hz
    have hfun : (fun t ↦ f t z) = fun t ↦
        wERegular μ zc z * Complex.normSq (χ_t t z) + pERegular μ z * Complex.normSq (χ_z t z) +
          qERegular μ q kSq z * Complex.normSq (χ t z) +
          (2 * μ * q * (1 - z) * wERegular μ zc z) *
            (Complex.I * starRingEnd ℂ (χ t z) * χ_t t z).re +
          (-2 * μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) *
            (Complex.I * starRingEnd ℂ (χ t z) * χ_z t z).re := by
      ext t; dsimp only [f]; rw [energyInnerRegularIntegrand_def]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hfun]
    refine (((((hasDerivAt_normSq_real dχt).const_mul (wERegular μ zc z)).fun_add
      ((hasDerivAt_normSq_real dχz).const_mul (pERegular μ z))).fun_add
      ((hasDerivAt_normSq_real dχ).const_mul (qERegular μ q kSq z))).fun_add
      ((hasDerivAt_re_I_conj_mul dχ dχt).const_mul
        (2 * μ * q * (1 - z) * wERegular μ zc z))).fun_add
      ((hasDerivAt_re_I_conj_mul dχ dχz).const_mul
        (-2 * μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z)) |>.congr_deriv ?_
    dsimp only [f']; rw [dtEnergyRegular_def]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]; ring
  refine (hasDerivAt_intervalIntegral_of_continuousOn hu hf_cont hf'_cont hderiv)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hu] with τ hτ
  rw [scalarEnergy_def, energyInner_eq_integral_regular hμ12 hroot]
  have hsl : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (g τ) (Set.Icc (0 : ℝ) 1) :=
    fun g hg ↦ hg.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ, hz⟩
  have hcont_c := continuousOn_energyInnerRegularIntegrand (ξ₁ := ⟨χ τ, χ_z τ, χ_t τ⟩)
    (ξ₂ := ⟨χ τ, χ_z τ, χ_t τ⟩) q kSq hμ12 hzc
    (hsl χ hχ_cont) (hsl χ_z hχz_cont) (hsl χ_t hχt_cont)
    (hsl χ hχ_cont) (hsl χ_z hχz_cont) (hsl χ_t hχt_cont)
  exact (Complex.reCLM.intervalIntegral_comp_comm
    ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable)).symm

/-- **Integrated $U(1)$ Charge Flux Theorem**: for any smooth solution of `\label{eq:Hamiltonian}`
on $u \times [0, 1]$, $\partial_\tau Q_\psi = J_z^{\mathrm{reg}}(1)$ at $\tau_0$. -/
theorem hasDerivAt_scalarCharge {μ q kSq zc τ₀ : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {u : Set ℝ} (hu : u ∈ nhds τ₀)
    {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ z) z)
    (hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ z) z)
    (hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ z) z)
    (hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) :
    HasDerivAt
      (fun τ ↦ scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩)
      (chargeFluxRegular μ q zc (χ τ₀ 1) (χ_z τ₀ 1) (χ_t τ₀ 1) 1) τ₀ := by
  have hzc := pos_of_isCauchyHorizonRoot hroot
  have hτ₀ := mem_of_mem_nhds hu
  have hsl : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (g τ₀) (Set.Icc (0 : ℝ) 1) :=
    fun g hg ↦ hg.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ₀, hz⟩
  obtain ⟨hρ_cont, hdt_cont, hderiv⟩ := chargeIntegrand_smooth (μ := μ) (q := q) (zc := zc)
    hμ12 hzc hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt
  have ht_deriv : HasDerivAt
      (fun τ ↦ scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩)
      (∫ z in (0 : ℝ)..1,
        dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
    have hrew : (fun τ ↦ scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩) =
        fun τ ↦ ∫ z in (0 : ℝ)..1, scalarChargeRegularIntegrand μ q zc ⟨χ τ, χ_z τ, χ_t τ⟩ z :=
      funext fun τ ↦ scalarCharge_eq_integral_regular hμ12 hroot ⟨χ τ, χ_z τ, χ_t τ⟩
    rw [hrew]; exact hasDerivAt_intervalIntegral_of_continuousOn hu hρ_cont hdt_cont hderiv
  obtain ⟨_, hg_c, _, hp_c, _⟩ := continuousOn_regularWeights (q := q) (kSq := 0) hμ12 hzc
  have hJ_cont : ContinuousOn (fun z ↦ chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) z) (Set.Icc 0 1) := by
    have c1 := hsl χ hχ_cont; have c2 := hsl χ_z hχz_cont; have c3 := hsl χ_t hχt_cont
    simp_rw [chargeFluxRegular_def]; fun_prop
  have hdt_int : IntervalIntegrable (fun z ↦ dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hdt_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨hτ₀, hz⟩)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hJ_cont
    (fun z hz ↦ hasDerivAt_chargeFluxRegular hμ12 hroot hz.1 hz.2
      (hχ_dz z hz) (hχz_dz z hz) (hχt_dz z hz) (hpde z hz)) hdt_int
  rw [chargeFluxRegular_zero, sub_zero] at hftc
  rwa [hftc] at ht_deriv

/-- **Integrated Scalar Energy Flux Theorem**:
for any smooth solution of `\label{eq:Hamiltonian}` on $u \times [0, 1]$, both Line 1 of
`\label{eq:Epsi_flux}` and its exact integration-by-parts evaluation hold at $\tau_0$:
1. $\partial_\tau E_\psi = -2 |\partial_\tau \chi(1)|^2 + \mu \int_0^1 J_z^{\mathrm{reg}}\, dz$;
2. $\partial_\tau E_\psi = -2 |\partial_\tau \chi(1)|^2 + \mu J_z^{\mathrm{reg}}(1) -
\mu \int_0^1 z\, \partial_\tau \rho_{Q,\mathrm{reg}}\, dz$. -/
theorem hasDerivAt_scalarEnergy {μ q kSq zc τ₀ : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {u : Set ℝ} (hu : u ∈ nhds τ₀)
    {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ z) z)
    (hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ z) z)
    (hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ z) z)
    (hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) :
    HasDerivAt
        (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩)
        (-2 * Complex.normSq (χ_t τ₀ 1) +
          μ * ∫ z in (0 : ℝ)..1,
            chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) z) τ₀ ∧
      HasDerivAt
        (fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩)
        (-2 * Complex.normSq (χ_t τ₀ 1) +
          μ * chargeFluxRegular μ q zc (χ τ₀ 1) (χ_z τ₀ 1) (χ_t τ₀ 1) 1 -
          μ * ∫ z in (0 : ℝ)..1,
            z * dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
              (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
  have hzc := pos_of_isCauchyHorizonRoot hroot
  have hτ₀ := mem_of_mem_nhds hu
  have hsl : ∀ g : ℝ → ℝ → ℂ, ContinuousOn g.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1) →
      ContinuousOn (g τ₀) (Set.Icc (0 : ℝ) 1) :=
    fun g hg ↦ hg.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ₀, hz⟩
  have ht_deriv := hasDerivAt_scalarEnergy_timeDeriv (q := q) (kSq := kSq) hμ12 hroot hu
    hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt
  obtain ⟨_, hg_c, hw_c, hp_c, hq_c⟩ := continuousOn_regularWeights (q := q) (kSq := kSq) hμ12 hzc
  have c1 := hsl χ hχ_cont; have c2 := hsl χ_z hχz_cont; have c3 := hsl χ_t hχt_cont
  have c4 := hsl χ_tz hχtz_cont; have c5 := hsl χ_tt hχtt_cont
  have hJ_cont : ContinuousOn (fun z ↦ chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) z) (Set.Icc 0 1) := by simp_rw [chargeFluxRegular_def]; fun_prop
  have hS_cont : ContinuousOn (fun z ↦ energyPoyntingFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) z) (Set.Icc 0 1) := by simp_rw [energyPoyntingFluxRegular_def]; fun_prop
  have hdtE_cont : ContinuousOn (fun z ↦ dtEnergyRegular μ q kSq zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) (Set.Icc 0 1) := by
    simp_rw [dtEnergyRegular_def]; fun_prop
  have hJ_int : IntervalIntegrable
      (fun z ↦ chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) z) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hJ_cont).intervalIntegrable
  have hdtE_int : IntervalIntegrable (fun z ↦ dtEnergyRegular μ q kSq zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hdtE_cont).intervalIntegrable
  have hftc_S := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hS_cont
    (fun z hz ↦ hasDerivAt_energyPoyntingFluxRegular hμ12 hroot hz.1 hz.2
      (hχ_dz z hz) (hχz_dz z hz) (hχt_dz z hz) (hpde z hz)) (hdtE_int.sub (hJ_int.const_mul μ))
  rw [energyPoyntingFluxRegular_zero, energyPoyntingFluxRegular_one, sub_zero,
    intervalIntegral.integral_sub hdtE_int (hJ_int.const_mul μ),
    intervalIntegral.integral_const_mul] at hftc_S
  have hline1 : ∫ z in (0 : ℝ)..1, dtEnergyRegular μ q kSq zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
        (χ_tz τ₀ z) (χ_tt τ₀ z) z =
      -2 * Complex.normSq (χ_t τ₀ 1) +
        μ * ∫ z in (0 : ℝ)..1, chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) z := by
    linarith
  have hline1_deriv := hline1 ▸ ht_deriv
  obtain ⟨_, hdtQ_cont_u, _⟩ := chargeIntegrand_smooth (μ := μ) (q := q) (zc := zc) hμ12 hzc
    hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt
  have hdtQ_cont : ContinuousOn (fun z ↦ dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) (Set.Icc 0 1) :=
    hdtQ_cont_u.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hτ₀, hz⟩
  have hdtQ_int : IntervalIntegrable (fun z ↦ z * dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
      (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      (continuousOn_id.mul hdtQ_cont)).intervalIntegrable
  have hzJ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_id.mul hJ_cont)
    (fun z hz ↦ ((hasDerivAt_id' z).fun_mul (hasDerivAt_chargeFluxRegular hμ12 hroot hz.1 hz.2
      (hχ_dz z hz) (hχz_dz z hz) (hχt_dz z hz) (hpde z hz))).congr_deriv (by ring))
    (hJ_int.add hdtQ_int)
  simp only [Pi.mul_apply, id_eq, one_mul, zero_mul, sub_zero] at hzJ_ftc
  rw [intervalIntegral.integral_add hJ_int hdtQ_int] at hzJ_ftc
  have hline2 : -2 * Complex.normSq (χ_t τ₀ 1) +
        μ * ∫ z in (0 : ℝ)..1, chargeFluxRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) z =
      -2 * Complex.normSq (χ_t τ₀ 1) +
        μ * chargeFluxRegular μ q zc (χ τ₀ 1) (χ_z τ₀ 1) (χ_t τ₀ 1) 1 -
        μ * ∫ z in (0 : ℝ)..1, z * dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
          (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z := by linear_combination μ * hzJ_ftc
  exact ⟨hline1_deriv, hline2 ▸ hline1_deriv⟩

/-- **Canonical Scalar Energy Flux Theorem (Repaired Line 2 of `\label{eq:Epsi_flux}`)**:
for any smooth solution of `\label{eq:Hamiltonian}` on $u \times [0, 1]$, the canonical
boundary-gauge energy $\tilde{E}_\psi$ satisfies
$\partial_\tau \tilde{E}_\psi = -2 |\partial_\tau \chi(1)|^2 + \mu J_z^{\mathrm{reg}}(1)$
at $\tau_0$. -/
theorem hasDerivAt_canonicalScalarEnergy {μ q kSq zc τ₀ : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {u : Set ℝ} (hu : u ∈ nhds τ₀)
    {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_cont : ContinuousOn χ.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχz_cont : ContinuousOn χ_z.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχt_cont : ContinuousOn χ_t.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtz_cont : ContinuousOn χ_tz.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχtt_cont : ContinuousOn χ_tt.uncurry (u ×ˢ Set.Icc (0 : ℝ) 1))
    (hχ_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ z) z)
    (hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ z) z)
    (hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ z) z)
    (hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1, hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) :
    HasDerivAt
      (fun τ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        ⟨χ τ, χ_z τ, χ_t τ⟩)
      (-2 * Complex.normSq (χ_t τ₀ 1) +
        μ * chargeFluxRegular μ q zc (χ τ₀ 1) (χ_z τ₀ 1) (χ_t τ₀ 1) 1) τ₀ := by
  have hzc := pos_of_isCauchyHorizonRoot hroot
  have hE := (hasDerivAt_scalarEnergy hμ12 hroot hu hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont
    hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde).2
  obtain ⟨hc1, hc2, hdt⟩ := chargeIntegrand_smooth (μ := μ) (q := q) (zc := zc) hμ12 hzc
    hχ_cont hχz_cont hχt_cont hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt
  have hz_int : HasDerivAt
      (fun τ ↦ ∫ z in (0 : ℝ)..1,
        z * scalarChargeIntegrand μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩ z)
      (∫ z in (0 : ℝ)..1, z * dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
    have hrew : (fun τ ↦ ∫ z in (0 : ℝ)..1,
          z * scalarChargeIntegrand μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩ z) =
        fun τ ↦ ∫ z in (0 : ℝ)..1,
          z * scalarChargeRegularIntegrand μ q zc ⟨χ τ, χ_z τ, χ_t τ⟩ z := by
      ext τ; refine integral_congr_ae ?_
      have hnull : ({0, 1} : Set ℝ)ᶜ ∈ ae volume := by
        rw [compl_mem_ae_iff]; exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
      filter_upwards [hnull] with z hz hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have hz1 : z < 1 := lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])
      rw [scalarChargeIntegrand_eq_regular hμ12 hroot hmem.1 hz1]
    rw [hrew]
    have hm1 : ContinuousOn (Function.uncurry fun τ z ↦
        z * scalarChargeRegularIntegrand μ q zc ⟨χ τ, χ_z τ, χ_t τ⟩ z) (u ×ˢ Set.Icc 0 1) :=
      continuous_snd.continuousOn.mul hc1
    have hm2 : ContinuousOn (Function.uncurry fun τ z ↦
        z * dtChargeRegular μ q zc (χ τ z) (χ_z τ z) (χ_t τ z) (χ_tz τ z) (χ_tt τ z) z)
        (u ×ˢ Set.Icc 0 1) :=
      continuous_snd.continuousOn.mul hc2
    exact hasDerivAt_intervalIntegral_of_continuousOn hu hm1 hm2
      fun τ hτ z hz ↦ (hdt τ hτ z hz).const_mul z
  have hfun : (fun τ ↦ canonicalScalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc)
        ⟨χ τ, χ_z τ, χ_t τ⟩) =
      fun τ ↦ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩ +
        μ * ∫ z in (0 : ℝ)..1,
          z * scalarChargeIntegrand μ q (hyperboloidalHeightDeriv μ zc) ⟨χ τ, χ_z τ, χ_t τ⟩ z :=
    funext fun τ ↦ canonicalScalarEnergy_def μ q kSq _ ⟨χ τ, χ_z τ, χ_t τ⟩
  rw [hfun]
  exact (hE.fun_add (hz_int.const_mul μ)).congr_deriv (by ring)

/-! ### Closed-Form Counterexample for Unshifted `scalarEnergy` -/

/-- Pole-free rational continuation of $-i (\mathcal{L}_1 \chi_0 + \mathcal{L}_2 \pi_0)$ on
$[0, 1]$ at $\mu = \sqrt{7/2}, z_c = 2, q = 1, \vec{k}^2 = 0$, $\chi_0(z) = z^2$,
$\pi_0(z) = i z^2 (1 - z)$. -/
def counterexampleAcc (z : ℝ) : ℂ :=
  let den : ℝ := (42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207)
  let re0 : ℝ := -(34969 / 16) * (245 * z ^ 7 - 700 * z ^ 6 + 200 * z ^ 5 + 200 * z ^ 4 +
    620 * z ^ 3 - 152 * z ^ 2 - 96 * z - 96)
  let reμ : ℝ := 69938 * Real.sqrt (7 / 2) * z ^ 2 * (z - 1)
  let im0 : ℝ := -(187 / 4) * z * (z - 2) * (7 * z ^ 2 + 6 * z + 4) *
    (231 * z ^ 4 + 166 * z ^ 3 - 41 * z ^ 2 - 109 * z - 60)
  (((re0 + reμ) / den : ℝ) : ℂ) + Complex.I * ((im0 / den : ℝ) : ℂ)

theorem counterexampleAcc_def (z : ℝ) :
    counterexampleAcc z =
      (((-(34969 / 16 : ℝ) * (245 * z ^ 7 - 700 * z ^ 6 + 200 * z ^ 5 + 200 * z ^ 4 +
          620 * z ^ 3 - 152 * z ^ 2 - 96 * z - 96) +
          69938 * Real.sqrt (7 / 2) * z ^ 2 * (z - 1)) /
          ((42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207)) : ℝ) : ℂ) +
        Complex.I *
          ((-(187 / 4 : ℝ) * z * (z - 2) * (7 * z ^ 2 + 6 * z + 4) *
              (231 * z ^ 4 + 166 * z ^ 3 - 41 * z ^ 2 - 109 * z - 60) /
              ((42 * z ^ 2 + 113 * z + 167) *
                (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207)) : ℝ) : ℂ) := by
  unfold counterexampleAcc; rfl

private lemma counterexample_den_pos {z : ℝ} (hz0 : 0 ≤ z) :
    0 < (42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207) := by
  positivity

private lemma counterexample_pde {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    hamiltonianAction (Real.sqrt (7 / 2)) 1 0 z (hyperboloidalBlackening (Real.sqrt (7 / 2)) z)
        (hyperboloidalBlackeningDeriv (Real.sqrt (7 / 2)) z)
        (hyperboloidalHeightDeriv (Real.sqrt (7 / 2)) 2 z)
        (hyperboloidalHeightSecondDeriv (Real.sqrt (7 / 2)) 2 z)
        ((z ^ 2 : ℝ) : ℂ) ((2 * z : ℝ) : ℂ) (2 : ℂ)
        (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ))
        (Complex.I * ((2 * z - 3 * z ^ 2 : ℝ) : ℂ)) =
      (Complex.I * (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ)),
        Complex.I * counterexampleAcc z) := by
  set μ := Real.sqrt (7 / 2)
  have hμ2 : μ ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hroot : IsCauchyHorizonRoot μ 2 := isCauchyHorizonRoot_two
  set ft := hyperboloidalBlackening μ z
  set dft := hyperboloidalBlackeningDeriv μ z
  set hp := hyperboloidalHeightDeriv μ 2 z
  set hpp := hyperboloidalHeightSecondDeriv μ 2 z
  have hgam : z ^ 2 * ft * hp = -((6 * z + 5) * (7 * z ^ 2 + 6 * z + 4) / 187) := by
    rw [mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1,
      hyperboloidalShiftPoly_def]; ring
  have hdgam : z ^ 4 * dft * hp + z ^ 3 * ft * (4 * hp + z * hpp) =
      -((2 * z * (6 * z + 5) * (7 * z ^ 2 + 6 * z + 4) +
        z ^ 2 * (6 * (7 * z ^ 2 + 6 * z + 4) + (6 * z + 5) * (14 * z + 6))) / 187) := by
    have hd1 := hasDerivAt_mul_sq_shiftPoly hμ12 hroot hz0 hz1
    have hfun : (fun x : ℝ ↦ x ^ 2 * hyperboloidalShiftPoly 2 x) =
        fun x ↦ -(x ^ 2 * (6 * x + 5) * (7 * x ^ 2 + 6 * x + 4) / 187) :=
      funext fun x ↦ by rw [hyperboloidalShiftPoly_def]; ring
    have hq1 : HasDerivAt (fun x : ℝ ↦ 6 * x + 5) 6 z :=
      (hasDerivAt_const_mul 6 (x := z)).add_const 5
    have hq2 : HasDerivAt (fun x : ℝ ↦ 7 * x ^ 2 + 6 * x + 4) (14 * z + 6) z :=
      ((((hasDerivAt_pow 2 z).const_mul 7).fun_add
        (hasDerivAt_const_mul 6 (x := z))).add_const 4).congr_deriv (by norm_num; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * hyperboloidalShiftPoly 2 x)
        (-((2 * z * (6 * z + 5) * (7 * z ^ 2 + 6 * z + 4) +
          z ^ 2 * (6 * (7 * z ^ 2 + 6 * z + 4) + (6 * z + 5) * (14 * z + 6))) / 187)) z := by
      rw [hfun]
      exact ((((hasDerivAt_pow 2 z).fun_mul hq1).fun_mul hq2).div_const 187).neg.congr_deriv
        (by norm_num; ring)
    exact hd1.unique hd2
  have hft : ft = (1 - z) * (2 - z) * (7 * z ^ 2 + 6 * z + 4) / (8 * z ^ 2) := by
    dsimp only [ft]
    rw [hyperboloidalBlackening_eq_factor μ hz0.ne', blackeningCubicFactor_def, hμ2]
    field_simp [hz0.ne']; ring
  have hdft : dft = -2 / z ^ 3 - 15 / 8 + 7 / 4 * z := by
    dsimp only [dft]; rw [hyperboloidalBlackeningDeriv_def, hμ2]; ring
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hden1 : (42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207) ≠ 0 :=
    (counterexample_den_pos hz0.le).ne'
  have hden_eq : -1 + z ^ 4 * ft ^ 2 * hp ^ 2 =
      -((1 - z) * (42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207) /
        34969) := by
    have hsq : z ^ 4 * ft ^ 2 * hp ^ 2 = (z ^ 2 * ft * hp) ^ 2 := by ring
    rw [hsq, hgam]; ring
  have hden_ne : ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hsl := hyperboloidal_spacelike_bound hμ12 hroot hz0 hz1
    exact_mod_cast (by linarith : -1 + z ^ 4 * ft ^ 2 * hp ^ 2 ≠ 0)
  have hL2_fac1 : z ^ 4 * ft * dft * hp + z ^ 3 * ft ^ 2 * (4 * hp + z * hpp) =
      ft * (z ^ 4 * dft * hp + z ^ 3 * ft * (4 * hp + z * hpp)) := by ring
  have hL2_fac2 : 2 * z ^ 4 * ft ^ 2 * hp = 2 * z ^ 2 * ft * (z ^ 2 * ft * hp) := by ring
  ext
  · rfl
  · rw [hamiltonianAction_def, hamiltonianL1Action_def, hamiltonianL2Action_def,
      counterexampleAcc_def, hL2_fac1, hL2_fac2, hdgam, hgam, hft, hdft]
    have hden_eq' : ((-1 + z ^ 4 * ((1 - z) * (2 - z) * (7 * z ^ 2 + 6 * z + 4) /
          (8 * z ^ 2)) ^ 2 * hp ^ 2 : ℝ) : ℂ) =
        ((-((1 - z) * (42 * z ^ 2 + 113 * z + 167) * (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207) /
          34969) : ℝ) : ℂ) := by exact_mod_cast (hft ▸ hden_eq)
    rw [hden_eq']
    have hden_ne' : ((-((1 - z) * (42 * z ^ 2 + 113 * z + 167) *
        (42 * z ^ 3 + 71 * z ^ 2 + 54 * z + 207) / 34969) : ℝ) : ℂ) ≠ 0 := by
      rw [← hden_eq']; exact_mod_cast (hft ▸ hden_ne)
    push_cast at hden_ne' ⊢
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
    have h1mzC : (1 - (z : ℂ)) ≠ 0 := by exact_mod_cast h1mz
    have hden1C : ((42 * (z : ℂ) ^ 2 + 113 * (z : ℂ) + 167) *
        (42 * (z : ℂ) ^ 3 + 71 * (z : ℂ) ^ 2 + 54 * (z : ℂ) + 207)) ≠ 0 := by
      exact_mod_cast hden1
    have hμC : (μ : ℂ) = (Real.sqrt (7 / 2) : ℂ) := rfl
    have hμ2C : (Real.sqrt (7 / 2) : ℂ) ^ 2 = (7 / 2 : ℂ) := by
      have hμ2' : Real.sqrt (7 / 2) ^ 2 = (7 / 2 : ℝ) := hμ2
      rw [← Complex.ofReal_pow, hμ2']
      push_cast; rfl
    rw [hμC]
    field_simp [hzC, h1mzC, hden1C, hden_ne']
    ring_nf
    simp only [Complex.I_sq, hμ2C]
    ring

/-- **Counterexample Disproving Line 2 of `\label{eq:Epsi_flux}` for Unshifted `scalarEnergy`**:
at $\mu = \sqrt{7/2}, z_c = 2, q = 1, \vec{k}^2 = 0$, the explicit smooth solution
$\chi(\tau, z) = z^2 + i \tau z^2 (1 - z) + \frac{\tau^2}{2} \mathrm{counterexampleAcc}(z)$
satisfies `\label{eq:Hamiltonian}` at $\tau = 0$ and has
$\frac{d}{d\tau}\big|_{\tau=0} E_\psi = \sqrt{7/2} \cdot \frac{31571}{1295910} > 0$ even though
$-2 |\partial_\tau \chi(0, 1)|^2 + \mu J_z^{\mathrm{reg}}(1) = 0$.
In contrast, $\frac{d}{d\tau}\big|_{\tau=0} \tilde{E}_\psi = 0$. -/
theorem unshifted_energy_flux_counterexample :
    let μ : ℝ := Real.sqrt (7 / 2)
    let hp : ℝ → ℝ := hyperboloidalHeightDeriv μ 2
    let χ : ℝ → ℝ → ℂ := fun τ z ↦
      ((z ^ 2 : ℝ) : ℂ) + (τ : ℂ) * (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ)) +
        ((τ ^ 2 / 2 : ℝ) : ℂ) * counterexampleAcc z
    let χ_z : ℝ → ℝ → ℂ := fun τ z ↦
      ((2 * z : ℝ) : ℂ) + (τ : ℂ) * (Complex.I * ((2 * z - 3 * z ^ 2 : ℝ) : ℂ))
    let χ_t : ℝ → ℝ → ℂ := fun τ z ↦
      Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ) + (τ : ℂ) * counterexampleAcc z
    IsCauchyHorizonRoot μ 2 ∧ μ ^ 2 < 8 ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1,
        hamiltonianAction μ 1 0 z (hyperboloidalBlackening μ z)
          (hyperboloidalBlackeningDeriv μ z) (hp z) (hyperboloidalHeightSecondDeriv μ 2 z)
          (χ 0 z) (χ_z 0 z) (2 : ℂ) (χ_t 0 z) (Complex.I * ((2 * z - 3 * z ^ 2 : ℝ) : ℂ)) =
          (Complex.I * χ_t 0 z, Complex.I * counterexampleAcc z)) ∧
      deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        μ * (31571 / 1295910) ∧
      0 < deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 ∧
      -2 * Complex.normSq (χ_t 0 1) +
        μ * chargeFluxRegular μ 1 2 (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 ∧
      deriv (fun τ ↦ scalarCharge μ 1 (hyperboloidalHeightDeriv μ 2) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 ∧
      deriv (fun τ ↦ canonicalScalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 := by
  intro μ hp χ χ_z χ_t
  have hμ2 : μ ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
  have hμ8 : μ ^ 2 < 8 := by linarith
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hroot : IsCauchyHorizonRoot μ 2 := isCauchyHorizonRoot_two
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by norm_num)
  let χ_zz : ℝ → ℝ → ℂ := fun _ _ ↦ 2
  let χ_tz : ℝ → ℝ → ℂ := fun _ z ↦ Complex.I * ((2 * z - 3 * z ^ 2 : ℝ) : ℂ)
  let χ_tt : ℝ → ℝ → ℂ := fun _ z ↦ counterexampleAcc z
  have hacc_cont : ContinuousOn counterexampleAcc (Set.Icc 0 1) := by
    rw [funext counterexampleAcc_def]
    fun_prop (disch := intro z hz; exact (counterexample_den_pos hz.1).ne')
  have hacc_prod : ContinuousOn (fun p : ℝ × ℝ ↦ counterexampleAcc p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hacc_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2
  have hχ_cont : ContinuousOn χ.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ ((p.2 ^ 2 : ℝ) : ℂ) +
      (p.1 : ℂ) * (Complex.I * ((p.2 ^ 2 * (1 - p.2) : ℝ) : ℂ)) +
      ((p.1 ^ 2 / 2 : ℝ) : ℂ) * counterexampleAcc p.2) (Set.univ ×ˢ Set.Icc 0 1)
    fun_prop
  have hχz_cont : ContinuousOn χ_z.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ ((2 * p.2 : ℝ) : ℂ) +
      (p.1 : ℂ) * (Complex.I * ((2 * p.2 - 3 * p.2 ^ 2 : ℝ) : ℂ))) (Set.univ ×ˢ Set.Icc 0 1)
    fun_prop
  have hχt_cont : ContinuousOn χ_t.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I * ((p.2 ^ 2 * (1 - p.2) : ℝ) : ℂ) +
      (p.1 : ℂ) * counterexampleAcc p.2) (Set.univ ×ˢ Set.Icc 0 1)
    fun_prop
  have hχtz_cont : ContinuousOn χ_tz.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I * ((2 * p.2 - 3 * p.2 ^ 2 : ℝ) : ℂ))
      (Set.univ ×ˢ Set.Icc 0 1)
    fun_prop
  have hχtt_cont : ContinuousOn χ_tt.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := hacc_prod
  have hofR : ∀ {f : ℝ → ℝ} {f' τ : ℝ}, HasDerivAt f f' τ →
      HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) τ :=
    fun h ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hχ_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ := fun τ _ z _ ↦ by
    have h1 := ((hofR (hasDerivAt_id' τ)).mul_const
      (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ))).const_add ((z ^ 2 : ℝ) : ℂ)
    have h2 := (hofR (((hasDerivAt_pow 2 τ).div_const 2).congr_deriv
      (by norm_num; ring))).mul_const (counterexampleAcc z)
    exact (h1.fun_add h2).congr_deriv (by simp [χ_t])
  have hχz_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ := fun τ _ z _ ↦
    (((hofR (hasDerivAt_id' τ)).mul_const
      (Complex.I * ((2 * z - 3 * z ^ 2 : ℝ) : ℂ))).const_add ((2 * z : ℝ) : ℂ)).congr_deriv
      (by simp [χ_tz])
  have hχt_dt : ∀ τ ∈ Set.univ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ := fun τ _ z _ ↦
    (((hofR (hasDerivAt_id' τ)).mul_const (counterexampleAcc z)).const_add
      (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ))).congr_deriv (by simp [χ_tt])
  have hχ0 : ∀ x, χ 0 x = ((x ^ 2 : ℝ) : ℂ) := fun x ↦ by simp [χ]
  have hχz0 : ∀ x, χ_z 0 x = ((2 * x : ℝ) : ℂ) := fun x ↦ by simp [χ_z]
  have hχt0 : ∀ x, χ_t 0 x = Complex.I * ((x ^ 2 * (1 - x) : ℝ) : ℂ) := fun x ↦ by simp [χ_t]
  have hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ 0) (χ_z 0 z) z := fun z _ ↦ by
    rw [funext hχ0]
    exact (hofR (hasDerivAt_pow 2 z)).congr_deriv (by simp [hχz0])
  have hχz_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z 0) (χ_zz 0 z) z := fun z _ ↦ by
    rw [funext hχz0]
    exact (hofR (hasDerivAt_const_mul 2 (x := z))).congr_deriv (by simp [χ_zz])
  have hχt_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t 0) (χ_tz 0 z) z := fun z _ ↦ by
    rw [funext hχt0]
    have hd_r : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x)) (2 * z - 3 * z ^ 2) z :=
      ((hasDerivAt_pow 2 z).fun_mul ((hasDerivAt_const z (1 : ℝ)).fun_sub
        (hasDerivAt_id' z))).congr_deriv (by norm_num; ring)
    exact (hofR hd_r).const_mul Complex.I
  have hpde : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      hamiltonianAction μ 1 0 z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hp z) (hyperboloidalHeightSecondDeriv μ 2 z)
        (χ 0 z) (χ_z 0 z) (χ_zz 0 z) (χ_t 0 z) (χ_tz 0 z) =
        (Complex.I * χ_t 0 z, Complex.I * χ_tt 0 z) := fun z hz ↦ by
    simpa [χ, χ_z, χ_zz, χ_t, χ_tz, χ_tt, μ, hp] using counterexample_pde hz.1 hz.2
  have hQ := hasDerivAt_scalarCharge hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde
  have hE := (hasDerivAt_scalarEnergy hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde).1
  have hC := hasDerivAt_canonicalScalarEnergy hμ12 hroot Filter.univ_mem hχ_cont hχz_cont hχt_cont
    hχtz_cont hχtt_cont hχ_dt hχz_dt hχt_dt hχ_dz hχz_dz hχt_dz hpde
  have hbdry : -2 * Complex.normSq (χ_t 0 1) +
      μ * chargeFluxRegular μ 1 2 (χ 0 1) (χ_z 0 1) (χ_t 0 1) 1 = 0 := by simp [χ_t]
  have hQ_zero :
      deriv (fun τ ↦ scalarCharge μ 1 (hyperboloidalHeightDeriv μ 2) ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
        0 := by
    rw [hQ.deriv, chargeFluxRegular_one]; simp [χ_t]
  have hint_J : ∫ z in (0 : ℝ)..1, chargeFluxRegular μ 1 2 (χ 0 z) (χ_z 0 z) (χ_t 0 z) z =
      31571 / 1295910 := by
    let F : ℝ → ℝ := fun z ↦ (2 / 187 : ℝ) *
      (-(42 / 11) * z ^ 11 - (29 / 10) * z ^ 10 + (17 / 9) * z ^ 9 +
        (34 / 8) * z ^ 8 + (20 / 7) * z ^ 7)
    have hrew : (fun z ↦ chargeFluxRegular μ 1 2 (χ 0 z) (χ_z 0 z) (χ_t 0 z) z) =
        fun z ↦ (2 / 187 : ℝ) * (-42 * z ^ 10 - 29 * z ^ 9 + 17 * z ^ 8 +
          34 * z ^ 7 + 20 * z ^ 6) := by
      ext z; rw [chargeFluxRegular_def, hyperboloidalShiftPoly_def, hχ0, hχz0, hχt0]
      have hre1 : (Complex.I * starRingEnd ℂ ((z ^ 2 : ℝ) : ℂ) *
          (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ))).re = -(z ^ 4 * (1 - z)) := by
        have h : Complex.I * starRingEnd ℂ ((z ^ 2 : ℝ) : ℂ) *
            (Complex.I * ((z ^ 2 * (1 - z) : ℝ) : ℂ)) =
            (Complex.I * Complex.I) * ((z ^ 4 * (1 - z) : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal]; push_cast; ring
        rw [h, Complex.I_mul_I, neg_one_mul, Complex.neg_re, Complex.ofReal_re]
      have hre2 : (Complex.I * starRingEnd ℂ ((z ^ 2 : ℝ) : ℂ) * ((2 * z : ℝ) : ℂ)).re = 0 := by
        simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre1, hre2]; ring
    rw [hrew]
    have hF_deriv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
        ((2 / 187 : ℝ) * (-42 * z ^ 10 - 29 * z ^ 9 + 17 * z ^ 8 + 34 * z ^ 7 + 20 * z ^ 6)) z :=
      fun z _ ↦ by
        have d11 := (hasDerivAt_pow 11 z).const_mul (-(42 / 11 : ℝ))
        have d10 := (hasDerivAt_pow 10 z).const_mul (29 / 10 : ℝ)
        have d9 := (hasDerivAt_pow 9 z).const_mul (17 / 9 : ℝ)
        have d8 := (hasDerivAt_pow 8 z).const_mul (34 / 8 : ℝ)
        have d7 := (hasDerivAt_pow 7 z).const_mul (20 / 7 : ℝ)
        exact (((((d11.fun_sub d10).fun_add d9).fun_add d8).fun_add d7).const_mul
          (2 / 187 : ℝ)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    dsimp only [F]; norm_num
  have hnorm0 : -2 * Complex.normSq (χ_t 0 1) = 0 := by simp [χ_t]
  have hE_val : deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 =
      μ * (31571 / 1295910) := by rw [hE.deriv, hint_J, hnorm0, zero_add]
  have hE_pos : 0 < deriv (fun τ ↦ scalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 := by
    rw [hE_val]; positivity
  have hC_zero : deriv (fun τ ↦ canonicalScalarEnergy μ 1 0 hp ⟨χ τ, χ_z τ, χ_t τ⟩) 0 = 0 := by
    rw [hC.deriv, hbdry]
  exact ⟨hroot, hμ8, hpde, hE_val, hE_pos, hbdry, hQ_zero, hC_zero⟩

end Papers.arxiv_2503_05871
