module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Hosseini, I. V. Karlin, "Linear
   stability of lattice Boltzmann models with non-ideal equation of state",
   arXiv:2503.07646 (v1), https://arxiv.org/abs/2503.07646v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2503_07646.Equilibrium
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chapman--Enskog Hydrodynamic Limit and Spectral Dispersion--Dissipation Analysis

This module formalizes under standard Lean axioms the hydrodynamic eigen-mode analysis,
multi-scale Chapman--Enskog expansion, and linearized spectral dispersion--dissipation theory from
S. A. Hosseini and I. V. Karlin, *Linear stability of lattice Boltzmann models with non-ideal
equation of state* (`arXiv:2503.07646v1`).

We establish the one-dimensional Euler propagation speeds $c^\pm = u \pm \varsigma_\rho$, transport
factors $\mathcal{A}$ and $\mathcal{B}$, acoustic attenuation rates $\mathcal{R}^\pm$, and the
equivalence between $\mathcal{R}^\pm \ge 0$ and $0 \le c^+ \le 1$, $-1 \le c^- \le 0$ (with
velocity intervals for shallow water and van der Waals equations of state). Next, we formalize the
characteristic Taylor theorem and the $D$-dimensional Chapman--Enskog expansion on
$\mathrm{D}D\mathrm{Q}3^D$, proving order-$\varepsilon$ conservation laws, bulk viscosity $\eta$,
and $\rho\bm{\pi}^{\mathrm{neq}} = \bm{T} + \bm{T}'$ for all $D \ge 1$. Finally, we formalize the
Fourier operators and characteristic polynomials for the target Navier--Stokes and Chapman--Enskog
systems, proving exact shear roots, exact and $O(k^3)$ acoustic dispersion relations, axis-aligned
splitting, third-moment dissipation bias, and independence of $\pi^* \ge 0$ from hyperbolicity.

## Main declarations

* `hydroModePlus`, `hydroModeMinus`, `viscosityFactor1D`, `compressibilityError1D`,
  `attenuationRatePlus`, `attenuationRateMinus`, `IsHydroModeBounded`, `IsDimHydroModeBounded`,
  `attenuationRates_nonneg_iff_isHydroModeBounded`, `isHydroModeBounded_hydroModes_iff_abs_le_min`.
* `taylor_secondOrder_isBigO`, `characteristicRay_lbgk_taylor_isBigO`,
  `chapmanEnskog_order1_continuity`, `chapmanEnskog_order1_momentum`, `bulkViscosity`,
  `targetViscousStress`, `targetViscousStress2D`, `deviationStress`,
  `chapmanEnskog_neqStress_eq_add_deviationStress`, `chapmanEnskog_neqStress_dim1`.
* `nsFourierMatrix2D`, `nsShearFreq2D`, `nsAcousticFreqExact2D`, `nsAcousticFreqApprox2D`,
  `ceFourierMatrix1D`, `ceAcousticFreqExact1D`, `ceFourierMatrix2D`,
  `ceAcousticFreqExact1D_sub_approx_isBigO`, `aeval_charpoly_ceFourierMatrix2D_ky_zero`,
  `ceAcousticDissipation_eq_ns_iff_errorDiag_zero`, `vdw_hyperbolic_and_piStar_neg`.

## Source correspondence

* Section III.A, Figs. 2--4, and Section IV.D: Section 1 below.
* Section IV.B and Appendix A: Section 2 below.
* Section IV.A--C and Appendix B: Section 3 below.

## Formalization Notes

1. Section III.A, Eq. (26) prints $\frac{\delta x}{\delta t} \le u - \varsigma_\rho \le 0$
   without a minus sign, which is empty for $\delta x, \delta t > 0$
   (`not_pos_div_le_and_le_zero`, `not_printed_condition1_SWE_shallowWater`); rescaling Eq. (25)
   gives $-\frac{\delta x}{\delta t} \le u - \varsigma_\rho \le 0$
   (`IsDimHydroModeBounded`, `isDimHydroModeBounded_iff_isHydroModeBounded`).
2. Appendix A, Eq. (A14) writes trace coefficient $-1$ (from 2D Eq. (34)) next to
   $D$-dimensional Eq. (A16), whereas Appendix B, Eq. (B3) uses $-2 / D$
   (`targetViscousStress_dim2_eq`, `targetViscousStress_ne_targetViscousStress2D`,
   `chapmanEnskog_neqStress_eq_add_deviationStress`).
3. Appendix B, Eq. (B6) and Eq. (B8) correspond to the conjugate phase
   $\exp[\mathrm{i}(\omega t - \bm{k}\cdot\bm{r})]$ relative to Eq. (B4)
   (`hasDerivAt_planeWaveStandard_vs_conjugate`), and Eqs. (36) and (B10)--(B11) omit the
   $+ O(k^3)$ acoustic remainder
   (`aeval_nsAcousticFreqApprox2D_charpoly_ne_zero`, `nsAcousticFreqExact2D_sub_approx_isBigO`).
-/

public section

namespace Papers.arxiv_2503_07646

/-! ### 1. One-dimensional hydrodynamic eigen-modes, transport factors, and attenuation rates -/

/-- Forward one-dimensional Euler acoustic propagation speed $c^+ = u + \varsigma_\rho$. -/
def hydroModePlus (u ςρ : ℝ) : ℝ := u + ςρ
theorem hydroModePlus_def (u ςρ : ℝ) : hydroModePlus u ςρ = u + ςρ := by rfl

/-- Backward one-dimensional Euler acoustic propagation speed $c^- = u - \varsigma_\rho$. -/
def hydroModeMinus (u ςρ : ℝ) : ℝ := u - ςρ
theorem hydroModeMinus_def (u ςρ : ℝ) : hydroModeMinus u ςρ = u - ςρ := by rfl

/-- For $\varsigma_\rho \ge 0$, the backward acoustic speed does not exceed the forward speed. -/
theorem hydroModeMinus_le_hydroModePlus {u ςρ : ℝ} (h : 0 ≤ ςρ) :
    hydroModeMinus u ςρ ≤ hydroModePlus u ςρ := by
  rw [hydroModeMinus_def, hydroModePlus_def]; linarith

/-- For $\varsigma_\rho > 0$, the backward acoustic speed is strictly below the forward speed. -/
theorem hydroModeMinus_lt_hydroModePlus {u ςρ : ℝ} (h : 0 < ςρ) :
    hydroModeMinus u ςρ < hydroModePlus u ςρ := by
  rw [hydroModeMinus_def, hydroModePlus_def]; linarith

/-- Difference identity $c^+ - c^- = 2 \varsigma_\rho$ between acoustic propagation speeds. -/
theorem hydroModePlus_sub_hydroModeMinus (u ςρ : ℝ) :
    hydroModePlus u ςρ - hydroModeMinus u ςρ = 2 * ςρ := by
  rw [hydroModePlus_def, hydroModeMinus_def]; ring

/-- Sum identity $c^+ + c^- = 2 u$ relating acoustic propagation speeds to flow velocity. -/
theorem hydroModePlus_add_hydroModeMinus (u ςρ : ℝ) :
    hydroModePlus u ςρ + hydroModeMinus u ςρ = 2 * u := by
  rw [hydroModePlus_def, hydroModeMinus_def]; ring

/-- Product identity $(c^+ - u)(c^- - u) = -\varsigma_\rho^2$ for shifted propagation speeds. -/
theorem sub_mul_sub_hydroModes (u ςρ : ℝ) :
    (hydroModePlus u ςρ - u) * (hydroModeMinus u ςρ - u) = -ςρ ^ 2 := by
  rw [hydroModePlus_def, hydroModeMinus_def]; ring

/-- One-dimensional LBGK viscosity factor
$\mathcal{A} = \frac{1}{2\varsigma^2}\left(3\varsigma^2 - (c^+)^2 - (c^-)^2 - c^+ c^-\right)$. -/
noncomputable def viscosityFactor1D (ς cPlus cMinus : ℝ) : ℝ :=
  (1 / (2 * ς ^ 2)) * (3 * ς ^ 2 - cPlus ^ 2 - cMinus ^ 2 - cPlus * cMinus)
theorem viscosityFactor1D_def (ς cPlus cMinus : ℝ) : viscosityFactor1D ς cPlus cMinus =
    (1 / (2 * ς ^ 2)) * (3 * ς ^ 2 - cPlus ^ 2 - cMinus ^ 2 - cPlus * cMinus) := by rfl

/-- One-dimensional LBGK compressibility error coefficient
$\mathcal{B} = \frac{3\varsigma^2}{2}(c^+ + c^-) - \frac{1}{2}\left((c^+)^3 + (c^-)^3\right)$. -/
noncomputable def compressibilityError1D (ς cPlus cMinus : ℝ) : ℝ :=
  (3 * ς ^ 2 / 2) * (cPlus + cMinus) - (1 / 2) * (cPlus ^ 3 + cMinus ^ 3)
theorem compressibilityError1D_def (ς cPlus cMinus : ℝ) : compressibilityError1D ς cPlus cMinus =
    (3 * ς ^ 2 / 2) * (cPlus + cMinus) - (1 / 2) * (cPlus ^ 3 + cMinus ^ 3) := by rfl

/-- Algebraic evaluation $2 \mathcal{A} \rho \varsigma^2 = \rho (3\varsigma^2 - \varsigma_\rho^2 -
3 u^2)$ at $c^\pm = u \pm \varsigma_\rho$ for $\varsigma \neq 0$. -/
theorem two_mul_viscosityFactor1D_hydroModes {ς : ℝ} (hς : ς ≠ 0) (ρ u ςρ : ℝ) :
    2 * viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) * ρ * ς ^ 2 =
      ρ * (3 * ς ^ 2 - ςρ ^ 2 - 3 * u ^ 2) := by
  rw [viscosityFactor1D_def, hydroModePlus_def, hydroModeMinus_def]; field_simp; ring

/-- Algebraic evaluation $\mathcal{B} = 3 \varsigma^2 u - u^3 - 3 u \varsigma_\rho^2$ at
$c^\pm = u \pm \varsigma_\rho$. -/
theorem compressibilityError1D_hydroModes (ς u ςρ : ℝ) :
    compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) =
      3 * ς ^ 2 * u - u ^ 3 - 3 * u * ςρ ^ 2 := by
  rw [compressibilityError1D_def, hydroModePlus_def, hydroModeMinus_def]; ring

/-- Forward one-dimensional acoustic attenuation rate
$\mathcal{R}^+ = \frac{c^+ (3\varsigma^2 - (c^+)^2)}{\varsigma^2 (c^+ - c^-)}$. -/
noncomputable def attenuationRatePlus (ς cPlus cMinus : ℝ) : ℝ :=
  cPlus * (3 * ς ^ 2 - cPlus ^ 2) / (ς ^ 2 * (cPlus - cMinus))
theorem attenuationRatePlus_def (ς cPlus cMinus : ℝ) : attenuationRatePlus ς cPlus cMinus =
    cPlus * (3 * ς ^ 2 - cPlus ^ 2) / (ς ^ 2 * (cPlus - cMinus)) := by rfl

/-- Backward one-dimensional acoustic attenuation rate
$\mathcal{R}^- = -\frac{c^- (3\varsigma^2 - (c^-)^2)}{\varsigma^2 (c^+ - c^-)}$. -/
noncomputable def attenuationRateMinus (ς cPlus cMinus : ℝ) : ℝ :=
  -(cMinus * (3 * ς ^ 2 - cMinus ^ 2) / (ς ^ 2 * (cPlus - cMinus)))
theorem attenuationRateMinus_def (ς cPlus cMinus : ℝ) : attenuationRateMinus ς cPlus cMinus =
    -(cMinus * (3 * ς ^ 2 - cMinus ^ 2) / (ς ^ 2 * (cPlus - cMinus))) := by rfl

/-- Decomposition of $\mathcal{R}^+$ in terms of $\mathcal{A}$ and $\mathcal{B}$ at
$c^\pm = u \pm \varsigma_\rho$ for $\varsigma \neq 0$ and $\varsigma_\rho \neq 0$. -/
theorem attenuationRatePlus_hydroModes {ς ςρ : ℝ} (hς : ς ≠ 0) (hςρ : ςρ ≠ 0) (u : ℝ) :
    attenuationRatePlus ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) =
      viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) +
        compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) / (2 * ςρ * ς ^ 2) := by
  rw [attenuationRatePlus_def, viscosityFactor1D_def, compressibilityError1D_def,
    hydroModePlus_def, hydroModeMinus_def]
  rw [show u + ςρ - (u - ςρ) = 2 * ςρ by ring]; field_simp; ring

/-- Decomposition of $\mathcal{R}^-$ in terms of $\mathcal{A}$ and $\mathcal{B}$ at
$c^\pm = u \pm \varsigma_\rho$ for $\varsigma \neq 0$ and $\varsigma_\rho \neq 0$. -/
theorem attenuationRateMinus_hydroModes {ς ςρ : ℝ} (hς : ς ≠ 0) (hςρ : ςρ ≠ 0) (u : ℝ) :
    attenuationRateMinus ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) =
      viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) -
        compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) / (2 * ςρ * ς ^ 2) := by
  rw [attenuationRateMinus_def, viscosityFactor1D_def, compressibilityError1D_def,
    hydroModePlus_def, hydroModeMinus_def]
  rw [show u + ςρ - (u - ςρ) = 2 * ςρ by ring]; field_simp; ring

/-- Dimensionless hydrodynamic eigen-mode stability condition $0 \le c^+ \le 1$,
$-1 \le c^- \le 0$. -/
def IsHydroModeBounded (cPlus cMinus : ℝ) : Prop :=
  0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0
theorem isHydroModeBounded_def (cPlus cMinus : ℝ) :
    IsHydroModeBounded cPlus cMinus = (0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0) := by rfl
theorem isHydroModeBounded_iff (cPlus cMinus : ℝ) :
    IsHydroModeBounded cPlus cMinus ↔ 0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0 := Iff.rfl

/-- For ordered eigen-modes $c^- < c^+$ on $\mathrm{D}1\mathrm{Q}3$ ($\varsigma = 1 / \sqrt{3}$),
both acoustic attenuation rates $\mathcal{R}^+$ and $\mathcal{R}^-$ are nonnegative if and only if
$0 \le c^+ \le 1$ and $-1 \le c^- \le 0$. -/
theorem attenuationRates_nonneg_iff_isHydroModeBounded {cPlus cMinus : ℝ} (hc : cMinus < cPlus) :
    0 ≤ attenuationRatePlus latticeSoundSpeed cPlus cMinus ∧
        0 ≤ attenuationRateMinus latticeSoundSpeed cPlus cMinus ↔
      IsHydroModeBounded cPlus cMinus := by
  have hden : 0 < latticeSoundSpeed ^ 2 * (cPlus - cMinus) :=
    mul_pos (sq_pos_of_pos latticeSoundSpeed_pos) (sub_pos.mpr hc)
  rw [attenuationRatePlus_def, attenuationRateMinus_def, three_mul_latticeSoundSpeed_sq,
    neg_div', le_div_iff₀ hden, le_div_iff₀ hden, zero_mul, isHydroModeBounded_iff]
  refine ⟨fun ⟨hp, hm⟩ ↦ ?_, fun ⟨hp0, hp1, hm1, hm0⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hcPlus_gt : -1 < cPlus := by
    by_contra hle; push Not at hle; nlinarith [lt_of_lt_of_le hc hle]
  have hcPlus_nonneg : 0 ≤ cPlus := by by_contra hlt; push Not at hlt; nlinarith
  have hcPlus_le : cPlus ≤ 1 := by by_contra hgt; push Not at hgt; nlinarith
  have hcMinus_lt_one : cMinus < 1 := lt_of_lt_of_le hc hcPlus_le
  exact ⟨hcPlus_nonneg, hcPlus_le, by by_contra hlt; push Not at hlt; nlinarith,
    by by_contra hgt; push Not at hgt; nlinarith⟩

/-- Dimensional hydrodynamic eigen-mode stability condition
$0 \le u + \varsigma_\rho \le \frac{\delta x}{\delta t}$ and
$-\frac{\delta x}{\delta t} \le u - \varsigma_\rho \le 0$. -/
def IsDimHydroModeBounded (δx δt u ςρ : ℝ) : Prop :=
  0 ≤ u + ςρ ∧ u + ςρ ≤ δx / δt ∧ -(δx / δt) ≤ u - ςρ ∧ u - ςρ ≤ 0
theorem isDimHydroModeBounded_def (δx δt u ςρ : ℝ) : IsDimHydroModeBounded δx δt u ςρ =
    (0 ≤ u + ςρ ∧ u + ςρ ≤ δx / δt ∧ -(δx / δt) ≤ u - ςρ ∧ u - ςρ ≤ 0) := by rfl
theorem isDimHydroModeBounded_iff (δx δt u ςρ : ℝ) : IsDimHydroModeBounded δx δt u ςρ ↔
    0 ≤ u + ςρ ∧ u + ςρ ≤ δx / δt ∧ -(δx / δt) ≤ u - ςρ ∧ u - ςρ ≤ 0 := Iff.rfl

/-- For $\delta x > 0$ and $\delta t > 0$, dimensional eigen-mode boundedness is equivalent to
dimensionless boundedness of $(u \pm \varsigma_\rho) / (\delta x / \delta t)$. -/
theorem isDimHydroModeBounded_iff_isHydroModeBounded {δx δt u ςρ : ℝ}
    (hδx : 0 < δx) (hδt : 0 < δt) : IsDimHydroModeBounded δx δt u ςρ ↔
      IsHydroModeBounded ((u + ςρ) / (δx / δt)) ((u - ςρ) / (δx / δt)) := by
  have hc : 0 < δx / δt := div_pos hδx hδt
  rw [isDimHydroModeBounded_iff, isHydroModeBounded_iff, le_div_iff₀ hc, div_le_one hc,
    le_div_iff₀ hc, div_le_iff₀ hc]; simp

/-- In lattice units $\delta x = \delta t = 1$, dimensional boundedness coincides with
`IsHydroModeBounded (hydroModePlus u ςρ) (hydroModeMinus u ςρ)`. -/
theorem isDimHydroModeBounded_one_one_iff (u ςρ : ℝ) : IsDimHydroModeBounded 1 1 u ςρ ↔
    IsHydroModeBounded (hydroModePlus u ςρ) (hydroModeMinus u ςρ) := by
  rw [isDimHydroModeBounded_iff, isHydroModeBounded_iff, hydroModePlus_def, hydroModeMinus_def]
  norm_num

/-- For $\delta x > 0$ and $\delta t > 0$, no real $y$ satisfies $\frac{\delta x}{\delta t} \le y
\le 0$. -/
theorem not_pos_div_le_and_le_zero {δx δt y : ℝ} (hδx : 0 < δx) (hδt : 0 < δt) :
    ¬ (δx / δt ≤ y ∧ y ≤ 0) := by
  rintro ⟨h1, h2⟩; linarith [div_pos hδx hδt]

/-- On the resting shallow water state $g = 2 / 3$, $\rho = 1$, $u = 0$, $\delta x = \delta t = 1$,
all standing hyperbolicity and boundedness conditions hold while the un-negated lower bound
$\frac{\delta x}{\delta t} \le u - \varsigma_\rho \le 0$ fails. -/
theorem not_printed_condition1_SWE_shallowWater :
    let ςρ := eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1;
    IsHyperbolicEOSAt (shallowWaterPiStar (2 / 3)) 1 ∧
      IsNonIdealAt (shallowWaterPiStar (2 / 3)) 1 ∧
      IsHydroModeBounded (hydroModePlus 0 ςρ) (hydroModeMinus 0 ςρ) ∧
      IsDimHydroModeBounded 1 1 0 ςρ ∧ ¬ ((1 : ℝ) / 1 ≤ 0 - ςρ ∧ 0 - ςρ ≤ 0) := by
  dsimp only
  have hς : eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1 = Real.sqrt (2 / 3) := by
    rw [eosSoundSpeed_shallowWater]; norm_num
  have hle1 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have hge0 : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  have hbnd : IsHydroModeBounded (hydroModePlus 0 (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1))
      (hydroModeMinus 0 (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1)) := by
    rw [isHydroModeBounded_iff, hydroModePlus_def, hydroModeMinus_def, hς]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨isHyperbolicEOSAt_shallowWater (by norm_num), isNonIdealAt_shallowWater (by norm_num) 1,
    hbnd, (isDimHydroModeBounded_one_one_iff _ _).mpr hbnd,
    not_pos_div_le_and_le_zero zero_lt_one zero_lt_one⟩

/-- Eigen-mode boundedness holds iff $|u| \le \min(\varsigma_\rho, 1 - \varsigma_\rho)$. -/
theorem isHydroModeBounded_hydroModes_iff_abs_le_min (u ςρ : ℝ) :
    IsHydroModeBounded (hydroModePlus u ςρ) (hydroModeMinus u ςρ) ↔ |u| ≤ min ςρ (1 - ςρ) := by
  rw [isHydroModeBounded_iff, hydroModePlus_def, hydroModeMinus_def, le_min_iff, abs_le, abs_le]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- When $\varsigma_\rho > 1$, no flow velocity $u \in \mathbb{R}$ satisfies eigen-mode
boundedness. -/
theorem not_isHydroModeBounded_hydroModes_of_one_lt {ςρ : ℝ} (h : 1 < ςρ) (u : ℝ) :
    ¬ IsHydroModeBounded (hydroModePlus u ςρ) (hydroModeMinus u ςρ) := by
  rw [isHydroModeBounded_hydroModes_iff_abs_le_min, le_min_iff]; rintro ⟨_, h2⟩
  linarith [abs_nonneg u]

/-- At $\varsigma_\rho = \varsigma = 1 / \sqrt{3}$, the maximal stable flow speed equals
$u^{\mathrm{max}} = 1 - 1 / \sqrt{3} \in (0.4226, 0.4227)$. -/
theorem maxVelocityAtLatticeSoundSpeed_bounds :
    min latticeSoundSpeed (1 - latticeSoundSpeed) = 1 - latticeSoundSpeed ∧
      0.4226 < 1 - latticeSoundSpeed ∧ 1 - latticeSoundSpeed < 0.4227 := by
  have hgt : 0.5773 < latticeSoundSpeed := by
    rw [latticeSoundSpeed_def, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 0.5773) ▸
      Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < (1 / 0.5773) ^ 2)
    nlinarith
  have hlt : latticeSoundSpeed < 0.5774 := by
    rw [latticeSoundSpeed_def, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 0.5774) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 / 0.5774 : ℝ) ^ 2 < 3)
    nlinarith
  exact ⟨min_eq_right (by linarith), by linarith, by linarith⟩

/-- For the shallow water state $g = 2 / 3$, $\rho = 1$, eigen-mode boundedness holds iff
$|u| \le 1 - \sqrt{2 / 3} \in (0.1835, 0.1836)$. -/
theorem isHydroModeBounded_shallowWater_fig3_iff (u : ℝ) :
    (IsHydroModeBounded (hydroModePlus u (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1))
        (hydroModeMinus u (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1)) ↔
      |u| ≤ 1 - Real.sqrt (2 / 3)) ∧
      0.1835 < 1 - Real.sqrt (2 / 3) ∧ 1 - Real.sqrt (2 / 3) < 0.1836 := by
  have hς : eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1 = Real.sqrt (2 / 3) := by
    rw [eosSoundSpeed_shallowWater]; norm_num
  have hlt : Real.sqrt (2 / 3) < 0.8165 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8165) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt : 0.8164 < Real.sqrt (2 / 3) := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8164) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith, by linarith⟩
  rw [isHydroModeBounded_hydroModes_iff_abs_le_min, hς, min_eq_right (by linarith)]

/-- Shallow water at $g = 2 / 3$, $\rho = 1$ fails unconditional stability on $u \in [-1, 1]$. -/
theorem not_unconditional_isHydroModeBounded_shallowWater_fig3 :
    (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 ∧ ¬ IsHydroModeBounded
      (hydroModePlus (1 / 2) (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1))
      (hydroModeMinus (1 / 2) (eosSoundSpeed (shallowWaterPiStar (2 / 3)) 1)) := by
  rcases isHydroModeBounded_shallowWater_fig3_iff (1 / 2) with ⟨hiff, _, hhi⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hiff, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-- For the subcritical van der Waals vapor state $R = 1$, $a = 1 / 49$, $b = 2 / 21$,
$T = \frac{4}{5} T_c$, $\rho = \frac{6}{25} \rho_c$, eigen-mode boundedness holds iff
$|u| \le \varsigma_\rho < 0.1605$, failing at $u = 1 / 2 \in [-1, 1]$. -/
theorem isHydroModeBounded_vanDerWaals_fig4_iff (u : ℝ) :
    let T := (4 / 5 : ℝ) * vdwCritTemp 1 (1 / 49) (2 / 21);
    let ρ := (6 / 25 : ℝ) * vdwCritDensity (2 / 21);
    let ςρ := eosSoundSpeed (vanDerWaalsPiStar 1 T (1 / 49) (2 / 21)) ρ;
    (IsHydroModeBounded (hydroModePlus u ςρ) (hydroModeMinus u ςρ) ↔ |u| ≤ ςρ) ∧
      0.1603 < ςρ ∧ ςρ < 0.1605 ∧
      ¬ IsHydroModeBounded (hydroModePlus (1 / 2) ςρ) (hydroModeMinus (1 / 2) ςρ) := by
  dsimp only; rcases eosSoundSpeed_vdw_fig4_bounds with ⟨_, hlo, hhi⟩
  set ςρ := eosSoundSpeed
    (vanDerWaalsPiStar 1 ((4 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21))
    ((6 / 25) * vdwCritDensity (2 / 21))
  have hmin : min ςρ (1 - ςρ) = ςρ := min_eq_left (by linarith)
  refine ⟨by rw [isHydroModeBounded_hydroModes_iff_abs_le_min, hmin], hlo, hhi, ?_⟩
  rw [isHydroModeBounded_hydroModes_iff_abs_le_min, hmin,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-! ### 2. Characteristic Taylor theorem and $D$-dimensional Chapman--Enskog expansion -/

/-- Second-order Taylor expansion with $O(\delta t^3)$ remainder at $0$ for any $C^3$ function
$\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem taylor_secondOrder_isBigO {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    (fun δt : ℝ ↦ φ δt - φ 0 - δt * deriv φ 0 - (δt ^ 2 / 2) * deriv (deriv φ) 0) =O[nhds 0]
      (fun δt : ℝ ↦ δt ^ 3) := by
  have hlo : (fun δt : ℝ ↦ φ δt - taylorWithinEval φ 3 Set.univ 0 δt) =O[nhds 0]
      (fun δt : ℝ ↦ δt ^ 3) := by
    simpa [sub_zero] using (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ).isBigO
  have hcubic : (fun δt : ℝ ↦ (6⁻¹ : ℝ) * iteratedDeriv 3 φ 0 * δt ^ 3) =O[nhds 0]
      (fun δt : ℝ ↦ δt ^ 3) :=
    (Asymptotics.isBigO_refl (fun δt : ℝ ↦ δt ^ 3) (nhds 0)).const_mul_left _
  refine (hlo.add hcubic).congr' (Filter.Eventually.of_forall fun δt ↦ ?_) Filter.EventuallyEq.rfl
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq, Nat.factorial, Nat.cast_one, Nat.cast_ofNat, sub_zero, smul_eq_mul]
  change (φ δt - _) + _ = _; ring

/-- Discrete characteristic ray $s \mapsto f(\bm{r} + s \bm{c}_i, t + s)_i$ along velocity $i$. -/
def characteristicRay {D : ℕ} (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ)
    (r : Fin D → ℝ) (t : ℝ) (i : VelDD D) (s : ℝ) : ℝ :=
  f (fun α ↦ r α + velCoord i α * s) (t + s) i
theorem characteristicRay_def {D : ℕ} (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ)
    (r : Fin D → ℝ) (t : ℝ) (i : VelDD D) (s : ℝ) :
    characteristicRay f r t i s = f (fun α ↦ r α + velCoord i α * s) (t + s) i := by rfl
@[simp] theorem characteristicRay_zero {D : ℕ} (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ)
    (r : Fin D → ℝ) (t : ℝ) (i : VelDD D) :
    characteristicRay f r t i 0 = f r t i := by simp [characteristicRay_def]

/-- Characteristic Taylor expansion of the discrete LBGK equation under acoustic scaling
($\delta r = \delta t$) for a $\delta t$-indexed family of population fields $f_{\delta t}$ with
uniformly bounded third characteristic derivative along $[0, \delta t]$:
$2\beta(f_i^{\mathrm{eq}} - f_i) - \delta t\,\mathcal{D}_t f_i -
\frac{\delta t^2}{2}\mathcal{D}_t^2 f_i = O(\delta t^3)$ as $\delta t \to 0$. -/
theorem characteristicRay_lbgk_taylor_isBigO {D : ℕ} {β : ℝ} {piStar : ℝ → ℝ}
    {f : ℝ → (Fin D → ℝ) → ℝ → VelDD D → ℝ} {r : Fin D → ℝ} {t : ℝ} {i : VelDD D}
    (hlbgk : ∀ᶠ δt in nhds 0, SatisfiesLBGK β δt δt piStar (f δt))
    (hreg : ∀ᶠ δt in nhds 0, ContDiff ℝ 3 (characteristicRay (f δt) r t i))
    (hbound : ∃ C : ℝ, ∀ᶠ δt in nhds 0, ∀ s ∈ Set.uIcc 0 δt,
      |iteratedDeriv 3 (characteristicRay (f δt) r t i) s| ≤ C) :
    (fun δt : ℝ ↦
      2 * β * (equilibriumPop (piStar (macroDensity (f δt r t))) (macroDensity (f δt r t))
          (macroVelocity (f δt r t)) i - f δt r t i) -
        δt * deriv (characteristicRay (f δt) r t i) 0 -
        (δt ^ 2 / 2) * deriv (deriv (characteristicRay (f δt) r t i)) 0) =O[nhds 0]
      (fun δt : ℝ ↦ δt ^ 3) := by
  obtain ⟨C, hC⟩ := hbound
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C| / 6, ?_⟩
  filter_upwards [hlbgk, hreg, hC] with δt hδt hcd hbd
  rw [satisfiesLBGK_iff] at hδt
  have hlbgk_pt : characteristicRay (f δt) r t i δt - characteristicRay (f δt) r t i 0 =
      2 * β * (equilibriumPop (piStar (macroDensity (f δt r t))) (macroDensity (f δt r t))
        (macroVelocity (f δt r t)) i - f δt r t i) := by
    rw [characteristicRay_def, characteristicRay_zero, hδt r t i]
  by_cases h0 : δt = 0
  · subst h0
    have hzero : 2 * β * (equilibriumPop (piStar (macroDensity (f 0 r t)))
        (macroDensity (f 0 r t)) (macroVelocity (f 0 r t)) i - f 0 r t i) = 0 := by
      simpa using hlbgk_pt.symm
    simp [hzero]
  · set φ : ℝ → ℝ := characteristicRay (f δt) r t i
    obtain ⟨s, hs_mem, hs_rem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
      (Ne.symm h0) hcd.contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc 0 δt) := uniqueDiffOn_uIcc (Ne.symm h0)
    have hmem0 : (0 : ℝ) ∈ Set.uIcc 0 δt := Set.left_mem_uIcc
    have hid1 : iteratedDerivWithin 1 φ (Set.uIcc 0 δt) 0 = deriv φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hcd.contDiffAt.of_le (by norm_num)) hmem0,
        iteratedDeriv_one]
    have hid2 : iteratedDerivWithin 2 φ (Set.uIcc 0 δt) 0 = deriv (deriv φ) 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hcd.contDiffAt.of_le (by norm_num)) hmem0,
        iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_succ,
        Function.iterate_zero, Function.comp_apply, Function.comp_apply, id_eq]
    have htay : taylorWithinEval φ 2 (Set.uIcc 0 δt) 0 δt =
        φ 0 + δt * deriv φ 0 + (δt ^ 2 / 2) * deriv (deriv φ) 0 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, hid1, hid2,
        Nat.factorial, Nat.cast_one, sub_zero, smul_eq_mul]
      ring
    have hres : 2 * β * (equilibriumPop (piStar (macroDensity (f δt r t)))
        (macroDensity (f δt r t)) (macroVelocity (f δt r t)) i - f δt r t i) -
        δt * deriv φ 0 - (δt ^ 2 / 2) * deriv (deriv φ) 0 =
        iteratedDeriv 3 φ s * δt ^ 3 / 6 := by
      have hsub : φ δt - taylorWithinEval φ 2 (Set.uIcc 0 δt) 0 δt =
          2 * β * (equilibriumPop (piStar (macroDensity (f δt r t)))
            (macroDensity (f δt r t)) (macroVelocity (f δt r t)) i - f δt r t i) -
          δt * deriv φ 0 - (δt ^ 2 / 2) * deriv (deriv φ) 0 := by
        rw [htay, ← hlbgk_pt]; ring
      rw [← hsub, hs_rem]; norm_num [Nat.factorial]
    rw [hres, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hs_le : |iteratedDeriv 3 φ s| ≤ |C| :=
      (hbd s (Set.uIoo_subset_uIcc_self hs_mem)).trans (le_abs_self C)
    calc |iteratedDeriv 3 φ s| * |δt ^ 3| / 6
        ≤ |C| * |δt ^ 3| / 6 := by gcongr
      _ = |C| / 6 * |δt ^ 3| := by ring

/-- Non-vacuity witness for `characteristicRay_lbgk_taylor_isBigO`: an exact 2D Couette shear
solution at $\beta = 1 / 2$ and $\pi^*(\rho) = \frac{1}{2}\rho$ whose characteristic ray has
nonzero first and second derivatives and nonzero non-equilibrium residual for $0 < \delta t < 1$. -/
theorem characteristicRay_lbgk_taylor_couette_witness :
    let f : ℝ → (Fin 2 → ℝ) → ℝ → VelDD 2 → ℝ := fun δt r _t i ↦
      equilibriumPop (shallowWaterPiStar 1 1) 1 ![r 1 - velCoord i 1 * δt, 0] i
    let r0 : Fin 2 → ℝ := 0
    let i0 : VelDD 2 := fun _ ↦ Vel1D.pos
    (∀ δt : ℝ, SatisfiesLBGK (1 / 2) δt δt (shallowWaterPiStar 1) (f δt)) ∧
    (∀ δt : ℝ, ContDiff ℝ 3 (characteristicRay (f δt) r0 0 i0)) ∧
    (∀ δt s : ℝ, |iteratedDeriv 3 (characteristicRay (f δt) r0 0 i0) s| ≤ 0) ∧
    (∀ δt : ℝ, 0 < δt → δt < 1 →
      2 * (1 / 2) * (equilibriumPop (shallowWaterPiStar 1 (macroDensity (f δt r0 0)))
          (macroDensity (f δt r0 0)) (macroVelocity (f δt r0 0)) i0 - f δt r0 0 i0) ≠ 0) ∧
    deriv (characteristicRay (f 0) r0 0 i0) 0 ≠ 0 ∧
    (∀ δt : ℝ, deriv (deriv (characteristicRay (f δt) r0 0 i0)) 0 ≠ 0) := by
  dsimp only
  let f : ℝ → (Fin 2 → ℝ) → ℝ → VelDD 2 → ℝ := fun δt r _t i ↦
    equilibriumPop (shallowWaterPiStar 1 1) 1 ![r 1 - velCoord i 1 * δt, 0] i
  have hsum2 : ∀ (g : VelDD 2 → ℝ), (∑ i : VelDD 2, g i) =
      ∑ σ0 : Vel1D, ∑ σ1 : Vel1D, g ![σ0, σ1] := fun g ↦ by
    have huniv : (Finset.univ : Finset (VelDD 2)) =
        Finset.image (fun p : Vel1D × Vel1D ↦ ![p.1, p.2]) Finset.univ := by decide
    rw [huniv, Finset.sum_image (fun p _ q _ h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1)),
      Fintype.sum_prod_type]
  have hmoms : ∀ δt r t, macroDensity (f δt r t) = 1 ∧
      macroMomentum (f δt r t) 0 = r 1 ∧ macroMomentum (f δt r t) 1 = 0 := fun δt r t ↦ by
    simp only [macroDensity_def, macroMomentum_def, hsum2, sum_vel1D, f, equilibriumPop_def,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, velCoord_apply,
      vel1DVal_neg, vel1DVal_zero, vel1DVal_pos, psiTriplet_neg, psiTriplet_zero, psiTriplet_pos,
      eqDiagPressure_def, shallowWaterPiStar_def]
    exact ⟨by ring, by ring, by ring⟩
  have hvel : ∀ δt r t, macroVelocity (f δt r t) = ![r 1, 0] := fun δt r t ↦ by
    ext γ; fin_cases γ
    · simp [macroVelocity_def, (hmoms δt r t).2.1, (hmoms δt r t).1]
    · simp [macroVelocity_def, (hmoms δt r t).2.2, (hmoms δt r t).1]
  have hray : ∀ δt, characteristicRay (f δt) 0 0 (fun _ ↦ Vel1D.pos) =
      fun s ↦ (1 / 8 : ℝ) * s ^ 2 + ((1 - 2 * δt) / 8) * s + (δt ^ 2 - δt + 1 / 2) / 8 := by
    intro δt; ext s
    simp only [characteristicRay_def, f, equilibriumPop_def, Fin.prod_univ_two, Fin.isValue,
      Pi.zero_apply, zero_add, velCoord_apply, vel1DVal_pos, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, psiTriplet_pos, eqDiagPressure_def, shallowWaterPiStar_def]
    ring
  have hd1 : ∀ δt, deriv (characteristicRay (f δt) 0 0 (fun _ ↦ Vel1D.pos)) =
      fun s : ℝ ↦ (1 / 4 : ℝ) * s + (1 - 2 * δt) / 8 := fun δt ↦ by
    rw [hray δt]; ext x
    exact ((((hasDerivAt_pow 2 x).const_mul (1 / 8 : ℝ)).add
      ((hasDerivAt_id x).const_mul ((1 - 2 * δt) / 8))).add_const
      ((δt ^ 2 - δt + 1 / 2) / 8)).congr_deriv (by ring) |>.deriv
  have hd2 : ∀ δt, deriv (deriv (characteristicRay (f δt) 0 0 (fun _ ↦ Vel1D.pos))) =
      fun _ : ℝ ↦ (1 / 4 : ℝ) := fun δt ↦ by
    rw [hd1 δt]; ext x
    exact (((hasDerivAt_id x).const_mul (1 / 4 : ℝ)).add_const _).congr_deriv (by ring) |>.deriv
  refine ⟨fun δt ↦ ?_, fun δt ↦ ?_, fun δt s ↦ ?_, fun δt h0 h1 ↦ ?_, ?_, fun δt ↦ ?_⟩
  · rw [satisfiesLBGK_iff]; intro r t i
    rw [(hmoms δt r t).1, hvel δt r t]; dsimp only [f]
    simp only [Fin.isValue, add_sub_cancel_right]; ring
  · rw [hray δt]; fun_prop
  · rw [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_succ,
      Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, id_eq, hd2 δt, deriv_const']
    simp
  · rw [(hmoms δt 0 0).1, hvel δt 0 0]
    simp only [equilibriumPop_def, Fin.prod_univ_two, Fin.isValue, Pi.zero_apply, zero_sub,
      velCoord_apply, vel1DVal_pos, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      psiTriplet_pos, eqDiagPressure_def, shallowWaterPiStar_def]
    nlinarith
  · rw [hd1 0]; norm_num
  · rw [hd2 δt]; norm_num

/-- Order-$\varepsilon$ Chapman--Enskog continuity balance from $\sum_i f_i^{(1)} = 0$. -/
theorem chapmanEnskog_order1_continuity {D : ℕ} {β : ℝ}
    {dt1_feq f1 : VelDD D → ℝ} {dx_feq : Fin D → VelDD D → ℝ} (hf1_mass : macroDensity f1 = 0)
    (hce1 : ∀ i, dt1_feq i + (∑ γ, velCoord i γ * dx_feq γ i) = -2 * β * f1 i) :
    (∑ i, dt1_feq i) + (∑ γ, ∑ i, velCoord i γ * dx_feq γ i) = 0 := by
  rw [macroDensity_def] at hf1_mass
  have hsum : (∑ i, (dt1_feq i + ∑ γ, velCoord i γ * dx_feq γ i)) = ∑ i, (-2 * β * f1 i) :=
    Finset.sum_congr rfl fun i _ ↦ hce1 i
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, hf1_mass, mul_zero] at hsum
  exact hsum

/-- Order-$\varepsilon$ Chapman--Enskog momentum balance from $\sum_i c_{i\alpha} f_i^{(1)} = 0$. -/
theorem chapmanEnskog_order1_momentum {D : ℕ} {β : ℝ}
    {dt1_feq f1 : VelDD D → ℝ} {dx_feq : Fin D → VelDD D → ℝ} (α : Fin D)
    (hf1_mom : macroMomentum f1 α = 0)
    (hce1 : ∀ i, dt1_feq i + (∑ γ, velCoord i γ * dx_feq γ i) = -2 * β * f1 i) :
    (∑ i, velCoord i α * dt1_feq i) + (∑ γ, ∑ i, velCoord i α * velCoord i γ * dx_feq γ i) = 0 := by
  rw [macroMomentum_def] at hf1_mom
  have hsum : (∑ i, velCoord i α * (dt1_feq i + ∑ γ, velCoord i γ * dx_feq γ i)) =
      ∑ i, (-2 * β * (velCoord i α * f1 i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hce1 i]; ring
  have hlhs : (∑ i, velCoord i α * (dt1_feq i + ∑ γ, velCoord i γ * dx_feq γ i)) =
      (∑ i, velCoord i α * dt1_feq i) + ∑ γ, ∑ i, velCoord i α * velCoord i γ * dx_feq γ i := by
    simp_rw [mul_add, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hlhs, ← Finset.mul_sum, hf1_mom, mul_zero] at hsum; exact hsum

/-- Order-$\varepsilon^2$ Chapman--Enskog continuity balance $\sum_i \partial_t^{(2)}
f_i^{\mathrm{eq}} = 0$ under zero-mass and zero-momentum perturbation constraints. -/
theorem chapmanEnskog_order2_continuity {D : ℕ} {β : ℝ}
    {dt2_feq dt1_f1 f2 : VelDD D → ℝ} {dx_f1 : Fin D → VelDD D → ℝ}
    (hf2_mass : macroDensity f2 = 0) (hdt1_mass : (∑ i, dt1_f1 i) = 0)
    (hdx1_mom : ∀ γ, (∑ i, velCoord i γ * dx_f1 γ i) = 0)
    (hce2 : ∀ i, dt2_feq i + (1 - β) * (dt1_f1 i + ∑ γ, velCoord i γ * dx_f1 γ i) = -2 * β * f2 i) :
    (∑ i, dt2_feq i) = 0 := by
  rw [macroDensity_def] at hf2_mass
  have hsum : (∑ i, (dt2_feq i + (1 - β) * (dt1_f1 i + ∑ γ, velCoord i γ * dx_f1 γ i))) =
      ∑ i, (-2 * β * f2 i) := Finset.sum_congr rfl fun i _ ↦ hce2 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm,
    hdt1_mass, Finset.sum_eq_zero (fun γ _ ↦ hdx1_mom γ), ← Finset.mul_sum, hf2_mass] at hsum
  linarith

/-- Bulk viscosity $\eta = \nu\left(\frac{2 + D}{D} - \frac{\partial_\rho(\rho\pi^*)}{\pi^*}\right)$
in spatial dimension $D$. -/
noncomputable def bulkViscosity (D : ℕ) (ν piStarVal dPdrho : ℝ) : ℝ :=
  ν * ((2 + (D : ℝ)) / (D : ℝ) - dPdrho / piStarVal)
theorem bulkViscosity_def (D : ℕ) (ν piStarVal dPdrho : ℝ) : bulkViscosity D ν piStarVal dPdrho =
    ν * ((2 + (D : ℝ)) / (D : ℝ) - dPdrho / piStarVal) := by rfl

/-- Logarithmic derivative identity
$\frac{\partial_\rho \ln(\rho\pi^*(\rho))}{\partial_\rho \ln \rho} =
\frac{\partial_\rho(\rho\pi^*(\rho))}{\pi^*(\rho)}$ for $\rho \neq 0$ and $\pi^*(\rho) \neq 0$. -/
theorem logDeriv_thermoPressure_div_logDeriv_id {piStar : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hpi : piStar ρ ≠ 0) (hdiff : DifferentiableAt ℝ piStar ρ) :
    deriv (fun x ↦ Real.log (thermoPressure piStar x)) ρ / deriv Real.log ρ =
      deriv (thermoPressure piStar) ρ / piStar ρ := by
  have hP_ne : thermoPressure piStar ρ ≠ 0 := by rw [thermoPressure_def]; exact mul_ne_zero hρ hpi
  have hP_deriv : HasDerivAt (thermoPressure piStar) (deriv (thermoPressure piStar) ρ) ρ := by
    rw [deriv_thermoPressure hdiff]; exact hasDerivAt_thermoPressure hdiff.hasDerivAt
  rw [(hP_deriv.log hP_ne).deriv, Real.deriv_log, thermoPressure_def]; field_simp

/-- General $D$-dimensional Newtonian viscous stress tensor
$T_{\alpha\gamma} = -\rho\nu\left(\partial_\gamma u_\alpha + \partial_\alpha u_\gamma -
\frac{2}{D}(\bm{\nabla}\cdot\bm{u})\delta_{\alpha\gamma}\right) -
\rho\eta(\bm{\nabla}\cdot\bm{u})\delta_{\alpha\gamma}$. -/
noncomputable def targetViscousStress {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ := Matrix.of fun α γ ↦
  -ρ * ν * (du α γ + du γ α - (2 / (D : ℝ)) * (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
    ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0)
theorem targetViscousStress_def {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ) :
    targetViscousStress ρ ν η du = Matrix.of fun α γ ↦
      -ρ * ν * (du α γ + du γ α - (2 / (D : ℝ)) * (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
        ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0) := by rfl
@[simp] theorem targetViscousStress_apply {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ)
    (α γ : Fin D) : targetViscousStress ρ ν η du α γ =
      -ρ * ν * (du α γ + du γ α - (2 / (D : ℝ)) * (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
        ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0) := by rfl

/-- Two-dimensional-form viscous stress tensor with unit trace coefficient $-1$ in place of
$-2 / D$. -/
noncomputable def targetViscousStress2D {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ := Matrix.of fun α γ ↦
  -ρ * ν * (du α γ + du γ α - (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
    ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0)
theorem targetViscousStress2D_def {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ) :
    targetViscousStress2D ρ ν η du = Matrix.of fun α γ ↦
      -ρ * ν * (du α γ + du γ α - (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
        ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0) := by rfl
@[simp] theorem targetViscousStress2D_apply {D : ℕ} (ρ ν η : ℝ) (du : Matrix (Fin D) (Fin D) ℝ)
    (α γ : Fin D) : targetViscousStress2D ρ ν η du α γ =
      -ρ * ν * (du α γ + du γ α - (∑ θ, du θ θ) * (if α = γ then 1 else 0)) -
        ρ * η * (∑ θ, du θ θ) * (if α = γ then 1 else 0) := by rfl

/-- In dimension $D = 2$, `targetViscousStress` equals `targetViscousStress2D` identically. -/
theorem targetViscousStress_dim2_eq (ρ ν η : ℝ) (du : Matrix (Fin 2) (Fin 2) ℝ) :
    targetViscousStress ρ ν η du = targetViscousStress2D ρ ν η du := by
  ext α γ; simp only [targetViscousStress_apply, targetViscousStress2D_apply]; norm_num

/-- For $D \neq 2$, `targetViscousStress` differs from `targetViscousStress2D` whenever
$\rho \neq 0$, $\nu \neq 0$, and $\bm{\nabla}\cdot\bm{u} \neq 0$. -/
theorem targetViscousStress_ne_targetViscousStress2D {D : ℕ} [NeZero D] (hD2 : D ≠ 2)
    {ρ ν : ℝ} (hρ : ρ ≠ 0) (hν : ν ≠ 0) (η : ℝ) {du : Matrix (Fin D) (Fin D) ℝ}
    (hdiv : (∑ θ, du θ θ) ≠ 0) : targetViscousStress ρ ν η du ≠ targetViscousStress2D ρ ν η du := by
  intro heq
  have hentry := congr_fun (congr_fun heq ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩
  simp only [targetViscousStress_apply, targetViscousStress2D_apply, ↓reduceIte, mul_one] at hentry
  have hdiff : ρ * ν * (2 / (D : ℝ) - 1) * (∑ θ, du θ θ) = 0 := by linarith
  have hD_ne0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hD_ne2 : (2 : ℝ) / (D : ℝ) - 1 ≠ 0 := fun h0 ↦
    hD2 (Nat.cast_injective (R := ℝ) ((div_eq_one_iff_eq hD_ne0).mp (sub_eq_zero.mp h0)).symm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hν) hD_ne2) hdiv hdiff

/-- Diagonal velocity-gradient error factor
$\mathcal{A}'_{\alpha\alpha} = -\frac{3 u_\alpha^2 + 3(\pi^* - \varsigma^2)}{\varsigma^2}$. -/
noncomputable def errorDiagA (ς piStarVal uα : ℝ) : ℝ :=
  -(3 * uα ^ 2 + 3 * (piStarVal - ς ^ 2)) / ς ^ 2
theorem errorDiagA_def (ς piStarVal uα : ℝ) :
    errorDiagA ς piStarVal uα = -(3 * uα ^ 2 + 3 * (piStarVal - ς ^ 2)) / ς ^ 2 := by rfl

/-- Diagonal density-gradient error factor
$\mathcal{B}_{\alpha\alpha} = -u_\alpha^3 - 3 u_\alpha (\varsigma_\rho^2 - \varsigma^2)$. -/
noncomputable def errorDiagB (ς dPdrho uα : ℝ) : ℝ := -uα ^ 3 - 3 * uα * (dPdrho - ς ^ 2)
theorem errorDiagB_def (ς dPdrho uα : ℝ) :
    errorDiagB ς dPdrho uα = -uα ^ 3 - 3 * uα * (dPdrho - ς ^ 2) := by rfl

/-- Diagonal lattice-deviation stress tensor $\bm{T}'$ with off-diagonal entries $0$ and diagonal
entries $-\frac{1 - \beta}{2\beta}\left(\rho\varsigma^2 \mathcal{A}'_{\alpha\alpha}
\partial_\alpha u_\alpha + \mathcal{B}_{\alpha\alpha}\partial_\alpha \rho\right)$. -/
noncomputable def deviationStress {D : ℕ} (β ς ρ piStarVal dPdrho : ℝ)
    (u drho : Fin D → ℝ) (du : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun α γ ↦ if α = γ then -((1 - β) / (2 * β)) *
    (ρ * ς ^ 2 * errorDiagA ς piStarVal (u α) * du α α + errorDiagB ς dPdrho (u α) * drho α) else 0
theorem deviationStress_def {D : ℕ} (β ς ρ piStarVal dPdrho : ℝ)
    (u drho : Fin D → ℝ) (du : Matrix (Fin D) (Fin D) ℝ) :
    deviationStress β ς ρ piStarVal dPdrho u drho du = Matrix.of fun α γ ↦
      if α = γ then -((1 - β) / (2 * β)) *
        (ρ * ς ^ 2 * errorDiagA ς piStarVal (u α) * du α α + errorDiagB ς dPdrho (u α) * drho α)
      else 0 := by rfl
@[simp] theorem deviationStress_apply {D : ℕ} (β ς ρ piStarVal dPdrho : ℝ)
    (u drho : Fin D → ℝ) (du : Matrix (Fin D) (Fin D) ℝ) (α γ : Fin D) :
    deviationStress β ς ρ piStarVal dPdrho u drho du α γ =
      if α = γ then -((1 - β) / (2 * β)) *
        (ρ * ς ^ 2 * errorDiagA ς piStarVal (u α) * du α α + errorDiagB ς dPdrho (u α) * drho α)
      else 0 := by rfl

/-- Partial derivative $\partial_\theta g(\bm{r}) = \left.\frac{\mathrm{d}}{\mathrm{d}s}
g(\bm{r} + s \bm{e}_\theta)\right|_{s = 0}$ of a scalar field along coordinate $\theta$. -/
noncomputable def coordPartial {D : ℕ} (g : (Fin D → ℝ) → ℝ) (r : Fin D → ℝ) (θ : Fin D) : ℝ :=
  deriv (fun s : ℝ ↦ g (Function.update r θ (r θ + s))) 0
theorem coordPartial_def {D : ℕ} (g : (Fin D → ℝ) → ℝ) (r : Fin D → ℝ) (θ : Fin D) :
    coordPartial g r θ = deriv (fun s : ℝ ↦ g (Function.update r θ (r θ + s))) 0 := by rfl

/-- Order-$\varepsilon$ thermodynamic pressure transport equation: under order-$\varepsilon$
continuity, $P(\rho) = \rho\pi^*(\rho)$ satisfies
$\partial_t^{(1)}(\rho\pi^*) + \bm{\nabla}\cdot(\rho\pi^*\bm{u}) =
(\rho\pi^* - \rho\partial_\rho(\rho\pi^*))(\bm{\nabla}\cdot\bm{u})$. -/
theorem chapmanEnskog_order1_pressure_transport {D : ℕ} {piStar : ℝ → ℝ}
    {r : Fin D → ℝ} {ρField : (Fin D → ℝ) → ℝ} {uField : (Fin D → ℝ) → Fin D → ℝ}
    {ρTime : ℝ → ℝ} {drho : Fin D → ℝ} {du : Matrix (Fin D) (Fin D) ℝ} {dt1_ρ : ℝ}
    (hρ0 : ρTime 0 = ρField r) (hpi_diff : DifferentiableAt ℝ piStar (ρField r))
    (hρ_t : HasDerivAt ρTime dt1_ρ 0)
    (hρ_x : ∀ θ, HasDerivAt (fun s ↦ ρField (Function.update r θ (r θ + s))) (drho θ) 0)
    (hu_x : ∀ β θ, HasDerivAt (fun s ↦ uField (Function.update r θ (r θ + s)) β) (du β θ) 0)
    (hEuler_ρ : dt1_ρ = -ρField r * (∑ θ, du θ θ) - ∑ θ, uField r θ * drho θ) :
    deriv (fun s ↦ thermoPressure piStar (ρTime s)) 0 +
        (∑ θ, coordPartial (fun x ↦ thermoPressure piStar (ρField x) * uField x θ) r θ) =
      (thermoPressure piStar (ρField r) -
          ρField r * deriv (thermoPressure piStar) (ρField r)) * ∑ θ, du θ θ := by
  have hP : HasDerivAt (thermoPressure piStar)
      (deriv (thermoPressure piStar) (ρField r)) (ρField r) := by
    rw [deriv_thermoPressure hpi_diff]; exact hasDerivAt_thermoPressure hpi_diff.hasDerivAt
  have hPt : deriv (fun s ↦ thermoPressure piStar (ρTime s)) 0 =
      deriv (thermoPressure piStar) (ρField r) * dt1_ρ := by
    have hP0 : HasDerivAt (thermoPressure piStar)
        (deriv (thermoPressure piStar) (ρField r)) (ρTime 0) := by rw [hρ0]; exact hP
    exact (hP0.comp 0 hρ_t).deriv
  have hPx : ∀ θ, coordPartial (fun x ↦ thermoPressure piStar (ρField x) * uField x θ) r θ =
      deriv (thermoPressure piStar) (ρField r) * drho θ * uField r θ +
        thermoPressure piStar (ρField r) * du θ θ := by
    intro θ; rw [coordPartial_def]
    have hbase : Function.update r θ (r θ + 0) = r := by simp
    have hPθ : HasDerivAt (thermoPressure piStar) (deriv (thermoPressure piStar) (ρField r))
        (ρField (Function.update r θ (r θ + 0))) := by rw [hbase]; exact hP
    have hcomp := (hPθ.comp 0 (hρ_x θ)).fun_mul (hu_x θ θ)
    simp only [Function.comp_apply, hbase] at hcomp; exact hcomp.deriv
  rw [hPt, Finset.sum_congr rfl fun θ _ ↦ hPx θ, hEuler_ρ, Finset.sum_add_distrib]
  have hsum1 : (∑ x, deriv (thermoPressure piStar) (ρField r) * drho x * uField r x) =
      deriv (thermoPressure piStar) (ρField r) * ∑ x, uField r x * drho x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum1, ← Finset.mul_sum]; ring

private theorem chapmanEnskog_flux_sum_deriv {D : ℕ} {piStar : ℝ → ℝ}
    {r : Fin D → ℝ} {ρField : (Fin D → ℝ) → ℝ} {uField : (Fin D → ℝ) → Fin D → ℝ}
    {ρTime : ℝ → ℝ} {uTime : ℝ → Fin D → ℝ} {drho : Fin D → ℝ} {du : Matrix (Fin D) (Fin D) ℝ}
    {dt1_ρ : ℝ} {dt1_u : Fin D → ℝ} (hρ0 : ρTime 0 = ρField r) (hu0 : uTime 0 = uField r)
    (hρ_ne : ρField r ≠ 0) (hpi_diff : DifferentiableAt ℝ piStar (ρField r))
    (hρ_t : HasDerivAt ρTime dt1_ρ 0) (hu_t : ∀ β, HasDerivAt (fun s ↦ uTime s β) (dt1_u β) 0)
    (hρ_x : ∀ θ, HasDerivAt (fun s ↦ ρField (Function.update r θ (r θ + s))) (drho θ) 0)
    (hu_x : ∀ β θ, HasDerivAt (fun s ↦ uField (Function.update r θ (r θ + s)) β) (du β θ) 0)
    (hEuler_ρ : dt1_ρ = -ρField r * (∑ θ, du θ θ) - ∑ θ, uField r θ * drho θ)
    (hEuler_u : ∀ β, dt1_u β = -(∑ θ, uField r θ * du β θ) -
      (deriv (thermoPressure piStar) (ρField r) / ρField r) * drho β) (α γ : Fin D) :
    deriv (fun s ↦ ∑ i : VelDD D, velCoord i α * velCoord i γ *
        equilibriumPop (piStar (ρTime s)) (ρTime s) (uTime s) i) 0 +
      (∑ θ, coordPartial (fun x ↦ ∑ i : VelDD D, velCoord i θ * velCoord i α * velCoord i γ *
          equilibriumPop (piStar (ρField x)) (ρField x) (uField x) i) r θ) =
      thermoPressure piStar (ρField r) * (du α γ + du γ α) +
        (if α = γ then
          (thermoPressure piStar (ρField r) -
              ρField r * deriv (thermoPressure piStar) (ρField r)) * (∑ θ, du θ θ) +
            ρField r * latticeSoundSpeed ^ 2 *
              errorDiagA latticeSoundSpeed (piStar (ρField r)) (uField r α) * du α α +
            errorDiagB latticeSoundSpeed (deriv (thermoPressure piStar) (ρField r))
              (uField r α) * drho α
        else 0) := by
  have hP : HasDerivAt (thermoPressure piStar)
      (deriv (thermoPressure piStar) (ρField r)) (ρField r) := by
    rw [deriv_thermoPressure hpi_diff]; exact hasDerivAt_thermoPressure hpi_diff.hasDerivAt
  have hM2_fn : (fun s ↦ ∑ i : VelDD D, velCoord i α * velCoord i γ *
      equilibriumPop (piStar (ρTime s)) (ρTime s) (uTime s) i) =
      fun s ↦ ρTime s * uTime s α * uTime s γ +
        if α = γ then thermoPressure piStar (ρTime s) else 0 := by
    ext s; rw [secondMoment_equilibriumPop, thermoPressure_def]
  have hM2_deriv : deriv (fun s ↦ ∑ i : VelDD D, velCoord i α * velCoord i γ *
        equilibriumPop (piStar (ρTime s)) (ρTime s) (uTime s) i) 0 =
      (dt1_ρ * uField r α + ρField r * dt1_u α) * uField r γ + ρField r * uField r α * dt1_u γ +
        if α = γ then deriv (thermoPressure piStar) (ρField r) * dt1_ρ else 0 := by
    rw [hM2_fn]
    have h1 := ((hρ_t.fun_mul (hu_t α)).fun_mul (hu_t γ)); rw [hρ0, hu0] at h1
    have h2 : HasDerivAt (fun s ↦ if α = γ then thermoPressure piStar (ρTime s) else 0)
        (if α = γ then deriv (thermoPressure piStar) (ρField r) * dt1_ρ else 0) 0 := by
      by_cases hαγ : α = γ
      · simp only [hαγ, ↓reduceIte]
        have hP0 : HasDerivAt (thermoPressure piStar)
            (deriv (thermoPressure piStar) (ρField r)) (ρTime 0) := by rw [hρ0]; exact hP
        exact hP0.comp 0 hρ_t
      · simp only [hαγ, ↓reduceIte]; exact hasDerivAt_const 0 0
    exact (h1.fun_add h2).deriv
  let d : Fin D → Fin D → ℝ := fun β θ ↦ du β θ
  let ρ := ρField r; let u := uField r
  let dP := deriv (thermoPressure piStar) ρ; let P := thermoPressure piStar ρ
  let anom (θ : Fin D) : ℝ :=
    (((drho θ * u θ + ρ * d θ θ) * u θ + ρ * u θ * d θ θ) * u θ + ρ * u θ * u θ * d θ θ) +
      3 * (dP * drho θ * u θ + P * d θ θ) - 3 * latticeSoundSpeed ^ 2 * (drho θ * u θ + ρ * d θ θ)
  let term (θ : Fin D) : ℝ :=
    ((drho θ * u θ + ρ * d θ θ) * u α + ρ * u θ * d α θ) * u γ + ρ * u θ * u α * d γ θ +
      (dP * drho θ * ((if α = γ then u θ else 0) + (if θ = γ then u α else 0) +
          (if θ = α then u γ else 0)) +
        P * ((if α = γ then d θ θ else 0) + (if θ = γ then d α θ else 0) +
          (if θ = α then d γ θ else 0))) - if θ = α ∧ α = γ then anom θ else 0
  have hM3_deriv : ∀ θ, coordPartial (fun x ↦ ∑ i : VelDD D,
      velCoord i θ * velCoord i α * velCoord i γ *
        equilibriumPop (piStar (ρField x)) (ρField x) (uField x) i) r θ = term θ := by
    intro θ; rw [coordPartial_def]
    have hbase : Function.update r θ (r θ + 0) = r := by simp
    have hPθ : HasDerivAt (fun s ↦ thermoPressure piStar (ρField (Function.update r θ (r θ + s))))
        (dP * drho θ) 0 := by
      have hP0 : HasDerivAt (thermoPressure piStar) dP
          (ρField (Function.update r θ (r θ + 0))) := by rw [hbase]; exact hP
      exact hP0.comp 0 (hρ_x θ)
    have hfn : (fun s ↦ ∑ i : VelDD D, velCoord i θ * velCoord i α * velCoord i γ *
        equilibriumPop (piStar (ρField (Function.update r θ (r θ + s))))
          (ρField (Function.update r θ (r θ + s)))
          (uField (Function.update r θ (r θ + s))) i) = fun s ↦
          let x := Function.update r θ (r θ + s)
          ρField x * uField x θ * uField x α * uField x γ + thermoPressure piStar (ρField x) *
            ((if α = γ then uField x θ else 0) + (if θ = γ then uField x α else 0) +
              (if θ = α then uField x γ else 0)) -
            if θ = α ∧ α = γ then ρField x * uField x θ * uField x θ * uField x θ +
              3 * (thermoPressure piStar (ρField x) * uField x θ) -
              3 * latticeSoundSpeed ^ 2 * (ρField x * uField x θ) else 0 := by
      ext s; dsimp only; rw [thirdMoment_equilibriumPop, maxwellThirdMoment_def, thermoPressure_def]
      split_ifs <;> ring
    rw [hfn]
    have hd1 := (((hρ_x θ).fun_mul (hu_x θ θ)).fun_mul (hu_x α θ)).fun_mul (hu_x γ θ)
    have hd_ite : ∀ (Q : Prop) [Decidable Q] (β : Fin D),
        HasDerivAt (fun s ↦ if Q then uField (Function.update r θ (r θ + s)) β else 0)
          (if Q then du β θ else 0) 0 := fun Q _ β ↦ by
      by_cases hQ : Q <;> simp only [hQ, ↓reduceIte]
      · exact hu_x β θ
      · exact hasDerivAt_const 0 0
    have hd2 := hPθ.fun_mul (((hd_ite (α = γ) θ).fun_add (hd_ite (θ = γ) α)).fun_add
      (hd_ite (θ = α) γ))
    have hd3 : HasDerivAt (fun s ↦ if θ = α ∧ α = γ then
          let x := Function.update r θ (r θ + s)
          ρField x * uField x θ * uField x θ * uField x θ +
            3 * (thermoPressure piStar (ρField x) * uField x θ) -
            3 * latticeSoundSpeed ^ 2 * (ρField x * uField x θ) else 0)
        (if θ = α ∧ α = γ then anom θ else 0) 0 := by
      by_cases hθαγ : θ = α ∧ α = γ
      · rcases hθαγ with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
        have ha := (((hρ_x θ).fun_mul (hu_x θ θ)).fun_mul (hu_x θ θ)).fun_mul (hu_x θ θ)
        have hb := (hPθ.fun_mul (hu_x θ θ)).const_mul 3
        have hc := ((hρ_x θ).fun_mul (hu_x θ θ)).const_mul (3 * latticeSoundSpeed ^ 2)
        simp only [hbase] at ha hb hc; exact (ha.fun_add hb).fun_sub hc
      · simp only [hθαγ, ↓reduceIte]; exact hasDerivAt_const 0 0
    simp only [hbase] at hd1 hd2; exact ((hd1.fun_add hd2).fun_sub hd3).deriv
  have hsplit : ∀ θ, term θ =
      (u α * u γ + if α = γ then dP else 0) * (u θ * drho θ) +
        (ρ * u α * u γ + if α = γ then P else 0) * d θ θ +
        ρ * u γ * (u θ * d α θ) + ρ * u α * (u θ * d γ θ) +
        ((if θ = γ then dP * drho θ * u α else 0) + (if θ = α then dP * drho θ * u γ else 0) +
          (if θ = γ then P * d α θ else 0) + (if θ = α then P * d γ θ else 0)) -
        if θ = α ∧ α = γ then anom θ else 0 := fun θ ↦ by dsimp only [term]; split_ifs <;> ring
  rw [hM2_deriv, Finset.sum_congr rfl fun θ _ ↦ (hM3_deriv θ).trans (hsplit θ)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hkr : (∑ θ, ((if θ = γ then dP * drho θ * u α else 0) +
      (if θ = α then dP * drho θ * u γ else 0) + (if θ = γ then P * d α θ else 0) +
      (if θ = α then P * d γ θ else 0))) =
      dP * drho γ * u α + dP * drho α * u γ + P * d α γ + P * d γ α := by
    simp [Finset.sum_add_distrib]
  have hanom : (∑ θ, if θ = α ∧ α = γ then anom θ else 0) = if α = γ then anom α else 0 := by
    by_cases h : α = γ <;> simp [h]
  rw [hkr, hanom]
  change ((dt1_ρ * u α + ρ * dt1_u α) * u γ + ρ * u α * dt1_u γ +
      if α = γ then dP * dt1_ρ else 0) + _ = P * (d α γ + d γ α) +
      if α = γ then (P - ρ * dP) * (∑ θ, d θ θ) +
        ρ * latticeSoundSpeed ^ 2 * errorDiagA latticeSoundSpeed (piStar ρ) (u α) * d α α +
        errorDiagB latticeSoundSpeed dP (u α) * drho α else 0
  have hEu_α : dt1_u α = -(∑ θ, u θ * d α θ) - (dP / ρ) * drho α := hEuler_u α
  have hEu_γ : dt1_u γ = -(∑ θ, u θ * d γ θ) - (dP / ρ) * drho γ := hEuler_u γ
  have hEρ : dt1_ρ = -ρ * (∑ θ, d θ θ) - ∑ θ, u θ * drho θ := hEuler_ρ
  rw [hEu_α, hEu_γ, hEρ]
  have hς : latticeSoundSpeed ≠ 0 := latticeSoundSpeed_pos.ne'
  have hρ' : ρ ≠ 0 := hρ_ne
  by_cases hαγ : α = γ
  · subst hαγ; dsimp only [anom]; simp only [↓reduceIte, errorDiagA_def, errorDiagB_def]
    rw [show P = ρ * piStar ρ from thermoPressure_def piStar ρ]; field_simp; ring
  · simp only [hαγ, ↓reduceIte]; field_simp; ring

/-- Exact $D$-dimensional Chapman--Enskog non-equilibrium stress decomposition: for $D \ge 1$
(`NeZero D`), $\rho \neq 0$, $\pi^*(\rho) \neq 0$, and $\beta \neq 0$, under the order-$\varepsilon$
Euler equations, the non-equilibrium second moment equals $\bm{T}_{\alpha\gamma} +
\bm{T}'_{\alpha\gamma}$. -/
theorem chapmanEnskog_neqStress_eq_add_deviationStress {D : ℕ} [NeZero D] {piStar : ℝ → ℝ}
    {r : Fin D → ℝ} {ρField : (Fin D → ℝ) → ℝ} {uField : (Fin D → ℝ) → Fin D → ℝ}
    {ρTime : ℝ → ℝ} {uTime : ℝ → Fin D → ℝ} {drho : Fin D → ℝ} {du : Matrix (Fin D) (Fin D) ℝ}
    {dt1_ρ : ℝ} {dt1_u : Fin D → ℝ} {β : ℝ} (hρ0 : ρTime 0 = ρField r) (hu0 : uTime 0 = uField r)
    (hρ_ne : ρField r ≠ 0) (hpi_ne : piStar (ρField r) ≠ 0) (hβ : β ≠ 0)
    (hpi_diff : DifferentiableAt ℝ piStar (ρField r)) (hρ_t : HasDerivAt ρTime dt1_ρ 0)
    (hu_t : ∀ α, HasDerivAt (fun s ↦ uTime s α) (dt1_u α) 0)
    (hρ_x : ∀ θ, HasDerivAt (fun s ↦ ρField (Function.update r θ (r θ + s))) (drho θ) 0)
    (hu_x : ∀ α θ, HasDerivAt (fun s ↦ uField (Function.update r θ (r θ + s)) α) (du α θ) 0)
    (hEuler_ρ : dt1_ρ = -ρField r * (∑ θ, du θ θ) - ∑ θ, uField r θ * drho θ)
    (hEuler_u : ∀ α, dt1_u α = -(∑ θ, uField r θ * du α θ) -
      (deriv (thermoPressure piStar) (ρField r) / ρField r) * drho α) (α γ : Fin D) :
    -((1 - β) / (2 * β)) * (deriv (fun s ↦ ∑ i : VelDD D, velCoord i α * velCoord i γ *
          equilibriumPop (piStar (ρTime s)) (ρTime s) (uTime s) i) 0 +
        ∑ θ, coordPartial (fun x ↦ ∑ i : VelDD D, velCoord i θ * velCoord i α * velCoord i γ *
            equilibriumPop (piStar (ρField x)) (ρField x) (uField x) i) r θ) =
      targetViscousStress (ρField r) (kinematicViscosity (piStar (ρField r)) 1 β)
          (bulkViscosity D (kinematicViscosity (piStar (ρField r)) 1 β) (piStar (ρField r))
            (deriv (thermoPressure piStar) (ρField r))) du α γ +
        deviationStress β latticeSoundSpeed (ρField r) (piStar (ρField r))
          (deriv (thermoPressure piStar) (ρField r)) (uField r) drho du α γ := by
  rw [chapmanEnskog_flux_sum_deriv hρ0 hu0 hρ_ne hpi_diff hρ_t hu_t hρ_x hu_x hEuler_ρ hEuler_u,
    targetViscousStress_apply, deviationStress_apply, bulkViscosity_def,
    kinematicViscosity_eq_div _ _ hβ, thermoPressure_def]
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  by_cases hαγ : α = γ
  · subst hαγ; simp only [↓reduceIte]; field_simp; ring
  · simp only [hαγ, ↓reduceIte]; ring

/-- One-dimensional ($D = 1$) specialization of the Chapman--Enskog non-equilibrium pressure:
for a hyperbolic equation of state at $\rho \neq 0$, the non-equilibrium second moment equals
$-\frac{1 - \beta}{2\beta}\left(2\mathcal{A}\rho\varsigma^2 \partial_x u +
\mathcal{B}\partial_x \rho\right)$. -/
theorem chapmanEnskog_neqStress_dim1 {piStar : ℝ → ℝ}
    {r : Fin 1 → ℝ} {ρField : (Fin 1 → ℝ) → ℝ} {uField : (Fin 1 → ℝ) → Fin 1 → ℝ}
    {ρTime : ℝ → ℝ} {uTime : ℝ → Fin 1 → ℝ} {drho : Fin 1 → ℝ} {du : Matrix (Fin 1) (Fin 1) ℝ}
    {dt1_ρ : ℝ} {dt1_u : Fin 1 → ℝ} {β : ℝ} (hρ0 : ρTime 0 = ρField r) (hu0 : uTime 0 = uField r)
    (hρ_ne : ρField r ≠ 0) (hpi_diff : DifferentiableAt ℝ piStar (ρField r))
    (hhyp : IsHyperbolicEOSAt piStar (ρField r)) (hρ_t : HasDerivAt ρTime dt1_ρ 0)
    (hu_t : ∀ α, HasDerivAt (fun s ↦ uTime s α) (dt1_u α) 0)
    (hρ_x : ∀ θ, HasDerivAt (fun s ↦ ρField (Function.update r θ (r θ + s))) (drho θ) 0)
    (hu_x : ∀ α θ, HasDerivAt (fun s ↦ uField (Function.update r θ (r θ + s)) α) (du α θ) 0)
    (hEuler_ρ : dt1_ρ = -ρField r * (∑ θ, du θ θ) - ∑ θ, uField r θ * drho θ)
    (hEuler_u : ∀ α, dt1_u α = -(∑ θ, uField r θ * du α θ) -
      (deriv (thermoPressure piStar) (ρField r) / ρField r) * drho α) :
    let ςρ := eosSoundSpeed piStar (ρField r);
    let cPlus := hydroModePlus (uField r 0) ςρ; let cMinus := hydroModeMinus (uField r 0) ςρ;
    -((1 - β) / (2 * β)) * (deriv (fun s ↦ ∑ i : VelDD 1, velCoord i 0 * velCoord i 0 *
          equilibriumPop (piStar (ρTime s)) (ρTime s) (uTime s) i) 0 +
        ∑ θ, coordPartial (fun x ↦ ∑ i : VelDD 1, velCoord i θ * velCoord i 0 * velCoord i 0 *
            equilibriumPop (piStar (ρField x)) (ρField x) (uField x) i) r θ) =
      -((1 - β) / (2 * β)) * (2 * viscosityFactor1D latticeSoundSpeed cPlus cMinus * ρField r *
        latticeSoundSpeed ^ 2 * du 0 0 +
          compressibilityError1D latticeSoundSpeed cPlus cMinus * drho 0) := by
  dsimp only
  rw [chapmanEnskog_flux_sum_deriv hρ0 hu0 hρ_ne hpi_diff hρ_t hu_t hρ_x hu_x hEuler_ρ hEuler_u,
    two_mul_viscosityFactor1D_hydroModes latticeSoundSpeed_pos.ne',
    compressibilityError1D_hydroModes, eosSoundSpeed_sq hhyp, Fin.sum_univ_one]
  simp only [↓reduceIte, errorDiagA_def, errorDiagB_def, thermoPressure_def]
  have hς : latticeSoundSpeed ≠ 0 := latticeSoundSpeed_pos.ne'
  field_simp; ring

/-! ### 3. Target Navier--Stokes and Chapman--Enskog spectral dispersion--dissipation analysis -/

/-- Quotient identity $\frac{\partial_\rho(\rho\pi^*(\rho))}{\rho} =
\frac{\pi^*(\rho)}{\rho} + \partial_\rho \pi^*(\rho)$ for $\rho \neq 0$. -/
theorem deriv_thermoPressure_div_eq {piStar : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hdiff : DifferentiableAt ℝ piStar ρ) :
    deriv (thermoPressure piStar) ρ / ρ = piStar ρ / ρ + deriv piStar ρ := by
  rw [deriv_thermoPressure hdiff]; field_simp

/-- Monochromatic plane wave $\exp[\mathrm{i}(\bm{k}\cdot\bm{r} - \omega t)]$. -/
noncomputable def planeWaveStandard {D : ℕ} (k : Fin D → ℝ) (ω : ℂ) (r : Fin D → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ α, (k α * r α : ℂ)) - ω * (t : ℂ)))
theorem planeWaveStandard_def {D : ℕ} (k : Fin D → ℝ) (ω : ℂ) (r : Fin D → ℝ) (t : ℝ) :
    planeWaveStandard k ω r t = Complex.exp (Complex.I * ((∑ α, (k α * r α : ℂ)) - ω * (t : ℂ))) :=
  by rfl

/-- Conjugate-phase monochromatic plane wave $\exp[\mathrm{i}(\omega t - \bm{k}\cdot\bm{r})]$,
under which $\partial_t \mapsto +\mathrm{i}\omega$ and $\partial_\alpha \mapsto
-\mathrm{i} k_\alpha$. -/
noncomputable def planeWaveConjugate {D : ℕ} (k : Fin D → ℝ) (ω : ℂ) (r : Fin D → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω * (t : ℂ) - ∑ α, (k α * r α : ℂ)))
theorem planeWaveConjugate_def {D : ℕ} (k : Fin D → ℝ) (ω : ℂ) (r : Fin D → ℝ) (t : ℝ) :
    planeWaveConjugate k ω r t = Complex.exp (Complex.I * (ω * (t : ℂ) - ∑ α, (k α * r α : ℂ))) :=
  by rfl

/-- Time derivatives of the two plane-wave conventions: `planeWaveStandard` gives
$\partial_t \psi = -\mathrm{i}\omega \psi$, while `planeWaveConjugate` gives
$\partial_t \psi = +\mathrm{i}\omega \psi$. -/
theorem hasDerivAt_planeWaveStandard_vs_conjugate {D : ℕ} (k : Fin D → ℝ) (ω : ℂ)
    (r : Fin D → ℝ) (t : ℝ) :
    HasDerivAt (planeWaveStandard k ω r) (-Complex.I * ω * planeWaveStandard k ω r t) t ∧
      HasDerivAt (planeWaveConjugate k ω r) (Complex.I * ω * planeWaveConjugate k ω r t) t := by
  let kr : ℂ := ∑ α, (k α * r α : ℂ)
  refine ⟨?_, ?_⟩
  · have hl := ((hasDerivAt_const (t : ℂ) kr).fun_sub
      ((hasDerivAt_id (t : ℂ)).const_mul ω)).const_mul Complex.I
    exact (hl.cexp.congr_deriv (by rw [planeWaveStandard_def]; simp only [id_eq, kr]; ring)
      ).comp_ofReal
  · have hl := (((hasDerivAt_id (t : ℂ)).const_mul ω).fun_sub
      (hasDerivAt_const (t : ℂ) kr)).const_mul Complex.I
    exact (hl.cexp.congr_deriv (by rw [planeWaveConjugate_def]; simp only [id_eq, kr]; ring)
      ).comp_ofReal

/-- Linearized $3 \times 3$ Fourier operator matrix $M$ of the two-dimensional non-ideal
Navier--Stokes equations acting on $[\hat{\rho}, \hat{u}_x, \hat{u}_y]^\top$. -/
noncomputable def nsFourierMatrix2D (ρ csSq ν η ux uy kx ky : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.ofReal (kx * ux + ky * uy), Complex.ofReal (ρ * kx), Complex.ofReal (ρ * ky);
     Complex.ofReal ((csSq / ρ) * kx), Complex.ofReal (kx * ux + ky * uy) +
       Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2) + η * kx ^ 2),
       Complex.I * Complex.ofReal (η * kx * ky);
     Complex.ofReal ((csSq / ρ) * ky), Complex.I * Complex.ofReal (η * kx * ky),
       Complex.ofReal (kx * ux + ky * uy) +
         Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2) + η * ky ^ 2)]
theorem nsFourierMatrix2D_def (ρ csSq ν η ux uy kx ky : ℝ) :
    nsFourierMatrix2D ρ csSq ν η ux uy kx ky =
      !![Complex.ofReal (kx * ux + ky * uy), Complex.ofReal (ρ * kx), Complex.ofReal (ρ * ky);
         Complex.ofReal ((csSq / ρ) * kx), Complex.ofReal (kx * ux + ky * uy) +
           Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2) + η * kx ^ 2),
           Complex.I * Complex.ofReal (η * kx * ky);
         Complex.ofReal ((csSq / ρ) * ky), Complex.I * Complex.ofReal (η * kx * ky),
           Complex.ofReal (kx * ux + ky * uy) +
             Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2) + η * ky ^ 2)] := by rfl

/-- Target two-dimensional Navier--Stokes shear-mode frequency
$\omega_{\mathrm{shear}} = \bm{k}\cdot\bm{u} + \mathrm{i}\nu k^2$. -/
def nsShearFreq2D (ν ux uy kx ky : ℝ) : ℂ :=
  Complex.ofReal (kx * ux + ky * uy) + Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2))
theorem nsShearFreq2D_def (ν ux uy kx ky : ℝ) : nsShearFreq2D ν ux uy kx ky =
    Complex.ofReal (kx * ux + ky * uy) + Complex.I * Complex.ofReal (ν * (kx ^ 2 + ky ^ 2)) :=
  by rfl

/-- Exact factorization of the characteristic polynomial of `nsFourierMatrix2D` into its shear
factor and its acoustic quadratic factor for $\rho \neq 0$. -/
theorem aeval_charpoly_nsFourierMatrix2D {ρ : ℝ} (hρ : ρ ≠ 0)
    (csSq ν η ux uy kx ky : ℝ) (ω : ℂ) :
    Polynomial.aeval ω (nsFourierMatrix2D ρ csSq ν η ux uy kx ky).charpoly =
      (ω - nsShearFreq2D ν ux uy kx ky) *
        ((ω - Complex.ofReal (kx * ux + ky * uy)) *
          (ω - Complex.ofReal (kx * ux + ky * uy) -
            Complex.I * Complex.ofReal ((ν + η) * (kx ^ 2 + ky ^ 2))) -
          Complex.ofReal (csSq * (kx ^ 2 + ky ^ 2))) := by
  rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [nsFourierMatrix2D_def, nsShearFreq2D_def, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 1), Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ; field_simp; ring

/-- The shear frequency $\omega_{\mathrm{shear}}$ is an exact eigenvalue of `nsFourierMatrix2D`
for every wave-vector $(k_x, k_y)$ whenever $\rho \neq 0$. -/
theorem aeval_nsShearFreq2D_charpoly {ρ : ℝ} (hρ : ρ ≠ 0) (csSq ν η ux uy kx ky : ℝ) :
    Polynomial.aeval (nsShearFreq2D ν ux uy kx ky)
      (nsFourierMatrix2D ρ csSq ν η ux uy kx ky).charpoly = 0 := by
  rw [aeval_charpoly_nsFourierMatrix2D hρ, sub_self, zero_mul]

/-- Exact acoustic eigenvalue of `nsFourierMatrix2D` with branch sign `sgn` ($\pm 1$). -/
noncomputable def nsAcousticFreqExact2D (sgn ςρ ν η ux uy kx ky : ℝ) : ℂ :=
  let kSq : ℝ := kx ^ 2 + ky ^ 2; let disc : ℝ := ςρ ^ 2 * kSq - ((ν + η) / 2) ^ 2 * kSq ^ 2
  Complex.ofReal (kx * ux + ky * uy) + Complex.ofReal sgn *
    (if 0 ≤ disc then Complex.ofReal (Real.sqrt disc)
     else Complex.I * Complex.ofReal (Real.sqrt (-disc))) +
    Complex.I * Complex.ofReal (((ν + η) / 2) * kSq)
theorem nsAcousticFreqExact2D_def (sgn ςρ ν η ux uy kx ky : ℝ) :
    nsAcousticFreqExact2D sgn ςρ ν η ux uy kx ky =
      let kSq : ℝ := kx ^ 2 + ky ^ 2; let disc : ℝ := ςρ ^ 2 * kSq - ((ν + η) / 2) ^ 2 * kSq ^ 2
      Complex.ofReal (kx * ux + ky * uy) + Complex.ofReal sgn *
        (if 0 ≤ disc then Complex.ofReal (Real.sqrt disc)
         else Complex.I * Complex.ofReal (Real.sqrt (-disc))) +
        Complex.I * Complex.ofReal (((ν + η) / 2) * kSq) := by rfl

private theorem ite_realSqrt_sq (disc : ℝ) :
    (if 0 ≤ disc then Complex.ofReal (Real.sqrt disc)
     else Complex.I * Complex.ofReal (Real.sqrt (-disc))) ^ 2 = Complex.ofReal disc := by
  by_cases h : 0 ≤ disc
  · simp only [h, ↓reduceIte, ← Complex.ofReal_pow, Real.sq_sqrt h]
  · simp only [h, ↓reduceIte, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (show 0 ≤ -disc by linarith), Complex.ofReal_neg]; ring

/-- For `sgn ^ 2 = 1` and $\rho \neq 0$, `nsAcousticFreqExact2D` is an exact root of the
characteristic polynomial of `nsFourierMatrix2D`. -/
theorem aeval_nsAcousticFreqExact2D_charpoly {ρ sgn : ℝ} (hρ : ρ ≠ 0) (hsgn : sgn ^ 2 = 1)
    (ςρ ν η ux uy kx ky : ℝ) :
    Polynomial.aeval (nsAcousticFreqExact2D sgn ςρ ν η ux uy kx ky)
      (nsFourierMatrix2D ρ (ςρ ^ 2) ν η ux uy kx ky).charpoly = 0 := by
  rw [aeval_charpoly_nsFourierMatrix2D hρ, nsAcousticFreqExact2D_def]; dsimp only
  set kSq : ℝ := kx ^ 2 + ky ^ 2; set disc : ℝ := ςρ ^ 2 * kSq - ((ν + η) / 2) ^ 2 * kSq ^ 2
  set S : ℂ := if 0 ≤ disc then Complex.ofReal (Real.sqrt disc)
    else Complex.I * Complex.ofReal (Real.sqrt (-disc))
  have hS : S ^ 2 = Complex.ofReal disc := ite_realSqrt_sq disc
  have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hquad : ((Complex.ofReal (kx * ux + ky * uy) + Complex.ofReal sgn * S +
        Complex.I * Complex.ofReal ((ν + η) / 2 * kSq) - Complex.ofReal (kx * ux + ky * uy)) *
      (Complex.ofReal (kx * ux + ky * uy) + Complex.ofReal sgn * S +
        Complex.I * Complex.ofReal ((ν + η) / 2 * kSq) - Complex.ofReal (kx * ux + ky * uy) -
        Complex.I * Complex.ofReal ((ν + η) * kSq)) - Complex.ofReal (ςρ ^ 2 * kSq)) = 0 := by
    calc _ = (sgn : ℂ) ^ 2 * S ^ 2 - Complex.I ^ 2 * Complex.ofReal (((ν + η) / 2) ^ 2 * kSq ^ 2) -
            Complex.ofReal (ςρ ^ 2 * kSq) := by push_cast; ring
      _ = 0 := by rw [hsgnC, one_mul, hS, Complex.I_sq]; dsimp only [disc]; push_cast; ring
  rw [hquad, mul_zero]

/-- Second-order small-wavenumber approximation
$\omega_{\mathrm{ac}\pm}^{\mathrm{approx}} = \bm{k}\cdot\bm{u} \pm |\bm{k}|\varsigma_\rho +
\mathrm{i}\frac{\nu + \eta}{2} k^2$ to the Navier--Stokes acoustic frequencies. -/
noncomputable def nsAcousticFreqApprox2D (sgn ςρ ν η ux uy kx ky : ℝ) : ℂ :=
  Complex.ofReal (kx * ux + ky * uy + sgn * Real.sqrt (kx ^ 2 + ky ^ 2) * ςρ) +
    Complex.I * Complex.ofReal (((ν + η) / 2) * (kx ^ 2 + ky ^ 2))
theorem nsAcousticFreqApprox2D_def (sgn ςρ ν η ux uy kx ky : ℝ) :
    nsAcousticFreqApprox2D sgn ςρ ν η ux uy kx ky =
      Complex.ofReal (kx * ux + ky * uy + sgn * Real.sqrt (kx ^ 2 + ky ^ 2) * ςρ) +
        Complex.I * Complex.ofReal (((ν + η) / 2) * (kx ^ 2 + ky ^ 2)) := by rfl

/-- Along any unit direction $(n_x, n_y)$ ($n_x^2 + n_y^2 = 1$) for $\varsigma_\rho > 0$,
`nsAcousticFreqExact2D` agrees with `nsAcousticFreqApprox2D` up to $O(k^3)$ as $k \to 0$. -/
theorem nsAcousticFreqExact2D_sub_approx_isBigO {ςρ nx ny : ℝ}
    (hςρ : 0 < ςρ) (hn : nx ^ 2 + ny ^ 2 = 1) (sgn ν η ux uy : ℝ) :
    (fun k : ℝ ↦ nsAcousticFreqExact2D sgn ςρ ν η ux uy (k * nx) (k * ny) -
      nsAcousticFreqApprox2D sgn ςρ ν η ux uy (k * nx) (k * ny)) =O[nhds 0] (fun k ↦ k ^ 3) := by
  let c : ℝ := ((ν + η) / 2) ^ 2
  have hc_nonneg : 0 ≤ c := sq_nonneg _
  have hopen : IsOpen {k : ℝ | c * k ^ 2 < ςρ ^ 2} :=
    isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
  rw [Asymptotics.isBigO_iff]
  refine ⟨|sgn| * c / ςρ, Filter.eventually_of_mem
    (hopen.mem_nhds (by simp [sq_pos_of_pos hςρ])) fun k hk ↦ ?_⟩
  change c * k ^ 2 < ςρ ^ 2 at hk
  have hkSq : (k * nx) ^ 2 + (k * ny) ^ 2 = k ^ 2 := by
    calc (k * nx) ^ 2 + (k * ny) ^ 2 = k ^ 2 * (nx ^ 2 + ny ^ 2) := by ring
      _ = k ^ 2 := by rw [hn, mul_one]
  have hsub_pos : 0 ≤ ςρ ^ 2 - c * k ^ 2 := by linarith
  have hfac : ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2 = k ^ 2 * (ςρ ^ 2 - c * k ^ 2) := by ring
  have hdisc_nonneg : 0 ≤ ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2 :=
    hfac ▸ mul_nonneg (sq_nonneg k) hsub_pos
  rw [nsAcousticFreqExact2D_def, nsAcousticFreqApprox2D_def]; dsimp only; simp only [hkSq]
  change ‖Complex.ofReal (k * nx * ux + k * ny * uy) +
      Complex.ofReal sgn * (if 0 ≤ ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2 then
        Complex.ofReal (Real.sqrt (ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2))
        else Complex.I * Complex.ofReal (Real.sqrt (-(ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2)))) +
      Complex.I * Complex.ofReal ((ν + η) / 2 * k ^ 2) -
      (Complex.ofReal (k * nx * ux + k * ny * uy + sgn * Real.sqrt (k ^ 2) * ςρ) +
        Complex.I * Complex.ofReal ((ν + η) / 2 * k ^ 2))‖ ≤ _
  simp only [hdisc_nonneg, ↓reduceIte]
  have hdiff_real : Complex.ofReal (k * nx * ux + k * ny * uy) +
      Complex.ofReal sgn * Complex.ofReal (Real.sqrt (ςρ ^ 2 * k ^ 2 - c * (k ^ 2) ^ 2)) +
      Complex.I * Complex.ofReal ((ν + η) / 2 * k ^ 2) -
      (Complex.ofReal (k * nx * ux + k * ny * uy + sgn * Real.sqrt (k ^ 2) * ςρ) +
        Complex.I * Complex.ofReal ((ν + η) / 2 * k ^ 2)) =
      Complex.ofReal (sgn * |k| * (Real.sqrt (ςρ ^ 2 - c * k ^ 2) - ςρ)) := by
    rw [hfac, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]; push_cast; ring
  rw [hdiff_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hden_pos : 0 < Real.sqrt (ςρ ^ 2 - c * k ^ 2) + ςρ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hςρ
  have hrat : Real.sqrt (ςρ ^ 2 - c * k ^ 2) - ςρ =
      -(c * k ^ 2) / (Real.sqrt (ςρ ^ 2 - c * k ^ 2) + ςρ) := by
    rw [eq_div_iff hden_pos.ne']; nlinarith [Real.sq_sqrt hsub_pos]
  rw [hrat, abs_mul, abs_mul, abs_abs, abs_div, abs_neg,
    abs_of_nonneg (mul_nonneg hc_nonneg (sq_nonneg k)), abs_of_pos hden_pos, abs_pow]
  have hdiv_le : c * k ^ 2 / (Real.sqrt (ςρ ^ 2 - c * k ^ 2) + ςρ) ≤ c * k ^ 2 / ςρ :=
    div_le_div_of_nonneg_left (mul_nonneg hc_nonneg (sq_nonneg k)) hςρ
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (abs_nonneg sgn) (abs_nonneg k))
  have hrhs : |sgn| * |k| * (c * k ^ 2 / ςρ) = |sgn| * c / ςρ * |k| ^ 3 := by
    rw [← sq_abs k]; ring
  linarith

/-- At finite wavenumber ($k_x = 1, k_y = 0$, $\rho = \varsigma_\rho = \nu = 1$, $\eta = 0$),
`nsAcousticFreqApprox2D` has a non-zero residual in `(nsFourierMatrix2D ...).charpoly`. -/
theorem aeval_nsAcousticFreqApprox2D_charpoly_ne_zero :
    Polynomial.aeval (nsAcousticFreqApprox2D 1 1 1 0 0 0 1 0)
      (nsFourierMatrix2D 1 1 1 0 0 0 1 0).charpoly ≠ 0 := by
  rw [aeval_charpoly_nsFourierMatrix2D one_ne_zero, nsAcousticFreqApprox2D_def, nsShearFreq2D_def]
  intro h; have hre := congr_arg Complex.re h; norm_num at hre

/-- Linearized $2 \times 2$ Fourier operator matrix of the one-dimensional Chapman--Enskog balance
equations acting on $[\hat{\rho}, \hat{u}]^\top$. -/
noncomputable def ceFourierMatrix1D (β ς ρ u ςρ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.ofReal (u * k), Complex.ofReal (ρ * k);
     Complex.ofReal ((ςρ ^ 2 / ρ) * k) + Complex.I * Complex.ofReal (((1 - β) / (2 * β)) *
       (compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) / ρ) * k ^ 2),
     Complex.ofReal (u * k) + Complex.I * Complex.ofReal (((1 - β) / (2 * β)) * 2 *
       viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) * ς ^ 2 * k ^ 2)]
theorem ceFourierMatrix1D_def (β ς ρ u ςρ k : ℝ) : ceFourierMatrix1D β ς ρ u ςρ k =
    !![Complex.ofReal (u * k), Complex.ofReal (ρ * k);
       Complex.ofReal ((ςρ ^ 2 / ρ) * k) + Complex.I * Complex.ofReal (((1 - β) / (2 * β)) *
         (compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) / ρ) * k ^ 2),
       Complex.ofReal (u * k) + Complex.I * Complex.ofReal (((1 - β) / (2 * β)) * 2 *
         viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ) * ς ^ 2 * k ^ 2)] := by rfl

/-- Characteristic polynomial evaluation of `ceFourierMatrix1D` for $\rho \neq 0$. -/
theorem aeval_charpoly_ceFourierMatrix1D {ρ : ℝ} (hρ : ρ ≠ 0) (β ς u ςρ k : ℝ) (ω : ℂ) :
    let cPlus := hydroModePlus u ςρ; let cMinus := hydroModeMinus u ςρ;
    let A := viscosityFactor1D ς cPlus cMinus; let B := compressibilityError1D ς cPlus cMinus;
    let τ' := (1 - β) / (2 * β);
    Polynomial.aeval ω (ceFourierMatrix1D β ς ρ u ςρ k).charpoly =
      (ω - Complex.ofReal (u * k)) *
          (ω - Complex.ofReal (u * k) - Complex.I * Complex.ofReal (τ' * 2 * A * ς ^ 2 * k ^ 2)) -
        (Complex.ofReal (ςρ ^ 2 * k ^ 2) + Complex.I * Complex.ofReal (τ' * B * k ^ 3)) := by
  dsimp only; rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [ceFourierMatrix1D_def, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ; field_simp; ring

/-- Principal algebraic square root of $w \in \mathbb{C}$ satisfying
$(\mathrm{complexPrincipalSqrt}\,w)^2 = w$ and $\mathrm{Re}(\mathrm{complexPrincipalSqrt}\,w) \ge 0$
whenever $\mathrm{Re}\,w \ge 0$. -/
noncomputable def complexPrincipalSqrt (w : ℂ) : ℂ :=
  let r := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  if 0 ≤ w.re then let s := Real.sqrt ((r + w.re) / 2)
    Complex.ofReal s + Complex.I * Complex.ofReal (w.im / (2 * s))
  else let t := Real.sqrt ((r - w.re) / 2)
    Complex.ofReal (w.im / (2 * t)) + Complex.I * Complex.ofReal t
theorem complexPrincipalSqrt_def (w : ℂ) : complexPrincipalSqrt w =
    let r := Real.sqrt (w.re ^ 2 + w.im ^ 2)
    if 0 ≤ w.re then let s := Real.sqrt ((r + w.re) / 2)
      Complex.ofReal s + Complex.I * Complex.ofReal (w.im / (2 * s))
    else let t := Real.sqrt ((r - w.re) / 2)
      Complex.ofReal (w.im / (2 * t)) + Complex.I * Complex.ofReal t := by rfl

/-- Exact squaring identity $(\mathrm{complexPrincipalSqrt}\,w)^2 = w$ on $\mathbb{C}$. -/
theorem complexPrincipalSqrt_sq (w : ℂ) : (complexPrincipalSqrt w) ^ 2 = w := by
  rw [complexPrincipalSqrt_def]; dsimp only
  set r := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hre : 0 ≤ w.re
  · simp only [hre, ↓reduceIte]; set s := Real.sqrt ((r + w.re) / 2)
    have hs_sq : s ^ 2 = (r + w.re) / 2 := Real.sq_sqrt (by linarith)
    by_cases hs0 : s = 0
    · rw [hs0] at hs_sq
      have hr_zero : r = 0 := by linarith
      have hre0 : w.re = 0 := by linarith
      rw [hr_zero, hre0] at hr_sq
      apply Complex.ext <;> simp [hs0, hre0, show w.im = 0 by nlinarith]
    · apply Complex.ext <;>
      · simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]; field_simp
        nlinarith [hs_sq, hr_sq]
  · simp only [hre, ↓reduceIte]; push Not at hre
    have hpos : 0 < (r - w.re) / 2 := by linarith
    set t := Real.sqrt ((r - w.re) / 2)
    have ht_ne : t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have ht_sq : t ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hpos.le
    apply Complex.ext <;>
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]; field_simp
      nlinarith [ht_sq, hr_sq]

private theorem complexPrincipalSqrt_re_nonneg_of_re_nonneg {w : ℂ} (h : 0 ≤ w.re) :
    0 ≤ (complexPrincipalSqrt w).re := by
  rw [complexPrincipalSqrt_def]; dsimp only
  simp only [h, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  linarith [Real.sqrt_nonneg ((Real.sqrt (w.re ^ 2 + w.im ^ 2) + w.re) / 2)]

/-- Exact eigenvalue $\omega^\pm(k)$ of `ceFourierMatrix1D` for branch sign `sgn` ($\pm 1$). -/
noncomputable def ceAcousticFreqExact1D (sgn β ς u ςρ k : ℝ) : ℂ :=
  let A := viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  let B := compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  let τ' := (1 - β) / (2 * β)
  Complex.ofReal (u * k) + Complex.I * Complex.ofReal (τ' * A * ς ^ 2 * k ^ 2) +
    Complex.ofReal (sgn * k) * complexPrincipalSqrt
      (Complex.ofReal (ςρ ^ 2 - (τ' * A * ς ^ 2) ^ 2 * k ^ 2) +
        Complex.I * Complex.ofReal (τ' * B * k))
theorem ceAcousticFreqExact1D_def (sgn β ς u ςρ k : ℝ) : ceAcousticFreqExact1D sgn β ς u ςρ k =
    let A := viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
    let B := compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
    let τ' := (1 - β) / (2 * β)
    Complex.ofReal (u * k) + Complex.I * Complex.ofReal (τ' * A * ς ^ 2 * k ^ 2) +
      Complex.ofReal (sgn * k) * complexPrincipalSqrt
        (Complex.ofReal (ςρ ^ 2 - (τ' * A * ς ^ 2) ^ 2 * k ^ 2) +
          Complex.I * Complex.ofReal (τ' * B * k)) := by rfl

/-- For `sgn ^ 2 = 1` and $\rho \neq 0$, `ceAcousticFreqExact1D` is an exact root of the
characteristic polynomial of `ceFourierMatrix1D` for every wavenumber $k \in \mathbb{R}$. -/
theorem aeval_ceAcousticFreqExact1D_charpoly {ρ sgn : ℝ} (hρ : ρ ≠ 0) (hsgn : sgn ^ 2 = 1)
    (β ς u ςρ k : ℝ) : Polynomial.aeval (ceAcousticFreqExact1D sgn β ς u ςρ k)
      (ceFourierMatrix1D β ς ρ u ςρ k).charpoly = 0 := by
  rw [aeval_charpoly_ceFourierMatrix1D hρ, ceAcousticFreqExact1D_def]; dsimp only
  set A := viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  set B := compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  set τ' := (1 - β) / (2 * β)
  set w : ℂ := Complex.ofReal (ςρ ^ 2 - (τ' * A * ς ^ 2) ^ 2 * k ^ 2) +
    Complex.I * Complex.ofReal (τ' * B * k)
  have hw := complexPrincipalSqrt_sq w
  have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  calc _ = (sgn : ℂ) ^ 2 * (k : ℂ) ^ 2 * (complexPrincipalSqrt w) ^ 2 -
          Complex.I ^ 2 * Complex.ofReal ((τ' * A * ς ^ 2 * k ^ 2) ^ 2) -
          (Complex.ofReal (ςρ ^ 2 * k ^ 2) + Complex.I * Complex.ofReal (τ' * B * k ^ 3)) := by
        push_cast; ring
    _ = 0 := by rw [hsgnC, one_mul, hw, Complex.I_sq]; dsimp only [w]; push_cast; ring

/-- Second-order Chapman--Enskog dispersion--dissipation approximation
$\omega_{\mathrm{approx}}^\pm(k) = c^\pm k + \mathrm{i}\varsigma^2 \frac{1 - \beta}{2\beta}
\mathcal{R}^\pm k^2$. -/
noncomputable def ceAcousticFreqApprox1D (isPlus : Bool) (β ς u ςρ k : ℝ) : ℂ :=
  let cPlus := hydroModePlus u ςρ; let cMinus := hydroModeMinus u ςρ
  Complex.ofReal ((if isPlus then cPlus else cMinus) * k) +
    Complex.I * Complex.ofReal (ς ^ 2 * ((1 - β) / (2 * β)) *
      (if isPlus then attenuationRatePlus ς cPlus cMinus
       else attenuationRateMinus ς cPlus cMinus) * k ^ 2)
theorem ceAcousticFreqApprox1D_def (isPlus : Bool) (β ς u ςρ k : ℝ) :
    ceAcousticFreqApprox1D isPlus β ς u ςρ k =
      let cPlus := hydroModePlus u ςρ; let cMinus := hydroModeMinus u ςρ
      Complex.ofReal ((if isPlus then cPlus else cMinus) * k) +
        Complex.I * Complex.ofReal (ς ^ 2 * ((1 - β) / (2 * β)) *
          (if isPlus then attenuationRatePlus ς cPlus cMinus
           else attenuationRateMinus ς cPlus cMinus) * k ^ 2) := by rfl

/-- For $\varsigma \neq 0$ and $\varsigma_\rho > 0$, the exact eigenvalues of `ceFourierMatrix1D`
satisfy $\omega^\pm(k) = c^\pm k + \mathrm{i}\varsigma^2 \frac{1 - \beta}{2\beta}\mathcal{R}^\pm
k^2 + O(k^3)$ as $k \to 0$. -/
theorem ceAcousticFreqExact1D_sub_approx_isBigO (isPlus : Bool) {ς ςρ : ℝ}
    (hς : ς ≠ 0) (hςρ : 0 < ςρ) (β u : ℝ) :
    (fun k : ℝ ↦ ceAcousticFreqExact1D (if isPlus then 1 else -1) β ς u ςρ k -
      ceAcousticFreqApprox1D isPlus β ς u ςρ k) =O[nhds 0] (fun k ↦ k ^ 3) := by
  set sgn : ℝ := if isPlus then 1 else -1
  set A := viscosityFactor1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  set B := compressibilityError1D ς (hydroModePlus u ςρ) (hydroModeMinus u ςρ)
  set τ' := (1 - β) / (2 * β); set Cnum := |(τ' * B / (2 * ςρ)) ^ 2 - (τ' * A * ς ^ 2) ^ 2|
  have hopen : IsOpen {k : ℝ | (τ' * A * ς ^ 2) ^ 2 * k ^ 2 < ςρ ^ 2} :=
    isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
  rw [Asymptotics.isBigO_iff]
  refine ⟨Cnum / ςρ, Filter.eventually_of_mem
    (hopen.mem_nhds (by simp [sq_pos_of_pos hςρ])) fun k hk ↦ ?_⟩
  change (τ' * A * ς ^ 2) ^ 2 * k ^ 2 < ςρ ^ 2 at hk
  let w : ℂ := Complex.ofReal (ςρ ^ 2 - (τ' * A * ς ^ 2) ^ 2 * k ^ 2) +
    Complex.I * Complex.ofReal (τ' * B * k)
  let L : ℂ := Complex.ofReal ςρ + Complex.I * Complex.ofReal (τ' * B * k / (2 * ςρ))
  have hw_re : 0 ≤ w.re := by
    dsimp only [w]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; linarith
  have hS_re : 0 ≤ (complexPrincipalSqrt w).re := complexPrincipalSqrt_re_nonneg_of_re_nonneg hw_re
  have hSL_re : ςρ ≤ (complexPrincipalSqrt w + L).re := by
    dsimp only [L]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; linarith
  have hSL_norm : ςρ ≤ ‖complexPrincipalSqrt w + L‖ :=
    hSL_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hSL_ne : complexPrincipalSqrt w + L ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le hςρ hSL_norm).ne'
  have hrew : ceAcousticFreqExact1D sgn β ς u ςρ k - ceAcousticFreqApprox1D isPlus β ς u ςρ k =
      Complex.ofReal (sgn * k) * (complexPrincipalSqrt w - L) := by
    rw [ceAcousticFreqExact1D_def, ceAcousticFreqApprox1D_def]
    have hςc : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hς
    have hςρc : (ςρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hςρ.ne'
    cases isPlus
    · dsimp only [sgn]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [attenuationRateMinus_hydroModes hς hςρ.ne']
      change Complex.ofReal (u * k) + Complex.I * Complex.ofReal (τ' * A * ς ^ 2 * k ^ 2) +
          Complex.ofReal (-1 * k) * complexPrincipalSqrt w -
        (Complex.ofReal (hydroModeMinus u ςρ * k) +
          Complex.I * Complex.ofReal (ς ^ 2 * τ' * (A - B / (2 * ςρ * ς ^ 2)) * k ^ 2)) =
        Complex.ofReal (-1 * k) * (complexPrincipalSqrt w - L)
      rw [hydroModeMinus_def]; dsimp only [L]; push_cast; field_simp; ring
    · dsimp only [sgn]; simp only [↓reduceIte]; rw [attenuationRatePlus_hydroModes hς hςρ.ne']
      change Complex.ofReal (u * k) + Complex.I * Complex.ofReal (τ' * A * ς ^ 2 * k ^ 2) +
          Complex.ofReal (1 * k) * complexPrincipalSqrt w -
        (Complex.ofReal (hydroModePlus u ςρ * k) +
          Complex.I * Complex.ofReal (ς ^ 2 * τ' * (A + B / (2 * ςρ * ς ^ 2)) * k ^ 2)) =
        Complex.ofReal (1 * k) * (complexPrincipalSqrt w - L)
      rw [hydroModePlus_def]; dsimp only [L]; push_cast; field_simp; ring
  have hsq_diff : (complexPrincipalSqrt w - L) * (complexPrincipalSqrt w + L) =
      Complex.ofReal (((τ' * B / (2 * ςρ)) ^ 2 - (τ' * A * ς ^ 2) ^ 2) * k ^ 2) := by
    have hςρc : (ςρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hςρ.ne'
    calc (complexPrincipalSqrt w - L) * (complexPrincipalSqrt w + L)
        = (complexPrincipalSqrt w) ^ 2 - L ^ 2 := by ring
      _ = w - (Complex.ofReal ςρ ^ 2 + 2 * Complex.ofReal ςρ * Complex.I *
            Complex.ofReal (τ' * B * k / (2 * ςρ)) +
            Complex.I ^ 2 * Complex.ofReal (τ' * B * k / (2 * ςρ)) ^ 2) := by
          rw [complexPrincipalSqrt_sq]; dsimp only [L]; ring
      _ = _ := by rw [Complex.I_sq]; dsimp only [w]; push_cast; field_simp; ring
  have hquot : complexPrincipalSqrt w - L =
      Complex.ofReal (((τ' * B / (2 * ςρ)) ^ 2 - (τ' * A * ς ^ 2) ^ 2) * k ^ 2) /
        (complexPrincipalSqrt w + L) := (eq_div_iff hSL_ne).mpr hsq_diff
  have hsgn_abs : |sgn| = 1 := by cases isPlus <;> simp [sgn]
  rw [hrew, hquot, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul, abs_mul,
    abs_of_nonneg (sq_nonneg k)]
  have hdiv_le : Cnum * k ^ 2 / ‖complexPrincipalSqrt w + L‖ ≤ Cnum * k ^ 2 / ςρ :=
    div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (sq_nonneg k)) hςρ hSL_norm
  have hmul := mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg k)
  have hrhs : |k| * (Cnum * k ^ 2 / ςρ) = Cnum / ςρ * |k ^ 3| := by rw [abs_pow, ← sq_abs k]; ring
  dsimp only [Cnum] at hmul hrhs ⊢; linarith

/-- Linearized $3 \times 3$ Fourier operator matrix of the two-dimensional Chapman--Enskog balance
equations acting on $[\hat{\rho}, \hat{u}_x, \hat{u}_y]^\top$. -/
noncomputable def ceFourierMatrix2D (β ς ρ piStarVal csSq ux uy kx ky : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let ν := kinematicViscosity piStarVal 1 β; let η := bulkViscosity 2 ν piStarVal csSq
  let τ' := (1 - β) / (2 * β)
  nsFourierMatrix2D ρ csSq ν η ux uy kx ky +
    !![0, 0, 0;
       Complex.I * Complex.ofReal (τ' * (errorDiagB ς csSq ux / ρ) * kx ^ 2),
         Complex.I * Complex.ofReal (τ' * ς ^ 2 * errorDiagA ς piStarVal ux * kx ^ 2), 0;
       Complex.I * Complex.ofReal (τ' * (errorDiagB ς csSq uy / ρ) * ky ^ 2), 0,
         Complex.I * Complex.ofReal (τ' * ς ^ 2 * errorDiagA ς piStarVal uy * ky ^ 2)]
theorem ceFourierMatrix2D_def (β ς ρ piStarVal csSq ux uy kx ky : ℝ) :
    ceFourierMatrix2D β ς ρ piStarVal csSq ux uy kx ky =
      let ν := kinematicViscosity piStarVal 1 β; let η := bulkViscosity 2 ν piStarVal csSq
      let τ' := (1 - β) / (2 * β)
      nsFourierMatrix2D ρ csSq ν η ux uy kx ky +
        !![0, 0, 0;
           Complex.I * Complex.ofReal (τ' * (errorDiagB ς csSq ux / ρ) * kx ^ 2),
             Complex.I * Complex.ofReal (τ' * ς ^ 2 * errorDiagA ς piStarVal ux * kx ^ 2), 0;
           Complex.I * Complex.ofReal (τ' * (errorDiagB ς csSq uy / ρ) * ky ^ 2), 0,
             Complex.I * Complex.ofReal (τ' * ς ^ 2 * errorDiagA ς piStarVal uy * ky ^ 2)] := by rfl

/-- For an $x$-aligned wave-vector $(k_x, 0)$, `(ceFourierMatrix2D ...).charpoly` splits into
$\omega_{\mathrm{shear}}$ and `(ceFourierMatrix1D ...).charpoly`. -/
theorem aeval_charpoly_ceFourierMatrix2D_ky_zero {β ς ρ piStarVal : ℝ}
    (hβ : β ≠ 0) (hς : ς ≠ 0) (hρ : ρ ≠ 0) (hpi : piStarVal ≠ 0) (ςρ ux uy kx : ℝ) (ω : ℂ) :
    Polynomial.aeval ω (ceFourierMatrix2D β ς ρ piStarVal (ςρ ^ 2) ux uy kx 0).charpoly =
      (ω - nsShearFreq2D (kinematicViscosity piStarVal 1 β) ux uy kx 0) *
        Polynomial.aeval ω (ceFourierMatrix1D β ς ρ ux ςρ kx).charpoly := by
  rw [aeval_charpoly_ceFourierMatrix1D hρ, Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly,
    Matrix.det_fin_three, ceFourierMatrix2D_def]; dsimp only
  simp only [nsFourierMatrix2D_def, nsShearFreq2D_def, bulkViscosity_def,
    kinematicViscosity_eq_div _ _ hβ, errorDiagA_def, errorDiagB_def, viscosityFactor1D_def,
    compressibilityError1D_def, hydroModePlus_def, hydroModeMinus_def, Matrix.add_apply,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have := Complex.ofReal_ne_zero.mpr hς; have := Complex.ofReal_ne_zero.mpr hρ
  have := Complex.ofReal_ne_zero.mpr hpi; push_cast; field_simp; ring

/-- Symmetric $y$-aligned wave-vector $(0, k_y)$ splitting of `ceFourierMatrix2D`. -/
theorem aeval_charpoly_ceFourierMatrix2D_kx_zero {β ς ρ piStarVal : ℝ}
    (hβ : β ≠ 0) (hς : ς ≠ 0) (hρ : ρ ≠ 0) (hpi : piStarVal ≠ 0) (ςρ ux uy ky : ℝ) (ω : ℂ) :
    Polynomial.aeval ω (ceFourierMatrix2D β ς ρ piStarVal (ςρ ^ 2) ux uy 0 ky).charpoly =
      (ω - nsShearFreq2D (kinematicViscosity piStarVal 1 β) ux uy 0 ky) *
        Polynomial.aeval ω (ceFourierMatrix1D β ς ρ uy ςρ ky).charpoly := by
  rw [aeval_charpoly_ceFourierMatrix1D hρ, Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly,
    Matrix.det_fin_three, ceFourierMatrix2D_def]; dsimp only
  simp only [nsFourierMatrix2D_def, nsShearFreq2D_def, bulkViscosity_def,
    kinematicViscosity_eq_div _ _ hβ, errorDiagA_def, errorDiagB_def, viscosityFactor1D_def,
    compressibilityError1D_def, hydroModePlus_def, hydroModeMinus_def, Matrix.add_apply,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have := Complex.ofReal_ne_zero.mpr hς; have := Complex.ofReal_ne_zero.mpr hρ
  have := Complex.ofReal_ne_zero.mpr hpi; push_cast; field_simp; ring

/-- Exact quadratic acoustic dissipation deviation between $\varsigma^2\frac{1 - \beta}{2\beta}
\mathcal{R}^\pm$ and $(\nu + \eta) / 2$. -/
theorem ceAcousticDissipation_sub_nsAcousticDissipation {β ς piStarVal ςρ : ℝ}
    (hβ : β ≠ 0) (hς : ς ≠ 0) (hpi : piStarVal ≠ 0) (hςρ : ςρ ≠ 0) (u : ℝ) :
    let ν := kinematicViscosity piStarVal 1 β; let η := bulkViscosity 2 ν piStarVal (ςρ ^ 2);
    let cPlus := hydroModePlus u ςρ; let cMinus := hydroModeMinus u ςρ;
    ς ^ 2 * ((1 - β) / (2 * β)) * attenuationRatePlus ς cPlus cMinus - (ν + η) / 2 =
        ((1 - β) / (4 * β)) * (ς ^ 2 * errorDiagA ς piStarVal u + errorDiagB ς (ςρ ^ 2) u / ςρ) ∧
      ς ^ 2 * ((1 - β) / (2 * β)) * attenuationRateMinus ς cPlus cMinus - (ν + η) / 2 =
        ((1 - β) / (4 * β)) *
          (ς ^ 2 * errorDiagA ς piStarVal u - errorDiagB ς (ςρ ^ 2) u / ςρ) := by
  dsimp only; rw [attenuationRatePlus_hydroModes hς hςρ, attenuationRateMinus_hydroModes hς hςρ,
    viscosityFactor1D_def, compressibilityError1D_def, hydroModePlus_def, hydroModeMinus_def,
    bulkViscosity_def, kinematicViscosity_eq_div _ _ hβ, errorDiagA_def, errorDiagB_def]
  constructor <;> · field_simp; ring

/-- For $0 < \beta < 1$, both Chapman--Enskog quadratic acoustic dissipation coefficients match
$(\nu + \eta) / 2$ iff $\mathcal{A}'_{\alpha\alpha} = 0$ and $\mathcal{B}_{\alpha\alpha} = 0$. -/
theorem ceAcousticDissipation_eq_ns_iff_errorDiag_zero {β ς piStarVal ςρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hς : ς ≠ 0) (hpi : piStarVal ≠ 0) (hςρ : ςρ ≠ 0) (u : ℝ) :
    let ν := kinematicViscosity piStarVal 1 β; let η := bulkViscosity 2 ν piStarVal (ςρ ^ 2);
    let cPlus := hydroModePlus u ςρ; let cMinus := hydroModeMinus u ςρ;
    (ς ^ 2 * ((1 - β) / (2 * β)) * attenuationRatePlus ς cPlus cMinus = (ν + η) / 2 ∧
      ς ^ 2 * ((1 - β) / (2 * β)) * attenuationRateMinus ς cPlus cMinus = (ν + η) / 2) ↔
      errorDiagA ς piStarVal u = 0 ∧ errorDiagB ς (ςρ ^ 2) u = 0 := by
  dsimp only
  rcases ceAcousticDissipation_sub_nsAcousticDissipation hβ0.ne' hς hpi hςρ u with ⟨hP, hM⟩
  have hfac : (1 - β) / (4 * β) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hβ1.ne') (mul_ne_zero (by norm_num) hβ0.ne')
  have hς2 : ς ^ 2 ≠ 0 := pow_ne_zero 2 hς
  rw [← sub_eq_zero (a := _ * attenuationRatePlus _ _ _),
    ← sub_eq_zero (a := _ * attenuationRateMinus _ _ _), hP, hM,
    mul_eq_zero, mul_eq_zero, or_iff_right hfac, or_iff_right hfac]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_eq_zero.mp (by linarith)).resolve_left hς2,
    (div_eq_zero_iff.mp (by linarith)).resolve_right hςρ⟩, fun ⟨hA, hB⟩ ↦ by simp [hA, hB]⟩

/-- For $0 < \beta < 1$ and $(k_x, k_y) \neq (0, 0)$, nonnegativity of
$\mathrm{Im}(\omega_{\mathrm{shear}})$ is equivalent to $\pi^*(\rho) \ge 0$. -/
theorem nsShearMode_dissipative_iff_piStar_nonneg {piStar : ℝ → ℝ} {ρ β ux uy kx ky : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hk : kx ≠ 0 ∨ ky ≠ 0) :
    0 ≤ (nsShearFreq2D (kinematicViscosity (piStar ρ) 1 β) ux uy kx ky).im ↔ 0 ≤ piStar ρ := by
  have hkSq : 0 < kx ^ 2 + ky ^ 2 := hk.elim
    (fun hkx ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hkx) (sq_nonneg ky))
    (fun hky ↦ add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero hky))
  rw [nsShearFreq2D_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, one_mul, zero_add]
  rw [mul_nonneg_iff_of_pos_right hkSq]; exact kinematicViscosity_nonneg_iff zero_lt_one hβ0 hβ1

/-- Explicit van der Waals physical state ($R = 1$, $T = 3 / 16$, $a = 1$, $b = 3 / 4$, $\rho = 1$,
$1 - b\rho = 1 / 4 > 0$) where acoustic hyperbolicity holds ($\partial_\rho(\rho\pi^*) = 1 > 0$)
while $\pi^*(\rho) = -1 / 4 < 0$. -/
theorem vdw_hyperbolic_and_piStar_neg :
    (0 : ℝ) < 1 - (3 / 4) * 1 ∧ IsHyperbolicEOSAt (vanDerWaalsPiStar 1 (3 / 16) 1 (3 / 4)) 1 ∧
      0 < deriv (thermoPressure (vanDerWaalsPiStar 1 (3 / 16) 1 (3 / 4))) 1 ∧
      vanDerWaalsPiStar 1 (3 / 16) 1 (3 / 4) 1 < 0 := by
  have hbρ : (1 : ℝ) - (3 / 4) * 1 ≠ 0 := by norm_num
  have hd : deriv (thermoPressure (vanDerWaalsPiStar 1 (3 / 16) 1 (3 / 4))) 1 = 1 := by
    rw [deriv_thermoPressure_vanDerWaals hbρ]; norm_num
  exact ⟨by norm_num,
    (isHyperbolicEOSAt_iff _ _).mpr
      ⟨(hasDerivAt_thermoPressure_vanDerWaals hbρ).differentiableAt, by rw [hd]; norm_num⟩,
    by rw [hd]; norm_num, by rw [vanDerWaalsPiStar_def]; norm_num⟩

/-- Converse van der Waals physical state ($R = 1$, $T = 3 / 4$, $a = 1$, $b = 1 / 3$, $\rho = 1$,
$1 - b\rho = 2 / 3 > 0$) where $\pi^*(\rho) = 1 / 8 > 0$ while hyperbolicity fails
($\partial_\rho(\rho\pi^*) = -5 / 16 < 0$). -/
theorem vdw_piStar_pos_and_not_hyperbolic :
    (0 : ℝ) < 1 - (1 / 3) * 1 ∧ 0 < vanDerWaalsPiStar 1 (3 / 4) 1 (1 / 3) 1 ∧
      ¬ IsHyperbolicEOSAt (vanDerWaalsPiStar 1 (3 / 4) 1 (1 / 3)) 1 := by
  have hd : deriv (thermoPressure (vanDerWaalsPiStar 1 (3 / 4) 1 (1 / 3))) 1 = -5 / 16 := by
    rw [deriv_thermoPressure_vanDerWaals (by norm_num)]; norm_num
  exact ⟨by norm_num, by rw [vanDerWaalsPiStar_def]; norm_num,
    fun h ↦ by linarith [((isHyperbolicEOSAt_iff _ _).mp h).2]⟩

end Papers.arxiv_2503_07646
