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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar RN-AdS$_4$ Black Brane Background and Hyperboloidal Slicing

This module formalizes the planar Reissner–Nordström–$\mathrm{AdS}_4$ black brane background,
its thermodynamic relations, the single-mode superradiant disk, and the hyperboloidal radial
compactification $r = 1/z$ with Cauchy-horizon-regularized height function $h(z)$ from Sections 3.1
and 3.2 of `arXiv:2503.05871v1`.

## Main declarations

- `Papers.arxiv_2503_05871.rnBlackening`, `Papers.arxiv_2503_05871.rnGaugePotential`:
  the planar RN-$\mathrm{AdS}_4$ blackening factor $f(r)$ and electrostatic potential $A_t(r)$.
- `Papers.arxiv_2503_05871.bhTemperature`, `Papers.arxiv_2503_05871.bhEntropyDensity`,
  `Papers.arxiv_2503_05871.bhChargeDensity`, `Papers.arxiv_2503_05871.bhEnergyDensity`,
  `Papers.arxiv_2503_05871.bhPressure`,
  `Papers.arxiv_2503_05871.thermodynamics_euler_relation`: black brane thermodynamic densities
  and their Euler/Smarr and conformal tracelessness identities.
- `Papers.arxiv_2503_05871.superradiantDisk`: the open disk
  $(\mathrm{Re}\,\omega + \mu q / 2)^2 + (\mathrm{Im}\,\omega)^2 < (\mu q / 2)^2$ characterizing
  single-mode superradiant amplification.
- `Papers.arxiv_2503_05871.IsCauchyHorizonRoot`, `Papers.arxiv_2503_05871.cauchyHorizonZ`,
  `Papers.arxiv_2503_05871.isCauchyHorizonRoot_cauchyHorizonZ`,
  `Papers.arxiv_2503_05871.cauchyHorizonRoot_unique`: explicit Cardano formula for the Cauchy
  horizon $z_c$ and proof that it is the unique real root of $\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$
  with $z_c > 1$ for $0 < \mu^2 < 12$.
- `Papers.arxiv_2503_05871.hyperboloidalHeight`,
  `Papers.arxiv_2503_05871.hyperboloidalHeightDeriv`,
  `Papers.arxiv_2503_05871.hyperboloidalShiftPoly`,
  `Papers.arxiv_2503_05871.hyperboloidal_spacelike_bound`,
  `Papers.arxiv_2503_05871.hyperboloidal_metric_det`: hyperboloidal slicing functions, exact
  cancellation of $(z_c - 1)$ and $(z_c - z)$ in $z^2 \tilde{f}(z) h'(z)$, unconditional spacelike
  slice inequality $z^4 \tilde{f}(z)^2 h'(z)^2 < 1$ on $(0, 1)$, and the metric determinant
  identity $g_{\tau\tau} g_{zz} - g_{\tau z}^2 = -1/z^4$.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v1`), Sections 3.1–3.2:
  - `\label{eq:RN}`: `rnBlackening`, `rnGaugePotential`, `rnBlackening_one`, `rnGaugePotential_one`.
  - `\label{thermodynamics}`: `bhTemperature`, `bhEntropyDensity`, `bhChargeDensity`,
    `bhEnergyDensity`, `bhPressure`, `bhEnergyDensity_eq_two_mul_bhPressure`,
    `thermodynamics_euler_relation`.
  - `\label{superradcircle}`: `superradiantDisk`, `mem_superradiantDisk_iff`.
  - `\label{eq:RNAdS4_hyperb}`, `\label{hchoice}`: `hyperboloidalBlackening`,
    `eventSurfaceGravity`, `cauchySurfaceGravity`, `IsCauchyHorizonRoot`, `cauchyHorizonZ`,
    `isCauchyHorizonRoot_cauchyHorizonZ`, `cauchyHorizonRoot_unique`, `hyperboloidalHeight`,
    `hyperboloidalHeightDeriv`, `hyperboloidalShiftPoly`, `hyperboloidal_spacelike_bound`,
    `hyperboloidal_metric_det`, `hyperboloidalGzz_pos_of_cauchyRoot`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

/-! ### Planar RN-AdS$_4$ Black Brane and Thermodynamics -/

/-- The planar Reissner–Nordström–$\mathrm{AdS}_4$ blackening function
$f(r) = r^2 - (1 + \mu^2 / 4)/r + \mu^2 / (4 r^2)$ in units where the AdS radius $L = 1$
and the event horizon is located at $r_h = 1$. -/
def rnBlackening (μ r : ℝ) : ℝ :=
  r ^ 2 - (1 + μ ^ 2 / 4) / r + μ ^ 2 / (4 * r ^ 2)

theorem rnBlackening_def (μ r : ℝ) :
    rnBlackening μ r = r ^ 2 - (1 + μ ^ 2 / 4) / r + μ ^ 2 / (4 * r ^ 2) := by
  unfold rnBlackening; rfl

/-- The background electrostatic gauge potential $A_t(r) = \mu (1 - 1 / r)$. -/
def rnGaugePotential (μ r : ℝ) : ℝ :=
  μ * (1 - 1 / r)

theorem rnGaugePotential_def (μ r : ℝ) :
    rnGaugePotential μ r = μ * (1 - 1 / r) := by
  unfold rnGaugePotential; rfl

@[simp]
theorem rnBlackening_one (μ : ℝ) : rnBlackening μ 1 = 0 := by
  unfold rnBlackening
  ring

@[simp]
theorem rnGaugePotential_one (μ : ℝ) : rnGaugePotential μ 1 = 0 := by
  unfold rnGaugePotential
  ring

/-- The surface gravity $\kappa = (12 - \mu^2) / 8$ at the outer event horizon $z = 1$. -/
def eventSurfaceGravity (μ : ℝ) : ℝ :=
  (12 - μ ^ 2) / 8

theorem eventSurfaceGravity_def (μ : ℝ) :
    eventSurfaceGravity μ = (12 - μ ^ 2) / 8 := by
  unfold eventSurfaceGravity; rfl

/-- Positivity of the event-horizon surface gravity for subextremal black branes $\mu^2 < 12$. -/
theorem eventSurfaceGravity_pos {μ : ℝ} (hμ : μ ^ 2 < 12) : 0 < eventSurfaceGravity μ := by
  unfold eventSurfaceGravity
  linarith

/-- The Hawking temperature $T = (3 - \mu^2 / 4) / (4 \pi)$ of the planar RN-$\mathrm{AdS}_4$
black brane at $r_h = 1$. -/
def bhTemperature (μ : ℝ) : ℝ :=
  (3 - μ ^ 2 / 4) / (4 * Real.pi)

theorem bhTemperature_def (μ : ℝ) :
    bhTemperature μ = (3 - μ ^ 2 / 4) / (4 * Real.pi) := by
  unfold bhTemperature; rfl

/-- Standard surface-gravity relation $T = \kappa / (2 \pi)$ for the Hawking temperature. -/
theorem bhTemperature_eq_div_two_pi (μ : ℝ) :
    bhTemperature μ = eventSurfaceGravity μ / (2 * Real.pi) := by
  unfold bhTemperature eventSurfaceGravity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- The Bekenstein–Hawking entropy density $s = 4 \pi$ at $r_h = 1$ ($16 \pi G = 1$). -/
def bhEntropyDensity : ℝ :=
  4 * Real.pi

theorem bhEntropyDensity_def : bhEntropyDensity = 4 * Real.pi := by
  unfold bhEntropyDensity; rfl

/-- The boundary charge density $\rho = \mu$. -/
def bhChargeDensity (μ : ℝ) : ℝ :=
  μ

theorem bhChargeDensity_def (μ : ℝ) : bhChargeDensity μ = μ := by
  unfold bhChargeDensity; rfl

/-- The boundary energy density $\varepsilon = 2 + \mu^2 / 2$. -/
def bhEnergyDensity (μ : ℝ) : ℝ :=
  2 + μ ^ 2 / 2

theorem bhEnergyDensity_def (μ : ℝ) : bhEnergyDensity μ = 2 + μ ^ 2 / 2 := by
  unfold bhEnergyDensity; rfl

/-- The boundary pressure $P = 1 + \mu^2 / 4$. -/
def bhPressure (μ : ℝ) : ℝ :=
  1 + μ ^ 2 / 4

theorem bhPressure_def (μ : ℝ) : bhPressure μ = 1 + μ ^ 2 / 4 := by
  unfold bhPressure; rfl

/-- Non-negativity of the Hawking temperature for subextremal chemical potentials $\mu^2 \le 12$. -/
theorem bhTemperature_nonneg {μ : ℝ} (hμ : μ ^ 2 ≤ 12) : 0 ≤ bhTemperature μ := by
  unfold bhTemperature
  have hpi : 0 < 4 * Real.pi := by positivity
  exact div_nonneg (by linarith) hpi.le

/-- Strict positivity of the Hawking temperature for subextremal chemical potentials
$\mu^2 < 12$. -/
theorem bhTemperature_pos {μ : ℝ} (hμ : μ ^ 2 < 12) : 0 < bhTemperature μ := by
  unfold bhTemperature
  have hpi : 0 < 4 * Real.pi := by positivity
  exact div_pos (by linarith) hpi

/-- Conformal tracelessness relation $\varepsilon = 2 P$ for the $d = 3$ boundary CFT fluid. -/
theorem bhEnergyDensity_eq_two_mul_bhPressure (μ : ℝ) :
    bhEnergyDensity μ = 2 * bhPressure μ := by
  unfold bhEnergyDensity bhPressure
  ring

/-- The planar RN-$\mathrm{AdS}_4$ thermodynamic Euler relation
$\varepsilon + P = T s + \mu \rho$. -/
theorem thermodynamics_euler_relation (μ : ℝ) :
    bhEnergyDensity μ + bhPressure μ =
      bhTemperature μ * bhEntropyDensity + μ * bhChargeDensity μ := by
  unfold bhEnergyDensity bhPressure bhTemperature bhEntropyDensity bhChargeDensity
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-! ### Single-Mode Superradiant Disk -/

/-- The open superradiant disk in the complex frequency plane:
$(\mathrm{Re}\,\omega + \mu q / 2)^2 + (\mathrm{Im}\,\omega)^2 < (\mu q / 2)^2$. -/
def superradiantDisk (μ q : ℝ) : Set ℂ :=
  {ω : ℂ | (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2 < (μ * q / 2) ^ 2}

theorem superradiantDisk_def (μ q : ℝ) :
    superradiantDisk μ q = {ω : ℂ | (ω.re + μ * q / 2) ^ 2 + ω.im ^ 2 < (μ * q / 2) ^ 2} := by
  unfold superradiantDisk; rfl

/-- Equivalence between membership in `superradiantDisk μ q` and the quadratic flux sign
condition $|\omega|^2 + \mu q\,\mathrm{Re}\,\omega < 0$. -/
@[simp, grind =]
theorem mem_superradiantDisk_iff {μ q : ℝ} {ω : ℂ} :
    ω ∈ superradiantDisk μ q ↔ Complex.normSq ω + μ * q * ω.re < 0 := by
  unfold superradiantDisk
  rw [Set.mem_ofPred_eq, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- If $\mu q = 0$, the open superradiant disk is empty. -/
theorem superradiantDisk_eq_empty_of_mul_eq_zero {μ q : ℝ} (h : μ * q = 0) :
    superradiantDisk μ q = ∅ := by
  ext ω
  simp only [mem_superradiantDisk_iff, h, zero_mul, add_zero, Set.mem_empty_iff_false, iff_false,
    not_lt]
  exact Complex.normSq_nonneg ω

/-! ### Hyperboloidal Compactification ($r = 1/z$) and Cauchy Horizon Root -/

/-- The compactified blackening function $\tilde{f}(z) = f(1/z)$ in radial coordinate $z = 1/r$. -/
def hyperboloidalBlackening (μ z : ℝ) : ℝ :=
  rnBlackening μ (1 / z)

theorem hyperboloidalBlackening_def (μ z : ℝ) :
    hyperboloidalBlackening μ z = rnBlackening μ (1 / z) := by
  unfold hyperboloidalBlackening; rfl

/-- Cubic factor $Q(z) = 4 + 4 z + 4 z^2 - \mu^2 z^3$ in the factorization
$4 - (4 + \mu^2) z^3 + \mu^2 z^4 = (1 - z) Q(z)$ of the compactified blackening numerator. -/
def blackeningCubicFactor (μ z : ℝ) : ℝ :=
  4 + 4 * z + 4 * z ^ 2 - μ ^ 2 * z ^ 3

theorem blackeningCubicFactor_def (μ z : ℝ) :
    blackeningCubicFactor μ z = 4 + 4 * z + 4 * z ^ 2 - μ ^ 2 * z ^ 3 := by
  unfold blackeningCubicFactor; rfl

/-- Rational representation $\tilde{f}(z) = (4 - (4 + \mu^2) z^3 + \mu^2 z^4) / (4 z^2)$ for
$z \ne 0$. -/
theorem hyperboloidalBlackening_eq_div (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    hyperboloidalBlackening μ z = (4 - (4 + μ ^ 2) * z ^ 3 + μ ^ 2 * z ^ 4) / (4 * z ^ 2) := by
  unfold hyperboloidalBlackening rnBlackening
  field_simp [hz]

/-- Factored representation $\tilde{f}(z) = (1 - z) Q(z) / (4 z^2)$ for $z \ne 0$. -/
theorem hyperboloidalBlackening_eq_factor (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    hyperboloidalBlackening μ z = (1 - z) * blackeningCubicFactor μ z / (4 * z ^ 2) := by
  rw [hyperboloidalBlackening_eq_div μ hz]
  unfold blackeningCubicFactor
  congr 1
  ring

/-- Strict positivity $Q(z) > 0$ on $[0, 1]$ whenever $\mu^2 < 12$. -/
theorem blackeningCubicFactor_pos_of_lt {μ z : ℝ} (hμ : μ ^ 2 < 12) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < blackeningCubicFactor μ z := by
  unfold blackeningCubicFactor
  rcases eq_or_lt_of_le hz0 with rfl | hzpos
  · norm_num
  · have hz3_pos : 0 < z ^ 3 := pow_pos hzpos 3
    have hz3_le_z2 : z ^ 3 ≤ z ^ 2 := by nlinarith
    have hz2_le_z : z ^ 2 ≤ z := by nlinarith
    have h1 : μ ^ 2 * z ^ 3 < 12 * z ^ 3 := mul_lt_mul_of_pos_right hμ hz3_pos
    linarith

/-- Strict positivity $Q(z) > 0$ on $[0, 1)$ whenever $\mu^2 \le 12$. -/
theorem blackeningCubicFactor_pos {μ z : ℝ} (hμ : μ ^ 2 ≤ 12) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 < blackeningCubicFactor μ z := by
  unfold blackeningCubicFactor
  rcases eq_or_lt_of_le hz0 with rfl | hzpos
  · norm_num
  · have hz3_pos : 0 < z ^ 3 := pow_pos hzpos 3
    have hz3_lt_z2 : z ^ 3 < z ^ 2 := by nlinarith [sq_pos_of_pos hzpos]
    have hz2_le_z : z ^ 2 ≤ z := by nlinarith
    have h1 : μ ^ 2 * z ^ 3 ≤ 12 * z ^ 3 := mul_le_mul_of_nonneg_right hμ hz3_pos.le
    linarith

/-- At the event horizon $z = 1$, $\tilde{f}(1) = 0$. -/
@[simp]
theorem hyperboloidalBlackening_one (μ : ℝ) : hyperboloidalBlackening μ 1 = 0 := by
  unfold hyperboloidalBlackening
  simp

/-- Positivity of the exterior blackening factor $\tilde{f}(z) > 0$ for all $z \in (0, 1)$
whenever $\mu^2 \le 12$. -/
theorem hyperboloidalBlackening_pos {μ z : ℝ} (hμ : μ ^ 2 ≤ 12) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < hyperboloidalBlackening μ z := by
  rw [hyperboloidalBlackening_eq_factor μ hz0.ne']
  exact div_pos (mul_pos (sub_pos.mpr hz1) (blackeningCubicFactor_pos hμ hz0.le hz1))
    (by positivity)

/-- Predicate asserting that $z_c$ is a Cauchy horizon root of the cubic factor
$\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$. -/
def IsCauchyHorizonRoot (μ zc : ℝ) : Prop :=
  μ ^ 2 * zc ^ 3 - 4 * zc ^ 2 - 4 * zc - 4 = 0

@[simp, grind =]
theorem isCauchyHorizonRoot_iff {μ zc : ℝ} :
    IsCauchyHorizonRoot μ zc ↔ μ ^ 2 * zc ^ 3 - 4 * zc ^ 2 - 4 * zc - 4 = 0 := Iff.rfl

/-- Explicit Cardano formula for the Cauchy horizon location $z_c(\mu)$ from Section 3.2
(`paper.tex`, below `\label{hchoice}`). -/
def cauchyHorizonZ (μ : ℝ) : ℝ :=
  let rad := Real.sqrt (27 * μ ^ 4 + 56 * μ ^ 2 + 48)
  let numA := (54 * μ ^ 4 + 6 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 64) ^ ((1 : ℝ) / 3)
  let denB := (27 * μ ^ 4 + 3 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 32) ^ ((1 : ℝ) / 3)
  (2 * numA + 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / denB + 8) / (6 * μ ^ 2)

/-- Unfolded definition of `cauchyHorizonZ`. -/
theorem cauchyHorizonZ_def (μ : ℝ) :
    cauchyHorizonZ μ =
      (2 * (54 * μ ^ 4 + 6 * (Real.sqrt 3 *
            Real.sqrt (27 * μ ^ 4 + 56 * μ ^ 2 + 48) + 12) * μ ^ 2 + 64) ^ ((1 : ℝ) / 3) +
          4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) /
            (27 * μ ^ 4 + 3 * (Real.sqrt 3 *
              Real.sqrt (27 * μ ^ 4 + 56 * μ ^ 2 + 48) + 12) * μ ^ 2 + 32) ^ ((1 : ℝ) / 3) + 8) /
        (6 * μ ^ 2) := by
  unfold cauchyHorizonZ; rfl

/-- Verification that the explicit Cardano formula `cauchyHorizonZ μ` satisfies the Cauchy horizon
cubic equation $\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$ for every $\mu \ne 0$. -/
theorem isCauchyHorizonRoot_cauchyHorizonZ {μ : ℝ} (hμ : μ ≠ 0) :
    IsCauchyHorizonRoot μ (cauchyHorizonZ μ) := by
  rw [isCauchyHorizonRoot_iff]
  unfold cauchyHorizonZ
  set rad := Real.sqrt (27 * μ ^ 4 + 56 * μ ^ 2 + 48)
  set R := 27 * μ ^ 4 + 3 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 32
  have hrad_pos : 0 ≤ rad := Real.sqrt_nonneg _
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ (Real.sqrt 3 * rad + 12) * μ ^ 2 := by positivity
    dsimp only [R]
    linarith [pow_nonneg (sq_nonneg μ) 2]
  have h2R_eq : 54 * μ ^ 4 + 6 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 64 = 2 * R := by
    dsimp only [R]; ring
  set B := R ^ ((1 : ℝ) / 3)
  set A := (2 * R) ^ ((1 : ℝ) / 3)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hR_pos _
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hA_eq : A = (2 : ℝ) ^ ((1 : ℝ) / 3) * B := by
    dsimp only [A, B]
    exact Real.mul_rpow (by norm_num) hR_pos.le
  have hA3 : A ^ 3 = 2 * R := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h2_pow : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  set V := 4 * (3 * μ ^ 2 + 4) / A
  have hterm : 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B = 2 * V := by
    dsimp only [V]
    rw [hA_eq]
    have hc : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc
      4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B
        = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (4 * (3 * μ ^ 2 + 4)) /
            ((2 : ℝ) ^ ((1 : ℝ) / 3) * B) := by
          field_simp [hB_pos.ne', hc]
      _ = 2 * (4 * (3 * μ ^ 2 + 4) / ((2 : ℝ) ^ ((1 : ℝ) / 3) * B)) := by
          rw [h2_pow, mul_div_assoc]
  set Rbar := 54 * μ ^ 4 + 72 * μ ^ 2 + 64 - 6 * μ ^ 2 * Real.sqrt 3 * rad
  have h2R_expand : 2 * R = 54 * μ ^ 4 + 72 * μ ^ 2 + 64 + 6 * μ ^ 2 * Real.sqrt 3 * rad := by
    dsimp only [R]; ring
  have hrad_sq : rad ^ 2 = 27 * μ ^ 4 + 56 * μ ^ 2 + 48 :=
    Real.sq_sqrt (by positivity)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod_R : (2 * R) * Rbar = 64 * (3 * μ ^ 2 + 4) ^ 3 := by
    rw [h2R_expand]
    dsimp only [Rbar]
    calc
      (54 * μ ^ 4 + 72 * μ ^ 2 + 64 + 6 * μ ^ 2 * Real.sqrt 3 * rad) *
          (54 * μ ^ 4 + 72 * μ ^ 2 + 64 - 6 * μ ^ 2 * Real.sqrt 3 * rad)
        = (54 * μ ^ 4 + 72 * μ ^ 2 + 64) ^ 2 -
            36 * μ ^ 4 * (Real.sqrt 3 ^ 2) * (rad ^ 2) := by ring
      _ = 64 * (3 * μ ^ 2 + 4) ^ 3 := by
        rw [hsqrt3_sq, hrad_sq]
        ring
  have hV3 : V ^ 3 = Rbar := by
    have hAV3 : A ^ 3 * V ^ 3 = 64 * (3 * μ ^ 2 + 4) ^ 3 := by
      dsimp only [V]
      field_simp [hA_pos.ne']
      ring
    have heq : A ^ 3 * V ^ 3 = A ^ 3 * Rbar := by
      rw [hAV3, ← hprod_R, hA3]
    exact mul_left_cancel₀ (pow_ne_zero 3 hA_pos.ne') heq
  have hsum_cubes : A ^ 3 + V ^ 3 = 108 * μ ^ 4 + 144 * μ ^ 2 + 128 := by
    rw [hA3, hV3, h2R_expand]
    dsimp only [Rbar]
    ring
  have hAV : A * V = 4 * (3 * μ ^ 2 + 4) := by
    dsimp only [V]
    field_simp [hA_pos.ne']
  change μ ^ 2 * ((2 * (54 * μ ^ 4 + 6 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 64) ^ ((1 : ℝ) / 3) +
      4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) / (6 * μ ^ 2)) ^ 3 -
    4 * ((2 * (54 * μ ^ 4 + 6 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 64) ^ ((1 : ℝ) / 3) +
      4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) / (6 * μ ^ 2)) ^ 2 -
    4 * ((2 * (54 * μ ^ 4 + 6 * (Real.sqrt 3 * rad + 12) * μ ^ 2 + 64) ^ ((1 : ℝ) / 3) +
      4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) / (6 * μ ^ 2)) - 4 = 0
  rw [h2R_eq]
  change μ ^ 2 * ((2 * A + 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) /
      (6 * μ ^ 2)) ^ 3 -
    4 * ((2 * A + 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) / (6 * μ ^ 2)) ^ 2 -
    4 * ((2 * A + 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * μ ^ 2 + 4) / B + 8) / (6 * μ ^ 2)) - 4 = 0
  rw [hterm]
  have hzc_simp : (2 * A + 2 * V + 8) / (6 * μ ^ 2) = (A + V + 4) / (3 * μ ^ 2) := by
    field_simp [hμ]
    ring
  rw [hzc_simp]
  have hμ2 : 3 * μ ^ 2 ≠ 0 := by positivity
  field_simp [hμ2]
  linear_combination hsum_cubes + 3 * (A + V) * hAV

/-- Rational benchmark: at chemical potential $\mu = \sqrt{7/2}$ ($\mu^2 = 7/2 < 8 < 12$),
the Cauchy horizon lies exactly at $z_c = 2$. -/
theorem isCauchyHorizonRoot_two : IsCauchyHorizonRoot (Real.sqrt (7 / 2)) 2 := by
  rw [isCauchyHorizonRoot_iff, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Every real Cauchy horizon root is strictly positive ($z_c > 0$). -/
theorem pos_of_isCauchyHorizonRoot {μ zc : ℝ} (hroot : IsCauchyHorizonRoot μ zc) : 0 < zc := by
  rw [isCauchyHorizonRoot_iff] at hroot
  by_contra hle
  push Not at hle
  have h1 : μ ^ 2 * zc ^ 3 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) (Odd.pow_nonpos (by decide) hle)
  have h2 : 0 < 4 * zc ^ 2 + 4 * zc + 4 := by
    have : 4 * zc ^ 2 + 4 * zc + 4 = (2 * zc + 1) ^ 2 + 3 := by ring
    rw [this]
    positivity
  linarith

/-- Uniqueness of the real Cauchy horizon root: $\mu^2 z^3 - 4 z^2 - 4 z - 4 = 0$ admits at most
one real solution. -/
theorem cauchyHorizonRoot_unique {μ z₁ z₂ : ℝ} (h₁ : IsCauchyHorizonRoot μ z₁)
    (h₂ : IsCauchyHorizonRoot μ z₂) : z₁ = z₂ := by
  have hz₁ : 0 < z₁ := pos_of_isCauchyHorizonRoot h₁
  have hz₂ : 0 < z₂ := pos_of_isCauchyHorizonRoot h₂
  rw [isCauchyHorizonRoot_iff] at h₁ h₂
  have hdiv₁ : μ ^ 2 = 4 / z₁ + 4 / z₁ ^ 2 + 4 / z₁ ^ 3 := by
    field_simp [hz₁.ne']
    linarith
  have hdiv₂ : μ ^ 2 = 4 / z₂ + 4 / z₂ ^ 2 + 4 / z₂ ^ 3 := by
    field_simp [hz₂.ne']
    linarith
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have ha : 4 / z₂ < 4 / z₁ := div_lt_div_of_pos_left (by norm_num) hz₁ hlt
    have hb : 4 / z₂ ^ 2 < 4 / z₁ ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hz₁ 2) (pow_lt_pow_left₀ hlt hz₁.le (by decide))
    have hc : 4 / z₂ ^ 3 < 4 / z₁ ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hz₁ 3) (pow_lt_pow_left₀ hlt hz₁.le (by decide))
    linarith
  · rfl
  · have ha : 4 / z₁ < 4 / z₂ := div_lt_div_of_pos_left (by norm_num) hz₂ hgt
    have hb : 4 / z₁ ^ 2 < 4 / z₂ ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hz₂ 2) (pow_lt_pow_left₀ hgt hz₂.le (by decide))
    have hc : 4 / z₁ ^ 3 < 4 / z₂ ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hz₂ 3) (pow_lt_pow_left₀ hgt hz₂.le (by decide))
    linarith

/-- Explicit evaluation of `cauchyHorizonZ` at the benchmark chemical potential $\mu = \sqrt{7/2}$:
`cauchyHorizonZ (√(7/2)) = 2`. -/
theorem cauchyHorizonZ_sqrt_seven_halves : cauchyHorizonZ (Real.sqrt (7 / 2)) = 2 := by
  have hμ : Real.sqrt (7 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact cauchyHorizonRoot_unique (isCauchyHorizonRoot_cauchyHorizonZ hμ) isCauchyHorizonRoot_two

/-- Any Cauchy horizon root $z_c$ is a zero of the compactified blackening factor
$\tilde{f}(z_c) = 0$. -/
theorem hyperboloidalBlackening_eq_zero_of_isCauchyHorizonRoot {μ zc : ℝ}
    (hroot : IsCauchyHorizonRoot μ zc) :
    hyperboloidalBlackening μ zc = 0 := by
  have hzc_pos : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [hyperboloidalBlackening_eq_factor μ hzc_pos.ne']
  unfold blackeningCubicFactor
  rw [isCauchyHorizonRoot_iff] at hroot
  have hfac : 4 + 4 * zc + 4 * zc ^ 2 - μ ^ 2 * zc ^ 3 = 0 := by linarith
  simp [hfac]

/-- For subextremal chemical potential $0 < \mu^2 < 12$, every Cauchy horizon root satisfies
$z_c > 1$, so the Cauchy horizon lies strictly beyond the exterior slice $z \in [0, 1]$. -/
theorem one_lt_of_isCauchyHorizonRoot {μ zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) :
    1 < zc := by
  have hzc_pos : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [isCauchyHorizonRoot_iff] at hroot
  by_contra hle
  push Not at hle
  have hz3_pos : 0 < zc ^ 3 := pow_pos hzc_pos 3
  have hz3_le_z2 : zc ^ 3 ≤ zc ^ 2 := by nlinarith
  have hz2_le_z : zc ^ 2 ≤ zc := by nlinarith
  have h1 : μ ^ 2 * zc ^ 3 < 12 * zc ^ 3 := mul_lt_mul_of_pos_right hμ12 hz3_pos
  linarith

/-- Radial derivative $\tilde{f}'(z) = -2 / z^3 - (1 + \mu^2 / 4) + (\mu^2 / 2) z$ of the
compactified blackening function $\tilde{f}(z) = f(1/z)$ on $z \ne 0$. -/
def hyperboloidalBlackeningDeriv (μ z : ℝ) : ℝ :=
  -2 / z ^ 3 - (1 + μ ^ 2 / 4) + μ ^ 2 / 2 * z

theorem hyperboloidalBlackeningDeriv_def (μ z : ℝ) :
    hyperboloidalBlackeningDeriv μ z = -2 / z ^ 3 - (1 + μ ^ 2 / 4) + μ ^ 2 / 2 * z := by
  unfold hyperboloidalBlackeningDeriv; rfl

/-- Analytic derivative identity $\frac{d}{dz} \tilde{f}(z) = \tilde{f}'(z)$ for $z \ne 0$. -/
theorem hasDerivAt_hyperboloidalBlackening {μ z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (hyperboloidalBlackening μ) (hyperboloidalBlackeningDeriv μ z) z := by
  have hfun : ∀ᶠ x in nhds z,
      hyperboloidalBlackening μ x = (x ^ 2)⁻¹ - (1 + μ ^ 2 / 4) * x + μ ^ 2 / 4 * x ^ 2 := by
    filter_upwards [eventually_ne_nhds hz] with x hx
    rw [hyperboloidalBlackening_eq_div μ hx]; field_simp [hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
  have h1 := (hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)
  have h2 := (hasDerivAt_id' z).const_mul (1 + μ ^ 2 / 4)
  have h3 := (hasDerivAt_pow 2 z).const_mul (μ ^ 2 / 4)
  convert (h1.sub h2).add h3 using 1
  unfold hyperboloidalBlackeningDeriv
  push_cast; field_simp [hz]; ring

/-- The surface gravity $\kappa_c = (2 z_c^4 \mu^2 - z_c^3 \mu^2 - 4 z_c^3 - 8) / (8 z_c)$
associated with the Cauchy horizon $z_c$. -/
def cauchySurfaceGravity (μ zc : ℝ) : ℝ :=
  (2 * zc ^ 4 * μ ^ 2 - zc ^ 3 * μ ^ 2 - 4 * zc ^ 3 - 8) / (8 * zc)

theorem cauchySurfaceGravity_def (μ zc : ℝ) :
    cauchySurfaceGravity μ zc =
      (2 * zc ^ 4 * μ ^ 2 - zc ^ 3 * μ ^ 2 - 4 * zc ^ 3 - 8) / (8 * zc) := by
  unfold cauchySurfaceGravity; rfl

/-- Simplification of $\kappa_c$ along a Cauchy horizon root $\mu^2 z_c^3 = 4 z_c^2 + 4 z_c + 4$:
$\kappa_c = (z_c - 1)(z_c^2 + 2 z_c + 3) / (2 z_c)$. -/
theorem cauchySurfaceGravity_eq_of_isCauchyHorizonRoot {μ zc : ℝ}
    (hroot : IsCauchyHorizonRoot μ zc) :
    cauchySurfaceGravity μ zc = (zc - 1) * (zc ^ 2 + 2 * zc + 3) / (2 * zc) := by
  have hzc0 : zc ≠ 0 := (pos_of_isCauchyHorizonRoot hroot).ne'
  unfold cauchySurfaceGravity
  rw [isCauchyHorizonRoot_iff] at hroot
  have hnum : 2 * zc ^ 4 * μ ^ 2 - zc ^ 3 * μ ^ 2 - 4 * zc ^ 3 - 8 =
      4 * ((zc - 1) * (zc ^ 2 + 2 * zc + 3)) := by linear_combination (2 * zc - 1) * hroot
  rw [hnum]; field_simp [hzc0]; ring

/-- Simplification of $\kappa$ along a Cauchy horizon root:
$\kappa = (z_c - 1)(3 z_c^2 + 2 z_c + 1) / (2 z_c^3)$. -/
theorem eventSurfaceGravity_eq_of_isCauchyHorizonRoot {μ zc : ℝ}
    (hroot : IsCauchyHorizonRoot μ zc) :
    eventSurfaceGravity μ = (zc - 1) * (3 * zc ^ 2 + 2 * zc + 1) / (2 * zc ^ 3) := by
  have hzc0 : zc ≠ 0 := (pos_of_isCauchyHorizonRoot hroot).ne'
  unfold eventSurfaceGravity
  rw [isCauchyHorizonRoot_iff] at hroot
  have hnum : (12 - μ ^ 2) * zc ^ 3 = 4 * ((zc - 1) * (3 * zc ^ 2 + 2 * zc + 1)) := by
    linear_combination -hroot
  rw [div_eq_div_iff (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 3 hzc0))]
  linear_combination 2 * hnum

/-- Positivity of $\kappa_c$ for any subextremal Cauchy horizon root ($\mu^2 < 12$). -/
theorem cauchySurfaceGravity_pos_of_isCauchyHorizonRoot {μ zc : ℝ}
    (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc) :
    0 < cauchySurfaceGravity μ zc := by
  have hzc1 : 1 < zc := one_lt_of_isCauchyHorizonRoot hμ12 hroot
  rw [cauchySurfaceGravity_eq_of_isCauchyHorizonRoot hroot]
  exact div_pos (mul_pos (sub_pos.mpr hzc1) (by positivity)) (by linarith)

/-! ### Hyperboloidal Height Function, Metric, and Spacelike Slice Proof -/

/-- The Cauchy-horizon-regularized hyperboloidal height function
$h(z) = \frac{1}{2\kappa} \log(1 - z) - \frac{z_c^2}{2\kappa_c} (\log(z_c - z) - \log(z_c))$. -/
def hyperboloidalHeight (μ zc z : ℝ) : ℝ :=
  1 / (2 * eventSurfaceGravity μ) * Real.log (1 - z) -
    zc ^ 2 / (2 * cauchySurfaceGravity μ zc) * (Real.log (zc - z) - Real.log zc)

theorem hyperboloidalHeight_def (μ zc z : ℝ) :
    hyperboloidalHeight μ zc z =
      1 / (2 * eventSurfaceGravity μ) * Real.log (1 - z) -
        zc ^ 2 / (2 * cauchySurfaceGravity μ zc) * (Real.log (zc - z) - Real.log zc) := by
  unfold hyperboloidalHeight; rfl

/-- Normalization $h(0) = 0$ ensuring asymptotic time $\tau = t$ at the conformal boundary
$z = 0$. -/
@[simp]
theorem hyperboloidalHeight_zero (μ zc : ℝ) : hyperboloidalHeight μ zc 0 = 0 := by
  unfold hyperboloidalHeight; simp

/-- Derivative $h'(z) = -\frac{1}{2\kappa(1 - z)} + \frac{z_c^2}{2\kappa_c(z_c - z)}$ of the
hyperboloidal height function on $z < 1 < z_c$. -/
def hyperboloidalHeightDeriv (μ zc z : ℝ) : ℝ :=
  -1 / (2 * eventSurfaceGravity μ * (1 - z)) +
    zc ^ 2 / (2 * cauchySurfaceGravity μ zc * (zc - z))

theorem hyperboloidalHeightDeriv_def (μ zc z : ℝ) :
    hyperboloidalHeightDeriv μ zc z =
      -1 / (2 * eventSurfaceGravity μ * (1 - z)) +
        zc ^ 2 / (2 * cauchySurfaceGravity μ zc * (zc - z)) := by
  unfold hyperboloidalHeightDeriv; rfl

/-- Second derivative $h''(z) = -\frac{1}{2\kappa(1 - z)^2} + \frac{z_c^2}{2\kappa_c(z_c - z)^2}$
of the hyperboloidal height function on $z < 1 < z_c$. -/
def hyperboloidalHeightSecondDeriv (μ zc z : ℝ) : ℝ :=
  -1 / (2 * eventSurfaceGravity μ * (1 - z) ^ 2) +
    zc ^ 2 / (2 * cauchySurfaceGravity μ zc * (zc - z) ^ 2)

theorem hyperboloidalHeightSecondDeriv_def (μ zc z : ℝ) :
    hyperboloidalHeightSecondDeriv μ zc z =
      -1 / (2 * eventSurfaceGravity μ * (1 - z) ^ 2) +
        zc ^ 2 / (2 * cauchySurfaceGravity μ zc * (zc - z) ^ 2) := by
  unfold hyperboloidalHeightSecondDeriv; rfl

private lemma hasDerivAt_const_sub_id (c z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c - x) (-1) z := by
  simpa [Pi.sub_def] using (hasDerivAt_const z c).sub (hasDerivAt_id' z)

/-- Analytic derivative identity $\frac{d}{dz} h(z) = h'(z)$ for $z < 1$ and $z < z_c$. -/
theorem hasDerivAt_hyperboloidalHeight {μ zc z : ℝ} (hz1 : z < 1) (hzzc : z < zc) :
    HasDerivAt (hyperboloidalHeight μ zc) (hyperboloidalHeightDeriv μ zc z) z := by
  unfold hyperboloidalHeight hyperboloidalHeightDeriv
  have h2 := (hasDerivAt_const_sub_id 1 z).log (sub_ne_zero.mpr hz1.ne')
  have h4 := ((hasDerivAt_const_sub_id zc z).log (sub_ne_zero.mpr hzzc.ne')).sub_const (Real.log zc)
  convert (h2.const_mul (1 / (2 * eventSurfaceGravity μ))).sub
    (h4.const_mul (zc ^ 2 / (2 * cauchySurfaceGravity μ zc))) using 1
  field_simp; ring

/-- Analytic second-derivative identity $\frac{d}{dz} h'(z) = h''(z)$ for $z < 1$, $z < z_c$,
$\kappa \ne 0$, and $\kappa_c \ne 0$. -/
theorem hasDerivAt_hyperboloidalHeightDeriv {μ zc z : ℝ} (hz1 : z < 1) (hzzc : z < zc)
    (hκ : eventSurfaceGravity μ ≠ 0) (hκc : cauchySurfaceGravity μ zc ≠ 0) :
    HasDerivAt (hyperboloidalHeightDeriv μ zc) (hyperboloidalHeightSecondDeriv μ zc z) z := by
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hzcmz : zc - z ≠ 0 := sub_ne_zero.mpr hzzc.ne'
  have h1 := ((hasDerivAt_const_sub_id 1 z).const_mul (2 * eventSurfaceGravity μ)).inv
    (mul_ne_zero (mul_ne_zero two_ne_zero hκ) h1mz)
  have h2 := ((hasDerivAt_const_sub_id zc z).const_mul (2 * cauchySurfaceGravity μ zc)).inv
    (mul_ne_zero (mul_ne_zero two_ne_zero hκc) hzcmz)
  have hrew : hyperboloidalHeightDeriv μ zc =
      fun x : ℝ ↦ (-1) * (2 * eventSurfaceGravity μ * (1 - x))⁻¹ +
        zc ^ 2 * (2 * cauchySurfaceGravity μ zc * (zc - x))⁻¹ := by
    ext x; unfold hyperboloidalHeightDeriv; simp only [div_eq_mul_inv]
  rw [hrew]
  convert (h1.const_mul (-1)).add (h2.const_mul (zc ^ 2)) using 1
  unfold hyperboloidalHeightSecondDeriv
  field_simp [h1mz, hzcmz, hκ, hκc]

/-- Exact cubic polynomial form of $\gamma(z) = z^2 \tilde{f}(z) h'(z)$ along a Cauchy horizon root
$z_c$, after cancelling both $(1 - z)$, $(z_c - 1)$, and $(z_c - z)$:
$\gamma(z) = -\frac{(z_c^2 + (z_c^2 + z_c) z + (z_c^2 + z_c + 1) z^2)(z_c^2 + 1 + 2(z_c + 1) z)}
{(3 z_c^2 + 2 z_c + 1)(z_c^2 + 2 z_c + 3)}$. -/
def hyperboloidalShiftPoly (zc z : ℝ) : ℝ :=
  -((zc ^ 2 + (zc ^ 2 + zc) * z + (zc ^ 2 + zc + 1) * z ^ 2) *
      (zc ^ 2 + 1 + 2 * (zc + 1) * z)) /
    ((3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3))

theorem hyperboloidalShiftPoly_def (zc z : ℝ) :
    hyperboloidalShiftPoly zc z =
      -((zc ^ 2 + (zc ^ 2 + zc) * z + (zc ^ 2 + zc + 1) * z ^ 2) *
          (zc ^ 2 + 1 + 2 * (zc + 1) * z)) /
        ((3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3)) := by
  unfold hyperboloidalShiftPoly; rfl

/-- At the future event horizon $z = 1$, $\gamma(1) = -1$ for every $z_c > 0$. -/
@[simp]
theorem hyperboloidalShiftPoly_one {zc : ℝ} (hzc : 0 < zc) :
    hyperboloidalShiftPoly zc 1 = -1 := by
  unfold hyperboloidalShiftPoly
  have hd1 : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by positivity
  have hd2 : zc ^ 2 + 2 * zc + 3 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- Along any subextremal Cauchy horizon root ($\mu^2 < 12$), $z^2 \tilde{f}(z) h'(z)$ coincides
with `hyperboloidalShiftPoly zc z` on $(0, 1)$. -/
theorem mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : z ≠ 0) (hz1 : z < 1) :
    z ^ 2 * hyperboloidalBlackening μ z * hyperboloidalHeightDeriv μ zc z =
      hyperboloidalShiftPoly zc z := by
  have hzc1 : 1 < zc := one_lt_of_isCauchyHorizonRoot hμ12 hroot
  have hzc_pos : 0 < zc := by linarith
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hzcmz : zc - z ≠ 0 := sub_ne_zero.mpr (hz1.trans hzc1).ne'
  have hzc_m1 : zc - 1 ≠ 0 := sub_ne_zero.mpr hzc1.ne'
  have hd1 : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by positivity
  have hd2 : zc ^ 2 + 2 * zc + 3 ≠ 0 := by positivity
  have hQ_fac : blackeningCubicFactor μ z =
      4 * (zc - z) * (zc ^ 2 + (zc ^ 2 + zc) * z + (zc ^ 2 + zc + 1) * z ^ 2) / zc ^ 3 := by
    unfold blackeningCubicFactor
    have hroot' := isCauchyHorizonRoot_iff.mp hroot
    rw [eq_div_iff (pow_ne_zero 3 hzc_pos.ne')]
    linear_combination -z ^ 3 * hroot'
  rw [hyperboloidalBlackening_eq_factor μ hz0, hQ_fac, hyperboloidalHeightDeriv_def,
    eventSurfaceGravity_eq_of_isCauchyHorizonRoot hroot,
    cauchySurfaceGravity_eq_of_isCauchyHorizonRoot hroot, hyperboloidalShiftPoly_def]
  field_simp [hz0, h1mz, hzcmz, hzc_m1, hzc_pos.ne', hd1, hd2]
  ring

/-- Strict bounds $-1 < \gamma(z) < 0$ on $[0, 1)$ for every $z_c > 0$. -/
theorem hyperboloidalShiftPoly_bounds {zc z : ℝ} (hzc : 0 < zc) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    -1 < hyperboloidalShiftPoly zc z ∧ hyperboloidalShiftPoly zc z < 0 := by
  unfold hyperboloidalShiftPoly
  have hd : 0 < (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) := by positivity
  set P1 := zc ^ 2 + (zc ^ 2 + zc) * z + (zc ^ 2 + zc + 1) * z ^ 2
  set P2 := zc ^ 2 + 1 + 2 * (zc + 1) * z
  have hP1_pos : 0 < P1 := by dsimp only [P1]; positivity
  have hP2_pos : 0 < P2 := by dsimp only [P2]; positivity
  have hP1_le : P1 ≤ 3 * zc ^ 2 + 2 * zc + 1 := by
    have hz2_le_1 : z ^ 2 ≤ 1 := by nlinarith
    dsimp only [P1]
    nlinarith
  have hP2_lt : P2 < zc ^ 2 + 2 * zc + 3 := by
    dsimp only [P2]
    nlinarith
  have hprod_lt : P1 * P2 < (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) := by
    calc
      P1 * P2 ≤ (3 * zc ^ 2 + 2 * zc + 1) * P2 :=
        mul_le_mul_of_nonneg_right hP1_le hP2_pos.le
      _ < (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) :=
        mul_lt_mul_of_pos_left hP2_lt (by positivity)
  rw [neg_div]
  refine ⟨?_, neg_lt_zero.mpr (div_pos (mul_pos hP1_pos hP2_pos) hd)⟩
  rw [neg_lt_neg_iff, div_lt_one hd]
  exact hprod_lt

/-- **Unconditional Spacelike Slice Theorem**: for every subextremal charged RN-$\mathrm{AdS}_4$
black brane ($0 < \mu^2 < 12$) with Cauchy horizon root $z_c$, the regularized height function
`\label{hchoice}` satisfies $z^4 \tilde{f}(z)^2 h'(z)^2 < 1$ at every exterior point
$z \in (0, 1)$. -/
theorem hyperboloidal_spacelike_bound {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) :
    z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * (hyperboloidalHeightDeriv μ zc z) ^ 2 < 1 := by
  have hzc_pos : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hsq : z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * (hyperboloidalHeightDeriv μ zc z) ^ 2 =
      (hyperboloidalShiftPoly zc z) ^ 2 := by
    linear_combination
      (z ^ 2 * hyperboloidalBlackening μ z * hyperboloidalHeightDeriv μ zc z +
        hyperboloidalShiftPoly zc z) * hgam
  rw [hsq]
  obtain ⟨hl, hu⟩ := hyperboloidalShiftPoly_bounds hzc_pos hz0.le hz1
  nlinarith

/-- The $\tau\tau$-component $g_{\tau\tau} = -\tilde{f}(z)$ of the hyperboloidal metric for
compactification $R(z) = 1/z$. -/
def hyperboloidalGtt (μ z : ℝ) : ℝ :=
  -hyperboloidalBlackening μ z

/-- Unfolded definition of `hyperboloidalGtt`. -/
theorem hyperboloidalGtt_def (μ z : ℝ) :
    hyperboloidalGtt μ z = -hyperboloidalBlackening μ z := by
  unfold hyperboloidalGtt; rfl

/-- The $\tau z$-component $g_{\tau z} = \tilde{f}(z) h'(z)$ of the hyperboloidal metric. -/
def hyperboloidalGtz (μ hp z : ℝ) : ℝ :=
  hyperboloidalBlackening μ z * hp

/-- Unfolded definition of `hyperboloidalGtz`. -/
theorem hyperboloidalGtz_def (μ hp z : ℝ) :
    hyperboloidalGtz μ hp z = hyperboloidalBlackening μ z * hp := by
  unfold hyperboloidalGtz; rfl

/-- The $zz$-component $g_{zz} = (R'(z)^2 / \tilde{f}(z)) - \tilde{f}(z) h'(z)^2$ with
$R(z) = 1/z$, so $R'(z)^2 = 1 / z^4$. -/
def hyperboloidalGzz (μ hp z : ℝ) : ℝ :=
  (1 / z ^ 4) / hyperboloidalBlackening μ z - hyperboloidalBlackening μ z * hp ^ 2

/-- Unfolded definition of `hyperboloidalGzz`. -/
theorem hyperboloidalGzz_def (μ hp z : ℝ) :
    hyperboloidalGzz μ hp z =
      (1 / z ^ 4) / hyperboloidalBlackening μ z - hyperboloidalBlackening μ z * hp ^ 2 := by
  unfold hyperboloidalGzz; rfl

/-- Determinant identity for the $(\tau, z)$ metric block of the hyperboloidal line element:
$g_{\tau\tau} g_{zz} - g_{\tau z}^2 = -1 / z^4$ whenever $\tilde{f}(z) \ne 0$. -/
theorem hyperboloidal_metric_det {μ hp z : ℝ} (hf : hyperboloidalBlackening μ z ≠ 0) :
    hyperboloidalGtt μ z * hyperboloidalGzz μ hp z - (hyperboloidalGtz μ hp z) ^ 2 =
      -(1 / z ^ 4) := by
  unfold hyperboloidalGtt hyperboloidalGzz hyperboloidalGtz
  field_simp [hf]
  ring

/-- A slice $\tau = \mathrm{const}$ is spacelike ($g_{zz} > 0$) whenever $\tilde{f}(z) > 0$ and
$z^4 \tilde{f}(z)^2 h'(z)^2 < 1$. -/
theorem hyperboloidalGzz_pos {μ hp z : ℝ} (hz : z ≠ 0) (hf : 0 < hyperboloidalBlackening μ z)
    (hsl : z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * hp ^ 2 < 1) :
    0 < hyperboloidalGzz μ hp z := by
  unfold hyperboloidalGzz
  have hz4 : 0 < z ^ 4 := by positivity
  rw [div_div, sub_pos, lt_div_iff₀ (mul_pos hz4 hf)]
  nlinarith [sq_nonneg hp]

/-- Every exterior hyperboloidal slice $z \in (0, 1)$ defined by `\label{hchoice}` is strictly
spacelike ($g_{zz} > 0$) for any subextremal charged black brane ($\mu^2 < 12$). -/
theorem hyperboloidalGzz_pos_of_cauchyRoot {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < hyperboloidalGzz μ (hyperboloidalHeightDeriv μ zc z) z :=
  hyperboloidalGzz_pos hz0.ne' (hyperboloidalBlackening_pos hμ12.le hz0 hz1)
    (hyperboloidal_spacelike_bound hμ12 hroot hz0 hz1)

/-- Background hyperboloidal gauge component $A_\tau(z) = \mu (1 - z)$.
-/
def hyperboloidalGaugeTau (μ z : ℝ) : ℝ :=
  μ * (1 - z)

/-- Unfolded definition of `hyperboloidalGaugeTau`. -/
theorem hyperboloidalGaugeTau_def (μ z : ℝ) :
    hyperboloidalGaugeTau μ z = μ * (1 - z) := by
  unfold hyperboloidalGaugeTau; rfl

/-- Background hyperboloidal gauge component $A_z(z) = -\mu (1 - z) h'(z)$. -/
def hyperboloidalGaugeZ (μ hp z : ℝ) : ℝ :=
  -μ * (1 - z) * hp

/-- Unfolded definition of `hyperboloidalGaugeZ`. -/
theorem hyperboloidalGaugeZ_def (μ hp z : ℝ) :
    hyperboloidalGaugeZ μ hp z = -μ * (1 - z) * hp := by
  unfold hyperboloidalGaugeZ; rfl

/-- Background radial electric field $F_{z\tau} = \partial_z A_\tau(z) = -\mu$. -/
theorem hasDerivAt_hyperboloidalGaugeTau (μ z : ℝ) :
    HasDerivAt (hyperboloidalGaugeTau μ) (-μ) z := by
  have hfun : hyperboloidalGaugeTau μ = fun x : ℝ ↦ μ * (1 - x) := rfl
  rw [hfun]
  simpa using (hasDerivAt_const_sub_id 1 z).const_mul μ

end Papers.arxiv_2503_05871
