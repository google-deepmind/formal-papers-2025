module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Multiscale BGK Kinetic Model, Moments, and Equilibrium Properties

Formalization of the velocity-space multiscale BGK relaxation model from `arXiv:2508.16564`:
local Maxwellians via `MeasureTheory.globalMaxwellian`, heat-kernel bridge via
`MeasureTheory.heatKernel`, exact mass/momentum/energy moments and kinetic temperature
consistency, collisional invariants, equilibrium characterization along characteristics,
2D rank-1 separability, ideal polytropic gas energy consistency, strict positivity of the
spatially varying Knudsen profile, and exact total moments for the smooth initial condition,
verified under standard Lean axioms.

## Main declarations

* `bgkMaxwellian`, `bgkTotalEnergy`, `bgkCollisionOp`, `bgkDensityMoment`, `bgkMomentumMoment`,
  `bgkEnergyMoment`, `bgkTempFromKinetic`, `bgkMaxwellianOfKinetic`: local Maxwellian,
  macroscopic moments, kinetic temperature, and BGK relaxation operator.
* `bgkMaxwellian_eq_mul_heatKernel`, `integral_bgkMaxwellian`, `integral_smul_bgkMaxwellian`,
  `integral_half_norm_sq_mul_bgkMaxwellian`, `bgkTempFromKinetic_eq_iff`: heat-kernel bridge,
  integrability, and exact velocity-moment integrals.
* `integral_bgkCollisionOp_eq_zero`, `integral_smul_bgkCollisionOp_eq_zero`,
  `integral_half_norm_sq_mul_bgkCollisionOp_eq_zero`, `bgkCollisionOp_collisional_invariants`:
  mass, momentum, and energy collisional invariants of the BGK operator.
* `bgkCollisionOp_eq_zero_iff`, `bgkCharacteristic_eq_zero_iff`,
  `bgkMaxwellian_moments_selfConsistent`, `bgkMaxwellianOfKinetic_eq`,
  `bgkMaxwellianOfKinetic_bgkMaxwellian`: equilibrium characterization and self-consistency.
* `bgkMaxwellian_eq_prod`, `bgkMaxwellian_finTwo_eq_separable`, `polytropicAdiabaticIndex`,
  `polytropicTotalEnergy`, `polytropicTotalEnergy_eq_bgkTotalEnergy`, `varKnudsen`,
  `lt_varKnudsen`, `varKnudsen_pos`, `smoothIC_totalMoments_integral`: 2D separability, ideal
  polytropic energy equivalence, variable Knudsen bounds, and smooth-example total moments.

## Source correspondence

* `sec_model.tex:5–10`, Eq. (1): `bgkCollisionOp`, `bgkCharacteristic_eq_zero_iff`.
* `sec_model.tex:13–18`, Eq. (2): `bgkMaxwellian`, `bgkMaxwellian_pos`,
  `bgkMaxwellian_eq_mul_heatKernel`.
* `sec_model.tex:21–31`, Eq. (3): `bgkDensityMoment`, `bgkMomentumMoment`,
  `bgkEnergyMoment`, `bgkTotalEnergy`, `bgkTempFromKinetic`, `bgkTempFromKinetic_eq_iff`.
* `sec_model.tex:35–41`, Property 1:
  `integral_bgkCollisionOp_eq_zero`, `integral_smul_bgkCollisionOp_eq_zero`,
  `integral_half_norm_sq_mul_bgkCollisionOp_eq_zero`, `bgkCollisionOp_collisional_invariants`.
* `sec_model.tex:43–49`, Property 2: `bgkCollisionOp_eq_zero_iff`,
  `bgkCharacteristic_eq_zero_iff`, `bgkMaxwellian_moments_selfConsistent`,
  `bgkMaxwellianOfKinetic_eq`, `bgkMaxwellianOfKinetic_bgkMaxwellian`,
  `bgkMaxwellian_finTwo_eq_separable`.
* `sec_numerics.tex:8–10, 136`: `smoothIC_totalMoments_integral`.
* `sec_numerics.tex:178`: `polytropicAdiabaticIndex`, `polytropicTotalEnergy`,
  `polytropicTotalEnergy_eq_bgkTotalEnergy`, `polytropicTotalEnergy_adiabaticIndex_eq`.
* `sec_numerics.tex:234`: `varKnudsen`, `lt_varKnudsen`, `varKnudsen_pos`,
  `varKnudsen_lt_add_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2508_16564

/-! ## 1. Local Maxwellian, Moments, and BGK Collision Operator -/

/-- Local Maxwellian velocity distribution
$M_{\mathbf{U}}(\mathbf{v}) = n (2\pi T)^{-d/2} \exp(-\|\mathbf{v} - \mathbf{u}\|^2 / (2 T))$. -/
noncomputable def bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.globalMaxwellian n u T v

/-- Unfolding identity for `bgkMaxwellian`. -/
theorem bgkMaxwellian_def {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    bgkMaxwellian n u T = MeasureTheory.globalMaxwellian n u T := (rfl)

/-- Evaluation identity for `bgkMaxwellian`. -/
@[simp, grind =]
theorem bgkMaxwellian_apply {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian n u T v = MeasureTheory.globalMaxwellian n u T v := (rfl)

/-- Explicit exponential-power formula for `bgkMaxwellian`. -/
theorem bgkMaxwellian_formula {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian n u T v =
      n * (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := by
  rw [bgkMaxwellian_apply, MeasureTheory.globalMaxwellian_apply]

/-- Strict positivity of `bgkMaxwellian` for positive density and positive temperature. -/
theorem bgkMaxwellian_pos {d : ℕ} {n T : ℝ} (hn : 0 < n) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 < bgkMaxwellian n u T v :=
  MeasureTheory.globalMaxwellian_pos hn hT u v

/-- Nonnegativity of `bgkMaxwellian` for nonnegative density and nonnegative temperature. -/
theorem bgkMaxwellian_nonneg {d : ℕ} {n T : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 ≤ bgkMaxwellian n u T v := by
  rw [bgkMaxwellian_formula]
  have hbase : 0 ≤ 2 * Real.pi * T := mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hT
  exact mul_nonneg (mul_nonneg hn (Real.rpow_nonneg hbase _)) (Real.exp_pos _).le

/-- Macroscopic total energy $E = (n \|\mathbf{u}\|^2 + d n T) / 2$ of a $d$-dimensional gas. -/
noncomputable def bgkTotalEnergy {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) : ℝ :=
  (n * ‖u‖ ^ 2 + (d : ℝ) * n * T) / 2

/-- Unfolding identity for `bgkTotalEnergy`. -/
theorem bgkTotalEnergy_def {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    bgkTotalEnergy n u = fun T ↦ (n * ‖u‖ ^ 2 + (d : ℝ) * n * T) / 2 := (rfl)

/-- Evaluation identity for `bgkTotalEnergy`. -/
@[simp, grind =]
theorem bgkTotalEnergy_apply {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    bgkTotalEnergy n u T = (n * ‖u‖ ^ 2 + (d : ℝ) * n * T) / 2 := (rfl)

/-- BGK relaxation collision operator $Q(f)(\mathbf{v}) = M(\mathbf{v}) - f(\mathbf{v})$. -/
noncomputable def bgkCollisionOp {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M v - f v

/-- Unfolding identity for `bgkCollisionOp`. -/
theorem bgkCollisionOp_def {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkCollisionOp M f = fun v ↦ M v - f v := (rfl)

/-- Evaluation identity for `bgkCollisionOp`. -/
@[simp, grind =]
theorem bgkCollisionOp_apply {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bgkCollisionOp M f v = M v - f v := (rfl)

/-- Zeroth velocity moment (number density)
$n = \int_{\mathbb{R}^d} f(\mathbf{v})\,d\mathbf{v}$. -/
noncomputable def bgkDensityMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, f v

/-- Unfolding identity for `bgkDensityMoment`. -/
theorem bgkDensityMoment_def (d : ℕ) :
    bgkDensityMoment (d := d) = fun f ↦ ∫ v, f v := (rfl)

/-- Evaluation identity for `bgkDensityMoment`. -/
@[simp, grind =]
theorem bgkDensityMoment_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkDensityMoment f = ∫ v, f v := (rfl)

/-- First velocity moment (momentum)
$n\mathbf{u} = \int_{\mathbb{R}^d} f(\mathbf{v})\mathbf{v}\,d\mathbf{v}$. -/
noncomputable def bgkMomentumMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ v, (f v) • v

/-- Unfolding identity for `bgkMomentumMoment`. -/
theorem bgkMomentumMoment_def (d : ℕ) :
    bgkMomentumMoment (d := d) = fun f ↦ ∫ v, (f v) • v := (rfl)

/-- Evaluation identity for `bgkMomentumMoment`. -/
@[simp, grind =]
theorem bgkMomentumMoment_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkMomentumMoment f = ∫ v, (f v) • v := (rfl)

/-- Second velocity moment (kinetic energy)
$E = \int_{\mathbb{R}^d} \frac{\|\mathbf{v}\|^2}{2} f(\mathbf{v})\,d\mathbf{v}$. -/
noncomputable def bgkEnergyMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, (‖v‖ ^ 2 / 2) * f v

/-- Unfolding identity for `bgkEnergyMoment`. -/
theorem bgkEnergyMoment_def (d : ℕ) :
    bgkEnergyMoment (d := d) = fun f ↦ ∫ v, (‖v‖ ^ 2 / 2) * f v := (rfl)

/-- Evaluation identity for `bgkEnergyMoment`. -/
@[simp, grind =]
theorem bgkEnergyMoment_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkEnergyMoment f = ∫ v, (‖v‖ ^ 2 / 2) * f v := (rfl)

/-- Kinetic temperature defined from the centered second velocity moment:
$T = \frac{1}{dn} \int_{\mathbb{R}^d} \|\mathbf{v} - \mathbf{u}\|^2 f(\mathbf{v})
\,d\mathbf{v}$. -/
noncomputable def bgkTempFromKinetic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((d : ℝ) * n)) * ∫ v, ‖v - u‖ ^ 2 * f v

/-- Unfolding identity for `bgkTempFromKinetic`. -/
theorem bgkTempFromKinetic_def (d : ℕ) :
    bgkTempFromKinetic (d := d) =
      fun f n u ↦ (1 / ((d : ℝ) * n)) * ∫ v, ‖v - u‖ ^ 2 * f v := (rfl)

/-- Evaluation identity for `bgkTempFromKinetic`. -/
@[simp, grind =]
theorem bgkTempFromKinetic_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    bgkTempFromKinetic f n u = (1 / ((d : ℝ) * n)) * ∫ v, ‖v - u‖ ^ 2 * f v := (rfl)

/-- Local Maxwellian $M_{\mathbf{U}}[f]$ constructed directly from the macroscopic moments of
$f$. -/
noncomputable def bgkMaxwellianOfKinetic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let n := bgkDensityMoment f
  let u := n⁻¹ • bgkMomentumMoment f
  let T := bgkTempFromKinetic f n u
  bgkMaxwellian n u T v

/-- Unfolding identity for `bgkMaxwellianOfKinetic`. -/
theorem bgkMaxwellianOfKinetic_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkMaxwellianOfKinetic f = fun v ↦
      let n := bgkDensityMoment f
      let u := n⁻¹ • bgkMomentumMoment f
      let T := bgkTempFromKinetic f n u
      bgkMaxwellian n u T v := (rfl)

/-- Evaluation identity for `bgkMaxwellianOfKinetic`. -/
@[simp, grind =]
theorem bgkMaxwellianOfKinetic_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellianOfKinetic f v =
      bgkMaxwellian (bgkDensityMoment f) ((bgkDensityMoment f)⁻¹ • bgkMomentumMoment f)
        (bgkTempFromKinetic f (bgkDensityMoment f)
          ((bgkDensityMoment f)⁻¹ • bgkMomentumMoment f)) v := (rfl)

/-! ## 2. Heat-Kernel Bridge and Maxwellian Moment Integrals -/

/-- Exact identification of the local Maxwellian with a scaled shifted Euclidean heat kernel:
$M_{n, \mathbf{u}, T}(\mathbf{v}) = n\, K_{T/2}(\mathbf{v} - \mathbf{u})$ for $T > 0$. -/
theorem bgkMaxwellian_eq_mul_heatKernel {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian n u T v = n * MeasureTheory.heatKernel d (T / 2) (v - u) := by
  rw [bgkMaxwellian_formula, MeasureTheory.heatKernel_def]
  have ha : 0 < 2 * Real.pi * T := by positivity
  have h4pi : 4 * Real.pi * (T / 2) = 2 * Real.pi * T := by ring
  have h4t : -(‖v - u‖ ^ 2) / (4 * (T / 2)) = -‖v - u‖ ^ 2 / (2 * T) := by ring
  have hsqrt : (√(4 * Real.pi * (T / 2)))⁻¹ ^ d = (2 * Real.pi * T) ^ (-(d : ℝ) / 2) := by
    rw [h4pi, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1; ring
  rw [hsqrt, h4t, mul_assoc]

/-- Integrability of the local Maxwellian over velocity space $\mathbb{R}^d$. -/
theorem integrable_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) : Integrable (bgkMaxwellian n u T) := by
  have hfn : bgkMaxwellian n u T = fun v ↦ n * MeasureTheory.heatKernel d (T / 2) (v - u) :=
    funext (bgkMaxwellian_eq_mul_heatKernel n u hT)
  rw [hfn]
  have hK := (MeasureTheory.integrable_heatKernel (n := d) (half_pos hT)).comp_sub_right u
  exact hK.const_mul n

private theorem integrable_smul_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (MeasureTheory.heatKernel d t w) • w) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (√(4 * Real.pi * t))⁻¹ ^ d * (‖w‖ ^ 1 * Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2))) :=
    (MeasureTheory.integrable_norm_pow_mul_exp_neg_mul_sq (n := d) 1 hb).const_mul _
  have haesm : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (MeasureTheory.heatKernel d t w) • w) volume := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        (MeasureTheory.heatKernel d t w) • w) := by
      simp_rw [MeasureTheory.heatKernel_def]
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (MeasureTheory.heatKernel_nonneg ht w), MeasureTheory.heatKernel_def, pow_one]
  have hexp : -(‖w‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖w‖ ^ 2 := by ring
  rw [hexp]
  exact le_of_eq (by ring)

/-- Integrability of the first velocity moment integrand
$\mathbf{v} \mapsto M(\mathbf{v})\mathbf{v}$. -/
theorem integrable_smul_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ (bgkMaxwellian n u T v) • v) := by
  have ht : 0 < T / 2 := half_pos hT
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      n • ((MeasureTheory.heatKernel d (T / 2) w) • w)) :=
    (integrable_smul_heatKernel ht).smul n
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (n * MeasureTheory.heatKernel d (T / 2) w) • u) :=
    ((MeasureTheory.integrable_heatKernel (n := d) ht).const_mul n).smul_const u
  have hsum : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (n * MeasureTheory.heatKernel d (T / 2) w) • (w + u)) := by
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [Pi.add_apply, smul_add, smul_smul]
  have hsub := hsum.comp_sub_right u
  refine hsub.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sub_add_cancel, bgkMaxwellian_eq_mul_heatKernel n u hT v]

/-- Integrability of each coordinate first moment $\mathbf{v} \mapsto v_i M(\mathbf{v})$. -/
theorem integrable_coord_mul_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (i : Fin d) :
    Integrable (fun v ↦ v i * bgkMaxwellian n u T v) := by
  let hL : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      hL ((bgkMaxwellian n u T v) • v)) :=
    hL.integrable_comp (integrable_smul_bgkMaxwellian n u hT)
  refine hproj.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [hL, smul_eq_mul, mul_comm]

private theorem integrable_norm_sq_mul_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ 2 * MeasureTheory.heatKernel d t w) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hdom := (MeasureTheory.integrable_norm_pow_mul_exp_neg_mul_sq (n := d) 2 hb).const_mul
    ((√(4 * Real.pi * t))⁻¹ ^ d)
  refine hdom.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [MeasureTheory.heatKernel_def]
  have hexp : -(‖w‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖w‖ ^ 2 := by ring
  rw [hexp]; ring

private theorem integrable_inner_mul_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      inner ℝ w u * MeasureTheory.heatKernel d t w) := by
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ * (‖w‖ ^ 1 * (√(4 * Real.pi * t))⁻¹ ^ d *
        Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2))) := by
    have hb : 0 < 1 / (4 * t) := by positivity
    have h0 := ((MeasureTheory.integrable_norm_pow_mul_exp_neg_mul_sq (n := d) 1 hb).const_mul
      ((√(4 * Real.pi * t))⁻¹ ^ d)).const_mul ‖u‖
    refine h0.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; ring
  have haesm : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      inner ℝ w u * MeasureTheory.heatKernel d t w) volume := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        inner ℝ w u * MeasureTheory.heatKernel d t w) := by
      simp_rw [MeasureTheory.heatKernel_def]
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (MeasureTheory.heatKernel_nonneg ht w),
    MeasureTheory.heatKernel_def, pow_one]
  have hexp : -(‖w‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖w‖ ^ 2 := by ring
  rw [hexp]
  have hcs : |inner ℝ w u| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
  calc |inner ℝ w u| * ((√(4 * Real.pi * t))⁻¹ ^ d * Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2))
      ≤ (‖w‖ * ‖u‖) * ((√(4 * Real.pi * t))⁻¹ ^ d * Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2)) := by
        gcongr
    _ = ‖u‖ * (‖w‖ * (√(4 * Real.pi * t))⁻¹ ^ d * Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2)) := by
        ring

/-- Integrability of $\mathbf{v} \mapsto \|\mathbf{v}\|^2 M(\mathbf{v})$. -/
theorem integrable_norm_sq_mul_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * bgkMaxwellian n u T v) := by
  have ht : 0 < T / 2 := half_pos hT
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) :=
    integrable_norm_sq_mul_heatKernel ht
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) * (inner ℝ w u * MeasureTheory.heatKernel d (T / 2) w)) :=
    (integrable_inner_mul_heatKernel ht u).const_mul 2
  have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) :=
    (MeasureTheory.integrable_heatKernel (n := d) ht).const_mul (‖u‖ ^ 2)
  have hsum : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      n * (‖w + u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w)) := by
    refine (((h1.add h2).add h3).const_mul n).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply, norm_add_sq_real]
    ring
  have hsub := hsum.comp_sub_right u
  refine hsub.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sub_add_cancel, bgkMaxwellian_eq_mul_heatKernel n u hT v]
  ring

/-- Integrability of the kinetic energy density
$\mathbf{v} \mapsto (\|\mathbf{v}\|^2 / 2) M(\mathbf{v})$. -/
theorem integrable_half_norm_sq_mul_bgkMaxwellian {d : ℕ} (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * bgkMaxwellian n u T v) := by
  refine ((integrable_norm_sq_mul_bgkMaxwellian n u hT).const_mul (1 / 2)).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)

/-- Integrability of the shifted second moment integrand
$\mathbf{v} \mapsto \|\mathbf{v} - \mathbf{u}'\|^2 M(\mathbf{v})$. -/
theorem integrable_norm_sub_sq_mul_bgkMaxwellian {d : ℕ} (n : ℝ)
    (u u' : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ ‖v - u'‖ ^ 2 * bgkMaxwellian n u T v) := by
  have hsum : Integrable (fun v ↦
      ‖v‖ ^ 2 * bgkMaxwellian n u T v -
        2 * inner ℝ ((bgkMaxwellian n u T v) • v) u' +
        ‖u'‖ ^ 2 * bgkMaxwellian n u T v) := by
    have hmid : Integrable (fun v ↦
        2 * (innerSL ℝ u') ((bgkMaxwellian n u T v) • v)) :=
      ((innerSL ℝ u').integrable_comp (integrable_smul_bgkMaxwellian n u hT)).const_mul 2
    have hmid' : Integrable (fun v ↦ 2 * inner ℝ ((bgkMaxwellian n u T v) • v) u') :=
      hmid.congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only
        rw [innerSL_apply_apply, real_inner_comm])
    exact ((integrable_norm_sq_mul_bgkMaxwellian n u hT).sub hmid').add
      ((integrable_bgkMaxwellian n u hT).const_mul (‖u'‖ ^ 2))
  refine hsum.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [norm_sub_sq_real, inner_smul_left, conj_trivial]
  ring

/-- Zeroth moment (mass) of a local Maxwellian:
$\int_{\mathbb{R}^d} M_{n, \mathbf{u}, T}(\mathbf{v})\,d\mathbf{v} = n$. -/
theorem integral_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    ∫ v, bgkMaxwellian n u T v = n := by
  have hfn : (fun v ↦ bgkMaxwellian n u T v) =
      fun v ↦ n * MeasureTheory.heatKernel d (T / 2) (v - u) :=
    funext (bgkMaxwellian_eq_mul_heatKernel n u hT)
  rw [hfn, integral_const_mul, integral_sub_right_eq_self (MeasureTheory.heatKernel d (T / 2)) u,
    MeasureTheory.integral_heatKernel (half_pos hT), mul_one]

private theorem integral_smul_heatKernel {d : ℕ} {t : ℝ} :
    ∫ w : EuclideanSpace ℝ (Fin d), (MeasureTheory.heatKernel d t w) • w = 0 := by
  have hneg : ∫ w : EuclideanSpace ℝ (Fin d),
      (MeasureTheory.heatKernel d t (-w)) • (-w) =
      ∫ w : EuclideanSpace ℝ (Fin d), (MeasureTheory.heatKernel d t w) • w :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (fun w ↦ (MeasureTheory.heatKernel d t w) • w)
  have hodd : (fun w : EuclideanSpace ℝ (Fin d) ↦ (MeasureTheory.heatKernel d t (-w)) • (-w)) =
      fun w ↦ -((MeasureTheory.heatKernel d t w) • w) := by
    ext w
    rw [MeasureTheory.heatKernel_neg, smul_neg]
  rw [hodd, integral_neg] at hneg
  have h2 : (2 : ℝ) • (∫ w : EuclideanSpace ℝ (Fin d), (MeasureTheory.heatKernel d t w) • w) =
      0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem integral_inner_mul_heatKernel {d : ℕ} {t : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), inner ℝ w u * MeasureTheory.heatKernel d t w = 0 := by
  have hneg : ∫ w : EuclideanSpace ℝ (Fin d),
      inner ℝ (-w) u * MeasureTheory.heatKernel d t (-w) =
      ∫ w : EuclideanSpace ℝ (Fin d), inner ℝ w u * MeasureTheory.heatKernel d t w :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (fun w ↦ inner ℝ w u * MeasureTheory.heatKernel d t w)
  have hodd : (fun w : EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (-w) u * MeasureTheory.heatKernel d t (-w)) =
      fun w ↦ -(inner ℝ w u * MeasureTheory.heatKernel d t w) := by
    ext w
    rw [inner_neg_left, MeasureTheory.heatKernel_neg, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

/-- First moment (momentum) of a local Maxwellian:
$\int_{\mathbb{R}^d} M_{n, \mathbf{u}, T}(\mathbf{v}) \mathbf{v}\,d\mathbf{v} = n\mathbf{u}$. -/
theorem integral_smul_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    ∫ v, (bgkMaxwellian n u T v) • v = n • u := by
  have ht : 0 < T / 2 := half_pos hT
  have hfn : (fun v ↦ (bgkMaxwellian n u T v) • v) =
      fun v ↦ (n * MeasureTheory.heatKernel d (T / 2) (v - u)) • ((v - u) + u) := by
    ext v
    rw [bgkMaxwellian_eq_mul_heatKernel n u hT v, sub_add_cancel]
  rw [hfn, integral_sub_right_eq_self
    (fun w : EuclideanSpace ℝ (Fin d) ↦ (n * MeasureTheory.heatKernel d (T / 2) w) • (w + u)) u]
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      n • ((MeasureTheory.heatKernel d (T / 2) w) • w)) :=
    (integrable_smul_heatKernel ht).smul n
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (n * MeasureTheory.heatKernel d (T / 2) w) • u) :=
    ((MeasureTheory.integrable_heatKernel (n := d) ht).const_mul n).smul_const u
  have hsplit : (fun w : EuclideanSpace ℝ (Fin d) ↦
      (n * MeasureTheory.heatKernel d (T / 2) w) • (w + u)) =
      fun w ↦ n • ((MeasureTheory.heatKernel d (T / 2) w) • w) +
        (n * MeasureTheory.heatKernel d (T / 2) w) • u := by
    ext w
    rw [smul_add, mul_smul]
  rw [hsplit, integral_add h1 h2, integral_smul, integral_smul_heatKernel, smul_zero, zero_add,
    integral_smul_const, integral_const_mul, MeasureTheory.integral_heatKernel ht, mul_one]

/-- Second moment (total energy) of a local Maxwellian:
$\int_{\mathbb{R}^d} \frac{\|\mathbf{v}\|^2}{2} M_{n, \mathbf{u}, T}(\mathbf{v})\,d\mathbf{v}
= E(n, \mathbf{u}, T)$. -/
theorem integral_half_norm_sq_mul_bgkMaxwellian {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    ∫ v, (‖v‖ ^ 2 / 2) * bgkMaxwellian n u T v = bgkTotalEnergy (d := d) n u T := by
  have ht : 0 < T / 2 := half_pos hT
  have hfn : (fun v ↦ (‖v‖ ^ 2 / 2) * bgkMaxwellian n u T v) =
      fun v ↦ (n / 2) * (‖(v - u) + u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) (v - u)) := by
    ext v
    rw [bgkMaxwellian_eq_mul_heatKernel n u hT v, sub_add_cancel]
    ring
  rw [hfn, integral_const_mul, integral_sub_right_eq_self
    (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w + u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) u]
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) :=
    integrable_norm_sq_mul_heatKernel ht
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) * (inner ℝ w u * MeasureTheory.heatKernel d (T / 2) w)) :=
    (integrable_inner_mul_heatKernel ht u).const_mul 2
  have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) :=
    (MeasureTheory.integrable_heatKernel (n := d) ht).const_mul (‖u‖ ^ 2)
  have h12 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w +
        (2 : ℝ) * (inner ℝ w u * MeasureTheory.heatKernel d (T / 2) w)) :=
    h1.add h2
  have hexpand : (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w + u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w) =
      fun w ↦ ‖w‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w +
        (2 : ℝ) * (inner ℝ w u * MeasureTheory.heatKernel d (T / 2) w) +
        ‖u‖ ^ 2 * MeasureTheory.heatKernel d (T / 2) w := by
    ext w
    rw [norm_add_sq_real]
    ring
  rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, MeasureTheory.integral_norm_sq_mul_heatKernel ht,
    integral_inner_mul_heatKernel u, MeasureTheory.integral_heatKernel ht, bgkTotalEnergy_apply]
  ring

/-- Consistency between the kinetic temperature definition and the total energy equation
$E = (n \|\mathbf{u}\|^2 + d n T) / 2$ for any distribution with moments $(n, n\mathbf{u}, E)$. -/
theorem bgkTempFromKinetic_eq_iff {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {n E T : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hn_ne : n ≠ 0) (hf : Integrable f) (hf1 : Integrable (fun v ↦ (f v) • v))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hmass : ∫ v, f v = n) (hmom : ∫ v, (f v) • v = n • u)
    (hen : ∫ v, (‖v‖ ^ 2 / 2) * f v = E) :
    bgkTempFromKinetic f n u = T ↔ E = bgkTotalEnergy n u T := by
  have hinner_int : Integrable (fun v ↦ 2 * inner ℝ ((f v) • v) u) := by
    have hL := ((innerSL ℝ u).integrable_comp hf1).const_mul 2
    refine hL.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_comm]
  have hmid : ∫ v, inner ℝ ((f v) • v) u = n * ‖u‖ ^ 2 := by
    have hL : ∫ v, (innerSL ℝ u) ((f v) • v) = (innerSL ℝ u) (∫ v, (f v) • v) :=
      (innerSL ℝ u).integral_comp_comm hf1
    have hL' : ∫ v, inner ℝ ((f v) • v) u = inner ℝ (∫ v, (f v) • v) u := by
      simpa only [innerSL_apply_apply, real_inner_comm] using hL
    rw [hL', hmom, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have h2E : ∫ v, ‖v‖ ^ 2 * f v = 2 * E := by
    have hmul : (fun v ↦ ‖v‖ ^ 2 * f v) = fun v ↦ 2 * ((‖v‖ ^ 2 / 2) * f v) := by
      ext v; ring
    rw [hmul, integral_const_mul, hen]
  have hexpand : (fun v ↦ ‖v - u‖ ^ 2 * f v) =
      fun v ↦ ‖v‖ ^ 2 * f v - 2 * inner ℝ ((f v) • v) u + ‖u‖ ^ 2 * f v := by
    ext v
    rw [norm_sub_sq_real, inner_smul_left, conj_trivial]
    ring
  have hf2_sub : Integrable (fun v ↦ ‖v‖ ^ 2 * f v - 2 * inner ℝ ((f v) • v) u) :=
    hf2.sub hinner_int
  have hsub_int : ∫ v, ‖v - u‖ ^ 2 * f v = 2 * E - n * ‖u‖ ^ 2 := by
    rw [hexpand, integral_add hf2_sub (hf.const_mul (‖u‖ ^ 2)),
      integral_sub hf2 hinner_int, integral_const_mul, integral_const_mul, h2E, hmid, hmass]
    ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdn_ne : (d : ℝ) * n ≠ 0 := mul_ne_zero hd_pos.ne' hn_ne
  rw [bgkTempFromKinetic_apply, hsub_int, bgkTotalEnergy_apply]
  constructor
  · intro hT
    have hmul := congrArg (· * ((d : ℝ) * n)) hT
    have hmul' : 2 * E - n * ‖u‖ ^ 2 = (d : ℝ) * n * T := by
      calc 2 * E - n * ‖u‖ ^ 2
          = ((1 / ((d : ℝ) * n)) * (2 * E - n * ‖u‖ ^ 2)) * ((d : ℝ) * n) := by
              field_simp [hdn_ne]
        _ = T * ((d : ℝ) * n) := hmul
        _ = (d : ℝ) * n * T := by ring
    linarith
  · intro hE
    rw [hE]
    field_simp [hdn_ne]
    ring

/-! ## 3. Collisional Invariants (Property 1) -/

/-- Conservation of mass for the BGK collision operator:
$\int_{\mathbb{R}^d} Q(f)(\mathbf{v})\,d\mathbf{v} = 0$. -/
theorem integral_bgkCollisionOp_eq_zero {d : ℕ} {n : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 < T) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hmass : bgkDensityMoment f = n) :
    ∫ v, bgkCollisionOp (bgkMaxwellian n u T) f v = 0 := by
  simp_rw [bgkCollisionOp_apply]
  rw [integral_sub (integrable_bgkMaxwellian n u hT) hf, integral_bgkMaxwellian n u hT,
    ← bgkDensityMoment_apply, hmass, sub_self]

/-- Conservation of momentum for the BGK collision operator:
$\int_{\mathbb{R}^d} Q(f)(\mathbf{v})\mathbf{v}\,d\mathbf{v} = 0$. -/
theorem integral_smul_bgkCollisionOp_eq_zero {d : ℕ} {n : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 < T) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf1 : Integrable (fun v ↦ (f v) • v)) (hmom : bgkMomentumMoment f = n • u) :
    ∫ v, (bgkCollisionOp (bgkMaxwellian n u T) f v) • v = 0 := by
  have hsub : (fun v ↦ (bgkCollisionOp (bgkMaxwellian n u T) f v) • v) =
      fun v ↦ (bgkMaxwellian n u T v) • v - (f v) • v := by
    ext v
    rw [bgkCollisionOp_apply, sub_smul]
  rw [hsub, integral_sub (integrable_smul_bgkMaxwellian n u hT) hf1,
    integral_smul_bgkMaxwellian n u hT, ← bgkMomentumMoment_apply, hmom, sub_self]

/-- Conservation of total kinetic energy for the BGK collision operator:
$\int_{\mathbb{R}^d} \frac{\|\mathbf{v}\|^2}{2} Q(f)(\mathbf{v})\,d\mathbf{v} = 0$. -/
theorem integral_half_norm_sq_mul_bgkCollisionOp_eq_zero {d : ℕ} {n : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * f v))
    (hen : bgkEnergyMoment f = bgkTotalEnergy n u T) :
    ∫ v, (‖v‖ ^ 2 / 2) * bgkCollisionOp (bgkMaxwellian n u T) f v = 0 := by
  have hsub : (fun v ↦ (‖v‖ ^ 2 / 2) * bgkCollisionOp (bgkMaxwellian n u T) f v) =
      fun v ↦ (‖v‖ ^ 2 / 2) * bgkMaxwellian n u T v - (‖v‖ ^ 2 / 2) * f v := by
    ext v
    rw [bgkCollisionOp_apply, mul_sub]
  rw [hsub, integral_sub (integrable_half_norm_sq_mul_bgkMaxwellian n u hT) hf2,
    integral_half_norm_sq_mul_bgkMaxwellian n u hT, ← bgkEnergyMoment_apply, hen, sub_self]

/-- All three collisional invariants (mass, momentum, energy) for a kinetic distribution $f$
matched to macroscopic moments $(n, n\mathbf{u}, T)$ with $d \ge 1$, $n > 0$, $T > 0$. -/
theorem bgkCollisionOp_collisional_invariants {d : ℕ} (hd : 1 ≤ d) {n T : ℝ}
    (hn : 0 < n) (hT : 0 < T) {u : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f)
    (hf1 : Integrable (fun v ↦ (f v) • v))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hmass : bgkDensityMoment f = n) (hmom : bgkMomentumMoment f = n • u)
    (htemp : bgkTempFromKinetic f n u = T) :
    (∫ v, bgkCollisionOp (bgkMaxwellian n u T) f v = 0) ∧
      (∫ v, (bgkCollisionOp (bgkMaxwellian n u T) f v) • v = 0) ∧
      (∫ v, (‖v‖ ^ 2 / 2) * bgkCollisionOp (bgkMaxwellian n u T) f v = 0) := by
  have hf2_half : Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * f v) :=
    (hf2.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have hen : bgkEnergyMoment f = bgkTotalEnergy n u T :=
    (bgkTempFromKinetic_eq_iff hd hn.ne' hf hf1 hf2 hmass hmom rfl).mp htemp
  exact ⟨integral_bgkCollisionOp_eq_zero hT hf hmass,
    integral_smul_bgkCollisionOp_eq_zero hT hf1 hmom,
    integral_half_norm_sq_mul_bgkCollisionOp_eq_zero hT hf2_half hen⟩

/-! ## 4. Equilibrium Characterization and Self-Consistency (Property 2) -/

/-- Pointwise equilibrium equivalence:
$Q(f)(\mathbf{v}) = 0 \iff f(\mathbf{v}) = M(\mathbf{v})$. -/
theorem bgkCollisionOp_apply_eq_zero_iff {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bgkCollisionOp M f v = 0 ↔ f v = M v := by
  rw [bgkCollisionOp_apply, sub_eq_zero, eq_comm]

/-- Global pointwise equilibrium equivalence: $Q(f) = 0 \iff f = M$. -/
theorem bgkCollisionOp_eq_zero_iff {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ v, bgkCollisionOp M f v = 0) ↔ (∀ v, f v = M v) :=
  forall_congr' (bgkCollisionOp_apply_eq_zero_iff M f)

/-- Almost-everywhere equilibrium equivalence on velocity space. -/
theorem bgkCollisionOp_ae_eq_zero_iff {d : ℕ} (M f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkCollisionOp M f =ᵐ[volume] 0 ↔ f =ᵐ[volume] M := by
  constructor
  · intro h
    filter_upwards [h] with v hv
    exact (bgkCollisionOp_apply_eq_zero_iff M f v).mp hv
  · intro h
    filter_upwards [h] with v hv
    exact (bgkCollisionOp_apply_eq_zero_iff M f v).mpr hv

/-- Characteristic-derivative formulation of BGK equilibrium: if $df/dt = Q(f)/\varepsilon$
with $\varepsilon \neq 0$, then equilibrium along characteristics is equivalent to $f = M$. -/
theorem bgkCharacteristic_eq_zero_iff {d : ℕ} {ε : ℝ}
    {df_dt M f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hchar : ∀ v, df_dt v = bgkCollisionOp M f v / ε) (hε : ε ≠ 0) :
    (∀ v, df_dt v = 0) ↔ (∀ v, f v = M v) := by
  constructor
  · intro hdf v
    have hq : bgkCollisionOp M f v / ε = 0 := (hchar v).symm.trans (hdf v)
    exact (bgkCollisionOp_apply_eq_zero_iff M f v).mp ((div_eq_zero_iff.mp hq).resolve_right hε)
  · intro hf v
    rw [hchar v, (bgkCollisionOp_apply_eq_zero_iff M f v).mpr (hf v), zero_div]

/-- Self-consistency of moments for a local Maxwellian $M_{n, \mathbf{u}, T}$: its density,
momentum, energy, and kinetic temperature recover $(n, n\mathbf{u}, E(n,\mathbf{u},T), T)$. -/
theorem bgkMaxwellian_moments_selfConsistent {d : ℕ} (hd : 1 ≤ d) {n T : ℝ}
    (hn_ne : n ≠ 0) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin d)) :
    bgkDensityMoment (bgkMaxwellian n u T) = n ∧
      bgkMomentumMoment (bgkMaxwellian n u T) = n • u ∧
      bgkEnergyMoment (bgkMaxwellian n u T) = bgkTotalEnergy n u T ∧
      bgkTempFromKinetic (bgkMaxwellian n u T) n u = T := by
  have hmass : bgkDensityMoment (bgkMaxwellian n u T) = n := integral_bgkMaxwellian n u hT
  have hmom : bgkMomentumMoment (bgkMaxwellian n u T) = n • u :=
    integral_smul_bgkMaxwellian n u hT
  have hen : bgkEnergyMoment (bgkMaxwellian n u T) = bgkTotalEnergy n u T :=
    integral_half_norm_sq_mul_bgkMaxwellian n u hT
  have htemp : bgkTempFromKinetic (bgkMaxwellian n u T) n u = T :=
    (bgkTempFromKinetic_eq_iff hd hn_ne (integrable_bgkMaxwellian n u hT)
      (integrable_smul_bgkMaxwellian n u hT) (integrable_norm_sq_mul_bgkMaxwellian n u hT)
      hmass hmom hen).mpr rfl
  exact ⟨hmass, hmom, hen, htemp⟩

/-- Moment-dependence identity $M_{\mathbf{U}}[f] = M_{\mathbf{U}}[\mathbf{U}]$: any distribution
$f$ with moments $(n, n\mathbf{u}, E(n,\mathbf{u},T))$ induces `bgkMaxwellian n u T`. -/
theorem bgkMaxwellianOfKinetic_eq {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {n T : ℝ} {u : EuclideanSpace ℝ (Fin d)} (hn_ne : n ≠ 0)
    (hf : Integrable f) (hf1 : Integrable (fun v ↦ (f v) • v))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hmass : bgkDensityMoment f = n) (hmom : bgkMomentumMoment f = n • u)
    (hen : bgkEnergyMoment f = bgkTotalEnergy n u T) :
    bgkMaxwellianOfKinetic f = bgkMaxwellian n u T := by
  ext v
  have hu : (bgkDensityMoment f)⁻¹ • bgkMomentumMoment f = u := by
    rw [hmass, hmom, inv_smul_smul₀ hn_ne]
  have hT_eq : bgkTempFromKinetic f n u = T :=
    (bgkTempFromKinetic_eq_iff hd hn_ne hf hf1 hf2 hmass hmom hen).mpr rfl
  rw [bgkMaxwellianOfKinetic_apply, hu, hmass, hT_eq]

/-- Fixed-point self-reproduction
$M_{\mathbf{U}}[M_{n, \mathbf{u}, T}] = M_{n, \mathbf{u}, T}$. -/
theorem bgkMaxwellianOfKinetic_bgkMaxwellian {d : ℕ} (hd : 1 ≤ d) {n T : ℝ}
    (hn_ne : n ≠ 0) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellianOfKinetic (bgkMaxwellian n u T) = bgkMaxwellian n u T :=
  bgkMaxwellianOfKinetic_eq hd hn_ne (integrable_bgkMaxwellian n u hT)
    (integrable_smul_bgkMaxwellian n u hT) (integrable_norm_sq_mul_bgkMaxwellian n u hT)
    (integral_bgkMaxwellian n u hT) (integral_smul_bgkMaxwellian n u hT)
    (integral_half_norm_sq_mul_bgkMaxwellian n u hT)

/-- Equilibrium characterization in terms of the moment-induced Maxwellian
$M_{\mathbf{U}}[f]$. -/
theorem bgkCollisionOp_bgkMaxwellianOfKinetic_eq_zero_iff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ v, bgkCollisionOp (bgkMaxwellianOfKinetic f) f v = 0) ↔
      (∀ v, f v = bgkMaxwellianOfKinetic f v) :=
  bgkCollisionOp_eq_zero_iff (bgkMaxwellianOfKinetic f) f

/-! ## 5. Rank-1 Velocity Separability and Numerics Analytic Identities -/

/-- Dimension-generic product factorization of the local Maxwellian for $T > 0$. -/
theorem bgkMaxwellian_eq_prod {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian n u T v =
      n * ∏ i : Fin d, ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(v i - u i) ^ 2 / (2 * T))) := by
  have ha : 0 < 2 * Real.pi * T := by positivity
  rw [bgkMaxwellian_formula, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.rpow_natCast ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ))) d,
    ← Real.rpow_mul ha.le, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  have hsum : (-∑ i : Fin d, ‖(v - u) i‖ ^ 2) / (2 * T) =
      ∑ i : Fin d, -(v i - u i) ^ 2 / (2 * T) := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hpow : -(1 / 2 : ℝ) * (d : ℝ) = -(d : ℝ) / 2 := by ring
  rw [hpow, hsum, mul_assoc]

/-- Rank-1 velocity separability of the 2D local Maxwellian:
$M_{n, \mathbf{u}, T}(v_0, v_1) = \frac{n}{2\pi T}
\exp\!\left(-\frac{(v_0 - u_0)^2}{2T}\right)\exp\!\left(-\frac{(v_1 - u_1)^2}{2T}\right)$. -/
theorem bgkMaxwellian_finTwo_eq_separable (n : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    bgkMaxwellian n u T v =
      (n / (2 * Real.pi * T)) * Real.exp (-(v 0 - u 0) ^ 2 / (2 * T)) *
        Real.exp (-(v 1 - u 1) ^ 2 / (2 * T)) := by
  rw [bgkMaxwellian_formula]
  have hpow : (2 * Real.pi * T) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi * T)⁻¹ := by
    have hexp : (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hnorm : ‖v - u‖ ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hexp : Real.exp (-‖v - u‖ ^ 2 / (2 * T)) =
      Real.exp (-(v 0 - u 0) ^ 2 / (2 * T)) * Real.exp (-(v 1 - u 1) ^ 2 / (2 * T)) := by
    rw [hnorm, ← Real.exp_add]
    congr 1
    ring
  rw [hpow, hexp, div_eq_mul_inv]
  ring

/-- Adiabatic index $\gamma = (d + 2) / d$ of an ideal monatomic gas
in $d$ velocity dimensions. -/
noncomputable def polytropicAdiabaticIndex (d : ℕ) : ℝ := ((d : ℝ) + 2) / d

/-- Unfolding identity for `polytropicAdiabaticIndex`. -/
theorem polytropicAdiabaticIndex_def :
    polytropicAdiabaticIndex = fun d : ℕ ↦ ((d : ℝ) + 2) / d := (rfl)

/-- Evaluation identity for `polytropicAdiabaticIndex`. -/
@[simp, grind =]
theorem polytropicAdiabaticIndex_apply (d : ℕ) :
    polytropicAdiabaticIndex d = ((d : ℝ) + 2) / d := (rfl)

/-- Ideal polytropic gas total energy
$E = \frac{n \|\mathbf{u}\|^2}{2} + \frac{p}{\gamma - 1}$. -/
noncomputable def polytropicTotalEnergy {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (p γ : ℝ) : ℝ :=
  n * ‖u‖ ^ 2 / 2 + p / (γ - 1)

/-- Unfolding identity for `polytropicTotalEnergy`. -/
theorem polytropicTotalEnergy_def {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    polytropicTotalEnergy n u p = fun γ ↦ n * ‖u‖ ^ 2 / 2 + p / (γ - 1) := (rfl)

/-- Evaluation identity for `polytropicTotalEnergy`. -/
@[simp, grind =]
theorem polytropicTotalEnergy_apply {d : ℕ} (n : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (p γ : ℝ) :
    polytropicTotalEnergy n u p γ = n * ‖u‖ ^ 2 / 2 + p / (γ - 1) := (rfl)

/-- Consistency between ideal polytropic constitutive energy and kinetic total energy:
for $d \ge 1$, $p = n T$, and $\gamma = (d + 2) / d$,
$\frac{n\|\mathbf{u}\|^2}{2} + \frac{p}{\gamma - 1} = \frac{n\|\mathbf{u}\|^2 + d n T}{2}$. -/
theorem polytropicTotalEnergy_eq_bgkTotalEnergy {d : ℕ} (hd : 1 ≤ d) {n p T γ : ℝ}
    (hp : p = n * T) (hγ : γ = ((d : ℝ) + 2) / d) (u : EuclideanSpace ℝ (Fin d)) :
    n * ‖u‖ ^ 2 / 2 + p / (γ - 1) = bgkTotalEnergy n u T := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [hp, hγ, bgkTotalEnergy_apply]
  have hgamma : ((d : ℝ) + 2) / (d : ℝ) - 1 = 2 / (d : ℝ) := by
    field_simp [hd_ne]; ring
  rw [hgamma]
  field_simp [hd_ne]

/-- Polytropic-to-BGK total energy identity stated via `polytropicTotalEnergy`. -/
theorem polytropicTotalEnergy_adiabaticIndex_eq {d : ℕ} (hd : 1 ≤ d) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    polytropicTotalEnergy n u (n * T) (polytropicAdiabaticIndex d) = bgkTotalEnergy n u T := by
  rw [polytropicTotalEnergy_apply, polytropicAdiabaticIndex_apply]
  exact polytropicTotalEnergy_eq_bgkTotalEnergy hd rfl rfl u

/-- Spatially varying Knudsen profile
$\varepsilon(x) = \varepsilon_0 + \frac{1}{2}[\tanh(1 - 11 x) + \tanh(1 + 11 x)]$. -/
noncomputable def varKnudsen (ε₀ x : ℝ) : ℝ :=
  ε₀ + (Real.tanh (1 - 11 * x) + Real.tanh (1 + 11 * x)) / 2

/-- Unfolding identity for `varKnudsen`. -/
theorem varKnudsen_def :
    varKnudsen =
      fun ε₀ x ↦ ε₀ + (Real.tanh (1 - 11 * x) + Real.tanh (1 + 11 * x)) / 2 := (rfl)

/-- Evaluation identity for `varKnudsen`. -/
@[simp, grind =]
theorem varKnudsen_apply (ε₀ x : ℝ) :
    varKnudsen ε₀ x = ε₀ + (Real.tanh (1 - 11 * x) + Real.tanh (1 + 11 * x)) / 2 := (rfl)

/-- Strict excess over the baseline Knudsen number:
$\varepsilon_0 < \varepsilon(x)$ for all $x \in \mathbb{R}$. -/
theorem lt_varKnudsen (ε₀ x : ℝ) : ε₀ < varKnudsen ε₀ x := by
  rw [varKnudsen_apply]
  have hlt : Real.tanh (-(1 + 11 * x)) < Real.tanh (1 - 11 * x) :=
    Real.tanh_strictMono (by linarith)
  rw [Real.tanh_neg] at hlt
  linarith

/-- Strict positivity $\varepsilon(x) > 0$ of the spatially varying Knudsen profile
when $\varepsilon_0 \ge 0$. -/
theorem varKnudsen_pos {ε₀ : ℝ} (hε : 0 ≤ ε₀) (x : ℝ) : 0 < varKnudsen ε₀ x :=
  lt_of_le_of_lt hε (lt_varKnudsen ε₀ x)

/-- Upper bound $\varepsilon(x) < \varepsilon_0 + 1$ for the spatially varying Knudsen profile. -/
theorem varKnudsen_lt_add_one (ε₀ x : ℝ) : varKnudsen ε₀ x < ε₀ + 1 := by
  rw [varKnudsen_apply]
  linarith [Real.tanh_lt_one (1 - 11 * x), Real.tanh_lt_one (1 + 11 * x)]

/-- Smooth-example initial macroscopic total moments over `[0, 2 * π]`: for
$n(x) = 1 + \frac{1}{2}\sin x$, $\mathbf{u} = 0$, and $T = 1$, the spatial integrals of density,
momentum, and total energy equal $2\pi$, $0$, and $2\pi$, matching the integrated moments of the
induced 2D local Maxwellian. -/
theorem smoothIC_totalMoments_integral :
    let n : ℝ → ℝ := fun x ↦ 1 + (1 / 2) * Real.sin x
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let T : ℝ := 1
    (∫ x in (0 : ℝ)..(2 * Real.pi), n x = 2 * Real.pi) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), (n x) • u = 0) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), bgkTotalEnergy (n x) u T = 2 * Real.pi) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        bgkDensityMoment (bgkMaxwellian (n x) u T) = 2 * Real.pi) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        bgkMomentumMoment (bgkMaxwellian (n x) u T) = 0) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        bgkEnergyMoment (bgkMaxwellian (n x) u T) = 2 * Real.pi) := by
  intro n u T
  have hsin : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x) = 0 := by
    rw [integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self]
  have hint_n : (∫ x in (0 : ℝ)..(2 * Real.pi), n x) = 2 * Real.pi := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2) * Real.sin x) volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.const_mul (1 / 2)).intervalIntegrable 0 (2 * Real.pi)
    dsimp only [n]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one, intervalIntegral.integral_const_mul, hsin, mul_zero, add_zero]
  have hmom_zero : ∀ x : ℝ, (n x) • u = 0 := fun _ ↦ smul_zero _
  have hint_mom : (∫ x in (0 : ℝ)..(2 * Real.pi), (n x) • u) = 0 := by
    simp_rw [hmom_zero]
    exact intervalIntegral.integral_zero
  have hE_eq : ∀ x : ℝ, bgkTotalEnergy (n x) u T = n x := fun x ↦ by
    rw [bgkTotalEnergy_apply]
    simp [u, T]
  have hint_E : (∫ x in (0 : ℝ)..(2 * Real.pi), bgkTotalEnergy (n x) u T) = 2 * Real.pi := by
    simp_rw [hE_eq]
    exact hint_n
  have hmax_mass : ∀ x : ℝ, bgkDensityMoment (bgkMaxwellian (n x) u T) = n x := fun x ↦ by
    rw [bgkDensityMoment_apply]
    exact integral_bgkMaxwellian (n x) u zero_lt_one
  have hmax_mom : ∀ x : ℝ, bgkMomentumMoment (bgkMaxwellian (n x) u T) = 0 := fun x ↦ by
    rw [bgkMomentumMoment_apply, integral_smul_bgkMaxwellian (n x) u zero_lt_one, smul_zero]
  have hmax_E : ∀ x : ℝ, bgkEnergyMoment (bgkMaxwellian (n x) u T) = n x := fun x ↦ by
    rw [bgkEnergyMoment_apply, integral_half_norm_sq_mul_bgkMaxwellian (n x) u zero_lt_one]
    exact hE_eq x
  refine ⟨hint_n, hint_mom, hint_E, ?_, ?_, ?_⟩
  · simp_rw [hmax_mass]; exact hint_n
  · simp_rw [hmax_mom]; exact intervalIntegral.integral_zero
  · simp_rw [hmax_E]; exact hint_n

/-! ## 6. Non-Vacuity Witness -/

/-- Non-vacuity witness in 2D velocity space: `n = 3 / 2`, `u = ![3 / 4, -3 / 4]`, `T = 7 / 20`,
and `ε₀ = 1 / 1000` give a strictly positive, non-isotropic Maxwellian equilibrium with
consistent moments, vanishing BGK collision operator, and strictly positive Knudsen profile. -/
theorem exists_nondegenerate_bgkEquilibrium_finTwo :
    ∃ (n T ε₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < n ∧ 0 < T ∧ 0 < ε₀ ∧ u ≠ 0 ∧
        (∀ v, 0 < f v) ∧
        Integrable f ∧
        Integrable (fun v ↦ (f v) • v) ∧
        Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧
        bgkDensityMoment f = n ∧
        bgkMomentumMoment f = n • u ∧
        bgkEnergyMoment f = bgkTotalEnergy n u T ∧
        bgkTempFromKinetic f n u = T ∧
        (∀ v, bgkCollisionOp (bgkMaxwellian n u T) f v = 0) ∧
        (∀ x, ε₀ < varKnudsen ε₀ x ∧ 0 < varKnudsen ε₀ x) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, -3 / 4]
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h0 : u₀ 0 = 0 := by simp [h]
    norm_num [u₀] at h0
  have hn : (0 : ℝ) < 3 / 2 := by norm_num
  have hT : (0 : ℝ) < 7 / 20 := by norm_num
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  have hd : 1 ≤ 2 := by norm_num
  have hm := bgkMaxwellian_moments_selfConsistent hd hn.ne' hT u₀
  refine ⟨3 / 2, 7 / 20, 1 / 1000, u₀, bgkMaxwellian (3 / 2) u₀ (7 / 20),
    hn, hT, hε, hu₀,
    fun v ↦ bgkMaxwellian_pos hn hT u₀ v,
    integrable_bgkMaxwellian (3 / 2) u₀ hT,
    integrable_smul_bgkMaxwellian (3 / 2) u₀ hT,
    integrable_norm_sq_mul_bgkMaxwellian (3 / 2) u₀ hT,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
    fun v ↦ (bgkCollisionOp_apply_eq_zero_iff _ _ v).mpr rfl,
    fun x ↦ ⟨lt_varKnudsen (1 / 1000) x, varKnudsen_pos hε.le x⟩⟩

end Papers.arxiv_2508_16564
