module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03505.LipschitzStability
public import Papers.arxiv_2510_03505.Nondegeneracy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth Intended-Domain Shallow-Water Witnesses

This module constructs genuine smooth (`C^∞`, real-analytic) non-flat steady shallow-water flows on
`I = (0, 4)` witnessing the joint non-vacuity of the forward Saint-Venant formulations,
single-instant inverse model, two-point steady bathymetry and discharge recovery, strong
subcritical and transcritical bottom-variation sufficient conditions, Sobolev `TauCeti.W1p`
sensitivity hypotheses, and supercritical Froude regime of Lamsahel Noureddine and Carole Rosier,
*"A Direct Approach for Detection of Bottom Topography in Shallow Water"*, `arXiv:2510.03505v1`,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.03505».bernoulliDepth`, `Papers.«arxiv-2510.03505».bernoulliVel`,
  `Papers.«arxiv-2510.03505».bernoulliSurface`, `Papers.«arxiv-2510.03505».bernoulliBed`,
  `Papers.«arxiv-2510.03505».subSurface`, `Papers.«arxiv-2510.03505».subVel`,
  `Papers.«arxiv-2510.03505».subDepth`, `Papers.«arxiv-2510.03505».subDischarge`,
  `Papers.«arxiv-2510.03505».subPhi`: smooth steady subcritical Bernoulli bump family.
* `Papers.«arxiv-2510.03505».isVelocitySurfaceSolution_bernoulli`,
  `Papers.«arxiv-2510.03505».isDischargeDepthSolution_bernoulli`,
  `Papers.«arxiv-2510.03505».isConservativeFluxSolution_bernoulli`,
  `Papers.«arxiv-2510.03505».isIntegratedShallowWaterSystem_bernoulli`,
  `Papers.«arxiv-2510.03505».isInverseModelAt_bernoulli`,
  `Papers.«arxiv-2510.03505».bernoulli_steady_discharge_sq_recovery`,
  `Papers.«arxiv-2510.03505».bernoulli_steady_bottom_recovery`,
  `Papers.«arxiv-2510.03505».bernoulli_steady_reduction_from_inverse_model`: forward and inverse
  PDE satisfaction, steady-state reduction, and two-point steady bathymetry recovery.
* `Papers.«arxiv-2510.03505».isStronglySubcritical_bernoulli`,
  `Papers.«arxiv-2510.03505».isStronglySubcriticalOn_shifted_bernoulli`,
  `Papers.«arxiv-2510.03505».posSlopeSet_bernoulliBed`,
  `Papers.«arxiv-2510.03505».posBottomVariation_bernoulliBed`,
  `Papers.«arxiv-2510.03505».bernoulli_subcritical_bottom_condition`,
  `Papers.«arxiv-2510.03505».bernoulli_transcritical_bottom_condition`,
  `Papers.«arxiv-2510.03505».exists_w1p_bernoulli_pair`,
  `Papers.«arxiv-2510.03505».stabilityMeasurement_bernoulli_pair_ne`: strong subcriticality, exact
  positive bed variation, bottom-variation sufficient conditions, and `TauCeti.W1p` Sobolev lifts.
* `Papers.«arxiv-2510.03505».superDepth`, `Papers.«arxiv-2510.03505».superVel`,
  `Papers.«arxiv-2510.03505».superSurface`, `Papers.«arxiv-2510.03505».superBed`,
  `Papers.«arxiv-2510.03505».isVelocitySurfaceSolution_super`,
  `Papers.«arxiv-2510.03505».isSupercriticalFlow_super`,
  `Papers.«arxiv-2510.03505».froudeNumber_super_gt_one`,
  `Papers.«arxiv-2510.03505».deriv_superBed_one_ne_zero`: smooth non-flat supercritical witness.
* `Papers.«arxiv-2510.03505».bernoulli_joint_main_theorems`: simultaneous intended-domain
  instantiation of Theorem 3.1, Remarks 3.1–3.2, Corollary 3.1, and Proposition 3.1.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  Equations (2)–(4) (L134–169), Equation (6) (L229–237), Equation (8) (L245–248),
  Equations (9)–(10) (L262–272), Equations (11)–(12) (L283–295), Equation (24) (L413–419),
  Equations (27)–(29) (L448–491), and Equation (33) (L514–525).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_03505

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Private analytic helpers for steady Bernoulli flows and `Lᵖ` positivity -/

private lemma hasDerivAt_sin_sq_quarter (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (Real.pi * y / 4) ^ 2)
      ((Real.pi / 2) * Real.sin (Real.pi * x / 4) * Real.cos (Real.pi * x / 4)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 4) (Real.pi * 1 / 4) x :=
    ((hasDerivAt_id x).const_mul Real.pi).div_const 4
  have hsin := HasDerivAt.scomp x (Real.hasDerivAt_sin (Real.pi * x / 4)) hlin
  convert hsin.pow 2 using 1
  · rfl
  · simp only [smul_eq_mul, Function.comp_apply]; ring

private lemma contDiff_sin_sq_quarter :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin (Real.pi * x / 4) ^ 2) :=
  (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 4)).pow 2

private lemma sin_mul_cos_pi_div_four_pos :
    0 < (Real.pi / 2) * Real.sin (Real.pi * 1 / 4) * Real.cos (Real.pi * 1 / 4) := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi * 1 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hcos : 0 < Real.cos (Real.pi * 1 / 4) := by
    rw [← Real.sin_pi_div_two_sub]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

private lemma steady_bernoulli_hasDerivAt {h : ℝ → ℝ} {E₀ x : ℝ}
    (hh_diff : DifferentiableAt ℝ h x) (hh_ne : h x ≠ 0) :
    HasDerivAt (fun y ↦ 1 / h y) (-deriv h x / (h x) ^ 2) x ∧
      HasDerivAt (fun y ↦ E₀ - 1 / (2 * (h y) ^ 2)) (deriv h x / (h x) ^ 3) x ∧
      HasDerivAt (fun y ↦ (E₀ - 1 / (2 * (h y) ^ 2)) - h y)
        ((1 / (h x) ^ 3 - 1) * deriv h x) x := by
  have hh := hh_diff.hasDerivAt
  have hu : HasDerivAt (fun y ↦ 1 / h y) (-deriv h x / (h x) ^ 2) x := by
    simpa only [one_div] using hh.fun_inv hh_ne
  have hden : HasDerivAt (fun y ↦ 2 * (h y) ^ 2) (4 * h x * deriv h x) x := by
    convert (hh.pow 2).const_mul 2 using 1; ring
  have hinv2 : HasDerivAt (fun y ↦ 1 / (2 * (h y) ^ 2)) (-(deriv h x / (h x) ^ 3)) x := by
    have hraw := hden.fun_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh_ne))
    simp_rw [← one_div] at hraw
    convert hraw using 1; field_simp [hh_ne]; ring
  have hζ : HasDerivAt (fun y ↦ E₀ - 1 / (2 * (h y) ^ 2)) (deriv h x / (h x) ^ 3) x := by
    convert hinv2.const_sub E₀ using 1; ring
  have hb : HasDerivAt (fun y ↦ (E₀ - 1 / (2 * (h y) ^ 2)) - h y)
      ((1 / (h x) ^ 3 - 1) * deriv h x) x := by
    convert hζ.fun_sub hh using 1; field_simp [hh_ne]
  exact ⟨hu, hζ, hb⟩

private lemma steady_bernoulli_isVelocitySurfaceSolutionOn
    {h : ℝ → ℝ} {E₀ ts tf a₁ a₂ : ℝ}
    (hh_diff : ∀ x, DifferentiableAt ℝ h x) (hh_pos : ∀ x, 0 < h x) :
    IsVelocitySurfaceSolutionOn 1 ts tf a₁ a₂ (fun x ↦ (E₀ - 1 / (2 * (h x) ^ 2)) - h x)
      (fun _ x ↦ E₀ - 1 / (2 * (h x) ^ 2)) (fun _ x ↦ 1 / h x) := by
  rw [isVelocitySurfaceSolutionOn_iff]
  refine ⟨fun x _ ↦ (steady_bernoulli_hasDerivAt (hh_diff x) (hh_pos x).ne').2.2.differentiableAt,
    fun _ _ x _ ↦ ?_, fun _ _ x _ ↦ ?_, fun _ _ x _ ↦ ?_⟩
  · obtain ⟨hu, hζ, _⟩ := steady_bernoulli_hasDerivAt (hh_diff x) (hh_pos x).ne'
    exact ⟨differentiableAt_const _, hζ.differentiableAt,
      differentiableAt_const _, hu.differentiableAt⟩
  · have hprod : (fun y ↦ ((E₀ - 1 / (2 * (h y) ^ 2)) -
        ((E₀ - 1 / (2 * (h y) ^ 2)) - h y)) * (1 / h y)) = fun _ ↦ (1 : ℝ) := by
      ext y; have hy := (hh_pos y).ne'; field_simp [hy]; ring
    rw [partialT_apply, deriv_const, hprod, deriv_const, add_zero]
  · obtain ⟨hu, hζ, _⟩ := steady_bernoulli_hasDerivAt (hh_diff x) (hh_pos x).ne'
    rw [partialT_apply, deriv_const, partialX_apply, partialX_apply, hu.deriv, hζ.deriv]
    have hx := (hh_pos x).ne'; field_simp [hx]; ring

private lemma lpNorm_top_pos_of_continuous_ne_zero {a₁ a₂ x₀ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hx₀ : x₀ ∈ Set.Ioo a₁ a₂) (hne : f x₀ ≠ 0) :
    0 < lpNorm f ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a₁ a₂)
  have hmem : MemLp f ⊤ μ := hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ lpNorm f ⊤ μ := ae_le_lpNorm_exponent_top hmem
  let U : Set ℝ := {x : ℝ | |f x₀| / 2 < ‖f x‖} ∩ Set.Ioo a₁ a₂
  have hU_open : IsOpen U := (isOpen_lt continuous_const hf.norm).inter isOpen_Ioo
  have hhalf : 0 < |f x₀| / 2 := half_pos (abs_pos.mpr hne)
  have hx₀U : x₀ ∈ U := ⟨by change |f x₀| / 2 < ‖f x₀‖; rw [Real.norm_eq_abs]; linarith, hx₀⟩
  by_contra! hle
  have hle' : lpNorm f ⊤ μ ≤ 0 := hle
  have hsub : U ⊆ {x : ℝ | ¬ ‖f x‖ ≤ lpNorm f ⊤ μ} := fun x hx hbound ↦ by
    have hx1 : |f x₀| / 2 < ‖f x‖ := hx.1; linarith
  have hμU : μ U = volume U := by
    rw [Measure.restrict_apply hU_open.measurableSet,
      Set.inter_eq_self_of_subset_left Set.inter_subset_right]
  exact (hU_open.measure_pos volume ⟨x₀, hx₀U⟩).ne'
    (hμU ▸ measure_mono_null hsub (ae_iff.mp hae))

private lemma lpNorm_one_pos_of_continuous_ne_zero {a₁ a₂ x₀ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hx₀ : x₀ ∈ Set.Ioo a₁ a₂) (hne : f x₀ ≠ 0) :
    0 < lpNorm f 1 (volume.restrict (Set.Ioo a₁ a₂)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a₁ a₂)
  have hmem : MemLp f 1 μ := hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self 1
  rw [lpNorm_one_eq_integral_norm hmem.aestronglyMeasurable]
  let U : Set ℝ := {x : ℝ | |f x₀| / 2 < ‖f x‖} ∩ Set.Ioo a₁ a₂
  have hU_open : IsOpen U := (isOpen_lt continuous_const hf.norm).inter isOpen_Ioo
  have hhalf : 0 < |f x₀| / 2 := half_pos (abs_pos.mpr hne)
  have hx₀U : x₀ ∈ U := ⟨by change |f x₀| / 2 < ‖f x₀‖; rw [Real.norm_eq_abs]; linarith, hx₀⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  rw [Real.ball_eq_Ioo] at hball
  have hsub_Ioo : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo a₁ a₂ := fun x hx ↦ (hball hx).2
  have hint_norm : IntegrableOn (fun x ↦ ‖f x‖) (Set.Ioo a₁ a₂) volume :=
    (memLp_one_iff_integrable.mp hmem).norm
  have hmono1 : (∫ x in Set.Ioo (x₀ - r) (x₀ + r), ‖f x‖) ≤ ∫ x in Set.Ioo a₁ a₂, ‖f x‖ :=
    setIntegral_mono_set hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _) hsub_Ioo.eventuallySubset
  have hmono2 : (∫ _ in Set.Ioo (x₀ - r) (x₀ + r), |f x₀| / 2) ≤
      ∫ x in Set.Ioo (x₀ - r) (x₀ + r), ‖f x‖ :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint_norm.mono_set hsub_Ioo)
      measurableSet_Ioo fun x hx ↦ le_of_lt (hball hx).1
  have heval : (∫ _ in Set.Ioo (x₀ - r) (x₀ + r), |f x₀| / 2) = r * |f x₀| := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      max_eq_left (by linarith : 0 ≤ x₀ + r - (x₀ - r))]; ring
  linarith [mul_pos hr_pos (abs_pos.mpr hne)]

/-! ### Smooth steady subcritical Bernoulli bump family on `I = (0, 4)` -/

/-- Smooth steady water-depth profile `h_δ(x) = 4 - δ sin²(π x / 4)` with amplitude `δ`. -/
def bernoulliDepth (δ x : ℝ) : ℝ := 4 - δ * Real.sin (Real.pi * x / 4) ^ 2
@[simp, grind =] theorem bernoulliDepth_apply (δ x : ℝ) :
    bernoulliDepth δ x = 4 - δ * Real.sin (Real.pi * x / 4) ^ 2 := by rfl

/-- Smooth steady horizontal velocity profile `u_δ(x) = 1 / h_δ(x)` with unit discharge `q₀ = 1`. -/
def bernoulliVel (δ x : ℝ) : ℝ := 1 / bernoulliDepth δ x
@[simp, grind =] theorem bernoulliVel_apply (δ x : ℝ) :
    bernoulliVel δ x = 1 / bernoulliDepth δ x := by rfl

/-- Smooth steady free-surface profile `ζ_δ(x) = 129 / 32 - 1 / (2 h_δ(x)²)` with `ζ_δ(0) = 4`. -/
def bernoulliSurface (δ x : ℝ) : ℝ := 129 / 32 - 1 / (2 * bernoulliDepth δ x ^ 2)
@[simp, grind =] theorem bernoulliSurface_apply (δ x : ℝ) :
    bernoulliSurface δ x = 129 / 32 - 1 / (2 * bernoulliDepth δ x ^ 2) := by rfl

/-- Smooth steady bed-topography profile `b_δ(x) = ζ_δ(x) - h_δ(x)` with `b_δ(0) = b_δ(4) = 0`. -/
def bernoulliBed (δ x : ℝ) : ℝ := bernoulliSurface δ x - bernoulliDepth δ x
@[simp, grind =] theorem bernoulliBed_apply (δ x : ℝ) :
    bernoulliBed δ x = bernoulliSurface δ x - bernoulliDepth δ x := by rfl

/-- Time-independent free-surface field `ζ(t, x) = bernoulliSurface δ x`. -/
def subSurface (δ : ℝ) : ℝ → ℝ → ℝ := fun _ x ↦ bernoulliSurface δ x
@[simp, grind =] theorem subSurface_apply (δ t x : ℝ) :
    subSurface δ t x = bernoulliSurface δ x := by rfl

/-- Time-independent horizontal velocity field `u(t, x) = bernoulliVel δ x`. -/
def subVel (δ : ℝ) : ℝ → ℝ → ℝ := fun _ x ↦ bernoulliVel δ x
@[simp, grind =] theorem subVel_apply (δ t x : ℝ) : subVel δ t x = bernoulliVel δ x := by rfl

/-- Time-independent water-depth field `h(t, x) = bernoulliDepth δ x`. -/
def subDepth (δ : ℝ) : ℝ → ℝ → ℝ := fun _ x ↦ bernoulliDepth δ x
@[simp, grind =] theorem subDepth_apply (δ t x : ℝ) : subDepth δ t x = bernoulliDepth δ x := by rfl

/-- Constant unit discharge field `q(t, x) = 1`. -/
def subDischarge : ℝ → ℝ → ℝ := fun _ _ ↦ 1
@[simp, grind =] theorem subDischarge_apply (t x : ℝ) : subDischarge t x = 1 := by rfl

/-- Time-independent momentum-flux auxiliary field `φ(t, x) = 1 / bernoulliDepth δ x`. -/
def subPhi (δ : ℝ) : ℝ → ℝ → ℝ := fun _ x ↦ 1 / bernoulliDepth δ x
@[simp, grind =] theorem subPhi_apply (δ t x : ℝ) :
    subPhi δ t x = 1 / bernoulliDepth δ x := by rfl

/-! ### Smoothness, depth bounds, and exact Bernoulli calculus -/

/-- For every `δ ≥ 0` and `x ∈ ℝ`, `4 - δ ≤ bernoulliDepth δ x ≤ 4`. -/
theorem bernoulliDepth_bounds {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    4 - δ ≤ bernoulliDepth δ x ∧ bernoulliDepth δ x ≤ 4 := by
  rw [bernoulliDepth_apply]
  have hm0 : 0 ≤ δ * Real.sin (Real.pi * x / 4) ^ 2 := mul_nonneg hδ (sq_nonneg _)
  have hm1 : δ * Real.sin (Real.pi * x / 4) ^ 2 ≤ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) hδ
  exact ⟨by linarith, by linarith⟩

/-- For `δ ∈ (0, 1 / 10)` and `x ∈ ℝ`, `39 / 10 ≤ bernoulliDepth δ x ≤ 4` and `0 < h_δ(x)`. -/
theorem bernoulliDepth_bounds_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) (x : ℝ) :
    39 / 10 ≤ bernoulliDepth δ x ∧ bernoulliDepth δ x ≤ 4 ∧ 0 < bernoulliDepth δ x := by
  obtain ⟨hl, hu⟩ := bernoulliDepth_bounds hδ.1.le x
  exact ⟨by linarith [hδ.2], hu, by linarith [hδ.2]⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `bernoulliDepth δ` for every `δ ∈ ℝ`. -/
theorem contDiff_bernoulliDepth (δ : ℝ) : ContDiff ℝ ⊤ (bernoulliDepth δ) :=
  contDiff_const.sub (contDiff_const.mul contDiff_sin_sq_quarter)

/-- Smoothness (`ContDiff ℝ ⊤`) of `bernoulliVel δ` for `δ ∈ (0, 1 / 10)`. -/
theorem contDiff_bernoulliVel {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ContDiff ℝ ⊤ (bernoulliVel δ) :=
  contDiff_const.div (contDiff_bernoulliDepth δ)
    fun x ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'

/-- Smoothness (`ContDiff ℝ ⊤`) of `bernoulliSurface δ` for `δ ∈ (0, 1 / 10)`. -/
theorem contDiff_bernoulliSurface {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ContDiff ℝ ⊤ (bernoulliSurface δ) :=
  contDiff_const.sub (contDiff_const.div (contDiff_const.mul ((contDiff_bernoulliDepth δ).pow 2))
    fun x ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'))

/-- Smoothness (`ContDiff ℝ ⊤`) of `bernoulliBed δ` for `δ ∈ (0, 1 / 10)`. -/
theorem contDiff_bernoulliBed {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ContDiff ℝ ⊤ (bernoulliBed δ) :=
  (contDiff_bernoulliSurface hδ).sub (contDiff_bernoulliDepth δ)

/-- Joint space-time smoothness of `subVel δ`, `subDepth δ`, and `subDischarge`, together with
continuity of `deriv (bernoulliBed δ)` on `ℝ`. -/
theorem contDiff_uncurry_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ContDiff ℝ ⊤ (Function.uncurry (subVel δ)) ∧
      ContDiff ℝ ⊤ (Function.uncurry (subDepth δ)) ∧
      ContDiff ℝ ⊤ (Function.uncurry subDischarge) ∧
      Continuous (deriv (bernoulliBed δ)) :=
  ⟨(contDiff_bernoulliVel hδ).comp contDiff_snd,
    (contDiff_bernoulliDepth δ).comp contDiff_snd, contDiff_const,
    ((contDiff_bernoulliBed hδ).of_le le_top : ContDiff ℝ 1 _).continuous_deriv le_rfl⟩

private lemma hasDerivAt_bernoulliDepth (δ x : ℝ) :
    HasDerivAt (bernoulliDepth δ)
      (-(δ * ((Real.pi / 2) * Real.sin (Real.pi * x / 4) * Real.cos (Real.pi * x / 4)))) x :=
  ((hasDerivAt_sin_sq_quarter x).const_mul δ).const_sub 4

/-- Spatial derivative formula for `bernoulliDepth δ`. -/
theorem deriv_bernoulliDepth (δ x : ℝ) :
    deriv (bernoulliDepth δ) x =
      -(δ * ((Real.pi / 2) * Real.sin (Real.pi * x / 4) * Real.cos (Real.pi * x / 4))) :=
  (hasDerivAt_bernoulliDepth δ x).deriv

/-- Spatial derivative formulas for `bernoulliVel`, `bernoulliSurface`, and `bernoulliBed`. -/
theorem deriv_bernoulli_profiles {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) (x : ℝ) :
    deriv (bernoulliVel δ) x = -deriv (bernoulliDepth δ) x / (bernoulliDepth δ x) ^ 2 ∧
      deriv (bernoulliSurface δ) x = deriv (bernoulliDepth δ) x / (bernoulliDepth δ x) ^ 3 ∧
      deriv (bernoulliBed δ) x =
        (1 / (bernoulliDepth δ x) ^ 3 - 1) * deriv (bernoulliDepth δ) x := by
  obtain ⟨hu, hζ, hb⟩ := steady_bernoulli_hasDerivAt (E₀ := 129 / 32)
    (hasDerivAt_bernoulliDepth δ x).differentiableAt
    (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'
  exact ⟨hu.deriv, hζ.deriv, hb.deriv⟩

/-- Exact steady momentum Bernoulli ODE `u_δ'(x) u_δ(x) + 1 * ζ_δ'(x) = 0`. -/
theorem bernoulli_ode {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) (x : ℝ) :
    deriv (bernoulliVel δ) x * bernoulliVel δ x + 1 * deriv (bernoulliSurface δ) x = 0 := by
  obtain ⟨hu, hζ, _⟩ := deriv_bernoulli_profiles hδ x
  have hne := (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'
  rw [hu, hζ, bernoulliVel_apply]; field_simp [hne]; ring

/-- Endpoint evaluations at `x = 0`, `x = 2`, and `x = 4` for the subcritical Bernoulli family. -/
theorem bernoulli_endpoint_values (δ : ℝ) :
    bernoulliDepth δ 0 = 4 ∧ bernoulliDepth δ 2 = 4 - δ ∧ bernoulliDepth δ 4 = 4 ∧
      bernoulliSurface δ 0 = 4 ∧ bernoulliSurface δ 4 = 4 ∧
      bernoulliBed δ 0 = 0 ∧ bernoulliBed δ 4 = 0 ∧
      bernoulliVel δ 0 = 1 / 4 ∧ bernoulliVel δ 4 = 1 / 4 := by
  have h0 : Real.sin (Real.pi * 0 / 4) = 0 := by simp
  have h2 : Real.sin (Real.pi * 2 / 4) = 1 := by
    rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h4 : Real.sin (Real.pi * 4 / 4) = 0 := by
    rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.sin_pi]
  simp only [bernoulliBed_apply, bernoulliSurface_apply, bernoulliVel_apply, bernoulliDepth_apply,
    h0, h2, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma inv_two_mul_four_sub_sq_gt {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    (1 : ℝ) / 32 < 1 / (2 * (4 - δ) ^ 2) := by
  have hpos : 0 < 4 - δ := by linarith [hδ.2]
  have hsq_lt : (4 - δ) ^ 2 < 16 := by nlinarith [hδ.1, hδ.2]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith

/-! ### Forward shallow-water systems, inverse model, and two-point steady recovery -/

/-- Shifted-horizon velocity-elevation Saint-Venant satisfaction on `(ts, tf) × (0, 4)`. -/
theorem isVelocitySurfaceSolutionOn_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) (ts tf : ℝ) :
    IsVelocitySurfaceSolutionOn 1 ts tf 0 4 (bernoulliBed δ) (subSurface δ) (subVel δ) :=
  steady_bernoulli_isVelocitySurfaceSolutionOn
    (fun x ↦ (hasDerivAt_bernoulliDepth δ x).differentiableAt)
    (fun x ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)

/-- Classical velocity-elevation Saint-Venant satisfaction on `(0, 20) × (0, 4)`. -/
theorem isVelocitySurfaceSolution_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsVelocitySurfaceSolution 1 0 4 20 (bernoulliBed δ) (subSurface δ) (subVel δ) :=
  isVelocitySurfaceSolutionOn_zero_iff.mp (isVelocitySurfaceSolutionOn_bernoulli hδ 0 20)

private lemma subSurface_sub_bed_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 20, ∀ x ∈ Set.Ioo (0 : ℝ) 4, 0 < subSurface δ t x - bernoulliBed δ x :=
  fun _ _ x _ ↦ by
    rw [subSurface_apply, bernoulliBed_apply, sub_sub_cancel]
    exact (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2

private lemma subSurface_sub_bed_eq {δ : ℝ} :
    (fun t x ↦ subSurface δ t x - bernoulliBed δ x) = subDepth δ := by
  ext t x; simp [bernoulliBed_apply]

/-- Classical discharge-depth Saint-Venant satisfaction on `(0, 20) × (0, 4)`. -/
theorem isDischargeDepthSolution_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsDischargeDepthSolution 1 0 4 20 (bernoulliBed δ) (subDepth δ) subDischarge := by
  have hsol := (isVelocitySurfaceSolution_iff_isDischargeDepthSolution
    (subSurface_sub_bed_pos hδ)).mp (isVelocitySurfaceSolution_bernoulli hδ)
  have hq_eq : (fun t x ↦ (subSurface δ t x - bernoulliBed δ x) * subVel δ t x) = subDischarge := by
    ext t x; simp only [subSurface_apply, bernoulliBed_apply, subVel_apply, bernoulliVel_apply,
      subDischarge_apply, sub_sub_cancel]
    exact mul_one_div_cancel (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'
  rwa [subSurface_sub_bed_eq, hq_eq] at hsol

/-- Conservative-flux shallow-water balance-law satisfaction on `(0, 20) × (0, 4)`. -/
theorem isConservativeFluxSolution_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsConservativeFluxSolution 1 0 4 20 (bernoulliBed δ) (subSurface δ) subDischarge := by
  refine (isDischargeDepthSolution_iff_isConservativeFluxSolution (subSurface_sub_bed_pos hδ)).mp ?_
  rw [subSurface_sub_bed_eq]; exact isDischargeDepthSolution_bernoulli hδ

/-- Spatially integrated shallow-water system satisfaction on `(0, 20) × (0, 4)`. -/
theorem isIntegratedShallowWaterSystem_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsIntegratedShallowWaterSystem 1 0 4 20 (subDepth δ) (subSurface δ) subDischarge := by
  refine isIntegratedShallowWaterSystem_of_isDischargeDepthSolution (by norm_num)
    (isDischargeDepthSolution_bernoulli hδ) (fun _ _ ↦ by simp [bernoulliBed_apply])
    (fun _ _ x _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
    (fun _ _ ↦ continuousOn_const) (fun t _ ↦ ?_)
  rw [show partialT (subSurface δ) t = fun _ ↦ (0 : ℝ) from
    funext fun x ↦ by rw [partialT_apply]; exact deriv_const t (bernoulliSurface δ x)]
  exact intervalIntegrable_const

/-- Discharge nondegeneracy on `(0, 20) × (0, 4)` for `subDischarge = 1`. -/
theorem hasDischargeNondegeneracy_subDischarge :
    HasDischargeNondegeneracy 0 4 20 subDischarge := by
  rw [hasDischargeNondegeneracy_iff]; exact ⟨1, zero_lt_one, 10, by norm_num, fun _ _ ↦ le_rfl⟩

/-- Single-instant direct inverse shallow-water system satisfaction at `t★ = 10` on `(0, 4)`. -/
theorem isInverseModelAt_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsInverseModelAt 1 0 4 10 (subSurface δ) subDischarge (subPhi δ) := by
  rw [isInverseModelAt_iff]
  have hqt : partialT subDischarge 10 = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ by rw [partialT_apply]; exact deriv_const (10 : ℝ) (1 : ℝ)
  have hζt : partialT (subSurface δ) 10 = fun _ ↦ (0 : ℝ) :=
    funext fun x ↦ by rw [partialT_apply]; exact deriv_const (10 : ℝ) (bernoulliSurface δ x)
  have hζtt : partialTT (subSurface δ) 10 = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [partialTT_apply, show (fun s ↦ deriv (fun τ ↦ subSurface δ τ x) s) = fun _ ↦ (0 : ℝ) from
      funext fun s ↦ deriv_const s (bernoulliSurface δ x), deriv_const]
  refine ⟨continuousOn_const, hqt ▸ continuousOn_const, hζt ▸ intervalIntegrable_const,
    hζtt ▸ intervalIntegrable_const, fun x _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hne := (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'
    obtain ⟨hu, hζ, _⟩ := steady_bernoulli_hasDerivAt (E₀ := 129 / 32)
      (hasDerivAt_bernoulliDepth δ x).differentiableAt hne
    exact ⟨hζ.differentiableAt, hu.differentiableAt, one_div_ne_zero hne⟩
  · rw [hζt, intervalIntegral.integral_zero, sub_zero]; simp
  · rw [hqt, hζtt, intervalIntegral.integral_zero, sub_zero]
  · obtain ⟨hu, hζ, _⟩ := deriv_bernoulli_profiles hδ x
    have hne := (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2.ne'
    rw [partialX_apply, partialX_apply, show subPhi δ 10 = bernoulliVel δ from rfl,
      show subSurface δ 10 = bernoulliSurface δ from rfl, hu, hζ, hqt, subDischarge_apply,
      bernoulliVel_apply]
    field_simp [hne]; ring

/-- Strict free-surface and depth contrast between `x★ = 2` and `x = 0` for `δ ∈ (0, 1 / 10)`. -/
theorem bernoulli_two_ne_zero {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    bernoulliSurface δ 2 ≠ bernoulliSurface δ 0 ∧ bernoulliDepth δ 2 ≠ bernoulliDepth δ 0 := by
  obtain ⟨hd0, hd2, _, hs0, _, _, _, _, _⟩ := bernoulli_endpoint_values δ
  refine ⟨?_, by rw [hd2, hd0]; linarith [hδ.1]⟩
  rw [bernoulliSurface_apply, hd2, hs0]; linarith [inv_two_mul_four_sub_sq_gt hδ]

/-- Discharge-free two-point steady bathymetry reconstruction across `[0, 4]` from `x = 0` and
`x★ = 2` for `δ ∈ (0, 1 / 10)`. -/
theorem bernoulli_steady_bottom_recovery {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    let qSq := -2 * 1 * ((bernoulliSurface δ 2 - bernoulliSurface δ 0) *
      (bernoulliDepth δ 0) ^ 2 * (bernoulliDepth δ 2) ^ 2) /
      ((bernoulliDepth δ 0) ^ 2 - (bernoulliDepth δ 2) ^ 2)
    ∀ x ∈ Set.Icc 0 4, bernoulliBed δ x = bernoulliSurface δ x -
      (1 / (bernoulliDepth δ 0) ^ 2 -
        (2 * 1 / qSq) * (bernoulliSurface δ x - bernoulliSurface δ 0)) ^ (-(1 / 2 : ℝ)) :=
  steady_bottom_eq_of_two_point_bed (by norm_num) zero_lt_one one_ne_zero (by norm_num)
    (contDiff_bernoulliDepth δ).continuous.continuousOn
    (contDiff_bernoulliSurface hδ).continuous.continuousOn
    (fun x _ ↦ ((contDiff_bernoulliVel hδ).differentiable (by decide)) x)
    (fun x _ ↦ ((contDiff_bernoulliSurface hδ).differentiable (by decide)) x)
    (fun x _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
    (fun _ _ ↦ by simp [bernoulliVel_apply]) (fun _ _ ↦ by simp [bernoulliBed_apply])
    (fun x _ ↦ by linear_combination bernoulli_ode hδ x) (bernoulli_two_ne_zero hδ).1

/-- Two-point steady discharge-squared recovery at `x★ = 2 ∈ (0, 4)` for `δ ∈ (0, 1 / 10)`. -/
theorem bernoulli_steady_discharge_sq_recovery {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    (bernoulliDepth δ 0) ^ 2 ≠ (bernoulliDepth δ 2) ^ 2 ∧
      (1 : ℝ) ^ 2 = -2 * 1 * ((bernoulliSurface δ 2 - bernoulliSurface δ 0) *
        (bernoulliDepth δ 0) ^ 2 * (bernoulliDepth δ 2) ^ 2) /
        ((bernoulliDepth δ 0) ^ 2 - (bernoulliDepth δ 2) ^ 2) := by
  have hinv := steady_inverse_depth_sq_inv (g := 1) (a₁ := 0) (a₂ := 4) (q₀ := 1)
    (b := bernoulliBed δ) (h := bernoulliDepth δ) (ζ := bernoulliSurface δ) (φ := bernoulliVel δ)
    (by norm_num) one_ne_zero (contDiff_bernoulliDepth δ).continuous.continuousOn
    (contDiff_bernoulliSurface hδ).continuous.continuousOn
    (fun x _ ↦ ((contDiff_bernoulliVel hδ).differentiable (by decide)) x)
    (fun x _ ↦ ((contDiff_bernoulliSurface hδ).differentiable (by decide)) x)
    (fun x _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
    (fun _ _ ↦ by simp [bernoulliVel_apply]) (fun _ _ ↦ by simp [bernoulliBed_apply])
    (fun x _ ↦ by linear_combination bernoulli_ode hδ x)
  exact steady_discharge_sq_of_two_point_bed zero_lt_one one_ne_zero
    (bernoulliDepth_bounds_of_mem_Ioo hδ 0).2.2 (bernoulliDepth_bounds_of_mem_Ioo hδ 2).2.2
    (bernoulli_two_ne_zero hδ).1 (hinv 2 (by norm_num)).1

/-- Direct steady-state reduction from `isInverseModelAt_bernoulli` (Equations (6) to (9))
together with single-instant `surfaceMeasurement` evaluation at `t★ = 10`. -/
theorem bernoulli_steady_reduction_from_inverse_model {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    (∀ x ∈ Set.Icc 0 4,
      surfaceMeasurement (subSurface δ) 10 x = (bernoulliSurface δ x, 0, 0)) ∧
      (∀ x ∈ Set.Icc 0 4,
        1 / (bernoulliDepth δ x) ^ 2 =
          1 / (bernoulliDepth δ 0) ^ 2 -
            (2 * 1 / (subDischarge 10 0) ^ 2) *
              (subSurface δ 10 x - subSurface δ 10 0) ∧
          bernoulliBed δ x = subSurface δ 10 x - bernoulliDepth δ x) := by
  have hζt : ∀ y ∈ Set.Icc (0 : ℝ) 4, partialT (subSurface δ) 10 y = 0 := fun y _ ↦ by
    rw [partialT_apply]; exact deriv_const (10 : ℝ) (bernoulliSurface δ y)
  have hζtt : ∀ y ∈ Set.Icc (0 : ℝ) 4, partialTT (subSurface δ) 10 y = 0 := fun y _ ↦ by
    rw [partialTT_apply, show (fun s ↦ deriv (fun τ ↦ subSurface δ τ y) s) = fun _ ↦ (0 : ℝ) from
      funext fun s ↦ deriv_const s (bernoulliSurface δ y), deriv_const]
  have hqt : ∀ x ∈ Set.Ioo (0 : ℝ) 4, partialT subDischarge 10 x = 0 := fun _ _ ↦ by
    rw [partialT_apply]; exact deriv_const (10 : ℝ) (1 : ℝ)
  refine ⟨fun x hx ↦ by simp only [surfaceMeasurement_apply, subSurface_apply, hζt x hx, hζtt x hx],
    ?_⟩
  exact (steady_inverse_depth_sq_inv_of_isInverseModelAt (g := 1) (a₁ := 0) (a₂ := 4) (tStar := 10)
    (b := bernoulliBed δ) (h := bernoulliDepth δ) (by norm_num) (by simp)
    (isInverseModelAt_bernoulli hδ) (contDiff_bernoulliDepth δ).continuous.continuousOn
    (contDiff_bernoulliSurface hδ).continuous.continuousOn
    (fun x _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
    (fun _ _ ↦ by simp [subPhi_apply, subDischarge_apply])
    (fun _ _ ↦ by simp [bernoulliBed_apply]) hζt hqt).2

/-! ### Strong subcriticality, positive bed variation, and sufficient conditions -/

/-- Uniform strong subcriticality `λ₁ ≥ 2` and `λ₂ ≤ -3 / 2` on `(ts, tf) × (0, 4)`. -/
theorem isStronglySubcriticalOn_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) (ts tf : ℝ) :
    IsStronglySubcriticalOn 1 ts tf 0 4 2 (3 / 2) (subVel δ) (subDepth δ) := by
  rw [isStronglySubcriticalOn_iff]
  refine ⟨by norm_num, by norm_num, fun _ _ x _ ↦ ?_⟩
  obtain ⟨hl, hu, hpos⟩ := bernoulliDepth_bounds_of_mem_Ioo hδ x
  have hsqrt : (9 : ℝ) / 5 ≤ Real.sqrt (1 * bernoulliDepth δ x) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hu_ge : (1 : ℝ) / 4 ≤ bernoulliVel δ x := by
    rw [bernoulliVel_apply, le_div_iff₀ hpos]; linarith
  have hu_le : bernoulliVel δ x ≤ 10 / 39 := by
    rw [bernoulliVel_apply, div_le_iff₀ hpos]; linarith
  rw [charSpeedRight_apply, charSpeedLeft_apply, subVel_apply, subDepth_apply]
  exact ⟨by linarith, by linarith⟩

/-- Strong subcriticality on `(0, 20) × (0, 4)` with `c₁ = 2` and `c₂ = 3 / 2`. -/
theorem isStronglySubcritical_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsStronglySubcritical 1 0 4 20 2 (3 / 2) (subVel δ) (subDepth δ) := by
  rw [isStronglySubcritical_iff, ← isStronglySubcriticalOn_iff]
  exact isStronglySubcriticalOn_bernoulli hδ 0 20

/-- Shifted strong subcriticality on `(1, 20) × (0, 4)` with `1 + 4 / min 2 (3 / 2) = 11 / 3`. -/
theorem isStronglySubcriticalOn_shifted_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    IsStronglySubcriticalOn 1 1 20 0 4 2 (3 / 2) (subVel δ) (subDepth δ) ∧
      (4 - 0 : ℝ) / min 2 (3 / 2) = 8 / 3 ∧
      1 + (4 - 0 : ℝ) / min 2 (3 / 2) = 11 / 3 := by
  refine ⟨isStronglySubcriticalOn_bernoulli hδ 1 20, ?_, ?_⟩ <;> norm_num

/-- For `δ ∈ (0, 1 / 10)`, `{x ∈ (0, 4) | b_δ'(x) > 0} = (0, 2)`. -/
theorem posSlopeSet_bernoulliBed {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    posSlopeSet 0 4 (bernoulliBed δ) = Set.Ioo 0 2 := by
  ext x; rw [mem_posSlopeSet_iff, (deriv_bernoulli_profiles hδ x).2.2, deriv_bernoulliDepth]
  obtain ⟨hl, _, hpos⟩ := bernoulliDepth_bounds_of_mem_Ioo hδ x
  have hcube_gt : 1 < (bernoulliDepth δ x) ^ 3 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 3)
  have hfac_neg : 1 / (bernoulliDepth δ x) ^ 3 - 1 < 0 := by
    linarith [(div_lt_one (by positivity)).mpr hcube_gt]
  constructor
  · rintro ⟨hx, hslope⟩
    refine ⟨hx.1, ?_⟩; by_contra! hx2
    have hpi := Real.pi_pos; have hx1 := hx.1; have hx4 := hx.2
    have hsin_pos : 0 < Real.sin (Real.pi * x / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (calc Real.pi * x / 4 < Real.pi * 4 / 4 := by nlinarith
          _ = Real.pi := by ring)
    have hcos_nonpos : Real.cos (Real.pi * x / 4) ≤ 0 := by
      rw [← Real.sin_pi_div_two_sub,
        show Real.pi / 2 - Real.pi * x / 4 = -(Real.pi * x / 4 - Real.pi / 2) by ring,
        Real.sin_neg]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
    have hprod_nonpos :
        δ * ((Real.pi / 2) * Real.sin (Real.pi * x / 4) * Real.cos (Real.pi * x / 4)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ.1.le
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (half_pos hpi).le hsin_pos.le) hcos_nonpos)
    linarith [mul_nonpos_of_nonpos_of_nonneg hfac_neg.le (neg_nonneg.mpr hprod_nonpos)]
  · intro hx
    have hx1 := hx.1; have hx2 := hx.2; have hpi := Real.pi_pos; have hδ_pos := hδ.1
    refine ⟨⟨hx1, by linarith⟩, ?_⟩
    have hθ_lt_half : Real.pi * x / 4 < Real.pi / 2 :=
      calc Real.pi * x / 4 < Real.pi * 2 / 4 := by nlinarith
        _ = Real.pi / 2 := by ring
    have hsin_pos : 0 < Real.sin (Real.pi * x / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hcos_pos : 0 < Real.cos (Real.pi * x / 4) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
    exact mul_pos_of_neg_of_neg hfac_neg (neg_lt_zero.mpr (by positivity))

/-- For `δ ∈ (0, 1 / 10)`, `posBottomVariation 0 4 (bernoulliBed δ) = b_δ(2) - b_δ(0) < δ`. -/
theorem posBottomVariation_bernoulliBed {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    posBottomVariation 0 4 (bernoulliBed δ) = bernoulliBed δ 2 - bernoulliBed δ 0 ∧
      posBottomVariation 0 4 (bernoulliBed δ) < δ := by
  have hb_c1 : ContDiff ℝ 1 (bernoulliBed δ) := (contDiff_bernoulliBed hδ).of_le le_top
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 2)
    hb_c1.continuous.continuousOn (fun x _ ↦ ((hb_c1.differentiable one_ne_zero) x).hasDerivAt)
    ((hb_c1.continuous_deriv le_rfl).intervalIntegrable 0 2)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo] at hftc
  have heq : posBottomVariation 0 4 (bernoulliBed δ) = bernoulliBed δ 2 - bernoulliBed δ 0 := by
    rw [posBottomVariation_def, posSlopeSet_bernoulliBed hδ, hftc]
  obtain ⟨_, hd2, _, _, _, hb0, _, _, _⟩ := bernoulli_endpoint_values δ
  refine ⟨heq, ?_⟩
  rw [heq, hb0, sub_zero, bernoulliBed_apply, bernoulliSurface_apply, hd2]
  linarith [inv_two_mul_four_sub_sq_gt hδ]

/-- On `(ts, tf) × (0, 4)` (`ts < tf`, `δ ≥ 0`), `subDepth δ` is bounded above with supremum `4`. -/
theorem bddAbove_and_sSup_subDepth {δ ts tf : ℝ} (hδ : 0 ≤ δ) (ht : ts < tf) :
    BddAbove ((Function.uncurry (subDepth δ)) '' (Set.Ioo ts tf ×ˢ Set.Ioo 0 4)) ∧
      sSup ((Function.uncurry (subDepth δ)) '' (Set.Ioo ts tf ×ˢ Set.Ioo 0 4)) = 4 := by
  let S := (Function.uncurry (subDepth δ)) '' (Set.Ioo ts tf ×ˢ Set.Ioo 0 4)
  have hbdd : BddAbove S := ⟨4, by rintro _ ⟨⟨_, x⟩, _, rfl⟩; exact (bernoulliDepth_bounds hδ x).2⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨subDepth δ ((ts + tf) / 2) 2, ⟨((ts + tf) / 2, 2),
      ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨_, x⟩, _, rfl⟩; exact (bernoulliDepth_bounds hδ x).2
  · refine le_of_forall_lt fun m hm ↦ ?_
    have hcont0 : ContinuousAt (bernoulliDepth δ) 0 :=
      (contDiff_bernoulliDepth δ).continuous.continuousAt
    have h0 : bernoulliDepth δ 0 = 4 := (bernoulli_endpoint_values δ).1
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), m < bernoulliDepth δ x :=
      hcont0.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds (h0 ▸ hm))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    let x₀ : ℝ := min (r / 2) 1
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hr_pos) zero_lt_one
    have hdist : dist x₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hmem : bernoulliDepth δ x₀ ∈ S := ⟨((ts + tf) / 2, x₀),
      ⟨⟨by linarith, by linarith⟩, ⟨hx₀_pos, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩⟩, rfl⟩
    exact lt_of_lt_of_le (hr hdist) (le_csSup hbdd hmem)

/-- Inlet-outlet bottom-variation sufficient condition for `δ = 1 / 100` with `ρ = 1 / 10 > 0`. -/
theorem bernoulli_subcritical_bottom_condition (s τ : ℝ) :
    (1 / 10 : ℝ) - 2 * Real.sqrt 1 *
        (Real.sqrt (subDepth (1 / 100) s 0) - Real.sqrt (subDepth (1 / 100) τ 4)) +
      1 * (1 / 2 + 1 / (3 / 2 : ℝ)) * posBottomVariation 0 4 (bernoulliBed (1 / 100)) ≤
      subVel (1 / 100) s 0 + subVel (1 / 100) τ 4 := by
  have hvar := (posBottomVariation_bernoulliBed (δ := 1 / 100) (by norm_num)).2
  obtain ⟨hd0, _, hd4, _, _, _, _, hv0, hv4⟩ := bernoulli_endpoint_values (1 / 100 : ℝ)
  simp only [subDepth_apply, subVel_apply, hd0, hd4, hv0, hv4, sub_self, mul_zero, sub_zero]
  linarith

/-- Inlet-only transcritical bottom-variation sufficient condition for `δ = 1 / 100` with
`ρ' = 1 / 10 > 0` on `(ts, tf) × (0, 4)` (`ts < tf`). -/
theorem bernoulli_transcritical_bottom_condition {ts tf : ℝ} (ht : ts < tf) (s : ℝ) :
    let hSup := sSup ((Function.uncurry (subDepth (1 / 100))) '' (Set.Ioo ts tf ×ˢ Set.Ioo 0 4))
    (1 / 10 : ℝ) - 2 * Real.sqrt 1 * (Real.sqrt (subDepth (1 / 100) s 0) - Real.sqrt hSup) +
      (1 / 2 : ℝ) * posBottomVariation 0 4 (bernoulliBed (1 / 100)) ≤ subVel (1 / 100) s 0 := by
  intro hSup
  have hvar := (posBottomVariation_bernoulliBed (δ := 1 / 100) (by norm_num)).2
  have hsup_eq : hSup = 4 := (bddAbove_and_sSup_subDepth (by norm_num) ht).2
  obtain ⟨hd0, _, _, _, _, _, _, hv0, _⟩ := bernoulli_endpoint_values (1 / 100 : ℝ)
  simp only [subDepth_apply, subVel_apply, hd0, hv0, hsup_eq, sub_self, mul_zero, sub_zero]
  linarith

/-! ### `TauCeti.W1p` Sobolev lifts and non-flatness / positive bed perturbation -/

private lemma exists_w1p_bernoulli {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 10)) :
    ∃ (bW qW qtW φW : TauCeti.W1p volume (channelOpens 0 4) 1)
      (ζW : TauCeti.W1p volume (channelOpens 0 4) ⊤),
      (∀ x ∈ Set.Icc (0 : ℝ) 4,
        channelRep (by norm_num : (0 : ℝ) < 4) bW x = bernoulliBed δ x ∧
        channelRep (by norm_num : (0 : ℝ) < 4) ζW x = bernoulliSurface δ x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 4,
        39 / 10 ≤ channelRep (by norm_num : (0 : ℝ) < 4) (sobolevDepth 0 4 ζW bW) x ∧
        1 ≤ channelRep (by norm_num : (0 : ℝ) < 4) qW x) ∧
      0 < lpNorm (TauCeti.W1p.gradient ζW) ⊤ (volume.restrict (Set.Ioo 0 4)) ∧
      IsSobolevInverseSolution (by norm_num : (0 : ℝ) < 4) 1 bW qW qtW φW ζW := by
  have hab : (0 : ℝ) < 4 := by norm_num
  have hqt : partialT subDischarge 10 = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ by rw [partialT_apply]; exact deriv_const (10 : ℝ) (1 : ℝ)
  obtain ⟨bW, qW, qtW, φW, ζW, hrep, hgrad, hsol⟩ :=
    exists_w1p_isSobolevInverseSolution_of_contDiffOn (g := 1) (tStar := 10)
      (b := bernoulliBed δ) (ζ := subSurface δ) (q := subDischarge) (φ := subPhi δ) hab
      ((contDiff_bernoulliBed hδ).contDiffOn.of_le le_top)
      ((contDiff_bernoulliSurface hδ).contDiffOn.of_le le_top) contDiffOn_const
      (hqt ▸ contDiffOn_const) ((contDiff_bernoulliVel hδ).contDiffOn.of_le le_top)
      (fun x _ ↦ by
        rw [subSurface_apply, bernoulliBed_apply, sub_sub_cancel]
        exact (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
      (fun x _ ↦ one_div_pos.mpr (bernoulliDepth_bounds_of_mem_Ioo hδ x).2.2)
      (fun _ _ ↦ by simp [bernoulliBed_apply]) (isInverseModelAt_bernoulli hδ)
  refine ⟨bW, qW, qtW, φW, ζW, fun x hx ↦ ⟨(hrep x hx).1, (hrep x hx).2.1⟩, fun x hx ↦ ?_, ?_,
    hsol⟩
  · obtain ⟨hb, hζ, hq, _, _⟩ := hrep x (Set.Ioo_subset_Icc_self hx)
    rw [channelRep_sobolevDepth, hζ, hb, hq, subSurface_apply, bernoulliBed_apply,
      subDischarge_apply, sub_sub_cancel]
    exact ⟨(bernoulliDepth_bounds_of_mem_Ioo hδ x).1, le_rfl⟩
  · rw [lpNorm_congr_ae hgrad, show partialX (subSurface δ) 10 = deriv (bernoulliSurface δ) from
      funext fun x ↦ by rw [partialX_apply]; rfl]
    have hcont : Continuous (deriv (bernoulliSurface δ)) :=
      ((contDiff_bernoulliSurface hδ).of_le le_top : ContDiff ℝ 1 _).continuous_deriv le_rfl
    have hne : deriv (bernoulliSurface δ) 1 ≠ 0 := by
      rw [(deriv_bernoulli_profiles hδ 1).2.1, deriv_bernoulliDepth]
      have hpos := (bernoulliDepth_bounds_of_mem_Ioo hδ 1).2.2
      have hnum := neg_lt_zero.mpr (mul_pos hδ.1 sin_mul_cos_pi_div_four_pos)
      exact (div_neg_of_neg_of_pos hnum (by positivity)).ne
    exact lpNorm_top_pos_of_continuous_ne_zero hcont (by norm_num) hne

/-- Joint `TauCeti.W1p` Sobolev lift of `δ₁ = 1 / 100` and `δ₂ = 1 / 200` at `t★ = 10` on `(0, 4)`
with non-flat free surfaces and strictly positive `L¹` bed perturbation. -/
theorem exists_w1p_bernoulli_pair :
    ∃ (bW₁ bW₂ qW₁ qW₂ qtW₁ qtW₂ φW₁ φW₂ : TauCeti.W1p volume (channelOpens 0 4) 1)
      (ζW₁ ζW₂ : TauCeti.W1p volume (channelOpens 0 4) ⊤),
      IsSobolevInverseSolution (by norm_num : (0 : ℝ) < 4) 1 bW₁ qW₁ qtW₁ φW₁ ζW₁ ∧
      IsSobolevInverseSolution (by norm_num : (0 : ℝ) < 4) 1 bW₂ qW₂ qtW₂ φW₂ ζW₂ ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 4,
        39 / 10 ≤ channelRep (by norm_num : (0 : ℝ) < 4) (sobolevDepth 0 4 ζW₁ bW₁) x ∧
        39 / 10 ≤ channelRep (by norm_num : (0 : ℝ) < 4) (sobolevDepth 0 4 ζW₂ bW₂) x ∧
        1 ≤ channelRep (by norm_num : (0 : ℝ) < 4) qW₁ x ∧
        1 ≤ channelRep (by norm_num : (0 : ℝ) < 4) qW₂ x) ∧
      0 < lpNorm (TauCeti.W1p.gradient ζW₁) ⊤ (volume.restrict (Set.Ioo 0 4)) ∧
      0 < lpNorm (TauCeti.W1p.gradient ζW₂) ⊤ (volume.restrict (Set.Ioo 0 4)) ∧
      0 < lpNorm (TauCeti.W1p.value bW₁ - TauCeti.W1p.value bW₂) 1
        (volume.restrict (Set.Ioo 0 4)) := by
  have hab : (0 : ℝ) < 4 := by norm_num
  obtain ⟨bW₁, qW₁, qtW₁, φW₁, ζW₁, hb₁, hbounds₁, hgrad₁, hsol₁⟩ :=
    exists_w1p_bernoulli (δ := 1 / 100) (by norm_num)
  obtain ⟨bW₂, qW₂, qtW₂, φW₂, ζW₂, hb₂, hbounds₂, hgrad₂, hsol₂⟩ :=
    exists_w1p_bernoulli (δ := 1 / 200) (by norm_num)
  refine ⟨bW₁, bW₂, qW₁, qW₂, qtW₁, qtW₂, φW₁, φW₂, ζW₁, ζW₂, hsol₁, hsol₂,
    fun x hx ↦ ⟨(hbounds₁ x hx).1, (hbounds₂ x hx).1, (hbounds₁ x hx).2, (hbounds₂ x hx).2⟩,
    hgrad₁, hgrad₂, ?_⟩
  rw [lpNorm_value_sub_eq_lpNorm_channelRep_sub hab]
  have hne : (channelRep hab bW₁ - channelRep hab bW₂) 2 ≠ 0 := by
    simp only [Pi.sub_apply, (hb₁ 2 (by norm_num)).1, (hb₂ 2 (by norm_num)).1, bernoulliBed_apply,
      bernoulliSurface_apply, (bernoulli_endpoint_values (1 / 100)).2.1,
      (bernoulli_endpoint_values (1 / 200)).2.1]
    norm_num
  exact lpNorm_one_pos_of_continuous_ne_zero
    ((continuous_channelRep hab bW₁).sub (continuous_channelRep hab bW₂)) (by norm_num) hne

/-- The two Bernoulli Sobolev measurement tuples `stabilityMeasurement` agree at the inlet `b(0)`
yet have distinct free-surface profiles `ζW₁ ≠ ζW₂`. -/
theorem stabilityMeasurement_bernoulli_pair_ne :
    ∃ (bW₁ bW₂ qW₁ qW₂ qtW₁ qtW₂ : TauCeti.W1p volume (channelOpens 0 4) 1)
      (ζW₁ ζW₂ : TauCeti.W1p volume (channelOpens 0 4) ⊤),
      (stabilityMeasurement (by norm_num : (0 : ℝ) < 4) bW₁ qW₁ qtW₁ ζW₁).1 =
        (stabilityMeasurement (by norm_num : (0 : ℝ) < 4) bW₂ qW₂ qtW₂ ζW₂).1 ∧
      stabilityMeasurement (by norm_num : (0 : ℝ) < 4) bW₁ qW₁ qtW₁ ζW₁ ≠
        stabilityMeasurement (by norm_num : (0 : ℝ) < 4) bW₂ qW₂ qtW₂ ζW₂ := by
  have hab : (0 : ℝ) < 4 := by norm_num
  obtain ⟨bW₁, qW₁, qtW₁, _, ζW₁, hrep₁, _, _, _⟩ :=
    exists_w1p_bernoulli (δ := 1 / 100) (by norm_num)
  obtain ⟨bW₂, qW₂, qtW₂, _, ζW₂, hrep₂, _, _, _⟩ :=
    exists_w1p_bernoulli (δ := 1 / 200) (by norm_num)
  refine ⟨bW₁, bW₂, qW₁, qW₂, qtW₁, qtW₂, ζW₁, ζW₂, ?_, ?_⟩
  · simp only [stabilityMeasurement_apply, ← channelRep_upstream]
    rw [(hrep₁ 0 (by norm_num)).1, (hrep₂ 0 (by norm_num)).1,
      (bernoulli_endpoint_values (1 / 100)).2.2.2.2.2.1,
      (bernoulli_endpoint_values (1 / 200)).2.2.2.2.2.1]
  · intro heq
    simp only [stabilityMeasurement_apply, Prod.mk.injEq] at heq
    have h2 : channelRep hab ζW₁ 2 = channelRep hab ζW₂ 2 := by rw [heq.2.1]
    rw [(hrep₁ 2 (by norm_num)).2, (hrep₂ 2 (by norm_num)).2, bernoulliSurface_apply,
      bernoulliSurface_apply, (bernoulli_endpoint_values (1 / 100)).2.1,
      (bernoulli_endpoint_values (1 / 200)).2.1] at h2
    norm_num at h2

/-! ### Smooth non-flat supercritical Bernoulli bump witness on `I = (0, 4)` -/

/-- Smooth supercritical water-depth profile `h(x) = 1 / 4 + (1 / 100) sin²(π x / 4)`. -/
def superDepth (x : ℝ) : ℝ := 1 / 4 + (1 / 100) * Real.sin (Real.pi * x / 4) ^ 2
@[simp, grind =] theorem superDepth_apply (x : ℝ) :
    superDepth x = 1 / 4 + (1 / 100) * Real.sin (Real.pi * x / 4) ^ 2 := by rfl

/-- Smooth supercritical horizontal velocity profile `u(x) = 1 / superDepth x`. -/
def superVel (x : ℝ) : ℝ := 1 / superDepth x
@[simp, grind =] theorem superVel_apply (x : ℝ) : superVel x = 1 / superDepth x := by rfl

/-- Smooth supercritical free-surface profile `ζ(x) = 33 / 4 - 1 / (2 superDepth x²)`. -/
def superSurface (x : ℝ) : ℝ := 33 / 4 - 1 / (2 * superDepth x ^ 2)
@[simp, grind =] theorem superSurface_apply (x : ℝ) :
    superSurface x = 33 / 4 - 1 / (2 * superDepth x ^ 2) := by rfl

/-- Smooth supercritical bed-topography profile `b(x) = superSurface x - superDepth x`. -/
def superBed (x : ℝ) : ℝ := superSurface x - superDepth x
@[simp, grind =] theorem superBed_apply (x : ℝ) :
    superBed x = superSurface x - superDepth x := by rfl

/-- Uniform depth bounds `1 / 4 ≤ superDepth x ≤ 26 / 100` across `x ∈ ℝ`. -/
theorem superDepth_bounds (x : ℝ) :
    1 / 4 ≤ superDepth x ∧ superDepth x ≤ 26 / 100 ∧ 0 < superDepth x := by
  rw [superDepth_apply]
  exact ⟨by linarith [sq_nonneg (Real.sin (Real.pi * x / 4))],
    by linarith [Real.sin_sq_le_one (Real.pi * x / 4)],
    by linarith [sq_nonneg (Real.sin (Real.pi * x / 4))]⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `superDepth`, `superVel`, `superSurface`, and `superBed`. -/
theorem contDiff_super_profiles :
    ContDiff ℝ ⊤ superDepth ∧ ContDiff ℝ ⊤ superVel ∧
      ContDiff ℝ ⊤ superSurface ∧ ContDiff ℝ ⊤ superBed := by
  have hd : ContDiff ℝ ⊤ superDepth :=
    contDiff_const.add (contDiff_const.mul contDiff_sin_sq_quarter)
  have hv : ContDiff ℝ ⊤ superVel :=
    contDiff_const.div hd fun x ↦ (superDepth_bounds x).2.2.ne'
  have hs : ContDiff ℝ ⊤ superSurface :=
    contDiff_const.sub (contDiff_const.div (contDiff_const.mul (hd.pow 2)) fun x ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (superDepth_bounds x).2.2.ne'))
  exact ⟨hd, hv, hs, hs.sub hd⟩

/-- Classical velocity-elevation Saint-Venant satisfaction on `(0, 10) × (0, 4)` for the
supercritical Bernoulli bump witness. -/
theorem isVelocitySurfaceSolution_super :
    IsVelocitySurfaceSolution 1 0 4 10 superBed
      (fun _ x ↦ superSurface x) (fun _ x ↦ superVel x) :=
  isVelocitySurfaceSolutionOn_zero_iff.mp
    (steady_bernoulli_isVelocitySurfaceSolutionOn
      (fun x ↦ (contDiff_super_profiles.1.differentiable (by decide)) x)
      (fun x ↦ (superDepth_bounds x).2.2))

private lemma sqrt_superDepth_lt_superVel (x : ℝ) :
    Real.sqrt (1 * superDepth x) < superVel x := by
  obtain ⟨_, hu, hpos⟩ := superDepth_bounds x
  have hsqrt : Real.sqrt (1 * superDepth x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hv : (100 : ℝ) / 26 ≤ superVel x := by
    rw [superVel_apply, div_le_div_iff₀ (by norm_num) hpos]; linarith
  linarith

/-- Global supercriticality `IsSupercriticalFlow 1 0 4 10` for the supercritical Bernoulli bump
witness. -/
theorem isSupercriticalFlow_super :
    IsSupercriticalFlow 1 0 4 10 (fun _ x ↦ superVel x) (fun _ x ↦ superDepth x) := by
  rw [isSupercriticalFlow_iff]; exact fun _ _ x _ ↦ sqrt_superDepth_lt_superVel x

/-- Pointwise supercritical Froude number `1 < froudeNumber 1 ... t x` across `(t, x) ∈ ℝ × ℝ`. -/
theorem froudeNumber_super_gt_one (t x : ℝ) :
    1 < froudeNumber 1 (fun _ y ↦ superVel y) (fun _ y ↦ superDepth y) t x :=
  (froudeNumber_gt_one_iff (g := 1) (u := fun _ y ↦ superVel y) (h := fun _ y ↦ superDepth y)
    zero_lt_one (superDepth_bounds x).2.2).mpr (sqrt_superDepth_lt_superVel x)

/-- Automatic discharge nondegeneracy on `(0, 10) × (0, 4)` deduced from `isSupercriticalFlow_super`
for unit discharge `subDischarge = 1`. -/
theorem hasDischargeNondegeneracy_super :
    HasDischargeNondegeneracy 0 4 10 subDischarge := by
  refine hasDischargeNondegeneracy_of_isSupercriticalFlow (g := 1) (ε := 1 / 4)
    (u := fun _ x ↦ superVel x) (h := fun _ x ↦ superDepth x) zero_lt_one (by norm_num)
    (by norm_num) (fun _ _ x _ ↦ (superDepth_bounds x).1) (fun _ _ x _ ↦ ?_)
    isSupercriticalFlow_super
  rw [subDischarge_apply, superVel_apply]
  exact (mul_one_div_cancel (superDepth_bounds x).2.2.ne').symm

/-- Strict non-flatness `deriv superBed 1 ≠ 0` of the supercritical Bernoulli bump bed profile. -/
theorem deriv_superBed_one_ne_zero : deriv superBed 1 ≠ 0 := by
  have hhd : HasDerivAt superDepth ((1 / 100) *
      ((Real.pi / 2) * Real.sin (Real.pi * 1 / 4) * Real.cos (Real.pi * 1 / 4))) 1 :=
    ((hasDerivAt_sin_sq_quarter 1).const_mul (1 / 100 : ℝ)).const_add (1 / 4 : ℝ)
  obtain ⟨_, hu, hpos⟩ := superDepth_bounds 1
  obtain ⟨_, _, hb⟩ := steady_bernoulli_hasDerivAt (E₀ := 33 / 4) hhd.differentiableAt hpos.ne'
  rw [show superBed = fun y ↦ (33 / 4 - 1 / (2 * (superDepth y) ^ 2)) - superDepth y from rfl,
    hb.deriv, hhd.deriv]
  have hcube_lt : (superDepth 1) ^ 3 < 1 :=
    lt_of_le_of_lt (pow_le_pow_left₀ hpos.le hu 3) (by norm_num)
  have hfac_pos : 0 < 1 / (superDepth 1) ^ 3 - 1 := by
    linarith [(one_lt_div (by positivity)).mpr hcube_lt]
  have hsc := sin_mul_cos_pi_div_four_pos
  exact (mul_pos hfac_pos (by positivity)).ne'

/-! ### Joint instantiation of Theorem 3.1, Remarks 3.1–3.2, Corollary 3.1, and Proposition 3.1 -/

/-- Joint intended-domain instantiation of Theorem 3.1, Remark 3.1, Remark 3.2, Corollary 3.1, and
Proposition 3.1 (with strictly positive `C₁, C₂, C₃, C₄ > 0` and `0 < ‖b₁ - b₂‖_{L¹(0, 4)}`) on
the smooth non-flat steady Bernoulli bump family (`δ₁ = 1 / 100`, `δ₂ = 1 / 200`). -/
theorem bernoulli_joint_main_theorems :
    (∀ x ∈ Set.Ioo (0 : ℝ) 4, (39 / 10 : ℝ) * ((1 / 10 : ℝ) / 2) ≤ subDischarge 10 x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 4,
      (1 / 10 : ℝ) / 2 ≤ subVel (1 / 100) 10 x ∧
        (39 / 10 : ℝ) * ((1 / 10 : ℝ) / 2) ≤ subDischarge 10 x) ∧
    (∃ V : Set ℝ, IsOpen V ∧ (10 : ℝ) ∈ V ∧ V ⊆ Set.Ioo 0 20 ∧
      ∀ t ∈ V, ∀ x ∈ Set.Ioo (0 : ℝ) 4, (1 : ℝ) / 2 ≤ subDischarge t x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 4, (39 / 10 : ℝ) * (1 / 10 : ℝ) ≤ subDischarge 10 x) ∧
    (∃ (bW₁ bW₂ qW₁ qW₂ qtW₁ qtW₂ φW₁ φW₂ : TauCeti.W1p volume (channelOpens 0 4) 1)
      (ζW₁ ζW₂ : TauCeti.W1p volume (channelOpens 0 4) ⊤),
      let hab : (0 : ℝ) < 4 := by norm_num
      0 < stabilityConstC1 0 4 1 ζW₁ ∧
      0 < stabilityConstC2 hab 1 1 bW₁ bW₂ ζW₁ ζW₂ ∧
      0 < stabilityConstC3 hab 1 1 bW₂ qW₁ qW₂ ζW₂ ∧
      0 < stabilityConstC4 hab 1 1 bW₂ qW₁ ζW₂ ∧
      0 < lpNorm (TauCeti.W1p.value bW₁ - TauCeti.W1p.value bW₂) 1
        (volume.restrict (Set.Ioo 0 4)) ∧
      lpNorm (TauCeti.W1p.value bW₁ - TauCeti.W1p.value bW₂) 1
        (volume.restrict (Set.Ioo 0 4)) ≤
        stabilityAmplificationPaper hab 1 1 bW₁ bW₂ ζW₁ ζW₂ *
            stabilityErrorTerm hab 1 1 bW₁ bW₂ qW₁ qW₂ qtW₁ qtW₂ ζW₁ ζW₂ +
          (1 / 1 ^ 2) *
            lpNorm (fun x ↦ channelRep hab (sobolevDepth 0 4 ζW₂ bW₂) x *
              (channelRep hab qW₁ x + channelRep hab qW₂ x)) ⊤
              (volume.restrict (Set.Ioo 0 4)) *
            lpNorm (TauCeti.W1p.value qW₁ - TauCeti.W1p.value qW₂) 1
              (volume.restrict (Set.Ioo 0 4)) +
          lpNorm (TauCeti.W1p.value ζW₁ - TauCeti.W1p.value ζW₂) 1
            (volume.restrict (Set.Ioo 0 4))) := by
  have hab : (0 : ℝ) < 4 := by norm_num
  have hδ : (1 / 100 : ℝ) ∈ Set.Ioo 0 (1 / 10) := by norm_num
  obtain ⟨hcu, hch, _, _⟩ := contDiff_uncurry_bernoulli hδ
  have hb_c1 : ContDiff ℝ 1 (bernoulliBed (1 / 100)) :=
    (contDiff_bernoulliBed hδ).of_le le_top
  have hζ_eq : ∀ s y, subSurface (1 / 100) s y =
      subDepth (1 / 100) s y + bernoulliBed (1 / 100) y :=
    fun _ _ ↦ by simp [bernoulliBed_apply]
  have hq_eq : ∀ s y, subDischarge s y = subDepth (1 / 100) s y * subVel (1 / 100) s y :=
    fun _ y ↦ by
      simp only [subDischarge_apply, subDepth_apply, subVel_apply, bernoulliVel_apply]
      exact (mul_one_div_cancel (bernoulliDepth_bounds_of_mem_Ioo hδ y).2.2.ne').symm
  let α : Unit → ℝ := fun _ ↦ 0
  let βp : Unit → ℝ := fun _ ↦ 2
  have hbounds : ∀ i : Unit, 0 ≤ α i ∧ α i ≤ βp i ∧ βp i ≤ 4 := fun _ ↦ by dsimp [α, βp]; norm_num
  have hdisj : Pairwise (Disjoint on fun i : Unit ↦ Set.Ioo (α i) (βp i)) :=
    fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _))
  have hunion : (⋃ i : Unit, Set.Ioo (α i) (βp i)) =
      posSlopeSet 0 4 (bernoulliBed (1 / 100)) := by
    dsimp [α, βp]
    rw [iUnion_const, posSlopeSet_bernoulliBed hδ]
  have htsum : (∑' i : Unit, (bernoulliBed (1 / 100) (βp i) - bernoulliBed (1 / 100) (α i))) =
      posBottomVariation 0 4 (bernoulliBed (1 / 100)) :=
    (posBottomVariation_eq_tsum_of_openInterval_partition hb_c1.continuous.continuousOn
      (fun x _ ↦ (hb_c1.differentiable one_ne_zero) x)
      (integrableOn_deriv_posSlopeSet_of_continuousOn (hb_c1.continuous_deriv le_rfl).continuousOn)
      hbounds hdisj hunion).2.symm
  have hthm31 := subcritical_discharge_lower_bound (t := 10) hab zero_lt_one
    (by norm_num : (0 : ℝ) < 39 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (isVelocitySurfaceSolution_bernoulli hδ) hζ_eq hq_eq
    (fun _ _ y _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ y).1)
    (hcu.contDiffOn.of_le le_top) (hch.contDiffOn.of_le le_top)
    hcu.continuous.continuousOn hch.continuous.continuousOn
    hb_c1.continuous.continuousOn (hb_c1.continuous_deriv le_rfl).continuousOn
    (isStronglySubcritical_bernoulli hδ) hbounds hdisj hunion (by norm_num)
    (fun s _ τ _ ↦ by rw [htsum]; exact bernoulli_subcritical_bottom_condition s τ)
  have hrem32 := subcritical_discharge_lower_bound_shifted (t := 10) hab zero_lt_one
    (by norm_num : (0 : ℝ) < 39 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (isVelocitySurfaceSolutionOn_bernoulli hδ 1 20) hζ_eq hq_eq
    (fun _ _ y _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ y).1)
    (hcu.contDiffOn.of_le le_top) (hch.contDiffOn.of_le le_top)
    hcu.continuous.continuousOn hch.continuous.continuousOn
    hb_c1.continuous.continuousOn (hb_c1.continuous_deriv le_rfl).continuousOn
    (isStronglySubcriticalOn_bernoulli hδ 1 20) hbounds hdisj hunion (by norm_num)
    (fun s _ τ _ ↦ by rw [htsum]; exact bernoulli_subcritical_bottom_condition s τ)
  obtain ⟨V, hV_open, h10V, hV_sub, _, hV_q⟩ :=
    exists_open_time_neighborhood_positive_discharge (q := subDischarge) hab continuousOn_const
      (by norm_num : (10 : ℝ) ∈ Set.Ioo 0 20) zero_lt_one (fun _ _ ↦ le_rfl)
  have hspd : HasRightCharSpeedLowerBound 1 0 4 20 2 (subVel (1 / 100)) (subDepth (1 / 100)) :=
    hasRightCharSpeedLowerBound_iff.mpr
      (hasRightCharSpeedLowerBoundOn_iff.mp
        (isStronglySubcriticalOn_bernoulli hδ 0 20).hasRightCharSpeedLowerBoundOn)
  have hcor31 := transcritical_discharge_lower_bound (t := 10) hab zero_lt_one
    (by norm_num : (0 : ℝ) < 39 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (isVelocitySurfaceSolution_bernoulli hδ) hζ_eq hq_eq
    (fun _ _ y _ ↦ (bernoulliDepth_bounds_of_mem_Ioo hδ y).1)
    (bddAbove_and_sSup_subDepth (by norm_num) (by norm_num : (0 : ℝ) < 20)).1
    (hcu.contDiffOn.of_le le_top) (hch.contDiffOn.of_le le_top)
    hcu.continuous.continuousOn hch.continuous.continuousOn
    hb_c1.continuous.continuousOn (hb_c1.continuous_deriv le_rfl).continuousOn
    hspd hbounds hdisj hunion (by norm_num)
    (fun s _ ↦ by
      rw [htsum]
      exact bernoulli_transcritical_bottom_condition (by norm_num : (0 : ℝ) < 20) s)
  obtain ⟨bW₁, bW₂, qW₁, qW₂, qtW₁, qtW₂, φW₁, φW₂, ζW₁, ζW₂,
    hsol₁, hsol₂, hhq, hgrad₁, hgrad₂, hb_pos⟩ := exists_w1p_bernoulli_pair
  obtain ⟨hC₁, hC₂, _, hC₄, hC₃_iff, hstab, _⟩ :=
    proposition_stability hab zero_lt_one (by norm_num : (0 : ℝ) < 39 / 10) zero_lt_one
      hsol₁ hsol₂ (fun x hx ↦ (hhq x hx).1) (fun x hx ↦ (hhq x hx).2.1)
      (fun x hx ↦ (hhq x hx).2.2.1) (fun x hx ↦ (hhq x hx).2.2.2) hgrad₁
  exact ⟨hthm31, hrem32, ⟨V, hV_open, h10V, hV_sub, hV_q⟩, hcor31,
    ⟨bW₁, bW₂, qW₁, qW₂, qtW₁, qtW₂, φW₁, φW₂, ζW₁, ζW₂,
      hC₁, hC₂, hC₃_iff.mp hgrad₂, hC₄, hb_pos, hstab⟩⟩

end Papers.arxiv_2510_03505
