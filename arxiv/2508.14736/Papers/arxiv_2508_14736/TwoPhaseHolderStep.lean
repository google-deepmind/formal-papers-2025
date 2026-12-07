module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2508_14736.EnergySetup

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2508_14736.AffineScaling
import Papers.arxiv_2508_14736.AffineTranslation
import Papers.arxiv_2508_14736.CampanatoDecay
import Papers.arxiv_2508_14736.HarmonicDecay
import Papers.arxiv_2508_14736.HarmonicReplacement
import Papers.arxiv_2508_14736.L2ToLInfty

/-!
# Single-Step Harmonic Approximation and Dyadic Constant Decay

This module formalizes the single-step harmonic replacement approximation and inductive dyadic
iteration (`\eqref{integral decay}`) inside the proof of Proposition 3.1
(`\label{interior holder regularity}`) in Section 3 of *Borderline regularity in singular free
boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`, lines 318–366), under standard Lean
axioms.

Given a local minimizer `u ∈ W^{1,2}(B_1(0))` of `dirichletPotentialEnergy σ` in the normalized
smallness regime `⨍_{B_1(0)} u² ≤ 1` and `|σ(x, t)| ≤ δ`, we establish:
1. **Affine pullback helpers** (`ae_affineMap_open`, `setAverage_ball_affineMap`,
   `setAverage_const_mul_congr`, `measurable_uncurry_scale0`) for transporting almost-everywhere
   identities, ball averages, and joint measurability across `x ↦ x₀ + a • x`.
2. **Single-step constant approximation** (`exists_const_approx_step`): rescaling `B_{1/2}(0)` to
   `B_1(0)`, comparing against the harmonic replacement, applying the ball Poincaré inequality, and
   combining with interior harmonic oscillation yields `a₁ = h(0)` satisfying `|a₁| ≤ M₀` and
   `⨍_{B_r(0)} (u - a₁)² ≤ r^{2α}`.
3. **Inductive dyadic iteration** (`exists_dyadic_const_approx`): iterating the single-step
   estimate via `rescaleW1p` and `affineW1p` constructs a Cauchy sequence `a : ℕ → ℝ` (`a 0 = 0`)
   such that `⨍_{B_{r^k}(0)} (u - a_k)² ≤ (r^k)^{2α}` and `|a_{k+1} - a_k| ≤ M₀ (r^k)^α`.

## Source correspondence

* `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`), Section 3, proof of
  Proposition 3.1 (`\label{interior holder regularity}`, lines 318–366) and `\eqref{integral
  decay}`: `exists_const_approx_step`, `exists_dyadic_const_approx`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Affine Pullback Helpers for Measures and Ball Averages -/

section Helpers

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- Pulling back an almost-everywhere property on an open set `V` along `x ↦ x₀ + a • x` (`a > 0`)
mapping an open set `U` into `V`. -/
theorem ae_affineMap_open (x₀ : Euc) {a : ℝ} (ha : 0 < a) {U V : Opens Euc}
    (hmap : MapsTo (fun x ↦ x₀ + a • x) (U : Set Euc) (V : Set Euc))
    {P : Euc → Prop} (hP : ∀ᵐ y ∂volume.restrict (V : Set Euc), P y) :
    ∀ᵐ x ∂volume.restrict (U : Set Euc), P (x₀ + a • x) :=
  ae_comp_of_map_absolutelyContinuous
    ((differentiableOn_affineMap x₀ a (U : Set Euc)).continuousOn.aemeasurable
      U.isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen
        (differentiableOn_affineMap x₀ a (U : Set Euc)) (injective_affineMap x₀ ha).injOn
        hmap (pow_pos ha (n + 1))
        (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))])))
    hP

private lemma image_affineMap_ball_radius (x₀ : Euc) {a r : ℝ} (ha : 0 < a) :
    (fun x : Euc ↦ x₀ + a • x) '' Metric.ball (0 : Euc) r = Metric.ball x₀ (a * r) := by
  ext z; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [sub_zero] at hx; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left hx ha
  · intro hz
    refine ⟨a⁻¹ • (z - x₀), ?_, by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]⟩
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    exact (inv_mul_lt_iff₀ ha).2 hz

private lemma setIntegral_ball_affineMap (x₀ : Euc) {a r : ℝ} (ha : 0 < a) (g : Euc → ℝ) :
    (∫ y in Metric.ball x₀ (a * r), g y) =
      a ^ (n + 1) * ∫ x in Metric.ball (0 : Euc) r, g (x₀ + a • x) := by
  rw [← image_affineMap_ball_radius x₀ ha,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (f := fun x ↦ x₀ + a • x) (f' := fun _ ↦ a • ContinuousLinearMap.id ℝ Euc)
      (fun x _ ↦ (hasFDerivAt_affineMap x₀ a x).hasFDerivWithinAt)
      (injective_affineMap x₀ ha).injOn g]
  have hdet : |(a • ContinuousLinearMap.id ℝ Euc).det| = a ^ (n + 1) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos ha (n + 1))]
  simp only [hdet, smul_eq_mul, integral_const_mul]

/-- Scale invariance of ball averages under `x ↦ x₀ + a • x` (`a > 0`, `r > 0`). -/
theorem setAverage_ball_affineMap (x₀ : Euc) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (g : Euc → ℝ) :
    (⨍ y in Metric.ball x₀ (a * r), g y) = ⨍ x in Metric.ball (0 : Euc) r, g (x₀ + a • x) := by
  have hω : 0 < volume.real (Metric.ball (0 : Euc) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, setIntegral_ball_affineMap x₀ ha g,
    (volume : Measure Euc).addHaar_real_ball_of_pos x₀ (mul_pos ha hr),
    (volume : Measure Euc).addHaar_real_ball_of_pos 0 hr, finrank_euclideanSpace_fin, mul_pow]
  have ha_ne : a ^ (n + 1) ≠ 0 := (pow_pos ha (n + 1)).ne'
  have hr_ne : r ^ (n + 1) ≠ 0 := (pow_pos hr (n + 1)).ne'
  have hω_ne : volume.real (Metric.ball (0 : Euc) 1) ≠ 0 := hω.ne'
  field_simp

/-- Factoring out a constant scalar multiple from a set average under almost-everywhere equality. -/
theorem setAverage_const_mul_congr {s : Set Euc} {f g : Euc → ℝ} (c : ℝ)
    (h : ∀ᵐ x ∂volume.restrict s, f x = c * g x) :
    (⨍ x in s, f x) = c * ⨍ x in s, g x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_congr_ae h,
    integral_const_mul]
  ring

/-- Joint measurability of a spatially and amplitude rescaled potential `k * σ(x₀ + a • x, b * t)`.
-/
theorem measurable_uncurry_scale0 {σ : Euc → ℝ → ℝ} (hσ : Measurable (Function.uncurry σ))
    (x₀ : Euc) (k a b : ℝ) :
    Measurable (Function.uncurry fun x t ↦ k * σ (x₀ + a • x) (b * t)) :=
  measurable_const.mul <| hσ.comp <|
    (measurable_const.add (measurable_fst.const_smul a)).prodMk
      (measurable_const.mul measurable_snd)

private lemma measurable_uncurry_rescaled {σ : Euc → ℝ → ℝ} (hσ : Measurable (Function.uncurry σ))
    (x₀ p : Euc) (k a b c : ℝ) :
    Measurable (Function.uncurry fun x t ↦ k * σ (x₀ + a • x) (b * t + (c + ⟪p, x₀ + a • x⟫_ℝ))) :=
  have haff : Measurable (fun q : Euc × ℝ ↦ x₀ + a • q.1) :=
    measurable_const.add (measurable_fst.const_smul a)
  measurable_const.mul <| hσ.comp <| haff.prodMk
    ((measurable_const.mul measurable_snd).add
      (measurable_const.add ((innerSL ℝ p).continuous.measurable.comp haff)))

end Helpers

/-! ### 2. Single-Step Constant Approximation -/

section StepApprox

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Single-step harmonic constant approximation** in the normalized smallness regime: for every
`α < 1`, there exist universal constants `r ∈ (0, 1/4]`, `δ ∈ (0, 1]`, and `M₀ > 0` depending
only on `n` and `α` such that if `u ∈ W^{1,2}(B_1(0))` is a local energy minimizer of `σ` with
`|σ(x, t)| ≤ δ` and `⨍_{B_1(0)} u² ≤ 1`, then there exists `a₁ ∈ ℝ` with `|a₁| ≤ M₀` and
`⨍_{B_r(0)} (u - a₁)² ≤ r^{2α}`. -/
theorem exists_const_approx_step {α : ℝ} (hα1 : α < 1) :
    ∃ r δ M₀ : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < M₀ ∧
      ∀ {σ : Euc → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (⨍ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ 1 →
          ∃ a₁ : ℝ, |a₁| ≤ M₀ ∧
            (⨍ y in Metric.ball (0 : Euc) r, (W1p.value u y - a₁) ^ 2) ≤ r ^ (2 * α) := by
  have hω : 0 < volume.real (Metric.ball (0 : Euc) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  let ω : ℝ := volume.real (Metric.ball (0 : Euc) 1)
  obtain ⟨C_inf, hC_inf, hLinf⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  obtain ⟨C_h, hC_h, hHarm⟩ := exists_harmonic_sub_zero_sq_le (n := n)
  let M₀ : ℝ := C_inf * (√ω + 1)
  have hM₀ : 0 < M₀ := by positivity
  let K₁ : ℝ := 8 * C_h * M₀ ^ 2 / ω
  have hK₁ : 0 < K₁ := by positivity
  have h2α : 0 < 2 - 2 * α := by linarith
  let r : ℝ := min (1 / 4) ((2 * K₁ + 1)⁻¹ ^ ((2 - 2 * α)⁻¹))
  have hr0 : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hr_K₁ : K₁ * r ^ 2 ≤ (1 / 2 : ℝ) * r ^ (2 * α) := by
    have hrpow_le : r ^ (2 - 2 * α) ≤ (2 * K₁ + 1)⁻¹ := by
      calc r ^ (2 - 2 * α)
          ≤ ((2 * K₁ + 1)⁻¹ ^ ((2 - 2 * α)⁻¹)) ^ (2 - 2 * α) :=
            Real.rpow_le_rpow hr0.le (min_le_right _ _) h2α.le
        _ = (2 * K₁ + 1)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h2α.ne', Real.rpow_one]
    have hK₁_inv : K₁ * (2 * K₁ + 1)⁻¹ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ), ← mul_assoc]
      exact (mul_inv_le_iff₀ (by positivity)).2 (by linarith)
    have hr_split : r ^ (2 : ℕ) = r ^ (2 - 2 * α) * r ^ (2 * α) := by
      rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_two]
    calc K₁ * r ^ 2 = K₁ * r ^ (2 - 2 * α) * r ^ (2 * α) := by rw [hr_split]; ring
      _ ≤ K₁ * (2 * K₁ + 1)⁻¹ * r ^ (2 * α) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le hK₁.le) (Real.rpow_nonneg hr0.le _)
      _ ≤ (1 / 2 : ℝ) * r ^ (2 * α) :=
          mul_le_mul_of_nonneg_right hK₁_inv (Real.rpow_nonneg hr0.le _)
  let K₂ : ℝ := 32 / (2 * r) ^ (n + 1)
  have hK₂ : 0 < K₂ := by positivity
  let δ : ℝ := min 1 (r ^ (2 * α) / (2 * K₂))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (Real.rpow_pos_of_pos hr0 _) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_K₂ : K₂ * δ ≤ (1 / 2 : ℝ) * r ^ (2 * α) := by
    calc K₂ * δ ≤ K₂ * (r ^ (2 * α) / (2 * K₂)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK₂.le
      _ = (1 / 2 : ℝ) * r ^ (2 * α) := by field_simp
  refine ⟨r, δ, M₀, hr0, hr4, hδ0, hδ1, hM₀, ?_⟩
  intro σ hσ_meas hσ_bdd u hu hL2
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ballOpen (0 : Euc) 1 : Set Euc)) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hint_u2 : ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 ≤ ω := by
    rw [setAverage_eq, smul_eq_mul] at hL2
    have h1 := (inv_mul_le_iff₀ hω).1 hL2
    linarith
  have hu_half_bdd_orig :
      ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) (1 / 2)), |W1p.value u y| ≤ M₀ := by
    have h1 : √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ √ω :=
      Real.sqrt_le_sqrt hint_u2
    have h2 : √δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ1
    filter_upwards [hLinf hσ_meas hσ_bdd hδ0.le hu] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_inf.le)
  -- Rescale `u` from `B_{1/2}(0)` to `B_1(0)`.
  have hball_half : ballOpen (0 : Euc) (1 / 2) ≤ ballOpen (0 : Euc) 1 :=
    ballOpen_mono (by norm_num)
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  let u_half : W1p volume (ballOpen (0 : Euc) 1) 2 :=
    rescaleW1p (0 : Euc) hhalf_pos one_pos (W1p.restrictL hball_half u)
  let σ_half : Euc → ℝ → ℝ :=
    fun x t ↦ ((1 / 2 : ℝ) / 1) ^ 2 * σ ((0 : Euc) + (1 / 2 : ℝ) • x) (1 * t)
  have hu_half_min : IsLocalEnergyMinimizer σ_half u_half :=
    isLocalEnergyMinimizer_rescaleW1p_restrictL (0 : Euc) hhalf_pos one_pos hball_half hu
  have hσ_half_meas : Measurable (Function.uncurry σ_half) :=
    measurable_uncurry_scale0 hσ_meas 0 (((1 / 2 : ℝ) / 1) ^ 2) (1 / 2) 1
  have hσ_half_bdd : ∀ x t, |σ_half x t| ≤ δ := fun x t ↦ by
    dsimp only [σ_half]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := hσ_bdd ((0 : Euc) + (1 / 2 : ℝ) • x) (1 * t); nlinarith
  have hu_half_val : W1p.value u_half =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)]
      fun x ↦ W1p.value u ((0 : Euc) + (1 / 2 : ℝ) • x) := by
    filter_upwards [value_rescaleW1p_ae (0 : Euc) hhalf_pos one_pos (W1p.restrictL hball_half u),
      ae_affineMap_open (0 : Euc) hhalf_pos (mapsTo_affineMap_ball (0 : Euc) hhalf_pos)
        (W1p.value_restrictL_ae hball_half u)] with x hx1 hx2
    rw [hx1, hx2, div_one]
  have hu_half_abs :
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), |W1p.value u_half x| ≤ M₀ := by
    filter_upwards [hu_half_val, ae_affineMap_open (0 : Euc) hhalf_pos
      (mapsTo_affineMap_ball (0 : Euc) hhalf_pos) hu_half_bdd_orig] with x hx1 hx2
    rwa [hx1]
  -- Harmonic replacement `h` of `u_half` on `B_1(0)` and classical representative `hRep`.
  obtain ⟨h, hh⟩ := exists_isHarmonicReplacement_of_subset_ball
    (Omega := ballOpen (0 : Euc) 1) (subset_rfl : Metric.ball (0 : Euc) 1 ⊆ Metric.ball 0 1) u_half
  obtain ⟨hRep, hhRep, hh_ae⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hhRep_bdd : ∀ x ∈ Metric.ball (0 : Euc) 1, |hRep x| ≤ M₀ :=
    hh.abs_le_const_of_harmonicOnNhd subset_rfl hM₀.le hu_half_abs hhRep hh_ae
  have ha₁_bdd : |hRep 0| ≤ M₀ := hhRep_bdd 0 (Metric.mem_ball_self one_pos)
  -- Energy comparison + Pythagorean identity + ball Poincaré inequality on `B_1(0)`.
  have hsub_hu : h - u_half ∈ w1p0Submodule volume (ballOpen (0 : Euc) 1) 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume (ballOpen (0 : Euc) 1) 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    rwa [neg_sub] at hneg
  have hint_pot_u : IntegrableOn (fun x ↦ σ_half x (W1p.value u_half x))
      (Metric.ball (0 : Euc) 1) volume :=
    integrableOn_potential_of_bound hσ_half_meas hσ_half_bdd (volume_ballOpen_ne_top 0 1) u_half
  have hint_pot_h : IntegrableOn (fun x ↦ σ_half x (W1p.value h x))
      (Metric.ball (0 : Euc) 1) volume :=
    integrableOn_potential_of_bound hσ_half_meas hσ_half_bdd (volume_ballOpen_ne_top 0 1) h
  have henergy_le := (dirichletPotentialEnergy_le_iff_integral hint_pot_u hint_pot_h).1
    ((isEnergyMinimizer_iff _ _).1 hu_half_min.isEnergyMinimizer h hsub_hu)
  have hpyth := hh.setIntegral_norm_gradient_sub_sq_eq
  have hpot_h_le : ∫ x in Metric.ball (0 : Euc) 1, σ_half x (W1p.value h x) ≤ ω * δ := by
    have hle := setIntegral_mono_on hint_pot_h (integrable_const δ) measurableSet_ball
      fun x _ ↦ (le_abs_self _).trans (hσ_half_bdd x (W1p.value h x))
    simpa [ω, setIntegral_const, smul_eq_mul] using hle
  have hpot_u_ge : -(ω * δ) ≤ ∫ x in Metric.ball (0 : Euc) 1, σ_half x (W1p.value u_half x) := by
    have hle := setIntegral_mono_on (integrable_const (-δ)) hint_pot_u measurableSet_ball
      fun x _ ↦ neg_le_of_abs_le (hσ_half_bdd x (W1p.value u_half x))
    simpa [ω, setIntegral_const, smul_eq_mul] using hle
  have hgrad_diff_le :
      ∫ x in Metric.ball (0 : Euc) 1, ‖W1p.gradient u_half x - W1p.gradient h x‖ ^ 2 ≤
        4 * ω * δ := by
    simp only [coe_ballOpen] at henergy_le hpyth; linarith
  have hval_diff_le :
      ∫ x in Metric.ball (0 : Euc) 1, (W1p.value u_half x - hRep x) ^ 2 ≤ 16 * ω * δ := by
    have hpoinc := setIntegral_value_sub_sq_le_of_sub_mem_w1p0
      (x₀ := (0 : Euc)) (R := 1) hh.sub_mem_w1p0Submodule
    have hcongr : ∫ x in Metric.ball (0 : Euc) 1, (W1p.value u_half x - hRep x) ^ 2 =
        ∫ x in Metric.ball (0 : Euc) 1, (W1p.value u_half x - W1p.value h x) ^ 2 :=
      integral_congr_ae (hh_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]; norm_num at hpoinc
    exact hpoinc.trans ((mul_le_mul_of_nonneg_left hgrad_diff_le (by norm_num)).trans_eq (by ring))
  -- Combine Poincaré error with harmonic oscillation on `B_{2r}(0)` and rescale back to `B_r(0)`.
  let ρ : ℝ := 2 * r
  have hρ0 : 0 < ρ := by positivity
  have hρ_half : ρ ≤ 1 / 2 := by dsimp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hharm_ρ := hHarm hhRep hM₀.le hhRep_bdd hρ0 hρ_half
  have hint_diff_B1 : IntegrableOn (fun x ↦ (W1p.value u_half x - hRep x) ^ 2)
      (Metric.ball (0 : Euc) 1) volume := by
    refine (Lp.memLp (W1p.value (u_half - h))).integrable_sq.congr ?_
    filter_upwards [W1p.value_sub_ae u_half h, hh_ae] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hval_diff_ρ : ∫ x in Metric.ball (0 : Euc) ρ, (W1p.value u_half x - hRep x) ^ 2 ≤
      16 * ω * δ :=
    (setIntegral_mono_set hint_diff_B1 (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Metric.ball_subset_ball hρ1).eventuallySubset).trans hval_diff_le
  have hint_harm_ρ : IntegrableOn (fun x ↦ (hRep x - hRep 0) ^ 2)
      (Metric.ball (0 : Euc) ρ) volume := by
    have hcb : Metric.closedBall (0 : Euc) ρ ⊆ Metric.ball (0 : Euc) 1 :=
      Metric.closedBall_subset_ball (by linarith)
    exact (((hhRep.continuousOn.mono hcb).sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
  have hint_u_a1_ρ : IntegrableOn (fun x ↦ (W1p.value u_half x - hRep 0) ^ 2)
      (Metric.ball (0 : Euc) ρ) volume :=
    IntegrableOn.mono_set ((Lp.memLp (W1p.value u_half)).sub (memLp_const (hRep 0))).integrable_sq
      (Metric.ball_subset_ball hρ1)
  have hcomb_int : ∫ x in Metric.ball (0 : Euc) ρ, (W1p.value u_half x - hRep 0) ^ 2 ≤
      32 * ω * δ + 2 * C_h * M₀ ^ 2 * ρ ^ (n + 1 + 2) := by
    have h1 : IntegrableOn (fun x ↦ 2 * (W1p.value u_half x - hRep x) ^ 2)
        (Metric.ball (0 : Euc) ρ) volume :=
      (hint_diff_B1.mono_set (Metric.ball_subset_ball hρ1)).const_mul 2
    have h2 : IntegrableOn (fun x ↦ 2 * (hRep x - hRep 0) ^ 2)
        (Metric.ball (0 : Euc) ρ) volume :=
      hint_harm_ρ.const_mul 2
    have h12 : IntegrableOn
        (fun x ↦ 2 * (W1p.value u_half x - hRep x) ^ 2 + 2 * (hRep x - hRep 0) ^ 2)
        (Metric.ball (0 : Euc) ρ) volume := h1.add h2
    have hmono := setIntegral_mono_on hint_u_a1_ρ h12 measurableSet_ball fun x _ ↦ by
      nlinarith [sq_nonneg ((W1p.value u_half x - hRep x) - (hRep x - hRep 0))]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hmono
    linarith
  have havg_ρ : (⨍ x in Metric.ball (0 : Euc) ρ, (W1p.value u_half x - hRep 0) ^ 2) ≤
      K₂ * δ + K₁ * r ^ 2 := by
    rw [setAverage_eq, smul_eq_mul, (volume : Measure Euc).addHaar_real_ball_of_pos 0 hρ0,
      finrank_euclideanSpace_fin]
    calc (ρ ^ (n + 1) * ω)⁻¹ * ∫ x in Metric.ball (0 : Euc) ρ, (W1p.value u_half x - hRep 0) ^ 2
        ≤ (ρ ^ (n + 1) * ω)⁻¹ * (32 * ω * δ + 2 * C_h * M₀ ^ 2 * ρ ^ (n + 1 + 2)) :=
          mul_le_mul_of_nonneg_left hcomb_int (by positivity)
      _ = K₂ * δ + K₁ * r ^ 2 := by
          dsimp only [K₁, K₂, ρ]
          have hr_ne : (2 * r) ^ (n + 1) ≠ 0 := (pow_pos hρ0 (n + 1)).ne'
          have hω_ne : ω ≠ 0 := hω.ne'
          rw [pow_add]; field_simp; ring
  refine ⟨hRep 0, ha₁_bdd, ?_⟩
  have hball_eq : Metric.ball (0 : Euc) r = Metric.ball (0 : Euc) ((1 / 2 : ℝ) * ρ) :=
    congrArg (Metric.ball (0 : Euc)) (by dsimp only [ρ]; ring)
  rw [hball_eq, setAverage_ball_affineMap (0 : Euc) hhalf_pos hρ0]
  have hcongr_avg :
      (⨍ x in Metric.ball (0 : Euc) ρ,
          (W1p.value u ((0 : Euc) + (1 / 2 : ℝ) • x) - hRep 0) ^ 2) =
        ⨍ x in Metric.ball (0 : Euc) ρ, (W1p.value u_half x - hRep 0) ^ 2 :=
    average_congr <| (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1)
      hu_half_val).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  rw [hcongr_avg]; linarith

end StepApprox

/-! ### 3. Inductive Dyadic Iteration -/

section DyadicIteration

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma exists_dyadic_step {α r δ M₀ : ℝ} (hα1 : α ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hstep : ∀ {σ : Euc → ℝ → ℝ}, Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ) →
      ∀ {w : W1p volume (ballOpen (0 : Euc) 1) 2}, IsLocalEnergyMinimizer σ w →
        (⨍ y in Metric.ball (0 : Euc) 1, W1p.value w y ^ 2) ≤ 1 →
        ∃ a₁ : ℝ, |a₁| ≤ M₀ ∧
          (⨍ y in Metric.ball (0 : Euc) r, (W1p.value w y - a₁) ^ 2) ≤ r ^ (2 * α))
    {σ : Euc → ℝ → ℝ} (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ δ)
    {u : W1p volume (ballOpen (0 : Euc) 1) 2} (hu : IsLocalEnergyMinimizer σ u) (k : ℕ) {c : ℝ}
    (hc : (⨍ y in Metric.ball (0 : Euc) (r ^ k), (W1p.value u y - c) ^ 2) ≤ (r ^ k) ^ (2 * α)) :
    ∃ c' : ℝ,
      (⨍ y in Metric.ball (0 : Euc) (r ^ (k + 1)),
        (W1p.value u y - c') ^ 2) ≤ (r ^ (k + 1)) ^ (2 * α) ∧
      |c' - c| ≤ M₀ * (r ^ k) ^ α := by
  let rk : ℝ := r ^ k
  have hrk_pos : 0 < rk := pow_pos hr0 k
  have hrk_le1 : rk ≤ 1 := pow_le_one₀ hr0.le hr1
  let bk : ℝ := rk ^ α
  have hbk_pos : 0 < bk := Real.rpow_pos_of_pos hrk_pos α
  have hbk_sq : bk ^ 2 = rk ^ (2 * α) := by
    dsimp only [bk]; rw [← Real.rpow_natCast (rk ^ α) 2, ← Real.rpow_mul hrk_pos.le, mul_comm α]
    norm_num
  have hball_k : ballOpen (0 : Euc) rk ≤ ballOpen (0 : Euc) 1 := ballOpen_mono hrk_le1
  let wk : W1p volume (ballOpen (0 : Euc) 1) 2 := rescaleW1p (0 : Euc) hrk_pos hbk_pos
    (W1p.restrictL hball_k u - affineW1p (ballOpen (0 : Euc) rk) (isBounded_ballOpen 0 rk) c 0)
  let σk : Euc → ℝ → ℝ := fun x t ↦
    (rk / bk) ^ 2 * σ ((0 : Euc) + rk • x) (bk * t + (c + ⟪(0 : Euc), (0 : Euc) + rk • x⟫_ℝ))
  have hwk_min : IsLocalEnergyMinimizer σk wk :=
    isLocalEnergyMinimizer_affineSubRescale_restrictL (0 : Euc) hrk_pos hbk_pos hball_k
      hσ_meas hσ_bdd c 0 hu
  have hσk_meas : Measurable (Function.uncurry σk) :=
    measurable_uncurry_rescaled hσ_meas 0 0 ((rk / bk) ^ 2) rk bk c
  have hσk_bdd : ∀ x t, |σk x t| ≤ δ := fun x t ↦ by
    have hrk_le_bk : rk ≤ bk := by
      simpa only [Real.rpow_one, bk] using Real.rpow_le_rpow_of_exponent_ge hrk_pos hrk_le1 hα1
    have hdiv_le : rk / bk ≤ 1 := (div_le_one hbk_pos).2 hrk_le_bk
    have hdiv_nn : 0 ≤ rk / bk := div_nonneg hrk_pos.le hbk_pos.le
    dsimp only [σk]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans (hσ_bdd _ _)
  have hwk_val : W1p.value wk =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)]
      fun x ↦ (W1p.value u ((0 : Euc) + rk • x) - c) / bk := by
    have hdiff_ae : W1p.value (W1p.restrictL hball_k u -
          affineW1p (ballOpen (0 : Euc) rk) (isBounded_ballOpen 0 rk) c 0)
        =ᵐ[volume.restrict (Metric.ball (0 : Euc) rk)] fun y ↦ W1p.value u y - c := by
      filter_upwards [W1p.value_sub_ae (W1p.restrictL hball_k u)
          (affineW1p (ballOpen (0 : Euc) rk) (isBounded_ballOpen 0 rk) c 0),
        W1p.value_restrictL_ae hball_k u,
        value_affineW1p_ae (ballOpen (0 : Euc) rk) (isBounded_ballOpen 0 rk) c 0]
        with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, inner_zero_left, add_zero]
    filter_upwards [value_rescaleW1p_ae (0 : Euc) hrk_pos hbk_pos _,
      ae_affineMap_open (0 : Euc) hrk_pos (mapsTo_affineMap_ball (0 : Euc) hrk_pos) hdiff_ae]
      with x hx1 hx2
    rw [hx1, hx2]
  have hwk_L2 : (⨍ x in Metric.ball (0 : Euc) 1, W1p.value wk x ^ 2) ≤ 1 := by
    have hcongr := setAverage_const_mul_congr (s := Metric.ball (0 : Euc) 1)
      (f := fun x ↦ W1p.value wk x ^ 2)
      (g := fun x ↦ (W1p.value u ((0 : Euc) + rk • x) - c) ^ 2) (bk⁻¹ ^ 2)
      (hwk_val.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, div_eq_inv_mul, mul_pow])
    rw [hcongr,
      ← setAverage_ball_affineMap (0 : Euc) hrk_pos one_pos (fun y ↦ (W1p.value u y - c) ^ 2),
      mul_one]
    calc bk⁻¹ ^ 2 * ⨍ y in Metric.ball (0 : Euc) rk, (W1p.value u y - c) ^ 2
        ≤ bk⁻¹ ^ 2 * rk ^ (2 * α) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = bk⁻¹ ^ 2 * bk ^ 2 := by rw [hbk_sq]
      _ = 1 := by field_simp [hbk_pos.ne']
  obtain ⟨a_bar, ha_bar_bdd, ha_bar_avg⟩ := hstep hσk_meas hσk_bdd hwk_min hwk_L2
  refine ⟨c + bk * a_bar, ?_, ?_⟩
  · rw [pow_succ]
    change (⨍ y in Metric.ball (0 : Euc) (rk * r), (W1p.value u y - (c + bk * a_bar)) ^ 2) ≤
      (rk * r) ^ (2 * α)
    rw [setAverage_ball_affineMap (0 : Euc) hrk_pos hr0]
    have hcongr := setAverage_const_mul_congr (s := Metric.ball (0 : Euc) r)
      (f := fun x ↦ (W1p.value u ((0 : Euc) + rk • x) - (c + bk * a_bar)) ^ 2)
      (g := fun x ↦ (W1p.value wk x - a_bar) ^ 2) (bk ^ 2) <|
      (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hr1) hwk_val).mono
        fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; have := hbk_pos.ne'; field_simp; ring
    rw [hcongr]
    calc bk ^ 2 * ⨍ x in Metric.ball (0 : Euc) r, (W1p.value wk x - a_bar) ^ 2
        ≤ bk ^ 2 * r ^ (2 * α) := mul_le_mul_of_nonneg_left ha_bar_avg (sq_nonneg _)
      _ = rk ^ (2 * α) * r ^ (2 * α) := by rw [hbk_sq]
      _ = (rk * r) ^ (2 * α) := (Real.mul_rpow hrk_pos.le hr0.le).symm
  · have hdiff : c + bk * a_bar - c = bk * a_bar := by ring
    rw [hdiff, abs_mul, abs_of_pos hbk_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right ha_bar_bdd hbk_pos.le

/-- **Dyadic constant approximation** in the smallness regime: for every `α ∈ (0, 1)`, there exist
universal constants `r ∈ (0, 1/4]`, `δ ∈ (0, 1]`, and `M₀ > 0` depending only on `n` and `α` such
that any local minimizer `u ∈ W^{1,2}(B_1(0))` of `σ` with `|σ| ≤ δ` and `⨍_{B_1(0)} u² ≤ 1`
admits a Cauchy sequence `a : ℕ → ℝ` (`a 0 = 0`) satisfying `⨍_{B_{r^k}(0)} (u - a_k)² ≤ r^{2αk}`
and `|a_{k+1} - a_k| ≤ M₀ (r^k)^α` for all `k : ℕ`. -/
theorem exists_dyadic_const_approx {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ r δ M₀ : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < M₀ ∧
      ∀ {σ : Euc → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (⨍ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ 1 →
          ∃ a : ℕ → ℝ, a 0 = 0 ∧ CauchySeq a ∧
            (∀ k : ℕ,
              (⨍ y in Metric.ball (0 : Euc) (r ^ k), (W1p.value u y - a k) ^ 2) ≤
                (r ^ k) ^ (2 * α)) ∧
            (∀ k : ℕ, |a (k + 1) - a k| ≤ M₀ * (r ^ k) ^ α) := by
  obtain ⟨r, δ, M₀, hr0, hr4, hδ0, hδ1, hM₀, hstep⟩ := exists_const_approx_step (n := n) hα1
  refine ⟨r, δ, M₀, hr0, hr4, hδ0, hδ1, hM₀, ?_⟩
  intro σ hσ_meas hσ_bdd u hu hL2
  let P : ℕ → ℝ → Prop := fun k c ↦
    (⨍ y in Metric.ball (0 : Euc) (r ^ k), (W1p.value u y - c) ^ 2) ≤ (r ^ k) ^ (2 * α)
  have hP0 : P 0 0 := by simpa [P] using hL2
  have hnext : ∀ (k : ℕ) (s : { c : ℝ // P k c }),
      ∃ c' : ℝ, P (k + 1) c' ∧ |c' - s.1| ≤ M₀ * (r ^ k) ^ α :=
    fun k s ↦ exists_dyadic_step hα1.le hr0 (by linarith) hstep hσ_meas hσ_bdd hu k s.2
  let seq : ∀ k : ℕ, { c : ℝ // P k c } :=
    Nat.rec ⟨0, hP0⟩ fun k s ↦ ⟨(hnext k s).choose, (hnext k s).choose_spec.1⟩
  let a : ℕ → ℝ := fun k ↦ (seq k).1
  have ha_inc : ∀ k : ℕ, |a (k + 1) - a k| ≤ M₀ * (r ^ k) ^ α :=
    fun k ↦ (hnext k (seq k)).choose_spec.2
  have ha_cauchy : CauchySeq a := by
    refine cauchySeq_of_norm_succ_sub_le_rpow hr0 (by linarith) hα0 hM₀.le fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_comm α, Real.rpow_mul hr0.le, Real.rpow_natCast]
    exact ha_inc k
  exact ⟨a, rfl, ha_cauchy, fun k ↦ (seq k).2, ha_inc⟩

/-- Non-vacuity witness: on `B_1(0)` with zero potential, the nonzero constant harmonic minimizer
`u ≡ 1` satisfies the smallness hypotheses of `exists_dyadic_const_approx` and yields a
non-constant Cauchy sequence `a : ℕ → ℝ` (`a 0 = 0` and `a 1 ≠ 0`) with geometric `L²` average
decay. -/
theorem exists_nonconstant_dyadic_const_approx {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (r M₀ : ℝ) (u : W1p volume (ballOpen (0 : Euc) 1) 2) (a : ℕ → ℝ),
      0 < r ∧ r ≤ 1 / 4 ∧ 0 < M₀ ∧
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u ∧
      (⨍ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ 1 ∧
      a 0 = 0 ∧ a 1 ≠ 0 ∧ CauchySeq a ∧
      (∀ k : ℕ,
        (⨍ y in Metric.ball (0 : Euc) (r ^ k), (W1p.value u y - a k) ^ 2) ≤ (r ^ k) ^ (2 * α)) ∧
      (∀ k : ℕ, |a (k + 1) - a k| ≤ M₀ * (r ^ k) ^ α) := by
  obtain ⟨r, δ, M₀, hr0, hr4, hδ0, _, hM₀, hdyad⟩ := exists_dyadic_const_approx (n := n) hα0 hα1
  let u₁ : W1p volume (ballOpen (0 : Euc) 1) 2 :=
    affineW1p (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) 1 0
  have hu_min : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u₁ := by
    refine (isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen (0 : Euc) 1) (M := 0)
      measurable_const (fun _ _ ↦ by simp) 1 0 u₁).2 ?_
    rw [show u₁ - affineW1p (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) 1 0 = 0 from
      sub_self u₁]
    exact isLocalEnergyMinimizer_zero_zero
  have hu_val : W1p.value u₁ =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)] fun _ ↦ (1 : ℝ) :=
    (value_affineW1p_ae (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) 1 0).mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [hy, inner_zero_left, add_zero]
  have hu_avg : (⨍ y in Metric.ball (0 : Euc) 1, W1p.value u₁ y ^ 2) ≤ 1 := by
    have hcongr : (⨍ y in Metric.ball (0 : Euc) 1, W1p.value u₁ y ^ 2) =
        ⨍ _y in Metric.ball (0 : Euc) 1, (1 : ℝ) :=
      average_congr (hu_val.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, one_pow])
    have hω : 0 < volume.real (Metric.ball (0 : Euc) 1) :=
      Metric.measureReal_ball_pos volume 0 one_pos
    rw [hcongr, setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hω.ne']
  obtain ⟨a, ha0, ha_cauchy, ha_decay, ha_inc⟩ :=
    hdyad measurable_const (fun _ _ ↦ by rw [abs_zero]; exact hδ0.le) hu_min hu_avg
  have ha1_ne : a 1 ≠ 0 := by
    intro ha1
    have hd1 := ha_decay 1
    rw [pow_one, ha1] at hd1
    have hu_r : W1p.value u₁ =ᵐ[volume.restrict (Metric.ball (0 : Euc) r)] fun _ ↦ (1 : ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by linarith)) hu_val
    have hcongr_r : (⨍ y in Metric.ball (0 : Euc) r, (W1p.value u₁ y - 0) ^ 2) =
        ⨍ _y in Metric.ball (0 : Euc) r, (1 : ℝ) :=
      average_congr (hu_r.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, sub_zero, one_pow])
    have hωr : 0 < volume.real (Metric.ball (0 : Euc) r) :=
      Metric.measureReal_ball_pos volume 0 hr0
    rw [hcongr_r, setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hωr.ne'] at hd1
    have hlt : r ^ (2 * α) < 1 := Real.rpow_lt_one hr0.le (by linarith) (by positivity)
    linarith
  exact ⟨r, M₀, u₁, a, hr0, hr4, hM₀, hu_min, hu_avg, ha0, ha1_ne, ha_cauchy, ha_decay, ha_inc⟩

end DyadicIteration

end Papers.arxiv_2508_14736

end
