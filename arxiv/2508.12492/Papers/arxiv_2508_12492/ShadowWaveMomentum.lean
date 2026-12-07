module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ShadowWaveMomentumCore

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Shadow Wave Weak Momentum Residual Asymptotics

Formalizes the master weak momentum residual asymptotic expansion from Section 2 of Nedeljkov
and Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 350–460), building
on `Papers.arxiv_2508_12492.ShadowWaveMomentumCore`:

- `sdwCanonicalMomResidual_asymptotic` and `sdwCanonicalMomResidual_asymptotic_of_radNSP`: expand
  `sdwCanonicalMomResidual` (`J_i`) to `O(ε)` as
  `(4 π / 3) cVisc ε^(ν - 1) ∫_a^b t³ α(t) β(t) ∂_{x_i} φ(0, t) dt` plus the `O(ε³)` exterior
  flux integral, showing both the core viscous stress contribution proportional to `ε^(ν - 1)`
  and the extra `ε` gain in all exterior boundary fluxes from `∫_{S²} θ_i = 0`.

The repaired viscous and inviscid shadow wave collapse theorems are proved in
`ShadowWaveTheorems`, and concrete
PDE benchmarks together with genuine-carrier counterexamples are proved in
`Papers.arxiv_2508_12492.ShadowWaveBenchmarks`.

## Main declarations

- `Papers.arxiv_2508_12492.sdwCanonicalMomResidual_asymptotic`
- `Papers.arxiv_2508_12492.sdwCanonicalMomResidual_asymptotic_of_radNSP`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Weak momentum residual decomposition `J_i = J_i^1 + J_i^2 + J_i^3 + J_i^4`:
  `sdwCanonicalMomResidual_asymptotic`,
  `sdwCanonicalMomResidual_asymptotic_of_radNSP`.

## Formalization Notes

- In `arXiv:2508.12492v1` Section 2 (lines 381, 423–424, 485–500), the core viscous stress
  `S_ε` is claimed to vanish identically because `u_ε(t)` is independent of `x`. Because the
  3D field `u_ε(t) ω(x)` depends on `x` via `ω(x) = x / ‖x‖`, `S_ε` contributes a leading
  volume term `(4 π / 3) cVisc ε^(ν - 1) ∫_a^b t³ α(t) β(t) ∂_{x_i} φ(0, t) dt` (`O(1)` at
  `ν = 1`).
- In `\label{Ji}` (lines 375, 441), the exterior isothermal boundary pressure `+A ρ₁(ε t, t)`
  is omitted, and all exterior momentum boundary integrals gain an extra `ε` factor from
  `∫_{S²} θ_i = 0`, making them `O(ε)` already under `ρ₁ = O(ε⁻²)`, `u₁ = O(1)`,
  `ρ₁ ∂_r u₁ = O(ε⁻²)` without assuming `\label{fake_u_1}`.
-/

namespace Papers.arxiv_2508_12492

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. Core Momentum Slice Bound -/

section MomentumHelpers

private lemma abs_radialUnitDir_coord_le_one (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    |(CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ j).trans ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CompressibleEuler.radialUnitDir_zero]
  · exact (CompressibleEuler.norm_radialUnitDir hx).le

private lemma norm_radialUnitDir_le_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖CompressibleEuler.radialUnitDir x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CompressibleEuler.radialUnitDir_zero]
  · exact (CompressibleEuler.norm_radialUnitDir hx).le

private lemma measurable_radialUnitDir :
    Measurable (CompressibleEuler.radialUnitDir (d := 3)) :=
  (continuous_norm.measurable.inv).smul measurable_id

private lemma fderiv_testFunction_smul_radialUnitDir (φ : 𝓓(spacetimeDomain, ℝ))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    fderiv ℝ φ p (c • CompressibleEuler.radialUnitDir x, 0) =
      ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) *
        fderiv ℝ φ p (EuclideanSpace.single j 1, 0) := by
  have hv : (c • CompressibleEuler.radialUnitDir x, (0 : ℝ)) =
      ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) •
        (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    ext k
    simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk; simp [EuclideanSpace.single, Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma sdwMom_core_slice_bound {cVisc eps a b ν Cα Cβ t M₁ M₂ : ℝ}
    (heps : 0 < eps) (heps1 : eps ≤ 1) (ha : 0 < a) (hab : a < b) (ht : t ∈ Set.Ioc a b)
    (hν : 1 ≤ ν) (hCα0 : 0 ≤ Cα) (hCβ0 : 0 ≤ Cβ) {α β : ℝ → ℝ}
    (hα_bd : |α t| ≤ Cα) (hβ_bd : |β t| ≤ Cβ) (φ : 𝓓(spacetimeDomain, ℝ))
    (hdφ_bd : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁)
    (hdφ_lip : ∀ x τ, ‖fderiv ℝ φ (x, τ) - fderiv ℝ φ (0, τ)‖ ≤ M₂ * ‖x‖)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (i : Fin 3) :
    let ρEps : ℝ → ℝ := fun τ ↦ α τ * eps ^ (-3 : ℝ)
    let uEps : ℝ → ℝ := fun τ ↦ β τ * eps ^ ν
    let F_core : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
      ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (0, 1) +
        ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
          fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
        (∑ j : Fin 3,
          (viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j -
            (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0)) *
            fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
        ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p
    |-(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
      (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) *
        fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)| ≤
      ((4 * Real.pi / 3) * Cα * Cβ * b ^ 3 * M₁ +
        (4 * Real.pi / 3) * Cα * Cβ ^ 2 * b ^ 3 * M₁ +
        8 * Real.pi * |cVisc| * Cα * Cβ * b ^ 4 * M₂) * eps := by
  intro ρEps uEps F_core
  have ht_pos : 0 < t := lt_trans ha ht.1
  have ht_le_b : t ≤ b := ht.2
  have hb_pos : 0 < b := lt_trans ha hab
  let term1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) * fderiv ℝ φ (x, t) (0, 1)
  let term2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
      fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)
  let term3m : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ∑ j : Fin 3, viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
      fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)
  let term3r : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ∑ j : Fin 3, viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
      (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)
  let term4 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ∑ j : Fin 3, (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
      fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)
  let term5 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)
  have hsplit : ∀ x, F_core (x, t) =
      (term1 x + term2 x) - (term3m x + term3r x) + (term4 x + term5 x) := fun x ↦ by
    dsimp [F_core, term1, term2, term3m, term3r, term4, term5]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, sub_apply]
    ring
  have hd_single : ∀ p v, ‖v‖ ≤ 1 → |fderiv ℝ φ p (v, 0)| ≤ M₁ := fun p v hv ↦ by
    calc |fderiv ℝ φ p (v, 0)| ≤ ‖fderiv ℝ φ p‖ * ‖(v, (0 : ℝ))‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * 1 := by
          rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
          exact mul_le_mul (hdφ_bd p) hv (norm_nonneg _) hM₁
      _ = M₁ := mul_one _
  have hm1 : Measurable term1 :=
    (measurable_const.mul (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      i).measurable.comp measurable_radialUnitDir))).mul
      (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)).measurable
  have hm2 : Measurable term2 := by
    have heq : term2 = fun x ↦ ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i) *
        ∑ j : Fin 3, (uEps t * (CompressibleEuler.radialUnitDir x).ofLp j) *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0) :=
      funext fun x ↦ by dsimp [term2]; rw [fderiv_testFunction_smul_radialUnitDir]
    rw [heq]
    refine (measurable_const.mul (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      i).measurable.comp measurable_radialUnitDir))).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
      measurable_radialUnitDir)).mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (continuous_id.prodMk continuous_const)).measurable
  have hm3r : Measurable term3r := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hv : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        viscousCoreStress cVisc t (ρEps t) (uEps t) x i j) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          viscousCoreStress cVisc t (ρEps t) (uEps t) x i j) =
          fun x ↦ (cVisc * t * ρEps t * uEps t) * ‖x‖⁻¹ *
            ((if i = j then 1 else 0) - (CompressibleEuler.radialUnitDir x).ofLp i *
              (CompressibleEuler.radialUnitDir x).ofLp j) := funext fun x ↦ by
        rw [viscousCoreStress_def]; ring
      rw [heq]
      exact (measurable_const.mul continuous_norm.measurable.inv).mul (measurable_const.sub
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_radialUnitDir).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp measurable_radialUnitDir)))
    have hdf : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)) :=
      (((φ.contDiff.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).sub
        continuous_const).clm_apply continuous_const
    exact hv.mul hdf.measurable
  have ht1 : IntegrableOn term1 (ball 0 (eps * t)) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top hm1.aestronglyMeasurable
      (|ρEps t| * |uEps t| * M₁) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [term1]; rw [abs_mul]
    have hd1 : |fderiv ℝ φ (x, t) (0, 1)| ≤ M₁ := by
      calc |fderiv ℝ φ (x, t) (0, 1)| ≤ ‖fderiv ℝ φ (x, t)‖ *
            ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * 1 := by simp [Prod.norm_mk, hdφ_bd (x, t)]
        _ = M₁ := mul_one _
    have huω : |uEps t * (CompressibleEuler.radialUnitDir x).ofLp i| ≤ |uEps t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_radialUnitDir_coord_le_one x i)
    have h12 : |ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i)| ≤
        |ρEps t| * |uEps t| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left huω (abs_nonneg _)
    exact mul_le_mul h12 hd1 (abs_nonneg _) (by positivity)
  have ht2 : IntegrableOn term2 (ball 0 (eps * t)) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top hm2.aestronglyMeasurable
      (|ρEps t| * |uEps t| ^ 2 * M₁) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [term2]; rw [abs_mul]
    have hd2 : |fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)| ≤
        |uEps t| * M₁ := by
      calc |fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)|
          ≤ ‖fderiv ℝ φ (x, t)‖ * ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * |uEps t| := by
            have hn : ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ ≤ |uEps t| := by
              rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (norm_radialUnitDir_le_one x)
            exact mul_le_mul (hdφ_bd (x, t)) hn (norm_nonneg _) hM₁
        _ = |uEps t| * M₁ := mul_comm _ _
    have huω : |uEps t * (CompressibleEuler.radialUnitDir x).ofLp i| ≤ |uEps t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_radialUnitDir_coord_le_one x i)
    have h12 : |ρEps t * (uEps t * (CompressibleEuler.radialUnitDir x).ofLp i)| ≤
        |ρEps t| * |uEps t| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left huω (abs_nonneg _)
    calc _ ≤ (|ρEps t| * |uEps t|) * (|uEps t| * M₁) :=
          mul_le_mul h12 hd2 (abs_nonneg _) (by positivity)
      _ = |ρEps t| * |uEps t| ^ 2 * M₁ := by ring
  have ht3m : IntegrableOn term3m (ball 0 (eps * t)) volume := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
          fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)) =
        fun x ↦ (cVisc * t * ρEps t * uEps t *
          fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)) *
          ((if i = j then ‖x‖⁻¹ else 0) -
            ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
              (CompressibleEuler.radialUnitDir x).ofLp j)) := funext fun x ↦ by
      rw [viscousCoreStress_def]; split_ifs <;> ring
    rw [heq]
    refine Integrable.const_mul (Integrable.sub (by split_ifs; exacts [integrableOn_ball_inv_norm _,
      integrableOn_zero]) ?_) _
    have hm_ij : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
          (CompressibleEuler.radialUnitDir x).ofLp j)) :=
      continuous_norm.measurable.inv.mul
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_radialUnitDir).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp measurable_radialUnitDir))
    refine (integrableOn_ball_inv_norm (eps * t)).mono' hm_ij.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    calc ‖x‖⁻¹ * (|(CompressibleEuler.radialUnitDir x).ofLp i| *
          |(CompressibleEuler.radialUnitDir x).ofLp j|) ≤ ‖x‖⁻¹ * (1 * 1) := by
          gcongr <;> exact abs_radialUnitDir_coord_le_one x _
      _ = ‖x‖⁻¹ := by ring
  have ht3r : IntegrableOn term3r (ball 0 (eps * t)) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top hm3r.aestronglyMeasurable
      (6 * |cVisc| * t * |ρEps t| * |uEps t| * M₂) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [term3r]
    have hterm : ∀ j : Fin 3, |viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
        (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)| ≤
        2 * |cVisc| * t * |ρEps t| * |uEps t| * M₂ := fun j ↦ by
      rw [abs_mul, viscousCoreStress_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos ht_pos, abs_of_nonneg (norm_nonneg x)]
      have hsub : |(if i = j then (1 : ℝ) else 0) - (CompressibleEuler.radialUnitDir x).ofLp i *
          (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 2 := by
        have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |(CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (abs_radialUnitDir_coord_le_one x i)
            (abs_radialUnitDir_coord_le_one x j) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        linarith [abs_sub (if i = j then (1 : ℝ) else 0)
          ((CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j)]
      have hdf_j : |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)| ≤
          M₂ * ‖x‖ := by
        have hs1 :
            ‖((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))‖ = 1 := by
          simp [Prod.norm_mk, PiLp.norm_single]
        calc |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)|
            ≤ ‖fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)‖ *
                ‖((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))‖ :=
              Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M₂ * ‖x‖) * 1 := by
              rw [hs1]; exact mul_le_mul_of_nonneg_right (hdφ_lip x t) zero_le_one
          _ = M₂ * ‖x‖ := mul_one _
      have hdiv_mul : (|uEps t| / ‖x‖) * (M₂ * ‖x‖) ≤ |uEps t| * M₂ := by
        by_cases hx0 : ‖x‖ = 0
        · rw [hx0, div_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hM₂
        · calc (|uEps t| / ‖x‖) * (M₂ * ‖x‖) = (|uEps t| * M₂) * (‖x‖ / ‖x‖) := by ring
            _ = |uEps t| * M₂ := by rw [div_self hx0, mul_one]
            _ ≤ |uEps t| * M₂ := le_rfl
      calc |cVisc| * t * |ρEps t| * (|uEps t| / ‖x‖) * _ *
            |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)|
          ≤ |cVisc| * t * |ρEps t| * (|uEps t| / ‖x‖) * 2 * (M₂ * ‖x‖) := by gcongr
        _ = 2 * |cVisc| * t * |ρEps t| * ((|uEps t| / ‖x‖) * (M₂ * ‖x‖)) := by ring
        _ ≤ 2 * |cVisc| * t * |ρEps t| * (|uEps t| * M₂) := by gcongr
        _ = 2 * |cVisc| * t * |ρEps t| * |uEps t| * M₂ := by ring
    calc |∑ j : Fin 3, viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
          (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)|
        ≤ ∑ j : Fin 3, |viscousCoreStress cVisc t (ρEps t) (uEps t) x i j *
            (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, 2 * |cVisc| * t * |ρEps t| * |uEps t| * M₂ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 6 * |cVisc| * t * |ρEps t| * |uEps t| * M₂ := by simp; ring
  have ht4 : IntegrableOn term4 (ball 0 (eps * t)) volume := by
    have hc4 : Continuous term4 := continuous_finsetSum Finset.univ fun j _ ↦ by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, coreHydrostaticPressure_def]
        exact (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).mul
          (((φ.contDiff.continuous_fderiv (by simp)).comp
            (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
      · simp [hij, continuous_const]
    exact (hc4.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (eps * t))).mono_set ball_subset_closedBall
  have ht5 : IntegrableOn term5 (ball 0 (eps * t)) volume := by
    have hc5 : Continuous term5 := by
      have hg : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (coreGravity ρEps x t).ofLp i) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (coreGravity ρEps x t).ofLp i) =
            fun x ↦ (-(1 / 3 : ℝ) * ρEps t) * x.ofLp i := funext fun x ↦ by
          rw [coreGravity_def]; simp
        rw [heq]; exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
      exact (continuous_const.mul hg).mul
        (φ.continuous.comp (continuous_id.prodMk continuous_const))
    exact (hc5.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (eps * t))).mono_set ball_subset_closedBall
  have hint_eq : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x) +
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x) -
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3m x) -
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x) +
      ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term4 x) +
       (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term5 x)) := by
    have ha12 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term1 x + term2 x) =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x) := integral_add ht1 ht2
    have ha3 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term3m x + term3r x) =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3m x) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x) := integral_add ht3m ht3r
    have ha45 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term4 x + term5 x) =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term4 x) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term5 x) := integral_add ht4 ht5
    have hs13 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ((term1 x + term2 x) - (term3m x + term3r x)) =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term1 x + term2 x)) -
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term3m x + term3r x)) :=
      integral_sub (ht1.add ht2) (ht3m.add ht3r)
    have htop : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ((term1 x + term2 x) - (term3m x + term3r x) + (term4 x + term5 x)) =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ((term1 x + term2 x) - (term3m x + term3r x))) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term4 x + term5 x)) :=
      integral_add ((ht1.add ht2).sub (ht3m.add ht3r)) (ht4.add ht5)
    have hf : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ((term1 x + term2 x) - (term3m x + term3r x) + (term4 x + term5 x)) :=
      setIntegral_congr_fun measurableSet_ball (fun x _ ↦ hsplit x)
    calc (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t))
        = ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ((term1 x + term2 x) - (term3m x + term3r x) + (term4 x + term5 x)) := hf
      _ = (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ((term1 x + term2 x) - (term3m x + term3r x))) +
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term4 x + term5 x)) := htop
      _ = ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term1 x + term2 x)) -
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (term3m x + term3r x))) +
          ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term4 x) +
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term5 x)) :=
          congrArg₂ (· + ·) hs13 ha45
      _ = (((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x) +
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x)) -
           ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3m x) +
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x))) +
          ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term4 x) +
           (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term5 x)) :=
          congrArg₂ (· + ·) (congrArg₂ (· - ·) ha12 ha3) rfl
      _ = _ := by ring
  have hcanc : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term4 x) +
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term5 x) = 0 :=
    hydrostaticCoreCancellation ρEps (mul_nonneg heps.le ht_pos.le) i φ
  have hm_visc : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3m x) =
      (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) *
        fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) := by
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun j : Fin 3 ↦ fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0))
    simpa [term3m, ρEps, uEps, v] using integral_ball_coreViscStress_dot_sdw heps ht_pos.le cVisc ν
      α β i v
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
      eps ^ (-3 : ℝ) = (4 * Real.pi / 3) * t ^ 3 := by
    have h1 := coreMass_eq heps ht_pos.le (fun _ ↦ (1 : ℝ))
    simpa [one_mul, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using h1
  have hepsν : eps ^ ν ≤ eps := by
    calc eps ^ ν ≤ eps ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge heps heps1 hν
      _ = eps := Real.rpow_one eps
  have heps2ν : eps ^ (2 * ν) ≤ eps := by
    calc eps ^ (2 * ν) ≤ eps ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge heps heps1 (by linarith)
      _ = eps := Real.rpow_one eps
  have hb1 : |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x| ≤
      (4 * Real.pi / 3) * Cα * Cβ * b ^ 3 * M₁ * eps := by
    have hni := norm_setIntegral_le_of_norm_le_const (f := term1) (s := ball 0 (eps * t))
      (μ := volume) measure_ball_lt_top (C := |α t| * |β t| * M₁ * eps ^ ν * eps ^ (-3 : ℝ))
      (fun x _ ↦ by
        rw [Real.norm_eq_abs]; dsimp [term1, ρEps, uEps]
        simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps (-3)),
          abs_of_pos (Real.rpow_pos_of_pos heps ν)]
        have hd1 : |fderiv ℝ φ (x, t) (0, 1)| ≤ M₁ := by
          calc |fderiv ℝ φ (x, t) (0, 1)| ≤ ‖fderiv ℝ φ (x, t)‖ *
                ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
              Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * 1 := by simp [Prod.norm_mk, hdφ_bd (x, t)]
            _ = M₁ := mul_one _
        calc |α t| * eps ^ (-3 : ℝ) *
              (|β t| * eps ^ ν * |(CompressibleEuler.radialUnitDir x).ofLp i|) *
              |fderiv ℝ φ (x, t) (0, 1)|
            ≤ |α t| * eps ^ (-3 : ℝ) * (|β t| * eps ^ ν * 1) * M₁ := by
              gcongr; exact abs_radialUnitDir_coord_le_one x i
          _ = _ := by ring)
    rw [Real.norm_eq_abs] at hni
    calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x|
        ≤ (|α t| * |β t| * M₁ * eps ^ ν) *
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
              eps ^ (-3 : ℝ)) := by linarith [hni]
      _ = (4 * Real.pi / 3) * |α t| * |β t| * t ^ 3 * M₁ * eps ^ ν := by rw [hvol]; ring
      _ ≤ (4 * Real.pi / 3) * Cα * Cβ * b ^ 3 * M₁ * eps := by gcongr
  have hb2 : |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x| ≤
      (4 * Real.pi / 3) * Cα * Cβ ^ 2 * b ^ 3 * M₁ * eps := by
    have hni := norm_setIntegral_le_of_norm_le_const (f := term2) (s := ball 0 (eps * t))
      (μ := volume) measure_ball_lt_top
      (C := |α t| * |β t| ^ 2 * M₁ * eps ^ (2 * ν) * eps ^ (-3 : ℝ))
      (fun x _ ↦ by
        rw [Real.norm_eq_abs]; dsimp [term2, ρEps, uEps]
        simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps (-3)),
          abs_of_pos (Real.rpow_pos_of_pos heps ν)]
        have hd2 : |fderiv ℝ φ (x, t) ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)| ≤
            |β t| * eps ^ ν * M₁ := by
          calc |fderiv ℝ φ (x, t) ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)|
              ≤ ‖fderiv ℝ φ (x, t)‖ *
                  ‖((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * (|β t| * eps ^ ν) := by
                have hn : ‖((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ ≤
                    |β t| * eps ^ ν := by
                  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps ν)]
                  exact mul_le_of_le_one_right (by positivity) (norm_radialUnitDir_le_one x)
                exact mul_le_mul (hdφ_bd (x, t)) hn (norm_nonneg _) hM₁
            _ = _ := by ring
        have h2ν : eps ^ ν * eps ^ ν = eps ^ (2 * ν) := by
          rw [← Real.rpow_add heps]; congr 1; ring
        calc |α t| * eps ^ (-3 : ℝ) *
              (|β t| * eps ^ ν * |(CompressibleEuler.radialUnitDir x).ofLp i|) *
              |fderiv ℝ φ (x, t) ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)|
            ≤ |α t| * eps ^ (-3 : ℝ) * (|β t| * eps ^ ν * 1) * (|β t| * eps ^ ν * M₁) := by
              gcongr; exact abs_radialUnitDir_coord_le_one x i
          _ = |α t| * |β t| ^ 2 * M₁ * (eps ^ ν * eps ^ ν) * eps ^ (-3 : ℝ) := by ring
          _ = |α t| * |β t| ^ 2 * M₁ * eps ^ (2 * ν) * eps ^ (-3 : ℝ) := by rw [h2ν])
    rw [Real.norm_eq_abs] at hni
    calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x|
        ≤ (|α t| * |β t| ^ 2 * M₁ * eps ^ (2 * ν)) *
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
              eps ^ (-3 : ℝ)) := by linarith [hni]
      _ = (4 * Real.pi / 3) * |α t| * |β t| ^ 2 * t ^ 3 * M₁ * eps ^ (2 * ν) := by rw [hvol]; ring
      _ ≤ (4 * Real.pi / 3) * Cα * Cβ ^ 2 * b ^ 3 * M₁ * eps := by gcongr
  have hb3 : |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x| ≤
      8 * Real.pi * |cVisc| * Cα * Cβ * b ^ 4 * M₂ * eps := by
    have hni := norm_setIntegral_le_of_norm_le_const (f := term3r) (s := ball 0 (eps * t))
      (μ := volume) measure_ball_lt_top
      (C := (6 * |cVisc| * t * |α t| * |β t| * M₂ * eps ^ ν) * eps ^ (-3 : ℝ))
      (fun x _ ↦ by
        rw [Real.norm_eq_abs]; dsimp [term3r, ρEps, uEps]
        have hterm : ∀ j : Fin 3, |viscousCoreStress cVisc t (α t * eps ^ (-3 : ℝ))
            (β t * eps ^ ν) x i j *
            (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)| ≤
            2 * |cVisc| * t * |α t| * |β t| * M₂ * eps ^ ν * eps ^ (-3 : ℝ) := fun j ↦ by
          rw [abs_mul, viscousCoreStress_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_pos ht_pos, abs_of_nonneg (norm_nonneg x), abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos heps (-3)), abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos heps ν)]
          have hsub : |(if i = j then (1 : ℝ) else 0) - (CompressibleEuler.radialUnitDir x).ofLp i *
              (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 2 := by
            have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            have h2 : |(CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
              rw [abs_mul]
              exact (mul_le_mul (abs_radialUnitDir_coord_le_one x i)
                (abs_radialUnitDir_coord_le_one x j) (abs_nonneg _) zero_le_one).trans_eq
                (one_mul 1)
            linarith [abs_sub (if i = j then (1 : ℝ) else 0)
              ((CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j)]
          have hdf_j : |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)| ≤
              M₂ * ‖x‖ := by
            have hs1 : ‖((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
                (0 : ℝ))‖ = 1 := by simp [Prod.norm_mk, PiLp.norm_single]
            calc |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)|
                ≤ ‖fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)‖ *
                    ‖((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
                      (0 : ℝ))‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
              _ ≤ (M₂ * ‖x‖) * 1 := by
                  rw [hs1]; exact mul_le_mul_of_nonneg_right (hdφ_lip x t) zero_le_one
              _ = M₂ * ‖x‖ := mul_one _
          have hdiv_mul : ((|β t| * eps ^ ν) / ‖x‖) * (M₂ * ‖x‖) ≤ |β t| * eps ^ ν * M₂ := by
            by_cases hx0 : ‖x‖ = 0
            · rw [hx0, div_zero, zero_mul]; positivity
            · calc ((|β t| * eps ^ ν) / ‖x‖) * (M₂ * ‖x‖)
                  = (|β t| * eps ^ ν * M₂) * (‖x‖ / ‖x‖) := by ring
                _ = |β t| * eps ^ ν * M₂ := by rw [div_self hx0, mul_one]
                _ ≤ |β t| * eps ^ ν * M₂ := le_rfl
          calc |cVisc| * t * (|α t| * eps ^ (-3 : ℝ)) * (|β t| * eps ^ ν / ‖x‖) * _ * _
              ≤ |cVisc| * t * (|α t| * eps ^ (-3 : ℝ)) * (|β t| * eps ^ ν / ‖x‖) * 2 *
                  (M₂ * ‖x‖) := by gcongr
            _ = 2 * |cVisc| * t * |α t| * eps ^ (-3 : ℝ) *
                  (((|β t| * eps ^ ν) / ‖x‖) * (M₂ * ‖x‖)) := by ring
            _ ≤ 2 * |cVisc| * t * |α t| * eps ^ (-3 : ℝ) * (|β t| * eps ^ ν * M₂) := by gcongr
            _ = 2 * |cVisc| * t * |α t| * |β t| * M₂ * eps ^ ν * eps ^ (-3 : ℝ) := by ring
        calc |∑ j : Fin 3, viscousCoreStress cVisc t (α t * eps ^ (-3 : ℝ)) (β t * eps ^ ν) x i j *
              (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (EuclideanSpace.single j 1, 0)|
            ≤ ∑ j : Fin 3, _ := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, 2 * |cVisc| * t * |α t| * |β t| * M₂ * eps ^ ν * eps ^ (-3 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = _ := by simp; ring)
    rw [Real.norm_eq_abs] at hni
    calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x|
        ≤ (6 * |cVisc| * t * |α t| * |β t| * M₂ * eps ^ ν) *
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
              eps ^ (-3 : ℝ)) := by linarith [hni]
      _ = 8 * Real.pi * |cVisc| * |α t| * |β t| * t ^ 4 * M₂ * eps ^ ν := by rw [hvol]; ring
      _ ≤ 8 * Real.pi * |cVisc| * Cα * Cβ * b ^ 4 * M₂ * eps := by gcongr
  have hdiff : -(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
      (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) *
        fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) =
      -(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x) -
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x) +
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x) := by
    rw [hint_eq, hcanc, hm_visc]; ring
  rw [hdiff]
  linarith [abs_add_le
    (-(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x) -
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x)
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term3r x),
    abs_sub (-(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x))
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term2 x),
    abs_neg (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), term1 x)]

end MomentumHelpers

/-! ### 2. Master Weak Momentum Residual Expansion -/

section WeakMomentumAsymptotics

/-- Master weak momentum residual expansion (`J_i(ε, φ)` in Section 2): for `ρ_ε(t) = α(t) ε⁻³`
and `u_ε(t) = β(t) ε^ν` (`ν ≥ 1`) paired with any radial Navier–Stokes–Poisson outer solution
`(ρ₁, u₁)` whose exterior flux boundary combination `G_ext` is `O(ε⁻³)`, `sdwCanonicalMomResidual`
expands to `O(ε)` as
`(4 π / 3) cVisc ε^(ν - 1) ∫_a^b t³ α(t) β(t) ∂_{x_i} φ(0, t) dt` plus
`(4 π / 3) ε³ ∫_a^b t³ G_ext(ε, t) ∂_{x_i} φ(0, t) dt`. -/
theorem sdwCanonicalMomResidual_asymptotic {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hmass : IsRadialMassSol ρ1 u1)
    (hmom : IsRadialMomentumSol cVisc A ρ1 u1 (radialGravityForce ρ1))
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hG_O : IsLocallyUniformlyBigO
      (fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t) +
        ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
        cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t)
      (fun eps ↦ eps ^ (-3 : ℝ)))
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    (fun eps ↦ sdwCanonicalMomResidual cVisc A (fun t ↦ α t * eps ^ (-3 : ℝ))
        (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ -
      ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
        (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
       (4 * Real.pi / 3) * eps ^ 3 *
        (∫ t in a..b, t ^ 3 *
          (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
            cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
          fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨M₀, hM₀, M₁, hM₁, M₂, hM₂, hφ_bd, hdφ_bd, _, hdφ_lip, htaylor⟩ :=
    exists_testFunction_taylor_bounds φ
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have hα_cont : ContinuousOn α (Set.Icc a b) := hα.continuousOn.mono hIcc_sub
  have hβ_cont : ContinuousOn β (Set.Icc a b) := hβ.mono hIcc_sub
  obtain ⟨Cα_raw, hCα_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  obtain ⟨Cβ_raw, hCβ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
  let Cα := max Cα_raw 0
  let Cβ := max Cβ_raw 0
  have hCα0 : 0 ≤ Cα := le_max_right _ _
  have hCβ0 : 0 ≤ Cβ := le_max_right _ _
  have hα_bd : ∀ t ∈ Set.Icc a b, |α t| ≤ Cα := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hCα_raw t ht).trans (le_max_left _ _)
  have hβ_bd : ∀ t ∈ Set.Icc a b, |β t| ≤ Cβ := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hCβ_raw t ht).trans (le_max_left _ _)
  obtain ⟨CG, hCG, εG, hεG, hG_bd⟩ := hG_O a b ha hab.le
  let ε₀ : ℝ := min 1 εG
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one hεG
  let C_core : ℝ := (4 * Real.pi / 3) * Cα * Cβ * b ^ 3 * M₁ +
    (4 * Real.pi / 3) * Cα * Cβ ^ 2 * b ^ 3 * M₁ +
    8 * Real.pi * |cVisc| * Cα * Cβ * b ^ 4 * M₂
  let C_ext : ℝ := 4 * Real.pi * M₂ * CG * b ^ 4
  refine isBigO_nhdsGT_id_of_Ioo hε₀ (C := (C_core + C_ext) * (b - a)) fun eps heps ↦ ?_
  have heps_pos : 0 < eps := heps.1
  have heps_le1 : eps ≤ 1 := (lt_of_lt_of_le heps.2 (min_le_left _ _)).le
  have heps_G : eps ∈ Set.Ioo 0 εG := ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_right _ _)⟩
  let ρEps : ℝ → ℝ := fun t ↦ α t * eps ^ (-3 : ℝ)
  let uEps : ℝ → ℝ := fun t ↦ β t * eps ^ ν
  let F_core : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (0, 1) +
      ρEps p.2 * (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
      (∑ j : Fin 3,
        (viscousCoreStress cVisc p.2 (ρEps p.2) (uEps p.2) p.1 i j -
          (if i = j then coreHydrostaticPressure ρEps eps ‖p.1‖ p.2 else 0)) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
      ρEps p.2 * (coreGravity ρEps p.1 p.2).ofLp i * φ p
  let F_ext : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (0, 1) +
      ρ1 ‖p.1‖ p.2 * (u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp i) *
        fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0) -
      (∑ j : Fin 3,
        (viscousRadialStress cVisc p.2 (ρ1 ‖p.1‖ p.2) (u1 ‖p.1‖ p.2) (u1r ‖p.1‖ p.2) p.1 i j -
          (if i = j then A * ρ1 ‖p.1‖ p.2 else 0)) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
      ρ1 ‖p.1‖ p.2 * (radialGravityForce ρ1 ‖p.1‖ p.2 *
        (CompressibleEuler.radialUnitDir p.1).ofLp i) * φ p
  have hsupp_zero : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      φ p = 0 ∧ fderiv ℝ φ p = 0 := fun p hp ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hp (hsupp h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hp (hsupp h)⟩
  obtain ⟨hint_core_prod, hint_core_slice⟩ := sdwMom_core_integrable heps_pos ha hab hCα0 hCβ0
    hα_cont hβ_cont hα_bd hβ_bd φ hφ_bd hdφ_bd hM₀ hM₁ hsupp i
  have hext_cont : ContinuousOn F_ext
      ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩
        (closedBall 0 R₀ ×ˢ Set.Icc a b)) :=
    sdwMom_ext_continuousOn heps_pos hρ1 hu1 hu1_c2 hu1r hf1 φ i
  let G_ext : ℝ → ℝ := fun t ↦
    -eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
      cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t
  have hres_split : sdwCanonicalMomResidual cVisc A ρEps uEps ρ1 u1 u1r eps i φ =
      -(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) +
      ∫ t in a..b, (eps * t) ^ 2 * G_ext t *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
            φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere := by
    have hpt : ∀ x t,
        sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i * fderiv ℝ φ (x, t) (0, 1) +
          sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i *
            fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0) -
          (∑ j : Fin 3,
            sdwTotalStressEntry A cVisc ρEps uEps (coreHydrostaticPressure ρEps eps)
              ρ1 u1 u1r eps x t i j * fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
          sdwRho ρEps ρ1 eps x t *
            (if ‖x‖ < eps * t then (coreGravity ρEps x t).ofLp i
             else radialGravityForce ρ1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) *
            φ (x, t) =
        if ‖x‖ < eps * t then F_core (x, t) else F_ext (x, t) := fun x t ↦ by
      simp_rw [sdwRho_def, sdwU_def, sdwTotalStressEntry_def, sdwViscStressEntry_def,
        PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> rfl
    rw [sdwCanonicalMomResidual_def, weakMomentumResidual_def]
    simp_rw [hpt]
    have hsplit := integral_Ioi_split_core_exterior ha hab
      (fun p hp ↦ by dsimp [F_core]; rw [(hsupp_zero p hp).1, (hsupp_zero p hp).2]; simp)
      (fun p hp ↦ by dsimp [F_ext]; rw [(hsupp_zero p hp).1, (hsupp_zero p hp).2]; simp)
      hint_core_prod hext_cont hint_core_slice
    have hext_div := (integral_exterior_ball_divergence heps_pos hρ1 hu1 hu1_c2 hu1r hf1 hmass
      hmom φ ha hab hsupp).2 i
    linarith [hsplit, hext_div]
  let core_main : ℝ → ℝ := fun t ↦
    (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) *
      fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)
  let ext_int : ℝ → ℝ := fun t ↦
    (eps * t) ^ 2 * G_ext t * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
        φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere
  let ext_main : ℝ → ℝ := fun t ↦
    (4 * Real.pi / 3) * eps ^ 3 * t ^ 3 * G_ext t *
      fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)
  have hFcore_int_ab : IntervalIntegrable
      (fun t ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t))
      volume a b := by
    let U_core : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}
    have hp : Integrable (U_core.indicator F_core)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure ℝ)) := by
      rwa [← Measure.volume_eq_prod]
    refine hp.integral_prod_right.intervalIntegrable.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab.le] at ht
    have ht_pos : 0 < t := lt_trans ha ht.1
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ U_core.indicator F_core (x, t)) =
        (ball 0 (eps * t)).indicator (fun x ↦ F_core (x, t)) := by
      ext x
      by_cases hx : ‖x‖ < eps * t
      · rw [indicator_of_mem (show (x, t) ∈ U_core from ⟨ht_pos, hx⟩),
          indicator_of_mem (mem_ball_zero_iff.mpr hx)]
      · rw [indicator_of_notMem (show (x, t) ∉ U_core from fun h ↦ hx h.2),
          indicator_of_notMem (fun h ↦ hx (mem_ball_zero_iff.mp h))]
    rw [heq, integral_indicator measurableSet_ball]
  have hd0_c : ContinuousOn (fun t : ℝ ↦
      fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) (Set.Icc a b) :=
    (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hcm_int : IntervalIntegrable core_main volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact (((((continuousOn_const.mul (continuousOn_pow 3)).mul hα_cont).mul hβ_cont).mul
      continuousOn_const).mul hd0_c)
  have hG_c : ContinuousOn G_ext (Set.Icc a b) := by
    have hmem : ∀ t ∈ Set.Icc a b, (eps * t, t) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun t ht ↦ ⟨mul_pos heps_pos (hIcc_sub ht), hIcc_sub ht⟩
    have hρc : ContinuousOn (fun t ↦ ρ1 (eps * t) t) (Set.Icc a b) :=
      hρ1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem
    have huc : ContinuousOn (fun t ↦ u1 (eps * t) t) (Set.Icc a b) :=
      hu1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem
    have hvisc_t : ContinuousOn (fun t ↦ cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t)
        (Set.Icc a b) := by
      by_cases hc0 : cVisc = 0
      · simp [hc0, continuousOn_const]
      · have hO : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
        have hU₁ : ContinuousOn (fun q ↦ fderiv ℝ (Function.uncurry u1) q (1, 0))
            (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
          (((hu1_c2 hc0).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply
            continuousOn_const)
        have hu1rc : ContinuousOn (fun t ↦ u1r (eps * t) t) (Set.Icc a b) :=
          (hU₁.comp ((continuous_const.mul continuous_id).continuousOn.prodMk continuousOn_id)
            hmem).congr fun t ht ↦ by
            have hud := ((hu1_c2 hc0).differentiableOn (by norm_num) _ (hmem t ht)).differentiableAt
              (hO.mem_nhds (hmem t ht))
            exact (hu1r hc0 (eps * t) (hmem t ht).1 t (hmem t ht).2).trans
              (hasDerivAt_uncurry_fst hud).deriv
        exact (((continuousOn_const.mul continuousOn_id).mul hρc).mul hu1rc)
    exact (((continuousOn_const.mul (hρc.mul huc)).add (hρc.mul (huc.pow 2))).sub hvisc_t).add
      (continuousOn_const.mul hρc)
  have hext_int_ab : IntervalIntegrable ext_int volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    have hsph_c : Continuous (fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) := by
      have hjc : Continuous (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (q.2 : EuclideanSpace ℝ (Fin 3)).ofLp i *
            φ ((eps * q.1) • (q.2 : EuclideanSpace ℝ (Fin 3)), q.1)) :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp (continuous_subtype_val.comp
          continuous_snd)).mul (φ.continuous.comp ((((continuous_const.mul continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst))
      refine continuous_of_dominated (bound := fun _ ↦ M₀)
        (fun t ↦ (hjc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun t ↦ ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hθ1 : |(θ : EuclideanSpace ℝ (Fin 3)).ofLp i| ≤ 1 := by
            rw [← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere θ)
          calc |(θ : EuclideanSpace ℝ (Fin 3)).ofLp i| *
                |φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t)| ≤ 1 * M₀ :=
                mul_le_mul hθ1 (hφ_bd _) (abs_nonneg _) zero_le_one
            _ = M₀ := one_mul M₀)
        (integrable_const M₀) (ae_of_all _ fun _ ↦ hjc.comp (continuous_id.prodMk continuous_const))
    exact (((((continuous_const.mul continuous_id).continuousOn.pow 2).mul hG_c).mul
      hsph_c.continuousOn))
  have hem_int_ab : IntervalIntegrable ext_main volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact (((continuousOn_const.mul (continuousOn_pow 3)).mul hG_c).mul hd0_c)
  have hcore_lead : (4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
      ∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) =
      ∫ t in a..b, core_main t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by dsimp [core_main]; ring
  have hext_lead : (4 * Real.pi / 3) * eps ^ 3 *
      ∫ t in a..b, t ^ 3 * G_ext t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) =
      ∫ t in a..b, ext_main t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by dsimp [ext_main]; ring
  have hcore_sub :
      -(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
      ∫ t in a..b, core_main t =
      ∫ t in a..b, (-(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
        core_main t) := by
    rw [← intervalIntegral.integral_neg (f := fun t ↦
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)),
      ← intervalIntegral.integral_sub (f := fun t ↦
        -(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)))
        (g := core_main) hFcore_int_ab.neg hcm_int]
  have hext_sub : (∫ t in a..b, ext_int t) - (∫ t in a..b, ext_main t) =
      ∫ t in a..b, (ext_int t - ext_main t) :=
    (intervalIntegral.integral_sub hext_int_ab hem_int_ab).symm
  have hbi1 : |-(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
      ∫ t in a..b, core_main t| ≤ C_core * eps * (b - a) := by
    rw [hcore_sub]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_core * eps) fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht
      have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      exact sdwMom_core_slice_bound heps_pos heps_le1 ha hab ht hν hCα0 hCβ0
        (hα_bd t htIcc) (hβ_bd t htIcc) φ hdφ_bd hdφ_lip hM₁ hM₂ i
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] at h
  have hbi2 : |(∫ t in a..b, ext_int t) - (∫ t in a..b, ext_main t)| ≤ C_ext * eps * (b - a) := by
    rw [hext_sub]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ ext_int t - ext_main t) (C := C_ext * eps) fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht
      have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
      have ht_pos : 0 < t := lt_trans ha ht.1
      rw [Real.norm_eq_abs]
      have hs := sphere_coord_mul_testFunction_bound (mul_nonneg heps_pos.le ht_pos.le) t i φ
        htaylor
      have hG_t := hG_bd eps heps_G t htIcc
      rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3))] at hG_t
      have heq_sub : ext_int t - ext_main t = (eps * t) ^ 2 * G_ext t *
          ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
                φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) -
            (4 * Real.pi / 3) * (eps * t) * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) := by
        dsimp [ext_int, ext_main]; ring
      have hpow : eps ^ (4 : ℕ) * eps ^ (-3 : ℝ) = eps := by
        rw [← Real.rpow_natCast eps 4, ← Real.rpow_add heps_pos]; norm_num
      rw [heq_sub, abs_mul, abs_mul, abs_of_pos (pow_pos (mul_pos heps_pos ht_pos) 2)]
      calc (eps * t) ^ 2 * |G_ext t| * _
          ≤ (eps * t) ^ 2 * (CG * eps ^ (-3 : ℝ)) * (4 * Real.pi * M₂ * (eps * t) ^ 2) := by
            gcongr
        _ = 4 * Real.pi * M₂ * CG * t ^ 4 * (eps ^ (4 : ℕ) * eps ^ (-3 : ℝ)) := by ring
        _ = 4 * Real.pi * M₂ * CG * t ^ 4 * eps := by rw [hpow]
        _ ≤ 4 * Real.pi * M₂ * CG * b ^ 4 * eps :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 4) (by positivity))
              heps_pos.le
        _ = C_ext * eps := rfl
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] at h
  have htot : sdwCanonicalMomResidual cVisc A ρEps uEps ρ1 u1 u1r eps i φ -
      ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
        (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
       (4 * Real.pi / 3) * eps ^ 3 *
        (∫ t in a..b, t ^ 3 * G_ext t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))) =
      (-(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
        ∫ t in a..b, core_main t) + ((∫ t in a..b, ext_int t) - (∫ t in a..b, ext_main t)) := by
    calc sdwCanonicalMomResidual cVisc A ρEps uEps ρ1 u1 u1r eps i φ -
          ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
            (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
           (4 * Real.pi / 3) * eps ^ 3 *
            (∫ t in a..b, t ^ 3 * G_ext t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))
        = (-(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) +
            ∫ t in a..b, ext_int t) -
          ((∫ t in a..b, core_main t) + (∫ t in a..b, ext_main t)) :=
          congrArg₂ (· - ·) hres_split (congrArg₂ (· + ·) hcore_lead hext_lead)
      _ = _ := by ring
  rw [htot]
  calc |(-(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) -
          ∫ t in a..b, core_main t) + ((∫ t in a..b, ext_int t) - (∫ t in a..b, ext_main t))|
      ≤ _ + _ := abs_add_le _ _
    _ ≤ C_core * eps * (b - a) + C_ext * eps * (b - a) := add_le_add hbi1 hbi2
    _ = (C_core + C_ext) * (b - a) * eps := by ring

/-- Specialization of `sdwCanonicalMomResidual_asymptotic` directly to an `IsRadialNSPSolOn`
solution on `{ (r, t) | 0 < r ∧ 0 < t }`. -/
theorem sdwCanonicalMomResidual_asymptotic_of_radNSP {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hG_O : IsLocallyUniformlyBigO
      (fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t) +
        ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
        cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t)
      (fun eps ↦ eps ^ (-3 : ℝ)))
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    (fun eps ↦ sdwCanonicalMomResidual cVisc A (fun t ↦ α t * eps ^ (-3 : ℝ))
        (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ -
      ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
        (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
       (4 * Real.pi / 3) * eps ^ 3 *
        (∫ t in a..b, t ^ 3 *
          (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
            cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
          fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hmass, hmom⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol
  exact sdwCanonicalMomResidual_asymptotic hα hβ hν hρ1 hu1 hu1_c2 hu1r hmass hmom hf1 hG_O i φ ha
    hab hsupp

end WeakMomentumAsymptotics

end

end

end Papers.arxiv_2508_12492

