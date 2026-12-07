/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v3,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Gaussian
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sphere Input, AWGN Output Density $Q^{cc}$, Bessel Formula, and Typical Concentration

This module formalizes the uniform-sphere input law, the induced AWGN output distribution $Q^{cc}$,
the isotropic Gaussian target output $Q^*$, the exact modified-Bessel density formula
(`\label{QccN}`, Appendix C), and the second-order norm moments and Chebyshev concentration on
$\mathcal{P}_n^*$ (Remark 4 and lines 938–940) from `main.tex`
(`arXiv:2501.10953`):

1. **Sphere input, $Q^{cc}$, and $Q^*$**:
   `sphereUniformMeasure`, `qccMeasure`, `qccDensity`, `qStarDensity`, and `qStarMeasure`, together
   with probability-measure instances, exact Lebesgue density representations
   (`qccMeasure_eq_withDensity`, `qStarMeasure_eq_withDensity`), positivity, measurability, and
   continuity.
2. **Exact modified-Bessel formula (`\label{QccN}`, Appendix C)**:
   `qccDensity_eq_besselI` for every dimension $n \ge 1$ ($n = 1$ via `cosh` and $I_{-1/2}$;
   $n \ge 2$ via the symmetric Beta projection law and Poisson's integral).
3. **Output norm moments and concentration on $\mathcal{P}_n^*$ (Remark 4 and lines 938–940)**:
   `typicalOutputSet`, `integral_norm_sq_qccMeasure`, `variance_norm_sq_qccMeasure`,
   `qccMeasure_compl_typicalOutputSet_le`, and convergence for $\Delta_n = \sqrt{\log n / n}$,
   uniformly over bounded $\Gamma$-intervals.

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `sphereUniformMeasure`, `sphereUniformMeasure_def`, `isProbabilityMeasure_sphereUniformMeasure`,
  `ae_norm_eq_of_sphereUniformMeasure`, `ae_norm_sq_eq_of_sphereUniformMeasure`,
  `memLp_norm_sq_sphereUniformMeasure`, `integral_norm_sq_sphereUniformMeasure`.
* `qccMeasure`, `qccMeasure_def`, `isProbabilityMeasure_qccMeasure`, `qccDensity`,
  `qccDensity_def`, `qccDensity_nonneg`, `qccDensity_pos`, `continuous_qccDensity`,
  `measurable_qccDensity`, `qccMeasure_eq_withDensity`.
* `qStarDensity`, `qStarDensity_def`, `qStarDensity_pos`, `continuous_qStarDensity`,
  `measurable_qStarDensity`, `qStarMeasure`, `qStarMeasure_def`, `qStarMeasure_eq_withDensity`.
* `qccDensity_eq_besselI`.
* `typicalOutputSet`, `typicalOutputSet_def`, `mem_typicalOutputSet_iff`,
  `measurableSet_typicalOutputSet`, `memLp_norm_sq_qccMeasure`, `integral_norm_sq_qccMeasure`,
  `variance_norm_sq_qccMeasure`, `qccMeasure_compl_typicalOutputSet_le`,
  `qccMeasure_compl_typicalOutputSet_sqrt_log_le`,
  `tendsto_qccMeasure_compl_typicalOutputSet_sqrt_log`,
  `tendsto_uniform_qccMeasure_compl_typicalOutputSet_sqrt_log`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Lemma 5 (`\label{QccN}`, Appendix C): `qccDensity_eq_besselI`.
* Remark 4 and lines 938–940: `typicalOutputSet`, `integral_norm_sq_qccMeasure`,
  `variance_norm_sq_qccMeasure`, `qccMeasure_compl_typicalOutputSet_le`,
  `tendsto_qccMeasure_compl_typicalOutputSet_sqrt_log`,
  `tendsto_uniform_qccMeasure_compl_typicalOutputSet_sqrt_log`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### Uniform sphere input, output distribution $Q^{cc}$, and Gaussian output $Q^*$ -/

section SphereAndQcc

/-- The uniform probability measure on the $(n - 1)$-sphere of radius `R` in
`EuclideanSpace ℝ (Fin n)`. When `n = 0`, the unit sphere is empty and this is the zero measure.
-/
def sphereUniformMeasure (n : ℕ) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      R • (u : EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `sphereUniformMeasure`. -/
theorem sphereUniformMeasure_def (n : ℕ) (R : ℝ) :
    sphereUniformMeasure n R =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Finite-measure instance for `sphereUniformMeasure n R`. -/
instance instIsFiniteMeasureSphereUniformMeasure (n : ℕ) (R : ℝ) :
    IsFiniteMeasure (sphereUniformMeasure n R) := by
  rw [sphereUniformMeasure_def]; infer_instance

/-- Probability-measure instance for `sphereUniformMeasure n R` when `n ≠ 0`. -/
instance instIsProbabilityMeasureSphereUniformMeasure (n : ℕ) [NeZero n] (R : ℝ) :
    IsProbabilityMeasure (sphereUniformMeasure n R) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      simpa [finrank_euclideanSpace_fin] using NeZero.pos n)
  rw [sphereUniformMeasure_def]; infer_instance

/-- For `1 ≤ n`, `sphereUniformMeasure n R` is a probability measure. -/
theorem isProbabilityMeasure_sphereUniformMeasure {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    IsProbabilityMeasure (sphereUniformMeasure n R) := by
  have : NeZero n := ⟨by omega⟩
  exact instIsProbabilityMeasureSphereUniformMeasure n R

/-- For `0 ≤ R`, a sample from `sphereUniformMeasure n R` has norm `R` almost surely. -/
theorem ae_norm_eq_of_sphereUniformMeasure {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ x ∂sphereUniformMeasure n R, ‖x‖ = R := by
  rw [sphereUniformMeasure_def]
  refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_norm measurable_const)).2 ?_
  refine .of_forall fun u ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg hR, norm_eq_of_mem_sphere u, mul_one]

/-- A sample from `sphereUniformMeasure n R` has squared norm `R ^ 2` almost surely. -/
theorem ae_norm_sq_eq_of_sphereUniformMeasure (n : ℕ) (R : ℝ) :
    ∀ᵐ x ∂sphereUniformMeasure n R, ‖x‖ ^ 2 = R ^ 2 := by
  rw [sphereUniformMeasure_def]
  refine (ae_map_iff (by fun_prop)
    (measurableSet_eq_fun (measurable_norm.pow_const 2) measurable_const)).2 ?_
  refine .of_forall fun u ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one, sq_abs]

/-- The squared norm `x ↦ ‖x‖ ^ 2` lies in `Lᵖ` under `sphereUniformMeasure n R` for every
`p : ℝ≥0∞`. -/
theorem memLp_norm_sq_sphereUniformMeasure (n : ℕ) (R : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) p (sphereUniformMeasure n R) := by
  refine MemLp.of_bound (by fun_prop) (R ^ 2) ?_
  filter_upwards [ae_norm_sq_eq_of_sphereUniformMeasure n R] with x hx
  rw [Real.norm_eq_abs, hx, abs_of_nonneg (sq_nonneg R)]

/-- For `1 ≤ n`, the expected squared norm under `sphereUniformMeasure n R` equals `R ^ 2`. -/
theorem integral_norm_sq_sphereUniformMeasure {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂sphereUniformMeasure n R = R ^ 2 := by
  have := isProbabilityMeasure_sphereUniformMeasure hn R
  rw [integral_congr_ae (ae_norm_sq_eq_of_sphereUniformMeasure n R), integral_const,
    probReal_univ, one_smul]

/-- The AWGN output distribution $Q^{cc}$ induced by `sphereUniformMeasure n R` passed through
`awgnVectorKernel n N`. -/
def qccMeasure (n : ℕ) (R N : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  awgnVectorKernel n N ∘ₘ sphereUniformMeasure n R

/-- Definitional unfolding of `qccMeasure`. -/
theorem qccMeasure_def (n : ℕ) (R N : ℝ) :
    qccMeasure n R N = awgnVectorKernel n N ∘ₘ sphereUniformMeasure n R :=
  rfl

/-- Finite-measure instance for `qccMeasure n R N`. -/
instance instIsFiniteMeasureQccMeasure (n : ℕ) (R N : ℝ) :
    IsFiniteMeasure (qccMeasure n R N) := by
  rw [qccMeasure_def]; infer_instance

/-- Probability-measure instance for `qccMeasure n R N` when `n ≠ 0`. -/
instance instIsProbabilityMeasureQccMeasure (n : ℕ) [NeZero n] (R N : ℝ) :
    IsProbabilityMeasure (qccMeasure n R N) := by
  rw [qccMeasure_def]; infer_instance

/-- For `1 ≤ n`, `qccMeasure n R N` is a probability measure. -/
theorem isProbabilityMeasure_qccMeasure {n : ℕ} (hn : 1 ≤ n) (R N : ℝ) :
    IsProbabilityMeasure (qccMeasure n R N) := by
  have : NeZero n := ⟨by omega⟩
  exact instIsProbabilityMeasureQccMeasure n R N

/-- The explicit Lebesgue density $Q^{cc}(y)$ of the AWGN output induced by a uniform sphere
input of radius `R` and noise variance `N`, defined as an average over the unit sphere so that it is
everywhere positive and continuous (including at `y = 0`) when `1 ≤ n` and `0 < N`. -/
def qccDensity (n : ℕ) (R N : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N))
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `qccDensity`. -/
theorem qccDensity_def (n : ℕ) (R N : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    qccDensity n R N y =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

private lemma abs_qccIntegrand_le {n : ℕ} {R N M : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ≤ M) :
    ‖(2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N))‖ ≤
      |(2 * Real.pi * N) ^ (-(n : ℝ) / 2)| * Real.exp (M ^ 2 / |2 * N|) := by
  have hsq : ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hexp_arg : -‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N) ≤ M ^ 2 / |2 * N| := by
    rcases le_or_gt 0 (2 * N) with hN | hN
    · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN).trans
        (div_nonneg (pow_nonneg ((norm_nonneg _).trans hy) 2) (abs_nonneg _))
    · rw [abs_of_neg hN, show -‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N) =
          ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (-(2 * N)) by ring]
      exact div_le_div_of_nonneg_right hsq (neg_pos.mpr hN).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (abs_nonneg _)

private lemma integrable_qccDensity_integrand (n : ℕ) (R N : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  refine Integrable.of_bound (by fun_prop)
    (|(2 * Real.pi * N) ^ (-(n : ℝ) / 2)| * Real.exp ((‖y‖ + |R|) ^ 2 / |2 * N|))
    (.of_forall fun u ↦ abs_qccIntegrand_le u ?_)
  calc ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖
      ≤ ‖y‖ + ‖R • (u : EuclideanSpace ℝ (Fin n))‖ := norm_sub_le _ _
    _ = ‖y‖ + |R| := by rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]

/-- For `0 < N`, `qccDensity n R N y` is nonnegative everywhere. -/
theorem qccDensity_nonneg (n : ℕ) (R : ℝ) {N : ℝ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ qccDensity n R N y := by
  rw [qccDensity_def]; exact integral_nonneg fun u ↦ by positivity

/-- For `1 ≤ n` and `0 < N`, `qccDensity n R N y` is strictly positive for every `y`,
including `y = 0`. -/
theorem qccDensity_pos {n : ℕ} (hn : 1 ≤ n) (R : ℝ) {N : ℝ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < qccDensity n R N y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      simpa [finrank_euclideanSpace_fin] using (by omega : 0 < n))
  rw [qccDensity_def, integral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N))) = Set.univ := by
      ext u; simp only [Function.mem_support, Set.mem_univ, iff_true]; positivity
    rw [hsupp, measure_univ]; exact zero_lt_one
  · exact .of_forall fun u ↦ by positivity
  · exact integrable_qccDensity_integrand n R N y

/-- `qccDensity n R N` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_qccDensity (n : ℕ) (R N : ℝ) : Continuous (qccDensity n R N) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let F : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun y u ↦ (2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N))
  let B : ℝ := |(2 * Real.pi * N) ^ (-(n : ℝ) / 2)| *
    Real.exp ((1 + ‖y₀‖ + |R|) ^ 2 / |2 * N|)
  change ContinuousAt (fun y ↦ ∫ u, F y u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) y₀
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    ?_ (integrable_const B) (.of_forall fun u ↦ by fun_prop)
  filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
  refine .of_forall fun u ↦ abs_qccIntegrand_le u ?_
  calc ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖
      ≤ ‖y - y₀‖ + ‖y₀ - R • (u : EuclideanSpace ℝ (Fin n))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 + (‖y₀‖ + |R|) := by
        gcongr
        · exact (Metric.mem_ball.mp hy).le
        · calc ‖y₀ - R • (u : EuclideanSpace ℝ (Fin n))‖
              ≤ ‖y₀‖ + ‖R • (u : EuclideanSpace ℝ (Fin n))‖ := norm_sub_le _ _
            _ = ‖y₀‖ + |R| := by
                rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]
    _ = 1 + ‖y₀‖ + |R| := by ring

/-- `qccDensity n R N` is Borel measurable. -/
@[fun_prop]
theorem measurable_qccDensity (n : ℕ) (R N : ℝ) : Measurable (qccDensity n R N) :=
  (continuous_qccDensity n R N).measurable

/-- For positive noise variance `0 < N`, `qccMeasure n R N` has Lebesgue density `qccDensity n R N`.
-/
theorem qccMeasure_eq_withDensity (n : ℕ) (R : ℝ) {N : ℝ} (hN : 0 < N) :
    qccMeasure n R N =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qccDensity n R N y)) := by
  ext s hs
  rw [qccMeasure_def, Measure.bind_apply hs (awgnVectorKernel n N).aemeasurable,
    withDensity_apply _ hs]
  have hker : ∀ x : EuclideanSpace ℝ (Fin n),
      awgnVectorKernel n N x s =
        ∫⁻ y in s, ENNReal.ofReal ((2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * N))) ∂volume := fun x ↦ by
    rw [awgnVectorKernel_eq_withDensity n hN x, withDensity_apply _ hs]
  simp_rw [hker]
  rw [sphereUniformMeasure_def, lintegral_map (by fun_prop) (by fun_prop)]
  let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun u y ↦ ENNReal.ofReal ((2 * Real.pi * N) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N)))
  have hF : Measurable (Function.uncurry F) := by fun_prop
  calc ∫⁻ u, ∫⁻ y in s, F u y ∂volume ∂μS
      = ∫⁻ y in s, ∫⁻ u, F u y ∂μS ∂volume :=
        lintegral_lintegral_swap (μ := μS) (ν := volume.restrict s) hF.aemeasurable
    _ = ∫⁻ y in s, ENNReal.ofReal (qccDensity n R N y) ∂volume := by
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        rw [qccDensity_def]
        exact (ofReal_integral_eq_lintegral_ofReal (integrable_qccDensity_integrand n R N y)
          (.of_forall fun u ↦ by positivity)).symm

/-- The density of the capacity-achieving isotropic Gaussian output distribution
$Q^* = \mathcal{N}(0, (\Gamma + N) I_n)$. -/
def qStarDensity (n : ℕ) (Γ N : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * (Γ + N)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N)))

/-- Definitional unfolding of `qStarDensity`. -/
theorem qStarDensity_def (n : ℕ) (Γ N : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    qStarDensity n Γ N y =
      (2 * Real.pi * (Γ + N)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N))) :=
  rfl

/-- For `0 < Γ + N`, `qStarDensity n Γ N y` is strictly positive everywhere. -/
theorem qStarDensity_pos (n : ℕ) {Γ N : ℝ} (hGN : 0 < Γ + N)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < qStarDensity n Γ N y := by
  rw [qStarDensity_def]; positivity

/-- `qStarDensity n Γ N` is continuous. -/
theorem continuous_qStarDensity (n : ℕ) (Γ N : ℝ) : Continuous (qStarDensity n Γ N) := by
  unfold qStarDensity; fun_prop

/-- `qStarDensity n Γ N` is Borel measurable. -/
@[fun_prop]
theorem measurable_qStarDensity (n : ℕ) (Γ N : ℝ) : Measurable (qStarDensity n Γ N) :=
  (continuous_qStarDensity n Γ N).measurable

/-- The isotropic Gaussian output measure $Q^* = \mathcal{N}(0, (\Gamma + N) I_n)$. -/
def qStarMeasure (n : ℕ) (Γ N : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (((Γ + N).toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `qStarMeasure`. -/
theorem qStarMeasure_def (n : ℕ) (Γ N : ℝ) :
    qStarMeasure n Γ N =
      multivariateGaussian 0 (((Γ + N).toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

/-- Probability-measure instance for `qStarMeasure n Γ N`. -/
instance instIsProbabilityMeasureQStarMeasure (n : ℕ) (Γ N : ℝ) :
    IsProbabilityMeasure (qStarMeasure n Γ N) := by
  rw [qStarMeasure_def]; infer_instance

/-- For `0 < Γ + N`, `qStarMeasure n Γ N` has Lebesgue density `qStarDensity n Γ N`. -/
theorem qStarMeasure_eq_withDensity (n : ℕ) {Γ N : ℝ} (hGN : 0 < Γ + N) :
    qStarMeasure n Γ N =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qStarDensity n Γ N y)) := by
  have h : qStarMeasure n Γ N = awgnVectorKernel n (Γ + N) 0 := by
    rw [qStarMeasure_def, awgnVectorKernel_apply]
  rw [h, awgnVectorKernel_eq_withDensity n hGN 0]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp [qStarDensity_def]

end SphereAndQcc

/-! ### Lemma 5 (`\label{QccN}`, Appendix C): Bessel formula for $Q^{cc}$ -/

section BesselFormula

private lemma integral_exp_inner_uniformSphereMeasure_eq_one
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Real.exp ⟪v, (u : EuclideanSpace ℝ (Fin 1))⟫
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * Real.Gamma ((1 : ℝ) / 2) *
        ‖v‖ ^ (-((1 : ℝ) / 2 - 1)) * Real.besselI ((1 : ℝ) / 2 - 1) ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne'])⟩
  have he_inner : ⟪v, (e : EuclideanSpace ℝ (Fin 1))⟫ = ‖v‖ := by
    dsimp only [e]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_right₀ _ hv_pos.ne']
  rw [integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one (by simp) v e, he_inner]
  have hI : Real.besselI ((1 : ℝ) / 2 - 1) ‖v‖ = √(2 / (Real.pi * ‖v‖)) * Real.cosh ‖v‖ := by
    rw [show (1 : ℝ) / 2 - 1 = -1 / 2 by ring]; exact Real.besselI_neg_one_half hv_pos
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) = (√2)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hvpow : ‖v‖ ^ (-((1 : ℝ) / 2 - 1)) = √‖v‖ := by
    rw [show -((1 : ℝ) / 2 - 1) = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
  have hcancel : (√2)⁻¹ * √Real.pi * √‖v‖ * √(2 / (Real.pi * ‖v‖)) = 1 := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr hv_pos).ne']
  rw [hI, Real.Gamma_one_half_eq, h2, hvpow]
  linear_combination -Real.cosh ‖v‖ * hcancel

private lemma integral_exp_inner_uniformSphereMeasure_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) *
        ‖v‖ ^ (-((n : ℝ) / 2 - 1)) * Real.besselI ((n : ℝ) / 2 - 1) ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  let ν : ℝ := (n : ℝ) / 2 - 1
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  have hmap := map_inner_uniformSphereMeasure hd2 v
  simp only [finrank_euclideanSpace_fin] at hmap
  have hint_map :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        ∫ x, Real.exp (‖v‖ * (-1 + 2 * x)) ∂betaMeasure a a := by
    calc _ = ∫ t, Real.exp t ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫)) := by
          rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ t, Real.exp t ∂((betaMeasure a a).map (fun x ↦ ‖v‖ * (-1 + 2 * x))) := by rw [hmap]
      _ = ∫ x, Real.exp (‖v‖ * (-1 + 2 * x)) ∂betaMeasure a a := by
          rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hint_map, integral_betaMeasure_eq_one_div_beta_smul ha ha, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [smul_eq_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun s : ℝ ↦ (1 - s ^ 2) ^ (a - 1) * Real.exp (‖v‖ * s))
    (a := (0 : ℝ)) (b := 1) two_ne_zero (-1)
  rw [mul_zero, zero_add, show (2 : ℝ) * 1 + -1 = 1 by ring, smul_eq_mul] at hcomp
  have hleft : ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (a - 1) *
        Real.exp (‖v‖ * (-1 + 2 * x)) =
      2⁻¹ * 4 ^ (-(a - 1)) *
        ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (a - 1) * Real.exp (‖v‖ * s) := by
    have hcongr : ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (a - 1) *
          Real.exp (‖v‖ * (-1 + 2 * x)) =
        4 ^ (-(a - 1)) * ∫ x in (0 : ℝ)..1,
          (1 - (2 * x + -1) ^ 2) ^ (a - 1) * Real.exp (‖v‖ * (2 * x + -1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      have h4x : (1 - (2 * x + -1) ^ 2) ^ (a - 1) =
          4 ^ (a - 1) * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by
        rw [show 1 - (2 * x + -1) ^ 2 = 4 * x * (1 - x) by ring,
          Real.mul_rpow (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),
          Real.mul_rpow (by norm_num) hx.1, mul_assoc]
      have h4inv : (4 : ℝ) ^ (-(a - 1)) * 4 ^ (a - 1) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      rw [h4x, show 2 * x + -1 = -1 + 2 * x by ring]
      calc x ^ (a - 1) * (1 - x) ^ (a - 1) * Real.exp (‖v‖ * (-1 + 2 * x))
          = (4 ^ (-(a - 1)) * 4 ^ (a - 1)) *
              (x ^ (a - 1) * (1 - x) ^ (a - 1) * Real.exp (‖v‖ * (-1 + 2 * x))) := by
            rw [h4inv, one_mul]
        _ = 4 ^ (-(a - 1)) * (4 ^ (a - 1) * (x ^ (a - 1) * (1 - x) ^ (a - 1)) *
              Real.exp (‖v‖ * (-1 + 2 * x))) := by ring
    rw [hcongr, hcomp]; ring
  have hpoisson := Real.besselI_eq_poisson_integral hν hv_pos
  have hsym : ∫ s in (-1 : ℝ)..1, Real.exp (-‖v‖ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (a - 1) * Real.exp (‖v‖ * s) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ Real.exp (-‖v‖ * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 : ν - 1 / 2 = a - 1 := by dsimp [ν, a]; ring
    rw [neg_sq, mul_neg, neg_mul, neg_neg, h1, mul_comm]
  rw [hsym] at hpoisson
  have hnu_a : ν + 1 / 2 = a := by dsimp [ν, a]; ring
  have ha_half : a + 1 / 2 = (n : ℝ) / 2 := by dsimp [a]; ring
  have hG_a : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG_2a : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let I : ℝ := ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (a - 1) * Real.exp (‖v‖ * s)
  change Real.besselI ν ‖v‖ = (‖v‖ / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * √Real.pi) * I at hpoisson
  have hI_val : I = Real.Gamma a * √Real.pi * (‖v‖ / 2) ^ (-ν) * Real.besselI ν ‖v‖ := by
    have hdiv : (‖v‖ / 2) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (half_pos hv_pos) _).ne'
    calc I = (‖v‖ / 2) ^ (-ν) * (Real.Gamma a * √Real.pi) *
            ((‖v‖ / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * √Real.pi) * I) := by
          rw [hnu_a, Real.rpow_neg (half_pos hv_pos).le]; field_simp [hG_a, hpi, hdiv]
      _ = Real.Gamma a * √Real.pi * (‖v‖ / 2) ^ (-ν) * Real.besselI ν ‖v‖ := by
          rw [← hpoisson]; ring
  have hdup := Real.Gamma_mul_Gamma_add_half a
  rw [ha_half] at hdup
  have hbeta_val : beta a a = Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a) := by
    rw [ProbabilityTheory.beta, two_mul]
  have hpow_v : (‖v‖ / 2) ^ (-ν) = (2 : ℝ) ^ ν * ‖v‖ ^ (-ν) := by
    rw [Real.div_rpow hv_pos.le zero_le_two, Real.rpow_neg hv_pos.le,
      Real.rpow_neg zero_le_two, div_eq_mul_inv, inv_inv, mul_comm]
  have hpow_two : (2 : ℝ)⁻¹ * 4 ^ (-(a - 1)) * ((2 : ℝ) ^ (1 - 2 * a))⁻¹ = 1 := by
    have h4 : (4 : ℝ) ^ (-(a - 1)) = (2 : ℝ) ^ (-2 * a + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have h2inv : ((2 : ℝ) ^ (1 - 2 * a))⁻¹ = (2 : ℝ) ^ (2 * a - 1) := by
      rw [← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [h4, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, h2inv,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show -1 + (-2 * a + 2) + (2 * a - 1) = 0 by ring, Real.rpow_zero]
  have hdup_ratio : Real.Gamma (2 * a) / Real.Gamma a * √Real.pi =
      Real.Gamma ((n : ℝ) / 2) * ((2 : ℝ) ^ (1 - 2 * a))⁻¹ := by
    have h2ne : (2 : ℝ) ^ (1 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hG_a, h2ne]; linarith [hdup]
  rw [hleft]
  change 1 / beta a a * (2⁻¹ * 4 ^ (-(a - 1)) * I) = _
  rw [hI_val, hbeta_val, hpow_v]
  calc 1 / (Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a)) *
        ((2 : ℝ)⁻¹ * 4 ^ (-(a - 1)) *
          (Real.Gamma a * √Real.pi * ((2 : ℝ) ^ ν * ‖v‖ ^ (-ν)) * Real.besselI ν ‖v‖))
      = (Real.Gamma (2 * a) / Real.Gamma a * √Real.pi) *
          ((2 : ℝ)⁻¹ * 4 ^ (-(a - 1))) * (2 : ℝ) ^ ν * ‖v‖ ^ (-ν) * Real.besselI ν ‖v‖ := by
        field_simp [hG_a, hG_2a]
    _ = (2 : ℝ) ^ ν * Real.Gamma ((n : ℝ) / 2) * ‖v‖ ^ (-ν) * Real.besselI ν ‖v‖ *
          ((2 : ℝ)⁻¹ * 4 ^ (-(a - 1)) * ((2 : ℝ) ^ (1 - 2 * a))⁻¹) := by
        rw [hdup_ratio]; ring
    _ = (2 : ℝ) ^ ν * Real.Gamma ((n : ℝ) / 2) * ‖v‖ ^ (-ν) * Real.besselI ν ‖v‖ := by
        rw [hpow_two, mul_one]

/-- **Exact modified-Bessel formula for the $Q^{cc}$ density**:
for `1 ≤ n`, `0 < R`, `0 < N`, and `y ≠ 0`,
`qccDensity n R N y` equals
`Γ(n / 2) / (2 * (π * N) ^ (n / 2)) * exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
  (N / (R * ‖y‖)) ^ (n / 2 - 1) * I_{n / 2 - 1}(R * ‖y‖ / N)`. -/
theorem qccDensity_eq_besselI {n : ℕ} (hn : 1 ≤ n) {R N : ℝ} (hR : 0 < R) (hN : 0 < N)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    qccDensity n R N y =
      Real.Gamma ((n : ℝ) / 2) / (2 * (Real.pi * N) ^ ((n : ℝ) / 2)) *
        Real.exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
        (N / (R * ‖y‖)) ^ ((n : ℝ) / 2 - 1) *
        Real.besselI ((n : ℝ) / 2 - 1) (R * ‖y‖ / N) := by
  let v : EuclideanSpace ℝ (Fin n) := (R / N) • y
  have hv_ne : v ≠ 0 := smul_ne_zero (div_pos hR hN).ne' hy
  have hv_norm : ‖v‖ = R * ‖y‖ / N := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR hN).le]; ring
  have hfactor : qccDensity n R N y =
      (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * Real.exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [qccDensity_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hnorm_sq : ‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * R * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ + R ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, norm_eq_of_mem_sphere u, one_pow, mul_one]; ring
    have hexp_eq : -‖y - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (2 * N) =
        -(R ^ 2 + ‖y‖ ^ 2) / (2 * N) + ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [hnorm_sq]; dsimp only [v]; rw [real_inner_smul_left]; field_simp [hN.ne']; ring
    dsimp only
    rw [hexp_eq, Real.exp_add]; ring
  have hsphere :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) *
          ‖v‖ ^ (-((n : ℝ) / 2 - 1)) * Real.besselI ((n : ℝ) / 2 - 1) ‖v‖ := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simpa using integral_exp_inner_uniformSphereMeasure_eq_one hv_ne
    · exact integral_exp_inner_uniformSphereMeasure_of_two_le hn2 hv_ne
  rw [hfactor, hsphere, hv_norm]
  have hκ_pos : 0 < R * ‖y‖ / N := div_pos (mul_pos hR (norm_pos_iff.mpr hy)) hN
  have hrpow_inv : (R * ‖y‖ / N) ^ (-((n : ℝ) / 2 - 1)) =
      (N / (R * ‖y‖)) ^ ((n : ℝ) / 2 - 1) := by
    rw [Real.rpow_neg hκ_pos.le, ← Real.inv_rpow hκ_pos.le, inv_div]
  have h2_piN : (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) =
      (2 * (Real.pi * N) ^ ((n : ℝ) / 2))⁻¹ := by
    rw [show 2 * Real.pi * N = 2 * (Real.pi * N) by ring,
      Real.mul_rpow zero_le_two (by positivity),
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity : 0 ≤ Real.pi * N)]
    have h2prod : (2 : ℝ) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add two_pos, show -((n : ℝ) / 2) + ((n : ℝ) / 2 - 1) = -1 by ring,
        Real.rpow_neg_one]
    rw [mul_right_comm, h2prod, mul_inv]
  rw [hrpow_inv, div_eq_mul_inv]
  calc (2 * Real.pi * N) ^ (-(n : ℝ) / 2) * Real.exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) *
          (N / (R * ‖y‖)) ^ ((n : ℝ) / 2 - 1) * Real.besselI ((n : ℝ) / 2 - 1) (R * ‖y‖ / N))
      = ((2 * Real.pi * N) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2 - 1)) *
          Real.Gamma ((n : ℝ) / 2) * Real.exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
          (N / (R * ‖y‖)) ^ ((n : ℝ) / 2 - 1) * Real.besselI ((n : ℝ) / 2 - 1) (R * ‖y‖ / N) := by
        ring
    _ = Real.Gamma ((n : ℝ) / 2) * (2 * (Real.pi * N) ^ ((n : ℝ) / 2))⁻¹ *
          Real.exp (-(R ^ 2 + ‖y‖ ^ 2) / (2 * N)) *
          (N / (R * ‖y‖)) ^ ((n : ℝ) / 2 - 1) * Real.besselI ((n : ℝ) / 2 - 1) (R * ‖y‖ / N) := by
        rw [h2_piN]; ring

end BesselFormula

/-! ### Output norm moments and typical output annulus $\mathcal{P}_n^*$ -/

section MomentsAndConcentration

/-- The typical output annulus $\mathcal{P}_n^*$ around normalized squared norm `Γ + N` with
tolerance `Δ`: `{ y | Γ + N - Δ ≤ ‖y‖ ^ 2 / n ∧ ‖y‖ ^ 2 / n ≤ Γ + N + Δ }`. -/
def typicalOutputSet (n : ℕ) (Γ N Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { y | Γ + N - Δ ≤ ‖y‖ ^ 2 / (n : ℝ) ∧ ‖y‖ ^ 2 / (n : ℝ) ≤ Γ + N + Δ }

/-- Definitional unfolding of `typicalOutputSet`. -/
theorem typicalOutputSet_def (n : ℕ) (Γ N Δ : ℝ) :
    typicalOutputSet n Γ N Δ =
      { y | Γ + N - Δ ≤ ‖y‖ ^ 2 / (n : ℝ) ∧ ‖y‖ ^ 2 / (n : ℝ) ≤ Γ + N + Δ } :=
  rfl

/-- Membership characterization for `typicalOutputSet`. -/
@[simp, grind =]
theorem mem_typicalOutputSet_iff {n : ℕ} {Γ N Δ : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ typicalOutputSet n Γ N Δ ↔
      Γ + N - Δ ≤ ‖y‖ ^ 2 / (n : ℝ) ∧ ‖y‖ ^ 2 / (n : ℝ) ≤ Γ + N + Δ :=
  Iff.rfl

/-- `typicalOutputSet n Γ N Δ` is Borel measurable. -/
@[measurability]
theorem measurableSet_typicalOutputSet (n : ℕ) (Γ N Δ : ℝ) :
    MeasurableSet (typicalOutputSet n Γ N Δ) := by
  rw [typicalOutputSet_def]
  exact (measurableSet_le measurable_const ((measurable_norm.pow_const 2).div_const _)).inter
    (measurableSet_le ((measurable_norm.pow_const 2).div_const _) measurable_const)

private lemma qccMeasure_eq_map_add (n : ℕ) (R N : ℝ) :
    qccMeasure n R N =
      ((sphereUniformMeasure n R).prod
        (multivariateGaussian 0 ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).map
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) := by
  let μX := sphereUniformMeasure n R
  let S : Matrix (Fin n) (Fin n) ℝ := (N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (NNReal.coe_nonneg N.toNNReal)
  have hker : ∀ x : EuclideanSpace ℝ (Fin n), awgnVectorKernel n N x = μZ.map (fun z ↦ x + z) :=
    fun x ↦ by
      simpa [μZ, S, one_smul, smul_zero, add_zero, awgnVectorKernel_apply] using
        (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) hS x 1).symm
  ext s hs
  rw [qccMeasure_def, Measure.bind_apply hs (awgnVectorKernel n N).aemeasurable,
    Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  rw [hker x, Measure.map_apply (by fun_prop) hs]; rfl

private lemma memLp_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal μ v) := by
  have h4 := memLp_id_gaussianReal 4 (μ := μ) (v := v)
  have htriple : ENNReal.HolderTriple 4 4 2 := ⟨by
    simp_rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl,
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    norm_cast; norm_num⟩
  simpa [sq] using h4.fun_mul h4 (hpqr := htriple)

private lemma multivariateGaussian_diag_eq_map_pi (n : ℕ) (N : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
  simpa [awgnVectorKernel_apply] using awgnVectorKernel_eq_map_pi n N 0

private lemma memLp_norm_sq_multivariateGaussian_diag (n : ℕ) (N : ℝ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) 2
      (multivariateGaussian 0 ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rw [multivariateGaussian_diag_eq_map_pi, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  have hsum : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ∘
      ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)) = fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y; simp [MeasurableEquiv.coe_toLp, EuclideanSpace.real_norm_sq_eq]
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_sq_gaussianReal 0 N.toNNReal).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) i)

private lemma memLp_two_inner_prod_sphere_gaussian (n : ℕ) (R N : ℝ) :
    MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪p.1, p.2⟫)
      2 ((sphereUniformMeasure n R).prod
        (multivariateGaussian 0 ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
  let μX := sphereUniformMeasure n R
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hZ2 : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (2 * |R|) * ‖p.2‖) 2 (μX.prod μZ) :=
    ((IsGaussian.memLp_id μZ 2 (by simp)).norm.comp_snd μX).const_mul (2 * |R|)
  refine hZ2.mono (by fun_prop) ?_
  filter_upwards [(measurePreserving_fst (μ := μX) (ν := μZ)).quasiMeasurePreserving.ae
    (ae_norm_sq_eq_of_sphereUniformMeasure n R)] with p hp
  have hp_abs : ‖p.1‖ = |R| := by
    have h1 : ‖p.1‖ ^ 2 = |R| ^ 2 := by rw [hp, sq_abs]
    nlinarith [norm_nonneg p.1, abs_nonneg R]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  calc 2 * |⟪p.1, p.2⟫|
      ≤ 2 * (‖p.1‖ * ‖p.2‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
    _ = 2 * |R| * ‖p.2‖ := by rw [hp_abs]; ring

/-- The squared output norm `y ↦ ‖y‖ ^ 2` lies in `L²(qccMeasure n R N)`. -/
theorem memLp_norm_sq_qccMeasure (n : ℕ) (R N : ℝ) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) 2 (qccMeasure n R N) := by
  let μX := sphereUniformMeasure n R
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  rw [qccMeasure_eq_map_add, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  have h_ae : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 + p.2‖ ^ 2)
      =ᵐ[μX.prod μZ] fun p ↦ R ^ 2 + (2 * ⟪p.1, p.2⟫ + ‖p.2‖ ^ 2) := by
    filter_upwards [(measurePreserving_fst (μ := μX) (ν := μZ)).quasiMeasurePreserving.ae
      (ae_norm_sq_eq_of_sphereUniformMeasure n R)] with p hp
    rw [norm_add_sq_real, hp]; ring
  exact ((memLp_const (R ^ 2)).add
    ((memLp_two_inner_prod_sphere_gaussian n R N).add
      ((memLp_norm_sq_multivariateGaussian_diag n N).comp_snd μX))).ae_eq h_ae.symm

private lemma integral_inner_multivariateGaussian_zero (n : ℕ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪x, z⟫ ∂multivariateGaussian 0
      ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hlin : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪x, z⟫) = (innerSL ℝ x) := by
    ext z; simp [innerSL_apply_apply]
  rw [hlin, ContinuousLinearMap.integral_comp_id_comm (IsGaussian.integrable_id (μ := μZ)),
    integral_id_multivariateGaussian, map_zero]

private lemma integral_inner_sq_multivariateGaussian_diag (n : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪x, z⟫ ^ 2 ∂multivariateGaussian 0
      ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = N * ‖x‖ ^ 2 := by
  let S : Matrix (Fin n) (Fin n) ℝ := (N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (NNReal.coe_nonneg N.toNNReal)
  have hLp : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪x, z⟫) 2 μZ := by
    refine ((IsGaussian.memLp_id μZ 2 (by simp)).norm.const_mul ‖x‖).mono (by fun_prop)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact abs_real_inner_le_norm x z
  have hvar := variance_eq_sub hLp
  have hcov : Var[fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪x, z⟫; μZ] =
      covarianceBilin μZ x x := by
    rw [← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  rw [hcov, covarianceBilin_multivariateGaussian hS, integral_inner_multivariateGaussian_zero,
    zero_pow two_ne_zero, sub_zero] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [← hvar]
  simp only [S, Real.coe_toNNReal N hN, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  simp_rw [dotProduct, ← sq, EuclideanSpace.real_norm_sq_eq]

private lemma integral_inner_mul_norm_sq_multivariateGaussian_diag (n : ℕ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪x, z⟫ * ‖z‖ ^ 2 ∂multivariateGaussian 0
      ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  let S : Matrix (Fin n) (Fin n) ℝ := (N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hsym : μZ.map (fun z : EuclideanSpace ℝ (Fin n) ↦ -z) = μZ := by
    simpa [μZ, S] using map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Matrix.PosSemidef.one.smul (NNReal.coe_nonneg N.toNNReal)) 0 (-1)
  have hneg : ∫ z, ⟪x, z⟫ * ‖z‖ ^ 2 ∂μZ = - ∫ z, ⟪x, z⟫ * ‖z‖ ^ 2 ∂μZ := by
    calc _ = ∫ z, ⟪x, z⟫ * ‖z‖ ^ 2 ∂(μZ.map (fun z ↦ -z)) := by rw [hsym]
      _ = ∫ z, ⟪x, -z⟫ * ‖-z‖ ^ 2 ∂μZ := integral_map (by fun_prop) (by fun_prop)
      _ = ∫ z, -(⟪x, z⟫ * ‖z‖ ^ 2) ∂μZ := by
          congr 1; ext z; simp [inner_neg_right, norm_neg]
      _ = - ∫ z, ⟪x, z⟫ * ‖z‖ ^ 2 ∂μZ := integral_neg _
  linarith

private lemma integral_norm_sq_multivariateGaussian_diag (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z, ‖z‖ ^ 2 ∂multivariateGaussian 0
      ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * N := by
  let μPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal
  rw [multivariateGaussian_diag_eq_map_pi, integral_map (by fun_prop) (by fun_prop)]
  have hsum : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ∘
      ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)) = fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y; simp [MeasurableEquiv.coe_toLp, EuclideanSpace.real_norm_sq_eq]
  change ∫ y : Fin n → ℝ,
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ))) y ∂μPi = _
  rw [hsum]
  dsimp only
  rw [integral_finsetSum Finset.univ (f := fun i (y : Fin n → ℝ) ↦ y i ^ 2) (fun i _ ↦
    ((memLp_sq_gaussianReal 0 N.toNNReal).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) i)).integrable
      one_le_two)]
  have hcoord : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ^ 2 ∂μPi = N := fun i ↦ by
    have heval : ∫ y : Fin n → ℝ, y i ^ 2 ∂μPi = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 N.toNNReal := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [heval, integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.coe_toNNReal N hN]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma variance_norm_sq_multivariateGaussian_diag (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    Var[fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2;
      multivariateGaussian 0 ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))] =
      2 * (n : ℝ) * N ^ 2 := by
  rw [multivariateGaussian_diag_eq_map_pi, variance_map (by fun_prop) (by fun_prop)]
  have hsum : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ∘
      ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)) = ∑ i : Fin n, fun y : Fin n → ℝ ↦ y i ^ 2 := by
    ext y; simp [MeasurableEquiv.coe_toLp, EuclideanSpace.real_norm_sq_eq]
  rw [hsum, variance_sum_pi (X := fun (_ : Fin n) (t : ℝ) ↦ t ^ 2)
    (fun _ ↦ memLp_sq_gaussianReal 0 N.toNNReal)]
  have hvar1 : Var[fun t : ℝ ↦ t ^ 2; gaussianReal 0 N.toNNReal] = 2 * N ^ 2 := by
    rw [variance_eq_sub (memLp_sq_gaussianReal 0 N.toNNReal)]
    have h4 : ∫ t : ℝ, (t ^ 2) ^ 2 ∂gaussianReal 0 N.toNNReal = 3 * N ^ 2 := by
      rw [show (fun t : ℝ ↦ (t ^ 2) ^ 2) = fun t ↦ (t - 0) ^ 4 by ext t; ring]
      simpa [Real.coe_toNNReal N hN] using integral_sub_pow_four_gaussianReal 0 N.toNNReal
    have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 N.toNNReal = N := by
      rw [integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.coe_toNNReal N hN]
    change (∫ t : ℝ, (t ^ 2) ^ 2 ∂gaussianReal 0 N.toNNReal) -
      (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 N.toNNReal) ^ 2 = 2 * N ^ 2
    rw [h4, h2]; ring
  simp_rw [hvar1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For `1 ≤ n` and `0 ≤ N`, the expected squared norm under `qccMeasure n R N` equals
`R ^ 2 + n * N`. -/
theorem integral_norm_sq_qccMeasure {n : ℕ} (hn : 1 ≤ n) (R : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ y, ‖y‖ ^ 2 ∂qccMeasure n R N = R ^ 2 + (n : ℝ) * N := by
  have := isProbabilityMeasure_sphereUniformMeasure hn R
  let μX := sphereUniformMeasure n R
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have h_ae : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 + p.2‖ ^ 2)
      =ᵐ[μX.prod μZ] fun p ↦ R ^ 2 + 2 * ⟪p.1, p.2⟫ + ‖p.2‖ ^ 2 := by
    filter_upwards [(measurePreserving_fst (μ := μX) (ν := μZ)).quasiMeasurePreserving.ae
      (ae_norm_sq_eq_of_sphereUniformMeasure n R)] with p hp
    rw [norm_add_sq_real, hp]
  have hU_int := (memLp_two_inner_prod_sphere_gaussian n R N).integrable one_le_two
  have hW_int := ((memLp_norm_sq_multivariateGaussian_diag n N).integrable one_le_two).comp_snd μX
  have hU_zero : ∫ p, 2 * ⟪p.1, p.2⟫ ∂(μX.prod μZ) = 0 := by
    have hz (x : EuclideanSpace ℝ (Fin n)) : ∫ z, 2 * ⟪x, z⟫ ∂μZ = 0 := by
      rw [integral_const_mul, integral_inner_multivariateGaussian_zero, mul_zero]
    rw [integral_prod _ hU_int, integral_congr_ae (.of_forall hz), integral_zero]
  have hW_val : ∫ p, ‖p.2‖ ^ 2 ∂(μX.prod μZ) = (n : ℝ) * N := by
    rw [integral_prod _ hW_int]
    simp_rw [integral_norm_sq_multivariateGaussian_diag n hN, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [qccMeasure_eq_map_add, integral_map (by fun_prop) (by fun_prop)]
  change ∫ p, ‖p.1 + p.2‖ ^ 2 ∂(μX.prod μZ) = R ^ 2 + (n : ℝ) * N
  rw [integral_congr_ae h_ae,
    integral_add ((integrable_const (R ^ 2)).fun_add hU_int) hW_int,
    integral_add (integrable_const (R ^ 2)) hU_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    hU_zero, hW_val, add_zero]

/-- For `1 ≤ n` and `0 ≤ N`, the variance of `‖y‖ ^ 2` under `qccMeasure n R N` equals
`4 * N * R ^ 2 + 2 * n * N ^ 2`. -/
theorem variance_norm_sq_qccMeasure {n : ℕ} (hn : 1 ≤ n) (R : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    Var[fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2; qccMeasure n R N] =
      4 * N * R ^ 2 + 2 * (n : ℝ) * N ^ 2 := by
  have := isProbabilityMeasure_sphereUniformMeasure hn R
  let μX := sphereUniformMeasure n R
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let U : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ 2 * ⟪p.1, p.2⟫
  let W : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ ‖p.2‖ ^ 2
  have h_ae : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 + p.2‖ ^ 2)
      =ᵐ[μX.prod μZ] fun p ↦ R ^ 2 + (U + W) p := by
    filter_upwards [(measurePreserving_fst (μ := μX) (ν := μZ)).quasiMeasurePreserving.ae
      (ae_norm_sq_eq_of_sphereUniformMeasure n R)] with p hp
    dsimp only [Pi.add_apply, U, W]; rw [norm_add_sq_real, hp]; ring
  have hW : MemLp W 2 (μX.prod μZ) :=
    (memLp_norm_sq_multivariateGaussian_diag n N).comp_snd μX
  have hU : MemLp U 2 (μX.prod μZ) := memLp_two_inner_prod_sphere_gaussian n R N
  have hU_mean : ∫ p, U p ∂(μX.prod μZ) = 0 := by
    have hz (x : EuclideanSpace ℝ (Fin n)) : ∫ z, U (x, z) ∂μZ = 0 := by
      dsimp only [U]
      rw [integral_const_mul, integral_inner_multivariateGaussian_zero, mul_zero]
    rw [integral_prod _ (hU.integrable one_le_two)]
    simp_rw [hz, integral_zero]
  have hU_var : Var[U; μX.prod μZ] = 4 * N * R ^ 2 := by
    rw [variance_eq_sub hU, hU_mean, zero_pow two_ne_zero, sub_zero,
      show (μX.prod μZ)[U ^ 2] = ∫ p, U p ^ 2 ∂(μX.prod μZ) from rfl,
      integral_prod _ hU.integrable_sq]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫ z, (2 * ⟪x, z⟫) ^ 2 ∂μZ = 4 * N * ‖x‖ ^ 2 := fun x ↦ by
      have h1 : (fun z : EuclideanSpace ℝ (Fin n) ↦ (2 * ⟪x, z⟫) ^ 2) =
          fun z ↦ 4 * ⟪x, z⟫ ^ 2 := funext fun z ↦ by ring
      rw [h1, integral_const_mul, integral_inner_sq_multivariateGaussian_diag n hN x]; ring
    dsimp only [U, μX]
    simp_rw [hinner, integral_const_mul, integral_norm_sq_sphereUniformMeasure hn R]
  have hW_var : Var[W; μX.prod μZ] = 2 * (n : ℝ) * N ^ 2 := by
    rw [(measurePreserving_snd (μ := μX) (ν := μZ)).variance_fun_comp
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (by fun_prop)]
    exact variance_norm_sq_multivariateGaussian_diag n hN
  have hUW_cov : cov[U, W; μX.prod μZ] = 0 := by
    rw [covariance_eq_sub hU hW, hU_mean, zero_mul, sub_zero,
      integral_prod _ (hU.integrable_mul hW)]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫ z, 2 * ⟪x, z⟫ * ‖z‖ ^ 2 ∂μZ = 0 := fun x ↦ by
      have h1 : (fun z : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, z⟫ * ‖z‖ ^ 2) =
          fun z ↦ 2 * (⟪x, z⟫ * ‖z‖ ^ 2) := funext fun z ↦ by ring
      rw [h1, integral_const_mul, integral_inner_mul_norm_sq_multivariateGaussian_diag n N x,
        mul_zero]
    simp_rw [Pi.mul_apply, U, W, hinner, integral_zero]
  rw [qccMeasure_eq_map_add, variance_map (by fun_prop) (by fun_prop)]
  change Var[fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 + p.2‖ ^ 2;
      μX.prod μZ] = 4 * N * R ^ 2 + 2 * (n : ℝ) * N ^ 2
  rw [variance_congr h_ae, variance_const_add (hU.add hW).aestronglyMeasurable (R ^ 2),
    variance_add hU hW, hU_var, hW_var, hUW_cov]; ring

/-- Chebyshev concentration bound on the complement of `typicalOutputSet n Γ N Δ` under
`qccMeasure n (√(n * Γ)) N`. -/
theorem qccMeasure_compl_typicalOutputSet_le {n : ℕ} (hn : 1 ≤ n) {Γ N Δ : ℝ}
    (hΓ : 0 ≤ Γ) (hN : 0 < N) (hΔ : 0 < Δ) :
    (qccMeasure n (√((n : ℝ) * Γ)) N).real (typicalOutputSet n Γ N Δ)ᶜ ≤
      (4 * N * Γ + 2 * N ^ 2) / ((n : ℝ) * Δ ^ 2) := by
  have := isProbabilityMeasure_qccMeasure hn (√((n : ℝ) * Γ)) N
  let μ := qccMeasure n (√((n : ℝ) * Γ)) N
  let X : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLp : MemLp X 2 μ := by
    have hX_eq : X = fun y ↦ (n : ℝ)⁻¹ * ‖y‖ ^ 2 := by
      ext y; dsimp [X]; rw [div_eq_inv_mul]
    rw [hX_eq]
    exact (memLp_norm_sq_qccMeasure n (√((n : ℝ) * Γ)) N).const_mul _
  have hmean : μ[X] = Γ + N := by
    change ∫ y, ‖y‖ ^ 2 / (n : ℝ) ∂μ = Γ + N
    rw [integral_div, integral_norm_sq_qccMeasure hn _ hN.le,
      Real.sq_sqrt (mul_nonneg hn_pos.le hΓ)]
    field_simp [hn_pos.ne']
  have hvar : Var[X; μ] = (4 * N * Γ + 2 * N ^ 2) / (n : ℝ) := by
    have h1 : X = fun y ↦ (n : ℝ)⁻¹ * ‖y‖ ^ 2 := by ext y; dsimp [X]; rw [div_eq_inv_mul]
    rw [h1, variance_const_mul, variance_norm_sq_qccMeasure hn _ hN.le,
      Real.sq_sqrt (mul_nonneg hn_pos.le hΓ)]
    field_simp [hn_pos.ne']
  have hsub : (typicalOutputSet n Γ N Δ)ᶜ ⊆ {y | Δ ≤ |X y - μ[X]|} := by
    intro y hy
    simp only [mem_compl_iff, mem_typicalOutputSet_iff, not_and_or, not_le] at hy
    rw [Set.mem_ofPred_eq, hmean]
    exact le_abs.mpr (by rcases hy with h | h <;> [right; left] <;> linarith)
  have hcheb := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hLp hΔ)
  rw [hvar] at hcheb
  rw [measureReal_def]
  calc (μ (typicalOutputSet n Γ N Δ)ᶜ).toReal
      ≤ (ENNReal.ofReal ((4 * N * Γ + 2 * N ^ 2) / (n : ℝ) / Δ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = (4 * N * Γ + 2 * N ^ 2) / ((n : ℝ) * Δ ^ 2) := by
        rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- Concrete Chebyshev tail bound for $\Delta_n = \sqrt{\log n / n}$ when `2 ≤ n`. -/
theorem qccMeasure_compl_typicalOutputSet_sqrt_log_le {n : ℕ} (hn : 2 ≤ n) {Γ N : ℝ}
    (hΓ : 0 ≤ Γ) (hN : 0 < N) :
    (qccMeasure n (√((n : ℝ) * Γ)) N).real
        (typicalOutputSet n Γ N (√(Real.log (n : ℝ) / (n : ℝ))))ᶜ ≤
      (4 * N * Γ + 2 * N ^ 2) / Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcheb := qccMeasure_compl_typicalOutputSet_le hn1 hΓ hN
    (Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos))
  rwa [Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le), mul_div_cancel₀ _ hn_pos.ne'] at hcheb

/-- For fixed `0 ≤ Γ` and `0 < N`, the complement of `typicalOutputSet n Γ N (√(log n / n))`
has `qccMeasure` probability tending to `0` as `n → ∞`. -/
theorem tendsto_qccMeasure_compl_typicalOutputSet_sqrt_log {Γ N : ℝ} (hΓ : 0 ≤ Γ) (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ (qccMeasure n (√((n : ℝ) * Γ)) N).real
        (typicalOutputSet n Γ N (√(Real.log (n : ℝ) / (n : ℝ))))ᶜ)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (4 * N * Γ + 2 * N ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact qccMeasure_compl_typicalOutputSet_sqrt_log_le hn hΓ hN

/-- Uniform convergence over `Γ ∈ Set.Icc a b` (`0 ≤ a`) of the complement probability of
`typicalOutputSet n Γ N (√(log n / n))` under `qccMeasure n (√(n * Γ)) N`. -/
theorem tendsto_uniform_qccMeasure_compl_typicalOutputSet_sqrt_log {a b N : ℝ}
    (ha : 0 ≤ a) (hN : 0 < N) :
    ∀ ε > 0, ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Γ ∈ Set.Icc a b,
      (qccMeasure n (√((n : ℝ) * Γ)) N).real
        (typicalOutputSet n Γ N (√(Real.log (n : ℝ) / (n : ℝ))))ᶜ < ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (4 * N * b + 2 * N ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max 2 N₀, le_max_left _ _, fun n hn Γ hΓ ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have h1 := qccMeasure_compl_typicalOutputSet_sqrt_log_le hn2 (ha.trans hΓ.1) hN
  have h2 : (4 * N * Γ + 2 * N ^ 2) / Real.log (n : ℝ) ≤
      (4 * N * b + 2 * N ^ 2) / Real.log (n : ℝ) := by gcongr; exact hΓ.2
  have h3 : (4 * N * b + 2 * N ^ 2) / Real.log (n : ℝ) < ε := by
    have hd := hN₀ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  linarith

end MomentsAndConcentration

end Papers.arxiv_2501_10953
