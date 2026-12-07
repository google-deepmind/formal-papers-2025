/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22258.ConvexErgodicity

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Small-$t$ Convergence, Discretization Bounds, and Step-Size Regimes (`arXiv:2503.22258v3`)

Formalizes Part 2 of the convex-case ULA theorem (Theorem 4.5, `main.tex:464-472`, specialized
to finite-valued convex `G : Euc(d) → ℝ` matching the standing §1 setting `main.tex:68`), the
repaired small-$t$ total-variation convergence and complexity theorem (Theorem 4.15,
`main.tex:677-786`, including the `d = 0` and `0 < d` cases, global gradient Lipschitzness,
uniform-in-$\tau$ second moments, and corrected $N(\varepsilon, \tau)$ quantifier order), and the
large-$t$ / small-$t$ step-size regimes (Remark 4.17, `main.tex:790-825`).

## Main declarations

* `Papers.«arxiv-2503.22258».thm_convex_ula_tendsto_tvDist`,
  `Papers.«arxiv-2503.22258».thm_convex_ula`: repaired convex-setting ULA geometric ergodicity
  and stationary-measure TV convergence $\pi_\tau^t \to \pi^t$ as $\tau \to 0^+$.
* `Papers.«arxiv-2503.22258».hasGradientAt_dazPotential_small_t`,
  `Papers.«arxiv-2503.22258».lipschitzWith_dazDrift_small_t`,
  `Papers.«arxiv-2503.22258».uniform_second_moment_dazKernel_small_t`: global smoothness and
  uniform second-moment bounds for $0 < t < 1 / \rho_G$.
* `Papers.«arxiv-2503.22258».prop_erg_small_t`,
  `Papers.«arxiv-2503.22258».tendsto_tvDist_small_t`: repaired TV convergence of both
  $\pi_\tau^t$ and $\delta_{x_0} R_\tau^k$ to $\pi^t$ for $t < 1 / \rho_G$, with step-size
  scaling $\bar{\tau}(\varepsilon) = \Theta(-\log^{-1}(\varepsilon)\varepsilon^2)$ and
  iteration complexity $N(\varepsilon, \tau) = \mathcal{O}(\log^2(\varepsilon)\varepsilon^{-2})$
  on $\tau \in [\bar{\tau}(\varepsilon)/2, \bar{\tau}(\varepsilon))$.
* `Papers.«arxiv-2503.22258».rmk_step_size_large_t`,
  `Papers.«arxiv-2503.22258».rmk_step_size_small_t`: large-$t$ ($F \equiv 0$) and small-$t$
  (Lipschitz $\nabla G$) step-size threshold analyses from Remark 4.17.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Gaussian Second Moments, Subsingleton TV Vanishing, and Fermat Helpers -/

section AuxiliaryHelpers

private lemma tvDist_eq_zero_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν ∧ tvDist μ ν = 0 := by
  have heq : μ = ν := by
    ext B _
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨b, hb⟩
    · simp
    · have hBu : B = Set.univ := Set.eq_univ_of_forall fun z ↦ by
        rwa [Subsingleton.elim z b]
      simp [hBu]
  exact ⟨heq, by simp [heq]⟩

private lemma norm_sq_le_two_div_sq_mul_exp {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    u ^ 2 ≤ (2 / α ^ 2) * Real.exp (α * u) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le hu) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have h1 : (α * u) ^ 2 / 2 ≤ Real.exp (α * u) := by
    have hnn : 0 ≤ 1 + α * u := by positivity
    linarith
  have h2 : α ^ 2 * u ^ 2 ≤ 2 * Real.exp (α * u) := by
    nlinarith [show (α * u) ^ 2 = α ^ 2 * u ^ 2 by ring]
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hα)]
  linarith

private lemma exp_sqrt_one_add_norm_sub_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (y xStar xStar₀ : Euc(d)) :
    Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ≤
      Real.exp (α * ‖xStar₀ - xStar‖) * Real.exp (α * √(1 + ‖y - xStar₀‖ ^ 2)) := by
  set r₀ : ℝ := √(1 + ‖y - xStar₀‖ ^ 2)
  set a : ℝ := ‖xStar₀ - xStar‖
  have hr₀_ge : ‖y - xStar₀‖ ≤ r₀ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hr₀_sq : r₀ ^ 2 = 1 + ‖y - xStar₀‖ ^ 2 := Real.sq_sqrt (by positivity)
  have htri : ‖y - xStar‖ ≤ ‖y - xStar₀‖ + a := norm_sub_le_norm_sub_add_norm_sub y xStar₀ xStar
  have hsq : 1 + ‖y - xStar‖ ^ 2 ≤ (r₀ + a) ^ 2 := by
    have h1 : ‖y - xStar‖ ^ 2 ≤ (‖y - xStar₀‖ + a) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : 2 * a * ‖y - xStar₀‖ ≤ 2 * a * r₀ := by gcongr
    nlinarith [sq_nonneg a]
  have hsqrt : √(1 + ‖y - xStar‖ ^ 2) ≤ r₀ + a := by
    calc √(1 + ‖y - xStar‖ ^ 2) ≤ √((r₀ + a) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r₀ + a := Real.sqrt_sq (by positivity)
  calc Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))
      ≤ Real.exp (α * (r₀ + a)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsqrt hα)
    _ = Real.exp (α * a) * Real.exp (α * r₀) := by rw [← Real.exp_add]; ring_nf

private lemma hasGradientAt_eq_zero_of_isMinOn {d : ℕ} {H : Euc(d) → ℝ} {g xStar : Euc(d)}
    (hmin : IsMinOn H Set.univ xStar) (hgrad : HasGradientAt H g xStar) : g = 0 := by
  have h0 : (0 : Euc(d)) ∈ regSubdiff H xStar := by
    rw [mem_regSubdiff_iff]
    intro ε hε
    refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    have hle : H xStar ≤ H y := hmin (mem_univ y)
    have hnn : 0 ≤ ε * ‖y - xStar‖ := mul_nonneg hε.le (norm_nonneg _)
    rw [inner_zero_left]
    linarith
  rw [regSubdiff_eq_singleton_of_hasGradientAt hgrad, mem_singleton_iff] at h0
  exact h0.symm

private lemma integrable_and_integral_norm_sq_ulaKernel {d : ℕ} {g : Euc(d) → Euc(d)}
    (hg : Measurable g) {τ : ℝ} (hτ : 0 ≤ τ) (x xStar : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ ‖y - xStar‖ ^ 2) (ulaKernel g τ x) ∧
      ∫ y : Euc(d), ‖y - xStar‖ ^ 2 ∂(ulaKernel g τ x) =
        ‖x - τ • g x - xStar‖ ^ 2 + 2 * (d : ℝ) * τ := by
  let w : Euc(d) := x - τ • g x - xStar
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)
  have hstd_eq : stdGaussian (Euc(d)) = μπ.map (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  have hT_eq : (fun z : Euc(d) ↦ ‖((x - τ • g x) + √(2 * τ) • z) - xStar‖ ^ 2) =
      fun z ↦ ‖w‖ ^ 2 + 2 * √(2 * τ) * (∑ i : Fin d, w i * z i) +
        2 * τ * (∑ i : Fin d, z i ^ 2) := by
    ext z
    have hrew : (x - τ • g x) + √(2 * τ) • z - xStar = w + √(2 * τ) • z := by
      dsimp [w]; abel
    have hin : ⟪w, √(2 * τ) • z⟫ = √(2 * τ) * ∑ i : Fin d, w i * z i := by
      rw [real_inner_smul_right, PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.inner_apply]
    have hzn : ‖√(2 * τ) • z‖ ^ 2 = 2 * τ * ∑ i : Fin d, z i ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
    rw [hrew, norm_add_sq_real, hin, hzn]
    ring
  have h_id_int : Integrable (fun s : ℝ ↦ s) (gaussianReal (0 : ℝ) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h_sq_int : Integrable (fun s : ℝ ↦ s ^ 2) (gaussianReal (0 : ℝ) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h_sq_val : ∫ s : ℝ, s ^ 2 ∂(gaussianReal (0 : ℝ) 1) = 1 := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  have h_pi_int1 : ∀ i : Fin d, Integrable (fun q : Fin d → ℝ ↦ q i) μπ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    rw [← hmp.map_eq] at h_id_int
    exact (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).1
      h_id_int
  have h_pi_int2 : ∀ i : Fin d, Integrable (fun q : Fin d → ℝ ↦ q i ^ 2) μπ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    have h_sq_map : Integrable (fun s : ℝ ↦ s ^ 2) (Measure.map (Function.eval i) μπ) := by
      rwa [hmp.map_eq]
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 h_sq_map
  have h_pi_val1 : ∀ i : Fin d, ∫ q : Fin d → ℝ, q i ∂μπ = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    have hmap : ∫ s : ℝ, s ∂Measure.map (Function.eval i) μπ = ∫ q : Fin d → ℝ, q i ∂μπ :=
      integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
    rw [hmp.map_eq, ProbabilityTheory.integral_id_gaussianReal] at hmap
    exact hmap.symm
  have h_pi_val2 : ∀ i : Fin d, ∫ q : Fin d → ℝ, q i ^ 2 ∂μπ = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    have hmap : ∫ s : ℝ, s ^ 2 ∂Measure.map (Function.eval i) μπ =
        ∫ q : Fin d → ℝ, q i ^ 2 ∂μπ :=
      integral_map (measurable_pi_apply i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq, h_sq_val] at hmap
    exact hmap.symm
  have h_quad_int_pi :
      Integrable (fun q : Fin d → ℝ ↦ ‖w‖ ^ 2 + 2 * √(2 * τ) * (∑ i : Fin d, w i * q i) +
        2 * τ * (∑ i : Fin d, q i ^ 2)) μπ := by
    have h1 : Integrable (fun q : Fin d → ℝ ↦ ∑ i : Fin d, w i * q i) μπ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (h_pi_int1 i).const_mul (w i)
    have h2 : Integrable (fun q : Fin d → ℝ ↦ ∑ i : Fin d, q i ^ 2) μπ :=
      integrable_finsetSum Finset.univ fun i _ ↦ h_pi_int2 i
    exact ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)
  have h_quad_int_std :
      Integrable (fun z : Euc(d) ↦ ‖w‖ ^ 2 + 2 * √(2 * τ) * (∑ i : Fin d, w i * z i) +
        2 * τ * (∑ i : Fin d, z i ^ 2)) (stdGaussian (Euc(d))) := by
    rw [hstd_eq]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 h_quad_int_pi
  have hT_int_std :
      Integrable (fun z : Euc(d) ↦ ‖((x - τ • g x) + √(2 * τ) • z) - xStar‖ ^ 2)
        (stdGaussian (Euc(d))) := by
    simpa only [hT_eq] using h_quad_int_std
  rw [ulaKernel_eq_map_stdGaussian hg hτ x]
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 hT_int_std, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hT_eq]
  rw [hstd_eq, integral_map (by fun_prop) (by fun_prop)]
  change ∫ q : Fin d → ℝ, (‖w‖ ^ 2 + 2 * √(2 * τ) * (∑ i : Fin d, w i * q i) +
    2 * τ * (∑ i : Fin d, q i ^ 2)) ∂μπ = _
  have hsum1 : ∫ q : Fin d → ℝ, (∑ i : Fin d, w i * q i) ∂μπ = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (h_pi_int1 i).const_mul (w i)]
    simp [integral_const_mul, h_pi_val1]
  have hsum2 : ∫ q : Fin d → ℝ, (∑ i : Fin d, q i ^ 2) ∂μπ = (d : ℝ) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ h_pi_int2 i]
    simp [h_pi_val2]
  have h0 : Integrable (fun _ : Fin d → ℝ ↦ ‖w‖ ^ 2) μπ := integrable_const _
  have h1 : Integrable (fun q : Fin d → ℝ ↦ 2 * √(2 * τ) * (∑ i : Fin d, w i * q i)) μπ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (h_pi_int1 i).const_mul (w i)).const_mul _
  have h01 : Integrable (fun q : Fin d → ℝ ↦ ‖w‖ ^ 2 +
      2 * √(2 * τ) * (∑ i : Fin d, w i * q i)) μπ :=
    h0.add h1
  have h2 : Integrable (fun q : Fin d → ℝ ↦ 2 * τ * (∑ i : Fin d, q i ^ 2)) μπ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ h_pi_int2 i).const_mul _
  rw [integral_add h01 h2, integral_add h0 h1,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, hsum1, hsum2, mul_zero, add_zero]; ring

end AuxiliaryHelpers

/-! ### 2. Convex-Case Stationary Convergence & Combined Theorem (`thm:convex_ula` Part 2) -/

section ConvexTVConvergence

/-- **Convex-case stationary total-variation convergence (repaired Theorem 4.5, `main.tex:471`,
Part 2)** under standard Lean axioms (via `durmusMoulines_ula_langevin_tvDist` and
`tvDist_langevinSemigroup_comp_le_of_exp_ergodic` when `d > 0`): under `cF ≤ F`, `cG ≤ G`,
convexity of `F` and finite-valued `G : Euc(d) → ℝ` (matching `main.tex:68`), `LF`-Lipschitzness
of `∇F`, and finite Gibbs normalization `∫ exp(-(F + G)) < ∞`, any family `piTau` of invariant
probability measures for `dazKernel F G t τ` on `Ioo 0 (2 / (LF + t⁻¹))` converges in `tvDist` to
`gibbsMeasure U^t` as `τ → 0⁺`. -/
theorem thm_convex_ula_tendsto_tvDist {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cF cG t : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hcG : ∀ x, cG ≤ G x)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_grad : ∀ x, HasGradientAt F (gradient F x) x)
    (hF_lip : LipschitzWith LF (gradient F)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hU_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume) (ht : 0 < t)
    {piTau : ℝ → Measure (Euc(d))}
    (hpi : ∀ τ ∈ Ioo (0 : ℝ) (2 / ((LF : ℝ) + t⁻¹)),
      IsProbabilityMeasure (piTau τ) ∧ (dazKernel F G t τ).Invariant (piTau τ)) :
    Tendsto (fun τ ↦ tvDist (piTau τ) (gibbsMeasure (dazPotential F G t))) (𝓝[>] 0) (𝓝 0) := by
  let L_r : ℝ := (LF : ℝ) + t⁻¹
  have hLr_pos : 0 < L_r := by positivity
  have hG_cont : Continuous G := continuousOn_univ.1 (hG_conv.continuousOn isOpen_univ)
  have hF_cont : Continuous F := continuousOn_univ.1 (hF_conv.continuousOn isOpen_univ)
  have hU_cont : Continuous (dazPotential F G t) :=
    hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hcG ht)
  obtain ⟨hUt_int, xStar, c_lin, M_lin, _, hg0, hc_pos, hM_nn, h_lin⟩ :=
    dazPotential_coercive_of_convex hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht
  have : IsProbabilityMeasure (gibbsMeasure (dazPotential F G t)) :=
    isProbabilityMeasure_gibbsMeasure hU_cont hUt_int
  by_cases hd0 : d = 0
  · subst hd0
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨1 / L_r, by positivity, fun τ hτ_pos hτ_dist ↦ ?_⟩
    have hτ_pos' : 0 < τ := mem_Ioi.1 hτ_pos
    have hτ_lt1 : τ < 1 / L_r := by simpa [Real.dist_eq, abs_of_pos hτ_pos'] using hτ_dist
    have hτ_lt2 : τ < 2 / L_r := hτ_lt1.trans (div_lt_div_of_pos_right one_lt_two hLr_pos)
    have : IsProbabilityMeasure (piTau τ) := (hpi τ ⟨hτ_pos', hτ_lt2⟩).1
    have hzero := (tvDist_eq_zero_of_subsingleton (piTau τ) (gibbsMeasure (dazPotential F G t))).2
    simpa [Real.dist_eq, hzero] using hε
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hU_grad : ∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x :=
    hasGradientAt_dazPotential_of_convex hF_grad hG_conv ht
  have hg_lip : LipschitzWith (Real.toNNReal L_r) (dazDrift F G t) := by
    have h1 := lipschitzWith_dazDrift_of_convex hF_lip hG_conv hcG ht
    have hco : (LF + Real.toNNReal t⁻¹ : ℝ≥0) = Real.toNNReal L_r := by
      ext; simp [L_r, Real.coe_toNNReal _ (inv_nonneg.2 ht.le), Real.coe_toNNReal _ hLr_pos.le]
    rwa [hco] at h1
  obtain ⟨xStar₀, α₀, τ₀, K_unif, hα₀, hτ₀, hτ₀_le, _, h_unif⟩ :=
    thm_convex_ula_uniform_moment hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht
  let α : ℝ := min α₀ (c_lin / 2)
  have hα_pos : 0 < α := lt_min hα₀ (half_pos hc_pos)
  have hα_le_c : α ≤ c_lin / 2 := min_le_right _ _
  have hα_le_α₀ : α ≤ α₀ := min_le_left _ _
  obtain ⟨B, hB_pos, κ, hκ, h_langevin⟩ :=
    tvDist_langevinSemigroup_comp_le_of_exp_ergodic hd_pos hU_grad hg_lip hUt_int
      xStar hc_pos hM_nn hα_pos hα_le_c h_lin
  let K_exp : ℝ := Real.exp (α * ‖xStar₀ - xStar‖) * K_unif
  have hK_exp_nn : 0 ≤ K_exp := by positivity
  let A_unif : ℝ := (2 * L_r ^ 2 / α ^ 2) * K_exp
  have hA_unif_nn : 0 ≤ A_unif := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have htend_κ : Tendsto (fun s : ℝ ↦ K_exp * B * κ ^ s) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_atTop_of_base_lt_one κ (by linarith [hκ.1]) hκ.2
    simpa using (tendsto_const_nhds.mul h1 : Tendsto (fun s : ℝ ↦ (K_exp * B) * κ ^ s) _ _)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 htend_κ) (ε / 2) (half_pos hε)
  let T : ℝ := max 1 (2 * T₀)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_half_ge : T₀ ≤ T / 2 := by dsimp [T]; linarith [le_max_right 1 (2 * T₀)]
  have h_κ_half : K_exp * B * κ ^ (T / 2) < ε / 2 := by
    have h1 := hT₀ (T / 2) hT_half_ge
    have hnn : 0 ≤ K_exp * B * κ ^ (T / 2) :=
      mul_nonneg (mul_nonneg hK_exp_nn hB_pos.le) (Real.rpow_nonneg hκ.1.le _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  let C_disc : ℝ := ((L_r / √2) ^ 2) * T * (τ₀ / 3 * A_unif + (d : ℝ)) + 1
  have hC_disc_pos : 0 < C_disc := by positivity
  let τBar : ℝ := min τ₀ (min (T / 2) ((ε / 3) ^ 2 / C_disc))
  have hτBar_pos : 0 < τBar := lt_min hτ₀ (lt_min (by positivity) (by positivity))
  refine ⟨τBar, hτBar_pos, fun τ hτ_pos hτ_dist ↦ ?_⟩
  have hτ_pos' : 0 < τ := mem_Ioi.1 hτ_pos
  have hτ_lt_bar : τ < τBar := by simpa [Real.dist_eq, abs_of_pos hτ_pos'] using hτ_dist
  have hτ_le_τ₀ : τ ≤ τ₀ := hτ_lt_bar.le.trans (min_le_left _ _)
  have hτ_lt_2L : τ < 2 / L_r :=
    (hτ_le_τ₀.trans hτ₀_le).trans_lt (div_lt_div_of_pos_right one_lt_two hLr_pos)
  have hτ_le_Thalf : τ ≤ T / 2 := hτ_lt_bar.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_lt_disc : τ < (ε / 3) ^ 2 / C_disc :=
    hτ_lt_bar.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hpi_prob, hpi_inv⟩ := hpi τ ⟨hτ_pos', hτ_lt_2L⟩
  have : IsProbabilityMeasure (piTau τ) := hpi_prob
  obtain ⟨hV₀_int, hV₀_le⟩ := h_unif τ ⟨hτ_pos', hτ_le_τ₀⟩ (piTau τ) hpi_prob hpi_inv
  have hV_shift : ∀ y : Euc(d),
      Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ≤
        Real.exp (α * ‖xStar₀ - xStar‖) * Real.exp (α₀ * √(1 + ‖y - xStar₀‖ ^ 2)) := fun y ↦ by
    have h1 := exp_sqrt_one_add_norm_sub_le hα_pos.le y xStar xStar₀
    have h2 : Real.exp (α * √(1 + ‖y - xStar₀‖ ^ 2)) ≤
        Real.exp (α₀ * √(1 + ‖y - xStar₀‖ ^ 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hα_le_α₀ (Real.sqrt_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hV_int : Integrable (fun y : Euc(d) ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) (piTau τ) :=
    (hV₀_int.const_mul (Real.exp (α * ‖xStar₀ - xStar‖))).mono' (by fun_prop) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hV_shift y)
  have hV_int_le :
      ∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ) ≤ K_exp := by
    calc ∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ)
        ≤ ∫ y : Euc(d), Real.exp (α * ‖xStar₀ - xStar‖) *
            Real.exp (α₀ * √(1 + ‖y - xStar₀‖ ^ 2)) ∂(piTau τ) :=
          integral_mono hV_int (hV₀_int.const_mul _) hV_shift
      _ = Real.exp (α * ‖xStar₀ - xStar‖) *
            ∫ y : Euc(d), Real.exp (α₀ * √(1 + ‖y - xStar₀‖ ^ 2)) ∂(piTau τ) :=
          integral_const_mul _ _
      _ ≤ Real.exp (α * ‖xStar₀ - xStar‖) * K_unif := by gcongr
  have h_drift_pt : ∀ y : Euc(d),
      ‖dazDrift F G t y‖ ^ 2 ≤
        (2 * L_r ^ 2 / α ^ 2) * Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) := fun y ↦ by
    have hg_diff : ‖dazDrift F G t y‖ ≤ L_r * ‖y - xStar‖ := by
      have hd := hg_lip.dist_le_mul y xStar
      rwa [dist_eq_norm, dist_eq_norm, hg0, sub_zero, Real.coe_toNNReal _ hLr_pos.le] at hd
    have hg_sq : ‖dazDrift F G t y‖ ^ 2 ≤ L_r ^ 2 * (1 + ‖y - xStar‖ ^ 2) := by
      have h1 : ‖dazDrift F G t y‖ ^ 2 ≤ (L_r * ‖y - xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg_diff 2
      have h2 : L_r ^ 2 * ‖y - xStar‖ ^ 2 ≤ L_r ^ 2 * (1 + ‖y - xStar‖ ^ 2) := by
        gcongr; linarith
      nlinarith [show (L_r * ‖y - xStar‖) ^ 2 = L_r ^ 2 * ‖y - xStar‖ ^ 2 by ring]
    have hexp := norm_sq_le_two_div_sq_mul_exp hα_pos (Real.sqrt_nonneg (1 + ‖y - xStar‖ ^ 2))
    rw [Real.sq_sqrt (by positivity)] at hexp
    calc ‖dazDrift F G t y‖ ^ 2
        ≤ L_r ^ 2 * ((2 / α ^ 2) * Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) :=
          hg_sq.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
      _ = (2 * L_r ^ 2 / α ^ 2) * Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) := by ring
  have hg_pi_int : Integrable (fun y : Euc(d) ↦ ‖dazDrift F G t y‖ ^ 2) (piTau τ) :=
    (hV_int.const_mul (2 * L_r ^ 2 / α ^ 2)).mono'
      (hg_lip.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_drift_pt y)
  have hg_pi_le : ∫ y : Euc(d), ‖dazDrift F G t y‖ ^ 2 ∂(piTau τ) ≤ A_unif := by
    calc ∫ y : Euc(d), ‖dazDrift F G t y‖ ^ 2 ∂(piTau τ)
        ≤ ∫ y : Euc(d), (2 * L_r ^ 2 / α ^ 2) *
            Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ) :=
          integral_mono hg_pi_int (hV_int.const_mul _) h_drift_pt
      _ = (2 * L_r ^ 2 / α ^ 2) *
            ∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ) :=
          integral_const_mul _ _
      _ ≤ (2 * L_r ^ 2 / α ^ 2) * K_exp := by gcongr
  let m : ℕ := Nat.floor (T / τ)
  have hm_le : (m : ℝ) * τ ≤ T := by
    have h1 := Nat.floor_le (div_nonneg hT_pos.le hτ_pos'.le : 0 ≤ T / τ)
    exact (mul_le_mul_of_nonneg_right h1 hτ_pos'.le).trans_eq (div_mul_cancel₀ T hτ_pos'.ne')
  have hm_ge : T / 2 ≤ (m : ℝ) * τ := by
    have h1 : T / τ < (m : ℝ) + 1 := Nat.lt_floor_add_one (T / τ)
    have h2 : T < (m : ℝ) * τ + τ := by
      have hm1 := mul_lt_mul_of_pos_right h1 hτ_pos'
      rwa [div_mul_cancel₀ T hτ_pos'.ne', add_mul, one_mul] at hm1
    linarith
  have hm_nn : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ_pos'.le
  have h_inv_pow : ∀ j : ℕ, ((ulaKernel (dazDrift F G t) τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ
      piTau τ) = piTau τ := fun j ↦
    Kernel.Invariant.pow_comp
      (show (ulaKernel (dazDrift F G t) τ).Invariant (piTau τ) from hpi_inv) j
  have h_dm := durmusMoulines_ula_langevin_tvDist hd_pos hg_lip hτ_pos' m hA_unif_nn
    fun j _ ↦ by rw [h_inv_pow j]; exact ⟨hg_pi_int, hg_pi_le⟩
  have h_lg := h_langevin (piTau τ) hV_int ((m : ℝ) * τ) hm_nn
  have h_tri := tvDist_triangle ((ulaKernel (dazDrift F G t) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ
    piTau τ) ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ piTau τ)
    (gibbsMeasure (dazPotential F G t))
  rw [h_inv_pow m] at h_tri
  have h_term1 : ((Real.toNNReal L_r : ℝ) / √2) * √(m : ℝ) *
      √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) < ε / 3 := by
    rw [Real.coe_toNNReal L_r hLr_pos.le]
    have h_rad : (m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) ≤
        T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ := by
      calc (m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)
          = ((m : ℝ) * τ) * (τ / 3 * A_unif + (d : ℝ)) * τ := by ring
        _ ≤ T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ := by gcongr
    have h_sqrt_eq : √(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) =
        √((m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) :=
      (Real.sqrt_mul (Nat.cast_nonneg m) _).symm
    have h_sq_lt : (L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ) < (ε / 3) ^ 2 := by
      have h1 : (L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ))) ≤ C_disc := by
        dsimp [C_disc]; linarith
      have h2 := mul_lt_mul_of_pos_left hτ_lt_disc hC_disc_pos
      rw [mul_div_cancel₀ _ hC_disc_pos.ne'] at h2
      have h3 : (L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ) ≤ C_disc * τ := by
        calc (L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ)
            = ((L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ)))) * τ := by ring
          _ ≤ C_disc * τ := mul_le_mul_of_nonneg_right h1 hτ_pos'.le
      exact h3.trans_lt h2
    calc (L_r / √2) * √(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)
        = (L_r / √2) * (√(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) := by ring
      _ = (L_r / √2) * √((m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) := by rw [h_sqrt_eq]
      _ ≤ (L_r / √2) * √(T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ) := by gcongr
      _ = √((L_r / √2) ^ 2 * (T * (τ₀ / 3 * A_unif + (d : ℝ)) * τ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ < √((ε / 3) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h_sq_lt
      _ = ε / 3 := Real.sqrt_sq (by positivity)
  have h_term2 : (∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ)) *
      B * κ ^ ((m : ℝ) * τ) < ε / 2 := by
    have hκ_pos : 0 < κ := hκ.1
    have hκ_anti : κ ^ ((m : ℝ) * τ) ≤ κ ^ (T / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le hm_ge
    calc (∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(piTau τ)) *
          B * κ ^ ((m : ℝ) * τ)
        ≤ K_exp * B * κ ^ (T / 2) := by gcongr
      _ < ε / 2 := h_κ_half
  have h_tv_lt : tvDist (piTau τ) (gibbsMeasure (dazPotential F G t)) < ε := by
    have hdm' : tvDist (piTau τ)
        ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ piTau τ) < ε / 3 := by
      calc tvDist (piTau τ) ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ piTau τ)
          = tvDist ((ulaKernel (dazDrift F G t) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ piTau τ)
              ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ piTau τ) := by
              congr 1; exact (h_inv_pow m).symm
        _ < ε / 3 := h_dm.trans_lt h_term1
    have hlg' : tvDist ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ piTau τ)
        (gibbsMeasure (dazPotential F G t)) < ε / 2 := h_lg.trans_lt h_term2
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  exact h_tv_lt

/-- **Convex-case geometric ergodicity and stationary TV convergence (repaired Theorem 4.5,
`main.tex:464-472`)** under standard Lean axioms (via `durmusMoulines_ula_langevin_tvDist` and
`tvDist_langevinSemigroup_comp_le_of_exp_ergodic` when `d > 0`, specialized to finite-valued
convex `G : Euc(d) → ℝ` matching `main.tex:68`): combines Part 1 (`thm_convex_ula_ergodic`) and
Part 2 (`thm_convex_ula_tendsto_tvDist`). -/
theorem thm_convex_ula {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cF cG t : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hcG : ∀ x, cG ≤ G x)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_grad : ∀ x, HasGradientAt F (gradient F x) x)
    (hF_lip : LipschitzWith LF (gradient F)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hU_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume) (ht : 0 < t) :
    ∃ (τMax : ℝ) (piTau : ℝ → Measure (Euc(d))),
      τMax = 2 / ((LF : ℝ) + t⁻¹) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τMax,
        IsProbabilityMeasure (piTau τ) ∧ (dazKernel F G t τ).Invariant (piTau τ) ∧
        (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
          (dazKernel F G t τ).Invariant pi' → pi' = piTau τ) ∧
        ∃ (xStar : Euc(d)) (α : ℝ), 0 < α ∧
          Integrable (fun y : Euc(d) ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) (piTau τ) ∧
          ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ M0 > (0 : ℝ), ∀ (x₀ : Euc(d)) (k : ℕ),
            weightedTVDist (fun y ↦ 1 + Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
              ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) (piTau τ) ≤
                M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k ∧
            tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
              (piTau τ) ≤
                M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k) ∧
      Tendsto (fun τ ↦ tvDist (piTau τ) (gibbsMeasure (dazPotential F G t))) (𝓝[>] 0) (𝓝 0) := by
  classical
  let τMax : ℝ := 2 / ((LF : ℝ) + t⁻¹)
  have h_ex : ∀ τ : ℝ, ∃ μ : Measure (Euc(d)),
      τ ∈ Ioo (0 : ℝ) τMax →
        ∃ (xStar : Euc(d)) (α : ℝ), 0 < α ∧
          IsProbabilityMeasure μ ∧ (dazKernel F G t τ).Invariant μ ∧
          (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
            (dazKernel F G t τ).Invariant pi' → pi' = μ) ∧
          Integrable (fun y : Euc(d) ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) μ ∧
          ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ M0 > (0 : ℝ), ∀ (x₀ : Euc(d)) (k : ℕ),
            weightedTVDist (fun y ↦ 1 + Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
              ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) μ ≤
                M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k ∧
            tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀) μ ≤
                M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k := by
    intro τ
    by_cases hτ : τ ∈ Ioo (0 : ℝ) τMax
    · obtain ⟨piStat, xStar, α, hα, hprob, hinv, huniq, hint, lam, hlam, M0, hM0, hgeom⟩ :=
        thm_convex_ula_ergodic hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht hτ.1 hτ.2
      exact ⟨piStat, fun _ ↦ ⟨xStar, α, hα, hprob, hinv, huniq, hint, lam, hlam, M0, hM0, hgeom⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hτ⟩
  choose piTau hpiTau using h_ex
  have hpi_inv : ∀ τ ∈ Ioo (0 : ℝ) τMax,
      IsProbabilityMeasure (piTau τ) ∧ (dazKernel F G t τ).Invariant (piTau τ) := fun τ hτ ↦ by
    obtain ⟨_, _, _, hprob, hinv, _⟩ := hpiTau τ hτ
    exact ⟨hprob, hinv⟩
  refine ⟨τMax, piTau, rfl, fun τ hτ ↦ ?_,
    thm_convex_ula_tendsto_tvDist hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht hpi_inv⟩
  obtain ⟨xStar, α, hα, hprob, hinv, huniq, hint, lam, hlam, M0, hM0, hgeom⟩ := hpiTau τ hτ
  exact ⟨hprob, hinv, huniq, xStar, α, hα, hint, lam, hlam, M0, hM0, hgeom⟩

end ConvexTVConvergence

/-! ### 3. Small-$t$ Smoothness & Uniform Second Moments (`prop:erg_small_t` Step 3) -/

section SmallTSecondMoment

/-- When `0 < t < 1 / ρG` under `StandingPotential` and `RegularAssumptions`, `dazPotential F G t`
is globally Fréchet differentiable everywhere with gradient `dazDrift F G t`. -/
theorem hasGradientAt_dazPotential_small_t {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 < t) (ht_lt : t < 1 / ρG) (x : Euc(d)) :
    HasGradientAt (dazPotential F G t) (dazDrift F G t x) x := by
  rcases hAss with ⟨⟨_, hF_grad, _⟩, ⟨hρG, hG_wc⟩, _, _, _⟩
  have hρt : 0 < 1 - ρG * t := by
    have : ρG * t < 1 := (lt_div_iff₀' hρG).1 ht_lt
    linarith
  have hM_grad := hasGradientAt_moreauEnv_small_t hG_wc ht hρt x
  rw [show dazPotential F G t = fun z ↦ F z + moreauEnv G t z from rfl, dazDrift_def,
    hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hF_grad x).hasFDerivAt.add hM_grad.hasFDerivAt

/-- Global Lipschitz continuity of `dazDrift F G t` for `0 < t < 1 / ρG`: if `F` has
`LF`-Lipschitz gradient and `G` is `ρG`-weakly convex, then `dazDrift F G t` is globally
`L_U`-Lipschitz with `L_U = LF + (2 - ρG * t) / (t * (1 - ρG * t))`. -/
theorem lipschitzWith_dazDrift_small_t {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {ρG t : ℝ}
    (hF_lip : LipschitzWith LF (gradient F)) (hρG : 0 < ρG)
    (hG_wc : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht : 0 < t) (ht_lt : t < 1 / ρG) :
    LipschitzWith (LF + Real.toNNReal ((2 - ρG * t) / (t * (1 - ρG * t)))) (dazDrift F G t) := by
  have hρt : 0 < 1 - ρG * t := by
    have : ρG * t < 1 := (lt_div_iff₀' hρG).1 ht_lt
    linarith
  have hM_lip := lipschitzWith_gradient_moreauEnv_small_t hG_wc ht hρt
  have h_eq : dazDrift F G t = fun x : Euc(d) ↦ gradient F x + gradient (moreauEnv G t) x := by
    funext x
    rw [dazDrift_def, (hasGradientAt_moreauEnv_small_t hG_wc ht hρt x).gradient]
  rw [h_eq]
  exact hF_lip.add hM_lip

/-- **Step 3 of `prop:erg_small_t` (repaired `main.tex:745-781`, including exact `+ 2 * d` noise
variance)**: for `0 < t < 1 / ρG` under `StandingPotential`, `RegularAssumptions`, and
`IsSuperexponential G ∨ IsSuperexponential F`, there exist a global minimizer `xStar` of `U^t`,
a global Lipschitz constant `L_U > 0` for `dazDrift F G t`, a step-size threshold `τ₀ > 0`, and
a `(τ, k)`-uniform second-moment constant `C_M₂ ≥ 0` such that for all `x₀ : Euc(d)`,
`τ ∈ Ioc 0 τ₀`, and `k : ℕ`:
`∫ y, ‖y - xStar‖ ^ 2 ∂((dazKernel F G t τ ^ k) x₀) ≤ ‖x₀ - xStar‖ ^ 2 + C_M₂`. -/
theorem uniform_second_moment_dazKernel_small_t {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (ht : 0 < t) (ht_lt : t < 1 / ρG) (hs : IsSuperexponential G ∨ IsSuperexponential F) :
    ∃ (xStar : Euc(d)) (L_U : ℝ≥0) (ρU MρU τ₀ C_M₂ : ℝ),
      0 < (L_U : ℝ) ∧ 0 < ρU ∧ 0 < MρU ∧ 0 < τ₀ ∧ 0 ≤ C_M₂ ∧
      IsMinOn (dazPotential F G t) Set.univ xStar ∧
      dazDrift F G t xStar = 0 ∧
      (∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x) ∧
      LipschitzWith L_U (dazDrift F G t) ∧
      (∀ x : Euc(d), MρU < ‖x - xStar‖ →
        ρU * ‖x - xStar‖ ^ 2 ≤ ⟪dazDrift F G t x, x - xStar⟫) ∧
      (∀ x : Euc(d), ∀ τ ∈ Ioc (0 : ℝ) τ₀,
        Integrable (fun y : Euc(d) ↦ ‖y - xStar‖ ^ 2) (dazKernel F G t τ x) ∧
        ∫ y : Euc(d), ‖y - xStar‖ ^ 2 ∂(dazKernel F G t τ x) ≤
          ‖x - xStar‖ ^ 2 + C_M₂) ∧
      (∀ (x₀ : Euc(d)) (τ : ℝ), τ ∈ Ioc (0 : ℝ) τ₀ → ∀ k : ℕ,
        Integrable (fun y : Euc(d) ↦ ‖y - xStar‖ ^ 2)
          ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) ∧
        ∫ y : Euc(d), ‖y - xStar‖ ^ 2 ∂((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) ≤
          ‖x₀ - xStar‖ ^ 2 + C_M₂) := by
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨LF, _, hF_lip⟩, ⟨hρG, hG_wc⟩, _, _, _⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hg_meas : Measurable (dazDrift F G t) := measurable_dazDrift F hG_cont hG0 ht
  have hU_grad : ∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x :=
    hasGradientAt_dazPotential_small_t hAss' ht ht_lt
  have hρt : 0 < 1 - ρG * t := by
    have : ρG * t < 1 := (lt_div_iff₀' hρG).1 ht_lt
    linarith
  let L_U : ℝ≥0 := LF + Real.toNNReal ((2 - ρG * t) / (t * (1 - ρG * t)))
  have hLU_pos : 0 < (L_U : ℝ) := by
    have hpos_term : 0 < (2 - ρG * t) / (t * (1 - ρG * t)) :=
      div_pos (by linarith) (mul_pos ht hρt)
    have hnn : 0 ≤ (LF : ℝ) := LF.coe_nonneg
    dsimp [L_U]
    have hmax : 0 < max ((2 - ρG * t) / (t * (1 - ρG * t))) 0 := lt_max_of_lt_left hpos_term
    linarith
  have hg_lip : LipschitzWith L_U (dazDrift F G t) :=
    lipschitzWith_dazDrift_small_t hF_lip hρG hG_wc ht ht_lt
  obtain ⟨xStar, ρU, MρU, _, _, hρU, hMρU, _, hxStar_min, hsU, _, _⟩ :=
    isSuperexponential_dazPotential hStand' hAss' ht hs
  have hg0 : dazDrift F G t xStar = 0 := hasGradientAt_eq_zero_of_isMinOn hxStar_min (hU_grad xStar)
  have h_sup_all : ∀ x : Euc(d), MρU < ‖x - xStar‖ →
      ρU * ‖x - xStar‖ ^ 2 ≤ ⟪dazDrift F G t x, x - xStar⟫ := fun x hx ↦
    hsU.2.2.2 x hx (dazDrift F G t x) (by
      rw [regSubdiff_eq_singleton_of_hasGradientAt (hU_grad x)]; exact mem_singleton _)
  let τ₀ : ℝ := min (ρU / ((L_U : ℝ) ^ 2 + 1)) (1 / (2 * ρU))
  have hτ₀_pos : 0 < τ₀ := lt_min (by positivity) (by positivity)
  let C_drift : ℝ := (ρU + 2 * (L_U : ℝ) + τ₀ * (L_U : ℝ) ^ 2) * MρU ^ 2
  let C_step : ℝ := C_drift + 2 * (d : ℝ)
  let C_M₂ : ℝ := C_step / ρU
  have hC_step_nn : 0 ≤ C_step := by positivity
  have hC_M₂_nn : 0 ≤ C_M₂ := by positivity
  have h_step_pt : ∀ x : Euc(d), ∀ τ ∈ Ioc (0 : ℝ) τ₀,
      Integrable (fun y : Euc(d) ↦ ‖y - xStar‖ ^ 2) (dazKernel F G t τ x) ∧
      ∫ y : Euc(d), ‖y - xStar‖ ^ 2 ∂(dazKernel F G t τ x) ≤
        (1 - ρU * τ) * ‖x - xStar‖ ^ 2 + C_step * τ := by
    intro x τ ⟨hτ_pos, hτ_le⟩
    have hbase := integrable_and_integral_norm_sq_ulaKernel hg_meas hτ_pos.le x xStar
    refine ⟨hbase.1, ?_⟩
    rw [dazKernel_def, hbase.2]
    have hgx_le : ‖dazDrift F G t x‖ ≤ (L_U : ℝ) * ‖x - xStar‖ := by
      have hd := hg_lip.dist_le_mul x xStar
      rwa [dist_eq_norm, dist_eq_norm, hg0, sub_zero] at hd
    have hτL2 : τ * (L_U : ℝ) ^ 2 ≤ ρU := by
      have h1 : τ ≤ ρU / ((L_U : ℝ) ^ 2 + 1) := hτ_le.trans (min_le_left _ _)
      have h2 : τ * ((L_U : ℝ) ^ 2 + 1) ≤ ρU := (le_div_iff₀ (by positivity)).1 h1
      nlinarith [sq_nonneg (L_U : ℝ), hτ_pos.le]
    have hsub_sq : ‖x - τ • dazDrift F G t x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * τ * ⟪dazDrift F G t x, x - xStar⟫ +
          τ ^ 2 * ‖dazDrift F G t x‖ ^ 2 := by
      have hrew : x - τ • dazDrift F G t x - xStar = (x - xStar) - τ • dazDrift F G t x := by abel
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le,
        real_inner_smul_right, real_inner_comm]
      ring
    have h_det : ‖x - τ • dazDrift F G t x - xStar‖ ^ 2 ≤
        (1 - ρU * τ) * ‖x - xStar‖ ^ 2 + C_drift * τ := by
      rw [hsub_sq]
      by_cases hx : MρU < ‖x - xStar‖
      · have h_in := h_sup_all x hx
        have h_g2 : ‖dazDrift F G t x‖ ^ 2 ≤ (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 := by
          calc ‖dazDrift F G t x‖ ^ 2 ≤ ((L_U : ℝ) * ‖x - xStar‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hgx_le 2
            _ = (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 := by ring
        have h1 : 2 * τ * (ρU * ‖x - xStar‖ ^ 2) ≤ 2 * τ * ⟪dazDrift F G t x, x - xStar⟫ := by
          nlinarith
        have h2 : τ ^ 2 * ‖dazDrift F G t x‖ ^ 2 ≤ τ * ρU * ‖x - xStar‖ ^ 2 := by
          calc τ ^ 2 * ‖dazDrift F G t x‖ ^ 2
              ≤ τ ^ 2 * ((L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2) :=
                mul_le_mul_of_nonneg_left h_g2 (sq_nonneg τ)
            _ = τ * (τ * (L_U : ℝ) ^ 2) * ‖x - xStar‖ ^ 2 := by ring
            _ ≤ τ * ρU * ‖x - xStar‖ ^ 2 := by gcongr
        have h_cd : 0 ≤ C_drift * τ := by positivity
        linarith
      · push Not at hx
        have h_in_neg : -⟪dazDrift F G t x, x - xStar⟫ ≤ (L_U : ℝ) * ‖x - xStar‖ ^ 2 := by
          have h1 := (abs_le.1 (abs_real_inner_le_norm (dazDrift F G t x) (x - xStar))).1
          have h2 : ‖dazDrift F G t x‖ * ‖x - xStar‖ ≤ (L_U : ℝ) * ‖x - xStar‖ ^ 2 := by
            calc ‖dazDrift F G t x‖ * ‖x - xStar‖
                ≤ ((L_U : ℝ) * ‖x - xStar‖) * ‖x - xStar‖ :=
                  mul_le_mul_of_nonneg_right hgx_le (norm_nonneg _)
              _ = (L_U : ℝ) * ‖x - xStar‖ ^ 2 := by ring
          linarith
        have h_g2 : ‖dazDrift F G t x‖ ^ 2 ≤ (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 := by
          calc ‖dazDrift F G t x‖ ^ 2 ≤ ((L_U : ℝ) * ‖x - xStar‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hgx_le 2
            _ = (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 := by ring
        have h_xsq : ‖x - xStar‖ ^ 2 ≤ MρU ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        have h_τ_bd : τ * (ρU + 2 * (L_U : ℝ) + τ * (L_U : ℝ) ^ 2) * ‖x - xStar‖ ^ 2 ≤
            C_drift * τ := by
          have h_br : ρU + 2 * (L_U : ℝ) + τ * (L_U : ℝ) ^ 2 ≤
              ρU + 2 * (L_U : ℝ) + τ₀ * (L_U : ℝ) ^ 2 := by gcongr
          calc τ * (ρU + 2 * (L_U : ℝ) + τ * (L_U : ℝ) ^ 2) * ‖x - xStar‖ ^ 2
              ≤ τ * (ρU + 2 * (L_U : ℝ) + τ₀ * (L_U : ℝ) ^ 2) * MρU ^ 2 := by gcongr
            _ = C_drift * τ := by dsimp [C_drift]; ring
        have h1 : -2 * τ * ⟪dazDrift F G t x, x - xStar⟫ ≤ 2 * τ * (L_U : ℝ) * ‖x - xStar‖ ^ 2 := by
          nlinarith
        have h2 : τ ^ 2 * ‖dazDrift F G t x‖ ^ 2 ≤ τ ^ 2 * (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 := by
          nlinarith [sq_nonneg τ]
        linarith [show ‖x - xStar‖ ^ 2 + 2 * τ * (L_U : ℝ) * ‖x - xStar‖ ^ 2 +
            τ ^ 2 * (L_U : ℝ) ^ 2 * ‖x - xStar‖ ^ 2 =
            (1 - ρU * τ) * ‖x - xStar‖ ^ 2 +
              τ * (ρU + 2 * (L_U : ℝ) + τ * (L_U : ℝ) ^ 2) * ‖x - xStar‖ ^ 2 by ring]
    linarith [show (C_drift + 2 * (d : ℝ)) * τ = C_drift * τ + 2 * (d : ℝ) * τ by ring]
  have h_one_step : ∀ x : Euc(d), ∀ τ ∈ Ioc (0 : ℝ) τ₀,
      Integrable (fun y : Euc(d) ↦ ‖y - xStar‖ ^ 2) (dazKernel F G t τ x) ∧
      ∫ y : Euc(d), ‖y - xStar‖ ^ 2 ∂(dazKernel F G t τ x) ≤ ‖x - xStar‖ ^ 2 + C_M₂ := by
    intro x τ hτ
    obtain ⟨hi, hle⟩ := h_step_pt x τ hτ
    refine ⟨hi, hle.trans ?_⟩
    have hτ1 : 1 - ρU * τ ≤ 1 := by linarith [mul_pos hρU hτ.1]
    have h_mul : (1 - ρU * τ) * ‖x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hτ1
    have h_cm : C_step * τ ≤ C_M₂ := by
      have hτ_le1 : τ ≤ 1 / (2 * ρU) := hτ.2.trans (min_le_right _ _)
      have hτ_ρ : τ * ρU ≤ 1 := by
        have h2 := (le_div_iff₀ (by positivity)).1 hτ_le1
        linarith
      calc C_step * τ ≤ C_step * (1 / ρU) := by
            rw [mul_one_div, le_div_iff₀ hρU, mul_assoc]
            exact (mul_le_mul_of_nonneg_left hτ_ρ hC_step_nn).trans_eq (mul_one _)
        _ = C_M₂ := by dsimp [C_M₂]; ring
    linarith
  refine ⟨xStar, L_U, ρU, MρU, τ₀, C_M₂, hLU_pos, hρU, hMρU, hτ₀_pos, hC_M₂_nn, hxStar_min, hg0,
    hU_grad, hg_lip, h_sup_all, h_one_step, ?_⟩
  intro x₀ τ hτ k
  have h_γ_nn : 0 ≤ 1 - ρU * τ := by
    have h1 : τ ≤ 1 / (2 * ρU) := hτ.2.trans (min_le_right _ _)
    have h2 : τ * (2 * ρU) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have h_γ_le1 : 1 - ρU * τ ≤ 1 := by linarith [mul_pos hρU hτ.1]
  let V₂ : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2
  have hV₂_meas : Measurable V₂ := by fun_prop
  have h_ind : ∀ m : ℕ,
      Integrable V₂ ((dazKernel F G t τ ^ m : Kernel (Euc(d)) (Euc(d))) x₀) ∧
      ∫ y : Euc(d), V₂ y ∂((dazKernel F G t τ ^ m : Kernel (Euc(d)) (Euc(d))) x₀) ≤
        (1 - ρU * τ) ^ m * ‖x₀ - xStar‖ ^ 2 + C_M₂ := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      refine ⟨integrable_dirac' hV₂_meas.stronglyMeasurable (by simp), ?_⟩
      rw [integral_dirac' _ x₀ hV₂_meas.stronglyMeasurable]
      simp [V₂, hC_M₂_nn]
    | succ n ih =>
      have hsucc : (dazKernel F G t τ ^ (n + 1) : Kernel (Euc(d)) (Euc(d))) x₀ =
          dazKernel F G t τ ∘ₘ ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) := by
        rw [pow_succ']
        exact Kernel.comp_apply _ _ _
      set μn := (dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀
      have hprob_μn : IsProbabilityMeasure μn :=
        IsMarkovKernel.isProbabilityMeasure x₀
      have hsm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖V₂ z‖ ∂(dazKernel F G t τ y)) μn :=
        hV₂_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      have hdom : Integrable (fun y ↦ (1 - ρU * τ) * V₂ y + C_step * τ) μn :=
        (ih.1.const_mul _).add (integrable_const _)
      have h_int_next : Integrable V₂ (dazKernel F G t τ ∘ₘ μn) := by
        rw [Measure.integrable_comp_iff hV₂_meas.aestronglyMeasurable]
        refine ⟨.of_forall fun y ↦ (h_step_pt y τ hτ).1, hdom.mono' hsm (.of_forall fun y ↦ ?_)⟩
        have hnorm_eq : (∫ z, ‖V₂ z‖ ∂(dazKernel F G t τ y)) =
            ∫ z, V₂ z ∂(dazKernel F G t τ y) :=
          integral_congr_ae (.of_forall fun z ↦ by
            dsimp [V₂]; exact abs_of_nonneg (sq_nonneg _))
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ by positivity), hnorm_eq]
        exact (h_step_pt y τ hτ).2
      refine ⟨hsucc ▸ h_int_next, ?_⟩
      rw [hsucc]
      have hcomp_eq : dazKernel F G t τ ∘ₘ μn = (dazKernel F G t τ ∘ₖ Kernel.const Unit μn) () :=
        Measure.comp_eq_comp_const_apply
      have hint_ker : Integrable V₂ ((dazKernel F G t τ ∘ₖ Kernel.const Unit μn) ()) := by
        rwa [← hcomp_eq]
      have h_fubini : ∫ z, V₂ z ∂(dazKernel F G t τ ∘ₘ μn) =
          ∫ y, (∫ z, V₂ z ∂(dazKernel F G t τ y)) ∂μn := by
        rw [hcomp_eq]
        simpa only [Kernel.const_apply] using Kernel.integral_comp hint_ker
      rw [h_fubini]
      have h_ker_int : Integrable (fun y ↦ ∫ z, V₂ z ∂(dazKernel F G t τ y)) μn := by
        refine hdom.mono' hV₂_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ by dsimp [V₂]; positivity)]
        exact (h_step_pt y τ hτ).2
      have h_mono : ∫ y, (∫ z, V₂ z ∂(dazKernel F G t τ y)) ∂μn ≤
          ∫ y, ((1 - ρU * τ) * V₂ y + C_step * τ) ∂μn :=
        integral_mono h_ker_int hdom fun y ↦ (h_step_pt y τ hτ).2
      have h_eval : ∫ y, ((1 - ρU * τ) * V₂ y + C_step * τ) ∂μn =
          (1 - ρU * τ) * (∫ y, V₂ y ∂μn) + C_step * τ := by
        rw [integral_add (ih.1.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      have h_id_cm : (1 - ρU * τ) * C_M₂ + C_step * τ = C_M₂ := by
        dsimp [C_M₂]; field_simp [hρU.ne']; ring
      calc ∫ y, (∫ z, V₂ z ∂(dazKernel F G t τ y)) ∂μn
          ≤ (1 - ρU * τ) * (∫ y, V₂ y ∂μn) + C_step * τ := h_mono.trans_eq h_eval
        _ ≤ (1 - ρU * τ) * ((1 - ρU * τ) ^ n * ‖x₀ - xStar‖ ^ 2 + C_M₂) + C_step * τ := by
            gcongr; exact ih.2
        _ = (1 - ρU * τ) ^ (n + 1) * ‖x₀ - xStar‖ ^ 2 + ((1 - ρU * τ) * C_M₂ + C_step * τ) := by
            rw [pow_succ']; ring
        _ = (1 - ρU * τ) ^ (n + 1) * ‖x₀ - xStar‖ ^ 2 + C_M₂ := by rw [h_id_cm]
  obtain ⟨hi_k, hle_k⟩ := h_ind k
  refine ⟨hi_k, hle_k.trans ?_⟩
  have hpow_le : (1 - ρU * τ) ^ k ≤ 1 := pow_le_one₀ h_γ_nn h_γ_le1
  nlinarith [sq_nonneg ‖x₀ - xStar‖]

end SmallTSecondMoment

/-! ### 4. Small-$t$ TV Convergence & Repaired Iteration Complexity (`prop:erg_small_t`) -/

section SmallTErgodicity

private lemma pow_add_kernel_comp_dirac {d : ℕ} (κ : Kernel (Euc(d)) (Euc(d)))
    (x₀ : Euc(d)) (m n : ℕ) :
    ((κ ^ (m + n) : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀) =
      (κ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ ((κ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) := by
  have h1 : (κ ^ (m + n) : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀ =
      ((κ ^ m) ∘ₖ (κ ^ n)) ∘ₘ Measure.dirac x₀ := by
    rw [pow_add]
    rfl
  rw [h1, ← Measure.comp_assoc, Measure.dirac_bind (Kernel.measurable _) x₀]

/-- **Small-$t$ TV convergence and complexity (repaired Theorem 4.15,
`main.tex:677-786`)** under standard Lean axioms (via `robertsTweedie_langevin_quad_ergodic`,
`tvDist_langevinSemigroup_comp_le_of_quad_ergodic`, and `durmusMoulines_ula_langevin_tvDist` when
`d > 0`):

For `0 < t < 1 / ρG`, under `StandingPotential`, `RegularAssumptions`, and
`IsSuperexponential G ∨ IsSuperexponential F`, for every initial point `x₀`:
1. There exists `τMax > 0` and unique stationary distributions `piTau τ` (`τ ∈ Ioo 0 τMax`)
   of `dazKernel F G t τ`;
2. Given explicit step-size and iteration schedules `τBarFun : ℝ → ℝ` and `NFun : ℝ → ℝ → ℕ`,
   for every `ε > 0` and every `τ ∈ Ioo 0 (τBarFun ε)`:
   - `tvDist (piTau τ) (gibbsMeasure (dazPotential F G t)) < ε`, and
   - for all `k ≥ NFun ε τ`,
     `tvDist ((dazKernel F G t τ ^ k) ∘ₘ Measure.dirac x₀) (gibbsMeasure (dazPotential F G t)) < ε`;
3. For `ε ∈ Ioo 0 (1 / 2)`, `τBarFun ε` is of exact order `(-Real.log ε)⁻¹ * ε ^ 2`, and on the
   upper step-size window `τ ∈ Ico (τBarFun ε / 2) (τBarFun ε)` (representing `τ ≍ τBarFun ε`,
   since in general `NFun ε τ = O((-log ε)/τ)` as `τ → 0⁺`),
   `NFun ε τ ≤ c_N * (Real.log ε) ^ 2 * ε ^ (-2 : ℝ)`. -/
theorem prop_erg_small_t {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (ht : 0 < t) (ht_lt : t < 1 / ρG) (hs : IsSuperexponential G ∨ IsSuperexponential F)
    (x₀ : Euc(d)) :
    ∃ (τMax : ℝ) (piTau : ℝ → Measure (Euc(d))) (τBarFun : ℝ → ℝ) (NFun : ℝ → ℝ → ℕ),
      0 < τMax ∧
      (∀ τ ∈ Ioo (0 : ℝ) τMax,
        IsProbabilityMeasure (piTau τ) ∧ (dazKernel F G t τ).Invariant (piTau τ) ∧
        (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
          (dazKernel F G t τ).Invariant pi' → pi' = piTau τ)) ∧
      (∀ ε > (0 : ℝ), 0 < τBarFun ε ∧ τBarFun ε ≤ τMax ∧
        ∀ τ ∈ Ioo (0 : ℝ) (τBarFun ε),
          tvDist (piTau τ) (gibbsMeasure (dazPotential F G t)) < ε ∧
          ∀ k : ℕ, NFun ε τ ≤ k →
            tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
              (gibbsMeasure (dazPotential F G t)) < ε) ∧
      (∃ c_lo c_hi c_N : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_N ∧
        ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
          c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) ≤ τBarFun ε ∧
          τBarFun ε ≤ c_hi * ((-Real.log ε)⁻¹ * ε ^ 2) ∧
          ∀ τ ∈ Ico (τBarFun ε / 2) (τBarFun ε),
            (NFun ε τ : ℝ) ≤ c_N * (Real.log ε) ^ 2 * ε ^ (-2 : ℝ)) := by
  classical
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨_, ⟨_, hG_wc⟩, _, _, _⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  obtain ⟨τMax₁, hτMax₁_pos, h_erg₁⟩ := prop_ergodic1 hStand' hAss' ht hs
  have h_ex_pi : ∀ τ : ℝ, ∃ μ : Measure (Euc(d)),
      τ ∈ Ioo (0 : ℝ) τMax₁ →
        IsProbabilityMeasure μ ∧ (dazKernel F G t τ).Invariant μ ∧
        (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
          (dazKernel F G t τ).Invariant pi' → pi' = μ) ∧
        ∃ (xStar : Euc(d)) (lam : ℝ), lam ∈ Ioo (0 : ℝ) 1 ∧ ∃ M0 > (0 : ℝ), ∀ (z₀ : Euc(d)) (k : ℕ),
          tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac z₀) μ ≤
            M0 * (1 + Real.exp ‖z₀ - xStar‖) * lam ^ k := by
    intro τ
    by_cases hτ : τ ∈ Ioo (0 : ℝ) τMax₁
    · obtain ⟨piStat, xStar, hprob, hinv, huniq, _, lam, hlam, M0, hM0, hgeom⟩ :=
        h_erg₁ τ hτ
      exact ⟨piStat, fun _ ↦ ⟨hprob, hinv, huniq, xStar, lam, hlam, M0, hM0,
        fun z₀ k ↦ (hgeom z₀ k).2⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hτ⟩
  choose piTau hpiTau using h_ex_pi
  have hUt_int : Integrable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume :=
    integrable_exp_neg_dazPotential hStand' hAss' ht.le
  obtain ⟨xStar, L_U, ρU, MρU, τ₀, C_M₂, hLU_pos, hρU, hMρU, hτ₀_pos, _, _, hg0, hU_grad,
      hg_lip, h_sup_all, _, h_mom⟩ :=
    uniform_second_moment_dazKernel_small_t hStand' hAss' ht ht_lt hs
  have hU_cont : Continuous (dazPotential F G t) :=
    continuous_iff_continuousAt.2 fun x ↦ (hU_grad x).continuousAt
  have : IsProbabilityMeasure (gibbsMeasure (dazPotential F G t)) :=
    isProbabilityMeasure_gibbsMeasure hU_cont hUt_int
  let τMax : ℝ := min τMax₁ τ₀
  have hτMax_pos : 0 < τMax := lt_min hτMax₁_pos hτ₀_pos
  by_cases hd0 : d = 0
  · subst hd0
    let τBarFun : ℝ → ℝ := fun ε ↦ min τMax ((-Real.log (min ε (1 / 2)))⁻¹ * ε ^ 2)
    let NFun : ℝ → ℝ → ℕ := fun _ _ ↦ 0
    have h_log_pos : ∀ ε > (0 : ℝ), 0 < -Real.log (min ε (1 / 2)) := fun ε hε ↦ by
      have h1 : min ε (1 / 2) < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
      have h0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      linarith [Real.log_neg h0 h1]
    refine ⟨τMax, piTau, τBarFun, NFun, hτMax_pos, fun τ hτ ↦ ?_, fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨hprob, hinv, huniq, _⟩ := hpiTau τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
      exact ⟨hprob, hinv, huniq⟩
    · have hτBar_pos : 0 < τBarFun ε := lt_min hτMax_pos (mul_pos (inv_pos.2 (h_log_pos ε hε))
        (sq_pos_of_pos hε))
      refine ⟨hτBar_pos, min_le_left _ _, fun τ hτ ↦ ?_⟩
      have hτ_1 : τ ∈ Ioo (0 : ℝ) τMax₁ :=
        ⟨hτ.1, hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      obtain ⟨hprob_pi, _⟩ := hpiTau τ hτ_1
      have : IsProbabilityMeasure (piTau τ) := hprob_pi
      have hzero1 := (tvDist_eq_zero_of_subsingleton (piTau τ)
        (gibbsMeasure (dazPotential F G t))).2
      refine ⟨by simpa [hzero1] using hε, fun k _ ↦ ?_⟩
      have hzero2 := (tvDist_eq_zero_of_subsingleton
        ((dazKernel F G t τ ^ k : Kernel (Euc(0)) (Euc(0))) ∘ₘ Measure.dirac x₀)
        (gibbsMeasure (dazPotential F G t))).2
      simpa [hzero2] using hε
    · let B₀ : ℝ := (Real.log 2)⁻¹ * (1 / 4) + 1
      let c_lo : ℝ := min (τMax / B₀) 1
      refine ⟨c_lo, 1, 1, by positivity, one_pos, one_pos, fun ε hε ↦ ?_⟩
      have hε0 : 0 < ε := hε.1
      have hmin_eq : min ε (1 / 2) = ε := min_eq_left hε.2.le
      have hlog_ge : Real.log 2 ≤ -Real.log ε := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by
          rw [← one_div, le_div_iff₀ hε.1]; linarith [hε.2])
      have hlog_pos : 0 < -Real.log ε := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
      have h_b₀ : (-Real.log ε)⁻¹ * ε ^ 2 ≤ B₀ := by
        have h1 : (-Real.log ε)⁻¹ ≤ (Real.log 2)⁻¹ :=
          inv_anti₀ (Real.log_pos one_lt_two) hlog_ge
        have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε.1, hε.2]
        dsimp [B₀]
        nlinarith [inv_nonneg.2 (Real.log_pos one_lt_two).le, sq_nonneg ε]
      refine ⟨?_, ?_, fun τ _ ↦ ?_⟩
      · refine le_min ?_ ?_
        · have hclo : c_lo ≤ τMax / B₀ := min_le_left _ _
          have h1 : c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) ≤ (τMax / B₀) * B₀ :=
            mul_le_mul hclo h_b₀ (by positivity) (by positivity)
          have h2 : (τMax / B₀) * B₀ = τMax := div_mul_cancel₀ τMax (by positivity)
          linarith
        · rw [hmin_eq]
          have hclo : c_lo ≤ 1 := min_le_right _ _
          exact mul_le_of_le_one_left (by positivity) hclo
      · dsimp [τBarFun]
        rw [hmin_eq, one_mul]
        exact min_le_right _ _
      · dsimp [NFun]; rw [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) (Real.rpow_nonneg hε.1.le _)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨B, hB_pos, κ, hκ, h_langevin⟩ :=
    tvDist_langevinSemigroup_comp_le_of_quad_ergodic hd_pos hU_grad hg_lip hUt_int
      xStar hρU (by positivity : (0 : ℝ) ≤ MρU + 1) fun x hx ↦ h_sup_all x (by linarith)
  have hlogκ_neg : Real.log κ < 0 := Real.log_neg hκ.1 hκ.2
  have hlogκ_pos : 0 < -Real.log κ := neg_pos.2 hlogκ_neg
  let M₂ : ℝ := ‖x₀ - xStar‖ ^ 2 + C_M₂
  let A_unif : ℝ := (L_U : ℝ) ^ 2 * M₂
  have hA_unif_nn : 0 ≤ A_unif := by positivity
  let C_kap : ℝ := (M₂ + 1) * B + 1
  have hC_kap_pos : 0 < C_kap := by positivity
  let K_T : ℝ := max 1 (Real.log (3 * C_kap) + 1)
  have hKT_pos : 0 < K_T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T_fun : ℝ → ℝ := fun ε ↦ (2 / (-Real.log κ)) * (max 0 (-Real.log ε) + K_T)
  let C_disc : ℝ := 10 * (((L_U : ℝ) / √2) ^ 2 + 1) *
    (τMax / 3 * A_unif + (d : ℝ) + 1) * (2 / (-Real.log κ))
  have hC_disc_pos : 0 < C_disc := by positivity
  let τ_step : ℝ → ℝ := fun ε ↦ ε ^ 2 / (C_disc * (max 0 (-Real.log ε) + K_T))
  let τBarFun : ℝ → ℝ := fun ε ↦ min τMax (min (T_fun ε / 2) (τ_step ε))
  let NFun : ℝ → ℝ → ℕ := fun ε τ ↦ Nat.floor (T_fun ε / τ)
  refine ⟨τMax, piTau, τBarFun, NFun, hτMax_pos, fun τ hτ ↦ ?_, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨hprob, hinv, huniq, _⟩ := hpiTau τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    exact ⟨hprob, hinv, huniq⟩
  · have hT_pos : 0 < T_fun ε := by
      dsimp [T_fun]
      exact mul_pos (by positivity) (by positivity)
    have hτ_step_pos : 0 < τ_step ε := by
      dsimp [τ_step]
      exact div_pos (sq_pos_of_pos hε) (mul_pos hC_disc_pos (by positivity))
    have hτBar_pos : 0 < τBarFun ε := lt_min hτMax_pos (lt_min (half_pos hT_pos) hτ_step_pos)
    refine ⟨hτBar_pos, min_le_left _ _, fun τ hτ ↦ ?_⟩
    have hτ_le_max : τ ≤ τMax := hτ.2.le.trans (min_le_left _ _)
    have hτ_1 : τ ∈ Ioo (0 : ℝ) τMax₁ := ⟨hτ.1, hτ.2.trans_le ((min_le_left _ _).trans
      (min_le_left _ _))⟩
    have hτ_0 : τ ∈ Ioc (0 : ℝ) τ₀ := ⟨hτ.1, hτ_le_max.trans (min_le_right _ _)⟩
    have hτ_le_Thalf : τ ≤ T_fun ε / 2 :=
      hτ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτ_lt_step : τ < τ_step ε :=
      hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let m : ℕ := NFun ε τ
    have hm_le : (m : ℝ) * τ ≤ T_fun ε := by
      have h1 := Nat.floor_le (div_nonneg hT_pos.le hτ.1.le)
      exact (mul_le_mul_of_nonneg_right h1 hτ.1.le).trans_eq (div_mul_cancel₀ _ hτ.1.ne')
    have hm_ge : T_fun ε / 2 ≤ (m : ℝ) * τ := by
      have h1 : T_fun ε / τ < (m : ℝ) + 1 := Nat.lt_floor_add_one (T_fun ε / τ)
      have h2 : T_fun ε < (m : ℝ) * τ + τ := by
        have hm1 := mul_lt_mul_of_pos_right h1 hτ.1
        rwa [div_mul_cancel₀ _ hτ.1.ne', add_mul, one_mul] at hm1
      linarith
    have hm_nn : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.1.le
    have h_kap_half : (M₂ + 1) * B * κ ^ ((m : ℝ) * τ) < ε / 3 := by
      have hκ_pos : 0 < κ := hκ.1
      have hκ_anti : κ ^ ((m : ℝ) * τ) ≤ κ ^ (T_fun ε / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le hm_ge
      have hexp_eq : (T_fun ε / 2) * Real.log κ = -(max 0 (-Real.log ε) + K_T) := by
        dsimp [T_fun]; field_simp [hlogκ_neg.ne]
      have hexp_le : -(max 0 (-Real.log ε) + K_T) ≤
          Real.log ε - Real.log (3 * C_kap) - 1 := by
        have h1 : -Real.log ε ≤ max 0 (-Real.log ε) := le_max_right _ _
        have h2 : Real.log (3 * C_kap) + 1 ≤ K_T := le_max_right _ _
        linarith
      have hκ_rpow : κ ^ (T_fun ε / 2) ≤ (ε / (3 * C_kap)) * Real.exp (-1) := by
        rw [Real.rpow_def_of_pos hκ.1, mul_comm, hexp_eq]
        calc Real.exp (-(max 0 (-Real.log ε) + K_T))
            ≤ Real.exp (Real.log ε - Real.log (3 * C_kap) - 1) := Real.exp_le_exp.2 hexp_le
          _ = Real.exp (Real.log ε) * (Real.exp (Real.log (3 * C_kap)))⁻¹ * Real.exp (-1) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg,
                Real.exp_neg]
          _ = (ε / (3 * C_kap)) * Real.exp (-1) := by
              rw [Real.exp_log hε, Real.exp_log (by positivity), div_eq_mul_inv]
      have hexp_m1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      have h_cb : (M₂ + 1) * B < C_kap := by dsimp [C_kap]; linarith
      calc (M₂ + 1) * B * κ ^ ((m : ℝ) * τ)
          ≤ (M₂ + 1) * B * κ ^ (T_fun ε / 2) := by gcongr
        _ ≤ C_kap * ((ε / (3 * C_kap)) * Real.exp (-1)) :=
            mul_le_mul h_cb.le hκ_rpow (Real.rpow_nonneg hκ.1.le _) hC_kap_pos.le
        _ = (ε / 3) * Real.exp (-1) := by field_simp [hC_kap_pos.ne']
        _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left hexp_m1 (by positivity)
        _ = ε / 3 := mul_one _
    have hτ_pos : 0 ≤ τ := hτ.1.le
    have h_disc_lt : ((L_U : ℝ) / √2) * √(m : ℝ) *
        √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) < ε / 3 := by
      have h_rad : (m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) ≤
          T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ := by
        calc (m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)
            = ((m : ℝ) * τ) * (τ / 3 * A_unif + (d : ℝ)) * τ := by ring
          _ ≤ T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ := by gcongr
      have h_sqrt_eq : √(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2) =
          √((m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) :=
        (Real.sqrt_mul (Nat.cast_nonneg m) _).symm
      have h_coef_le : ((L_U : ℝ) / √2) ^ 2 * T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) ≤
          (C_disc / 10) * (max 0 (-Real.log ε) + K_T) := by
        dsimp [C_disc, T_fun]
        have h1 : ((L_U : ℝ) / √2) ^ 2 ≤ ((L_U : ℝ) / √2) ^ 2 + 1 :=
          le_add_of_nonneg_right zero_le_one
        have h2 : τMax / 3 * A_unif + (d : ℝ) ≤ τMax / 3 * A_unif + (d : ℝ) + 1 :=
          le_add_of_nonneg_right zero_le_one
        have h_eq : (10 * (((L_U : ℝ) / √2) ^ 2 + 1) * (τMax / 3 * A_unif + (d : ℝ) + 1) *
            (2 / (-Real.log κ)) / 10) * (max 0 (-Real.log ε) + K_T) =
            (((L_U : ℝ) / √2) ^ 2 + 1) * ((2 / (-Real.log κ)) * (max 0 (-Real.log ε) + K_T)) *
              (τMax / 3 * A_unif + (d : ℝ) + 1) := by ring
        rw [h_eq]
        gcongr
      have h_sq_lt : ((L_U : ℝ) / √2) ^ 2 * (T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ) <
          (ε / 3) ^ 2 := by
        have h_mul := mul_lt_mul_of_pos_left hτ_lt_step (by positivity :
          0 < (C_disc / 10) * (max 0 (-Real.log ε) + K_T))
        have h_rhs : ((C_disc / 10) * (max 0 (-Real.log ε) + K_T)) * τ_step ε = ε ^ 2 / 10 := by
          dsimp [τ_step]; field_simp [hC_disc_pos.ne']
        rw [h_rhs] at h_mul
        have h_lhs_le : ((L_U : ℝ) / √2) ^ 2 * (T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ) ≤
            ((C_disc / 10) * (max 0 (-Real.log ε) + K_T)) * τ := by
          calc ((L_U : ℝ) / √2) ^ 2 * (T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ)
              = (((L_U : ℝ) / √2) ^ 2 * T_fun ε * (τMax / 3 * A_unif + (d : ℝ))) * τ := by ring
            _ ≤ ((C_disc / 10) * (max 0 (-Real.log ε) + K_T)) * τ :=
                mul_le_mul_of_nonneg_right h_coef_le hτ.1.le
        have h10 : ε ^ 2 / 10 < (ε / 3) ^ 2 := by
          have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
          linarith [show (ε / 3) ^ 2 = ε ^ 2 / 9 by ring]
        exact (h_lhs_le.trans_lt h_mul).trans h10
      calc ((L_U : ℝ) / √2) * √(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)
          = ((L_U : ℝ) / √2) * (√(m : ℝ) * √(τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) := by ring
        _ = ((L_U : ℝ) / √2) * √((m : ℝ) * (τ ^ 3 / 3 * A_unif + (d : ℝ) * τ ^ 2)) := by
            rw [h_sqrt_eq]
        _ ≤ ((L_U : ℝ) / √2) * √(T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ) := by gcongr
        _ = √(((L_U : ℝ) / √2) ^ 2 * (T_fun ε * (τMax / 3 * A_unif + (d : ℝ)) * τ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ < √((ε / 3) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h_sq_lt
        _ = ε / 3 := Real.sqrt_sq (by positivity)
    have h_k_bound : ∀ k : ℕ, m ≤ k →
        tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
          (gibbsMeasure (dazPotential F G t)) < (2 / 3 : ℝ) * ε := by
      intro k hk
      let n : ℕ := k - m
      have hkn : k = m + n := by omega
      rw [hkn, pow_add_kernel_comp_dirac]
      set μn := (dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀
      have : IsProbabilityMeasure μn := IsMarkovKernel.isProbabilityMeasure x₀
      obtain ⟨hμn_int, hμn_le⟩ := h_mom x₀ τ hτ_0 n
      have h_dm := durmusMoulines_ula_langevin_tvDist hd_pos hg_lip hτ.1 m hA_unif_nn
        fun j _ ↦ by
          have heq : ((ulaKernel (dazDrift F G t) τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μn) =
              (dazKernel F G t τ ^ (j + n) : Kernel (Euc(d)) (Euc(d))) x₀ := by
            rw [← dazKernel_def, pow_add]
            exact (Kernel.comp_apply _ _ x₀).symm
          rw [heq]
          obtain ⟨hint_jn, hle_jn⟩ := h_mom x₀ τ hτ_0 (j + n)
          have hg_pt : ∀ y : Euc(d), ‖dazDrift F G t y‖ ^ 2 ≤
              (L_U : ℝ) ^ 2 * ‖y - xStar‖ ^ 2 := fun y ↦ by
            have hd := hg_lip.dist_le_mul y xStar
            rw [dist_eq_norm, dist_eq_norm, hg0, sub_zero] at hd
            calc ‖dazDrift F G t y‖ ^ 2 ≤ ((L_U : ℝ) * ‖y - xStar‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hd 2
              _ = (L_U : ℝ) ^ 2 * ‖y - xStar‖ ^ 2 := by ring
          have hg_int : Integrable (fun y ↦ ‖dazDrift F G t y‖ ^ 2)
              ((dazKernel F G t τ ^ (j + n) : Kernel (Euc(d)) (Euc(d))) x₀) :=
            (hint_jn.const_mul ((L_U : ℝ) ^ 2)).mono'
              (hg_lip.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_pt y)
          refine ⟨hg_int, ?_⟩
          calc ∫ y, ‖dazDrift F G t y‖ ^ 2 ∂((dazKernel F G t τ ^ (j + n) :
                  Kernel (Euc(d)) (Euc(d))) x₀)
              ≤ ∫ y, (L_U : ℝ) ^ 2 * ‖y - xStar‖ ^ 2 ∂((dazKernel F G t τ ^ (j + n) :
                  Kernel (Euc(d)) (Euc(d))) x₀) :=
                integral_mono hg_int (hint_jn.const_mul _) hg_pt
            _ = (L_U : ℝ) ^ 2 * ∫ y, ‖y - xStar‖ ^ 2 ∂((dazKernel F G t τ ^ (j + n) :
                  Kernel (Euc(d)) (Euc(d))) x₀) := integral_const_mul _ _
            _ ≤ (L_U : ℝ) ^ 2 * M₂ := by gcongr
      have h_lg := h_langevin μn hμn_int ((m : ℝ) * τ) hm_nn
      have h_tri := tvDist_triangle
        ((ulaKernel (dazDrift F G t) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μn)
        ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ μn)
        (gibbsMeasure (dazPotential F G t))
      have h_dm' : tvDist ((ulaKernel (dazDrift F G t) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μn)
          ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ μn) < ε / 3 :=
        h_dm.trans_lt h_disc_lt
      have h_lg' : tvDist ((langevinSemigroup (dazDrift F G t) ((m : ℝ) * τ)) ∘ₘ μn)
          (gibbsMeasure (dazPotential F G t)) < ε / 3 :=
        h_lg.trans_lt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          hB_pos.le) (Real.rpow_nonneg hκ.1.le _)).trans_lt h_kap_half)
      change tvDist ((ulaKernel (dazDrift F G t) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μn)
        (gibbsMeasure (dazPotential F G t)) < (2 / 3 : ℝ) * ε
      linarith
    obtain ⟨hprob_pi, _, _, xStar_τ, lam, hlam, M0, hM0_pos, hgeom_τ⟩ := hpiTau τ hτ_1
    have : IsProbabilityMeasure (piTau τ) := hprob_pi
    have htend_lam : Tendsto (fun k : ℕ ↦
        M0 * (1 + Real.exp ‖x₀ - xStar_τ‖) * lam ^ k) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2
      simpa using (tendsto_const_nhds.mul h1 :
        Tendsto (fun k : ℕ ↦ (M0 * (1 + Real.exp ‖x₀ - xStar_τ‖)) * lam ^ k) _ _)
    obtain ⟨N_lim, hN_lim⟩ := (Metric.tendsto_atTop.1 htend_lam) (ε / 3) (by positivity)
    let k_big : ℕ := max m N_lim
    have hlam_nn : 0 ≤ lam := hlam.1.le
    have h_pi_k : tvDist (piTau τ)
        ((dazKernel F G t τ ^ k_big : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀) <
        ε / 3 := by
      have h1 := hN_lim k_big (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [tvDist_comm]
      exact (hgeom_τ x₀ k_big).trans_lt h1
    have h_tri_pi := tvDist_triangle (piTau τ)
      ((dazKernel F G t τ ^ k_big : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
      (gibbsMeasure (dazPotential F G t))
    have h_k_pi := h_k_bound k_big (le_max_left _ _)
    refine ⟨by linarith, fun k hk ↦ (h_k_bound k hk).trans (by linarith)⟩
  · let K_log : ℝ := 1 + K_T / Real.log 2
    have hK_log_gt : 1 < K_log := by
      have h1 : 0 < K_T / Real.log 2 := div_pos hKT_pos (Real.log_pos one_lt_two)
      dsimp [K_log]; linarith
    let B₀ : ℝ := (Real.log 2)⁻¹ * (1 / 4) + 1
    have hB₀_pos : 0 < B₀ := by positivity
    let c_const : ℝ := min τMax (K_T / (-Real.log κ))
    have hc_const_pos : 0 < c_const := lt_min hτMax_pos (div_pos hKT_pos hlogκ_pos)
    let c_lo : ℝ := min (c_const / B₀) (1 / (C_disc * K_log))
    let c_hi : ℝ := 1 / C_disc
    let c_N : ℝ := 4 * K_log / (c_lo * (-Real.log κ)) + 1
    have hc_lo_pos : 0 < c_lo := by positivity
    refine ⟨c_lo, c_hi, c_N, hc_lo_pos, by positivity, by positivity, fun ε hε ↦ ?_⟩
    have hlog_ge : Real.log 2 ≤ -Real.log ε := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by
        rw [← one_div, le_div_iff₀ hε.1]; linarith [hε.2])
    have hlog_pos : 0 < -Real.log ε := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
    have hmax_log : max 0 (-Real.log ε) = -Real.log ε := max_eq_right hlog_pos.le
    have hlog_KT : -Real.log ε + K_T ≤ K_log * (-Real.log ε) := by
      have h1 : K_T = (K_T / Real.log 2) * Real.log 2 := by
        field_simp [(Real.log_pos one_lt_two).ne']
      have h2 : (K_T / Real.log 2) * Real.log 2 ≤ (K_T / Real.log 2) * (-Real.log ε) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      dsimp [K_log]; linarith
    have h_b₀ : (-Real.log ε)⁻¹ * ε ^ 2 ≤ B₀ := by
      have h1 : (-Real.log ε)⁻¹ ≤ (Real.log 2)⁻¹ :=
        inv_anti₀ (Real.log_pos one_lt_two) hlog_ge
      have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε.1, hε.2]
      dsimp [B₀]
      nlinarith [inv_nonneg.2 (Real.log_pos one_lt_two).le, sq_nonneg ε]
    have h_clo_le : c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) ≤ τBarFun ε := by
      refine le_min ?_ (le_min ?_ ?_)
      · have h1 : c_lo ≤ c_const / B₀ := min_le_left _ _
        have h2 : c_const ≤ τMax := min_le_left _ _
        have h3 : (c_const / B₀) * B₀ = c_const := div_mul_cancel₀ _ hB₀_pos.ne'
        have h4 : c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) ≤ (c_const / B₀) * B₀ := by gcongr
        linarith
      · have h1 : c_lo ≤ c_const / B₀ := min_le_left _ _
        have h2 : c_const ≤ K_T / (-Real.log κ) := min_le_right _ _
        have h3 : K_T / (-Real.log κ) ≤ T_fun ε / 2 := by
          dsimp [T_fun]; rw [hmax_log]
          have hnn : 0 ≤ -Real.log ε := hlog_pos.le
          have h_eq : (2 / (-Real.log κ)) * (-Real.log ε + K_T) / 2 =
              (-Real.log ε + K_T) / (-Real.log κ) := by ring
          rw [h_eq]; gcongr; linarith
        have h4 : (c_const / B₀) * B₀ = c_const := div_mul_cancel₀ _ hB₀_pos.ne'
        have h5 : c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) ≤ (c_const / B₀) * B₀ := by gcongr
        linarith
      · have h1 : c_lo ≤ 1 / (C_disc * K_log) := min_le_right _ _
        have h2 : C_disc * (-Real.log ε + K_T) ≤ C_disc * K_log * (-Real.log ε) := by
          calc C_disc * (-Real.log ε + K_T)
              ≤ C_disc * (K_log * (-Real.log ε)) :=
                mul_le_mul_of_nonneg_left hlog_KT hC_disc_pos.le
            _ = C_disc * K_log * (-Real.log ε) := by ring
        dsimp [τ_step]
        rw [hmax_log]
        calc c_lo * ((-Real.log ε)⁻¹ * ε ^ 2)
            ≤ (1 / (C_disc * K_log)) * ((-Real.log ε)⁻¹ * ε ^ 2) := by gcongr
          _ = ε ^ 2 / (C_disc * K_log * (-Real.log ε)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
          _ ≤ ε ^ 2 / (C_disc * (-Real.log ε + K_T)) := by
              exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) h2
    have h_chi_ge : τBarFun ε ≤ c_hi * ((-Real.log ε)⁻¹ * ε ^ 2) := by
      have h1 : τBarFun ε ≤ τ_step ε := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : -Real.log ε ≤ -Real.log ε + K_T := le_add_of_nonneg_right hKT_pos.le
      refine h1.trans ?_
      dsimp [τ_step, c_hi]
      rw [hmax_log, show (1 / C_disc) * ((-Real.log ε)⁻¹ * ε ^ 2) =
        ε ^ 2 / (C_disc * (-Real.log ε)) by simp only [div_eq_mul_inv, mul_inv]; ring]
      exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (mul_le_mul_of_nonneg_left h2 hC_disc_pos.le)
    refine ⟨h_clo_le, h_chi_ge, fun τ hτ ↦ ?_⟩
    have h_clo_pos : 0 < c_lo * ((-Real.log ε)⁻¹ * ε ^ 2) :=
      mul_pos hc_lo_pos (mul_pos (inv_pos.2 hlog_pos) (sq_pos_of_pos hε.1))
    have h_den_pos : 0 < (c_lo * ((-Real.log ε)⁻¹ * ε ^ 2)) / 2 := half_pos h_clo_pos
    have hτBar_pos : 0 < τBarFun ε := lt_of_lt_of_le h_clo_pos h_clo_le
    have hτ_pos : 0 < τ := lt_of_lt_of_le (half_pos hτBar_pos) hτ.1
    have h_n_le : (NFun ε τ : ℝ) ≤ T_fun ε / τ := Nat.floor_le (by positivity)
    have h_div_le : T_fun ε / τ ≤ T_fun ε / (τBarFun ε / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hτBar_pos) hτ.1
    have h_T_le : T_fun ε ≤ (2 / (-Real.log κ)) * K_log * (-Real.log ε) := by
      dsimp [T_fun]
      rw [hmax_log, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog_KT (by positivity)
    have h_rpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.1.le, Real.rpow_natCast]
    have h_log_sq : (-Real.log ε) ^ 2 = (Real.log ε) ^ 2 := by ring
    calc (NFun ε τ : ℝ)
        ≤ T_fun ε / (τBarFun ε / 2) := h_n_le.trans h_div_le
      _ ≤ ((2 / (-Real.log κ)) * K_log * (-Real.log ε)) /
            ((c_lo * ((-Real.log ε)⁻¹ * ε ^ 2)) / 2) :=
          div_le_div₀ (by positivity) h_T_le h_den_pos
            (div_le_div_of_nonneg_right h_clo_le zero_le_two)
      _ = (4 * K_log / (c_lo * (-Real.log κ))) * (-Real.log ε) ^ 2 * (ε ^ 2)⁻¹ := by
          field_simp [hlogκ_pos.ne', hlog_pos.ne', hε.1.ne']; ring
      _ ≤ c_N * (-Real.log ε) ^ 2 * (ε ^ 2)⁻¹ := by
          have hcn : 4 * K_log / (c_lo * (-Real.log κ)) ≤ c_N := by dsimp [c_N]; linarith
          gcongr
      _ = c_N * (Real.log ε) ^ 2 * ε ^ (-2 : ℝ) := by rw [h_rpow, h_log_sq]

/-- Filter-limit corollary of `prop_erg_small_t`: for $0 < t < 1 / \rho_G$, any invariant
probability measure family `piTau τ` (`τ ∈ Ioo 0 τMax`) of `dazKernel F G t τ` converges in `tvDist`
to `gibbsMeasure (dazPotential F G t)` as `τ → 0⁺`. -/
theorem tendsto_tvDist_small_t {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (ht : 0 < t) (ht_lt : t < 1 / ρG) (hs : IsSuperexponential G ∨ IsSuperexponential F)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {piTau : ℝ → Measure (Euc(d))}
    (hpi : ∀ τ ∈ Ioo (0 : ℝ) τ₀,
      IsProbabilityMeasure (piTau τ) ∧ (dazKernel F G t τ).Invariant (piTau τ)) :
    Tendsto (fun τ ↦ tvDist (piTau τ) (gibbsMeasure (dazPotential F G t))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨τMax, piStat, τBarFun, _, hτMax_pos, h_stat, h_eps, _⟩ :=
    prop_erg_small_t hStand hAss ht ht_lt hs 0
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨hτBar_pos, hτBar_le, h_bd⟩ := h_eps ε hε
  refine ⟨min τ₀ (τBarFun ε), lt_min hτ₀ hτBar_pos, fun τ hτ_pos hτ_dist ↦ ?_⟩
  have hτ_pos' : 0 < τ := mem_Ioi.1 hτ_pos
  have hτ_lt : τ < min τ₀ (τBarFun ε) := by
    simpa [Real.dist_eq, abs_of_pos hτ_pos'] using hτ_dist
  have hτ_bar : τ ∈ Ioo (0 : ℝ) (τBarFun ε) := ⟨hτ_pos', hτ_lt.trans_le (min_le_right _ _)⟩
  have hτ_max : τ ∈ Ioo (0 : ℝ) τMax := ⟨hτ_pos', hτ_bar.2.trans_le hτBar_le⟩
  have hτ_0 : τ ∈ Ioo (0 : ℝ) τ₀ := ⟨hτ_pos', hτ_lt.trans_le (min_le_left _ _)⟩
  have heq := (h_stat τ hτ_max).2.2 (piTau τ) (hpi τ hτ_0).1 (hpi τ hτ_0).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg, heq]
  exact (h_bd τ hτ_bar).1

end SmallTErgodicity

/-! ### 5. Large-$t$ and Small-$t$ Step-Size Regimes (`rmk:step_size`) -/

section StepSizeRegimes

/-- **Large-$t$ step-size threshold with $F \equiv 0$ (`rmk:step_size` item 1,
`main.tex:798-806`)**: when $U = G$ is bounded below, $\rho_G$-weakly convex, convex outside
$B_M(0)$, and superexponential with modulus $\rho$, for $t \ge 2 / \rho$ the Moreau envelope
$U^t = M_G^t$ has superexponential modulus $\rho_t = \min(\rho / 4, 1 / (2t)) = 1 / (2t)$ and
exterior gradient Lipschitz constant $L_{\mathrm{ext}} = 1 / t$, yielding the step-size threshold
$2 \rho_t / L_{\mathrm{ext}}^2 = t$. -/
theorem rmk_step_size_large_t {d : ℕ} {G : Euc(d) → ℝ} {ρG M cG t : ℝ}
    {xStar : Euc(d)} {ρ Mρ : ℝ}
    (hconv : ConvexOutsideBall M G) (hG_wc : NonsmoothOptimization.IsWeaklyConvex ρG G)
    (hcG : ∀ y, cG ≤ G y) (hsG : IsSuperexponentialWith G xStar ρ Mρ)
    (ht : 0 < t) (ht_large : 2 / ρ ≤ t) :
    ∃ (Mρ' R : ℝ), 0 < Mρ' ∧ 0 < R ∧
      IsSuperexponentialWith (dazPotential 0 G t) xStar (1 / (2 * t)) Mρ' ∧
      LipschitzOnWith (Real.toNNReal t⁻¹) (dazDrift 0 G t) {x : Euc(d) | R < ‖x‖} ∧
      2 * (1 / (2 * t)) / (t⁻¹) ^ 2 = t := by
  have hρ_pos : 0 < ρ := hsG.2.1
  have hmin_eq : min (ρ / 4) (1 / (2 * t)) = 1 / (2 * t) := by
    refine min_eq_right ?_
    have h1 : 2 ≤ t * ρ := (div_le_iff₀ hρ_pos).1 ht_large
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨Mρ', hMρ', hsM, _⟩ := isSuperexponentialWith_moreauEnv hconv hG_wc ht hsG
  rw [hmin_eq] at hsM
  obtain ⟨R, hR, _, _, hM_grad, hM_lip⟩ := moreau_diffble_outside hconv hG_wc hcG ht
  have hU_eq : dazPotential (0 : Euc(d) → ℝ) G t = moreauEnv G t := by
    funext x; rw [dazPotential_def, Pi.zero_apply, zero_add]
  have h_drift_eq : dazDrift (0 : Euc(d) → ℝ) G t = fun x ↦ t⁻¹ • (x - proxSel G t x) := by
    funext x
    rw [dazDrift_def]
    have h_grad0 : gradient (0 : Euc(d) → ℝ) x = 0 := (hasGradientAt_const x (0 : ℝ)).gradient
    rw [h_grad0, zero_add]
  refine ⟨Mρ', R, hMρ', hR, hU_eq ▸ hsM, ?_, by field_simp [ht.ne']⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hd := hM_lip.dist_le_mul x hx y hy
  rw [(hM_grad x hx).gradient, (hM_grad y hy).gradient] at hd
  rwa [h_drift_eq]

/-- **Small-$t$ Lipschitz-gradient saturation with $F \equiv 0$ (`rmk:step_size` item 2,
`main.tex:807-822`)**: if $G : \mathbb{R}^d \to \mathbb{R}$ is everywhere differentiable with
globally $L$-Lipschitz gradient $\nabla G$, then for every $0 < t$ with $t L < 1$:
1. $G$ is $L$-weakly convex and $\mathrm{prox}_{tG}(x)$ is a singleton for all $x$;
2. Setting $q_x \coloneqq x - \mathrm{prox}_{tG}(x)$, the exact fixed-point identity
   $q_x = t \nabla G(x - q_x)$ holds;
3. $\nabla M_G^t$ is globally Lipschitz with constant $\frac{L}{1 - t L}$, converging to $L$ as
   $t \to 0^+$. -/
theorem rmk_step_size_small_t {d : ℕ} {G : Euc(d) → ℝ} {L : ℝ≥0}
    (hG_grad : ∀ x, HasGradientAt G (gradient G x) x) (hG_lip : LipschitzWith L (gradient G)) :
    NonsmoothOptimization.IsWeaklyConvex (L : ℝ) G ∧
    (∀ t : ℝ, 0 < t → t * (L : ℝ) < 1 →
      (∀ x, x - proxSel G t x = t • gradient G (proxSel G t x)) ∧
      LipschitzWith (Real.toNNReal ((L : ℝ) / (1 - t * (L : ℝ))))
        (gradient (moreauEnv G t))) ∧
    Tendsto (fun t : ℝ ↦ (L : ℝ) / (1 - t * (L : ℝ))) (𝓝[>] 0) (𝓝 (L : ℝ)) := by
  have hG_wc : NonsmoothOptimization.IsWeaklyConvex (L : ℝ) G := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    refine (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
      convex_univ (g := fun z ↦ gradient G z + (L : ℝ) • z) fun z _ ↦ ?_).2
      fun x _ y _ ↦ ?_
    · have hq : HasGradientAt (fun w : Euc(d) ↦ ((L : ℝ) / 2) * ‖w‖ ^ 2 + (0 : ℝ))
          ((L : ℝ) • z) z := TauCeti.hasGradientAt_mul_norm_sq_add (L : ℝ) 0 z
      have hq' : HasGradientAt (fun w : Euc(d) ↦ ((L : ℝ) / 2) * ‖w‖ ^ 2) ((L : ℝ) • z) z := by
        simpa using hq
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hG_grad z).hasFDerivAt.add hq'.hasFDerivAt
    · have hrew : (gradient G y + (L : ℝ) • y) - (gradient G x + (L : ℝ) • x) =
          (gradient G y - gradient G x) + (L : ℝ) • (y - x) := by module
      rw [hrew, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcs : -⟪gradient G y - gradient G x, y - x⟫ ≤
          ‖gradient G y - gradient G x‖ * ‖y - x‖ := by
        calc -⟪gradient G y - gradient G x, y - x⟫ ≤ |⟪gradient G y - gradient G x, y - x⟫| :=
              neg_le_abs _
          _ ≤ ‖gradient G y - gradient G x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      have hlip : ‖gradient G y - gradient G x‖ ≤ (L : ℝ) * ‖y - x‖ := by
        simpa [dist_eq_norm] using hG_lip.dist_le_mul y x
      have hmul : ‖gradient G y - gradient G x‖ * ‖y - x‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
        calc ‖gradient G y - gradient G x‖ * ‖y - x‖
            ≤ ((L : ℝ) * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = (L : ℝ) * ‖y - x‖ ^ 2 := by ring
      linarith
  refine ⟨hG_wc, fun t ht htL ↦ ?_, ?_⟩
  · have hρt : 0 < 1 - (L : ℝ) * t := by linarith
    have hq_id : ∀ x : Euc(d), x - proxSel G t x = t • gradient G (proxSel G t x) := fun x ↦ by
      have hp : proxSel G t x ∈ proxSet G t x := by
        rw [proxSet_eq_singleton_small_t hG_wc ht hρt x]; exact mem_singleton _
      have hv : t⁻¹ • (x - proxSel G t x) ∈ regSubdiff G (proxSel G t x) :=
        smul_sub_mem_regSubdiff_of_mem_proxSet ht hp
      rw [regSubdiff_eq_singleton_of_hasGradientAt (hG_grad (proxSel G t x)),
        mem_singleton_iff] at hv
      calc x - proxSel G t x = t • (t⁻¹ • (x - proxSel G t x)) := by
            rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        _ = t • gradient G (proxSel G t x) := by rw [hv]
    refine ⟨hq_id, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal _ (div_nonneg L.coe_nonneg (by linarith : 0 ≤ 1 - t * (L : ℝ))),
      dist_eq_norm, dist_eq_norm,
      (hasGradientAt_moreauEnv_small_t hG_wc ht hρt x).gradient,
      (hasGradientAt_moreauEnv_small_t hG_wc ht hρt y).gradient]
    let px := proxSel G t x
    let py := proxSel G t y
    let qx := x - px
    let qy := y - py
    have hqx : qx = t • gradient G px := hq_id x
    have hqy : qy = t • gradient G py := hq_id y
    have hq_diff : ‖qx - qy‖ ≤ t * (L : ℝ) * (‖x - y‖ + ‖qx - qy‖) := by
      have hlip_p : ‖gradient G px - gradient G py‖ ≤ (L : ℝ) * ‖px - py‖ := by
        simpa [dist_eq_norm] using hG_lip.dist_le_mul px py
      have hp_tri : ‖px - py‖ ≤ ‖x - y‖ + ‖qx - qy‖ := by
        calc ‖px - py‖ = ‖(x - y) - (qx - qy)‖ := by dsimp [px, py, qx, qy]; abel_nf
          _ ≤ ‖x - y‖ + ‖qx - qy‖ := norm_sub_le _ _
      calc ‖qx - qy‖ = ‖t • gradient G px - t • gradient G py‖ := by rw [hqx, hqy]
        _ = ‖t • (gradient G px - gradient G py)‖ := by rw [smul_sub]
        _ = t * ‖gradient G px - gradient G py‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ ≤ t * ((L : ℝ) * ‖px - py‖) := mul_le_mul_of_nonneg_left hlip_p ht.le
        _ ≤ t * ((L : ℝ) * (‖x - y‖ + ‖qx - qy‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_tri L.coe_nonneg) ht.le
        _ = t * (L : ℝ) * (‖x - y‖ + ‖qx - qy‖) := by ring
    have hq_le : ‖qx - qy‖ ≤ (t * (L : ℝ) / (1 - t * (L : ℝ))) * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    have hrew : t⁻¹ • qx - t⁻¹ • qy = t⁻¹ • (qx - qy) := by module
    change ‖t⁻¹ • qx - t⁻¹ • qy‖ ≤ _
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    calc t⁻¹ * ‖qx - qy‖
        ≤ t⁻¹ * ((t * (L : ℝ) / (1 - t * (L : ℝ))) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hq_le (inv_nonneg.2 ht.le)
      _ = ((L : ℝ) / (1 - t * (L : ℝ))) * ‖x - y‖ := by
          field_simp [ht.ne']
  · have hc : ContinuousAt (fun t : ℝ ↦ (L : ℝ) / (1 - t * (L : ℝ))) 0 :=
      ContinuousAt.div continuousAt_const (continuousAt_const.sub (continuousAt_id.mul
        continuousAt_const)) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

end StepSizeRegimes

end Papers.arxiv_2503_22258

