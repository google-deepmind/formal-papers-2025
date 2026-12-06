/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2508_19100.Defs
public import Papers.arxiv_2508_19100.LocalSmoothness

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive Feedback-Feedforward Gradient Descent (AFFGD)

Section 3.2 of Andrea Iannelli, "Adaptive control mechanisms in gradient descent algorithms"
(`arXiv:2508.19100`), under standard Lean axioms: Assumption 1, $C^2$
local smoothness, AFFGD stepsize properties, closed-ball Bregman lower
bounds, and Theorem 2.

## Source correspondence (`main.tex`)

* `main.tex:153-171, 222`: `isStandingAssumption_iff_tangent_le`,
  `isLocallySmooth_of_contDiff_two`, `seqLocalSmoothness_eq_of_isGDSeq`.
* `main.tex:275-282`: `affgd_step_pos`, `affgd_mul_seqLocalSmoothness_le`, `affgd_le_bound2`,
  `affgd_optGap_antitone`.
* `main.tex:636-640`: `bregman_lower_bound_of_lipschitzOn_closedBall`.
* `main.tex:302-323, 628-716`: `affgd_energy_step_of_bounds`, `lyapunovAFFGD_sub_le`,
  `lyapunovAFFGD_antitone`, `norm_sub_minimizer_le_affgd`, `optGap_le_affgd_sharp`,
  `optGap_le_affgd`, `affgd_step_ge_of_limsup_liminf`,
  `optGap_affgd_linear_rate_of_limsup_liminf`, `tendsto_optGap_affgd_zero_of_limsup_liminf`,
  `tendsto_norm_gradient_affgd_zero_of_limsup_liminf`, `clusterSet_affgd_subset_minimizerSet`,
  `tendsto_affgd_minimizer`.

## Formalization Notes

1. Theorem 2 Eq. `(16b)` (`main.tex:312`): $2 \sum_{i=1}^{k-1} \alpha_i = 0$ for
   $k < 2$, so the literal bound needs $k \ge 2$ (`optGap_le_affgd`); retaining
   $2\alpha_0 / (1 - \gamma_0^2)$ yields `optGap_le_affgd_sharp` for all $k \ge 1$.
2. `main.tex:700`: claims $\alpha_k \ge \gamma_k / L_k \ge \gamma_k / L_{D^\star} > 0$, whereas
   $\alpha_k \le \gamma_k / L_k$ and Theorem 2 Eq. `(16c)` (`main.tex:314`) can fail if
   $\gamma_k \to 0$ or $\gamma_k \to 1$. Assuming $\limsup \gamma_k \ne 1$ and
   $\liminf \gamma_k \ne 0$, induction on $\alpha_k / (1 - \gamma_k^2)$ yields
   `affgd_step_ge_of_limsup_liminf` and global convergence.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section StandingBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order tangent-plane characterization of `IsStandingAssumption`. -/
theorem isStandingAssumption_iff_tangent_le {f : E → ℝ} :
    IsStandingAssumption f ↔ IsLocallySmooth f ∧ Differentiable ℝ f ∧
      (∀ x y : E, f x + ⟪gradient f x, y - x⟫ ≤ f y) ∧ (minimizerSet f).Nonempty := by
  rw [isStandingAssumption_iff]
  refine ⟨fun ⟨hloc, hconv, hne⟩ ↦ ?_, fun ⟨hloc, hdiff, htan, hne⟩ ↦ ?_⟩
  · have hdiff := (isLocallySmooth_iff.mp hloc).1
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hdiff x).hasGradientAt)).mp hconv
    exact ⟨hloc, hdiff, fun x y ↦ htan x (mem_univ x) y (mem_univ y), hne⟩
  · exact ⟨hloc, (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hdiff x).hasGradientAt)).mpr (fun x _ y _ ↦ htan x y), hne⟩

/-- Every $C^2$ function $f : E \to \mathbb{R}$ on a real Hilbert space is locally smooth. -/
theorem isLocallySmooth_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    IsLocallySmooth f := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hgrad_diff := hgrad_c1.differentiable one_ne_zero
  rw [isLocallySmooth_iff]
  refine ⟨hf.differentiable (by norm_num), fun D hD_conv hD_comp ↦ ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ absurd hx (notMem_empty _)⟩
  · obtain ⟨v₀, _, hv₀_max⟩ := hD_comp.exists_isMaxOn hD_ne
      (hgrad_c1.continuous_fderiv one_ne_zero).norm.continuousOn
    exact ⟨max ‖fderiv ℝ (gradient f) v₀‖ 1, zero_lt_one.trans_le (le_max_right _ 1),
      fun x hx y hy ↦ hD_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v _ ↦ (hgrad_diff v).hasFDerivAt.hasFDerivWithinAt)
        (fun v hv ↦ (hv₀_max hv).trans (le_max_left _ 1)) hx hy⟩

/-- Along a gradient descent sequence, `seqLocalSmoothness f x k` equals the forward-difference
gradient quotient at `x k - α k • gradient f (x k)`. -/
theorem seqLocalSmoothness_eq_of_isGDSeq {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hgd : IsGDSeq f α x) (k : ℕ) :
    seqLocalSmoothness f x k =
      ‖gradient f (x k - α k • gradient f (x k)) - gradient f (x k)‖ /
        (|α k| * ‖gradient f (x k)‖) := by
  have hx := isGDSeq_iff.mp hgd k
  rw [seqLocalSmoothness_apply, localSmoothnessEst_apply,
    show x (k + 1) - x k = -(α k • gradient f (x k)) by rw [hx]; abel,
    hx, norm_neg, norm_smul, Real.norm_eq_abs]

end StandingBridges

section StepsizeProperties

/-- If `γ_init ∈ (0, 1)` and `∀ k, γ k ∈ (0, 1)`, then `prevGamma γ_init γ k ∈ (0, 1)`. -/
theorem prevGamma_mem_Ioo {γ_init : ℝ} {γ : ℕ → ℝ} (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) : ∀ k : ℕ, prevGamma γ_init γ k ∈ Ioo (0 : ℝ) 1
  | 0 => by simpa only [prevGamma_zero] using hγ_init
  | m + 1 => by simpa only [prevGamma_succ] using hγ m

/-- If `0 < α_init` and `∀ k, 0 < α k`, then `0 < prevAlpha α_init α k`. -/
theorem prevAlpha_pos {α_init : ℝ} {α : ℕ → ℝ} (hα_init : 0 < α_init)
    (hα : ∀ k : ℕ, 0 < α k) : ∀ k : ℕ, 0 < prevAlpha α_init α k
  | 0 => by simpa only [prevAlpha_zero] using hα_init
  | m + 1 => by simpa only [prevAlpha_succ] using hα m

/-- Positivity of `affgdBound2` at `k` when `prevAlpha > 0` and `γ k, prevGamma k ∈ (0, 1)`. -/
theorem affgdBound2_pos {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {k : ℕ}
    (hα_prev : 0 < prevAlpha α_init α k) (hγk : γ k ∈ Ioo (0 : ℝ) 1)
    (hγ_prev : prevGamma γ_init γ k ∈ Ioo (0 : ℝ) 1) : 0 < affgdBound2 α_init γ_init α γ k := by
  rw [affgdBound2_apply]
  have : 0 < 1 - (γ k) ^ 2 := by nlinarith [hγk.1, hγk.2]
  have : 0 < 1 - (prevGamma γ_init γ k) ^ 2 := by nlinarith [hγ_prev.1, hγ_prev.2]
  have := hγk.1; positivity

private lemma lyapunovAFFGD_nonneg {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hxstar : xstar ∈ minimizerSet f)
    (hα_init : 0 < α_init) (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1) (hα_pos : ∀ j : ℕ, 0 < α j) (k : ℕ) :
    0 ≤ lyapunovAFFGD f x α_init γ_init α γ xstar k := by
  rw [lyapunovAFFGD_apply]
  have hγp := prevGamma_mem_Ioo hγ_init hγ k; have := prevAlpha_pos hα_init hα_pos k
  have : 0 < 1 - (prevGamma γ_init γ k) ^ 2 := by nlinarith [hγp.1, hγp.2]
  have := optGap_nonneg ⟨xstar, hxstar⟩ x k; positivity

/-- Positivity of AFFGD stepsizes. -/
theorem affgd_step_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (k : ℕ) : 0 < α k := by
  obtain ⟨hα_init, hγ_init, hk_law⟩ := isAFFGDStepSeq_iff.mp hstep
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨hγm, hαm⟩ := hk_law m
    have hα_prev : 0 < prevAlpha α_init α m := match m with
      | 0 => by simpa only [prevAlpha_zero] using hα_init
      | j + 1 => by simpa only [prevAlpha_succ] using ih j (Nat.lt_succ_self j)
    have hb2 := affgdBound2_pos hα_prev hγm (prevGamma_mem_Ioo hγ_init (fun j ↦ (hk_law j).1) m)
    rw [hαm]; split_ifs with hL0
    · exact hb2
    · exact lt_min (by
        rw [affgdBound1_apply]
        exact div_pos hγm.1 (lt_of_le_of_ne (seqLocalSmoothness_nonneg f x m) (Ne.symm hL0))) hb2

/-- First AFFGD upper-bound inequality $L_k \alpha_k \le \gamma_k$. -/
theorem affgd_mul_seqLocalSmoothness_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {α_init γ_init : ℝ}
    {α γ : ℕ → ℝ} (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (k : ℕ) :
    seqLocalSmoothness f x k * α k ≤ γ k := by
  obtain ⟨hγk, hαk⟩ := (isAFFGDStepSeq_iff.mp hstep).2.2 k
  by_cases hL0 : seqLocalSmoothness f x k = 0
  · rw [hL0, zero_mul]; exact hγk.1.le
  · have hle1 : α k ≤ affgdBound1 f x γ k := by
      rw [hαk, ite_eq_right_iff.mpr fun h ↦ absurd h hL0]; exact min_le_left _ _
    rwa [affgdBound1_apply, le_div_iff₀ (lt_of_le_of_ne (seqLocalSmoothness_nonneg f x k)
      (Ne.symm hL0)), mul_comm] at hle1

/-- Second AFFGD growth-bound inequality $\alpha_k \le \alpha_k^{(2)}$. -/
theorem affgd_le_bound2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (k : ℕ) :
    α k ≤ affgdBound2 α_init γ_init α γ k := by
  rw [((isAFFGDStepSeq_iff.mp hstep).2.2 k).2]
  split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- Monotonicity of the optimality gap along gradient descent under relaxed bounds. -/
theorem optGap_antitone_of_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) (hgd : IsGDSeq f α x)
    (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) (hα_nonneg : ∀ k : ℕ, 0 ≤ α k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ γ k) : Antitone (optGap f x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := optGap_succ_le_of_localSmoothness hf hdiff hgd k
  have := mul_nonneg (mul_nonneg (by linarith [hα_L k, (hγ k).2] :
    0 ≤ 1 - seqLocalSmoothness f x k * α k) (hα_nonneg k)) (sq_nonneg ‖gradient f (x k)‖)
  linarith

/-- Monotonicity of the optimality gap $F_{k+1} \le F_k$ along AFFGD. -/
theorem affgd_optGap_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) : Antitone (optGap f x) :=
  optGap_antitone_of_bounds hf hdiff hgd (fun k ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 k).1)
    (fun k ↦ (affgd_step_pos hstep k).le) (affgd_mul_seqLocalSmoothness_le hstep)

end StepsizeProperties

section ClosedBallBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Closed-ball local Bregman lower bound**: if $f$ is convex and differentiable, $x^\star \in
X^\star$, $y \in \overline{B}(x^\star, r)$, and $\nabla f$ is $L$-Lipschitz on
$\overline{B}(x^\star, r)$ ($L > 0$), then
$f(x^\star) \ge f(y) + \langle \nabla f(y), x^\star - y \rangle + \frac{1}{2L}\|\nabla f(y)\|^2$.
-/
theorem bregman_lower_bound_of_lipschitzOn_closedBall {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) {xstar y : E} {r L : ℝ}
    (hxstar : xstar ∈ minimizerSet f) (hL : 0 < L) (hy : y ∈ Metric.closedBall xstar r)
    (hLip : ∀ u ∈ Metric.closedBall xstar r, ∀ v ∈ Metric.closedBall xstar r,
      ‖gradient f v - gradient f u‖ ≤ L * ‖v - u‖) :
    f y + ⟪gradient f y, xstar - y⟫ + (1 / (2 * L)) * ‖gradient f y‖ ^ 2 ≤ f xstar := by
  have hy_norm : ‖y - xstar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hxstar_mem : xstar ∈ Metric.closedBall xstar r :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans hy_norm)
  have hg_star : gradient f xstar = 0 := gradient_eq_zero_of_mem_minimizerSet hxstar
  let z : E := xstar + (1 / L) • gradient f y
  have hzx : z - xstar = (1 / L) • gradient f y := by simp [z]
  have hz_mem : z ∈ Metric.closedBall xstar r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlip_y := hLip xstar hxstar_mem y hy; rw [hg_star, sub_zero] at hlip_y
    calc (1 / L) * ‖gradient f y‖ ≤ (1 / L) * (L * ‖y - xstar‖) := by gcongr
      _ = ‖y - xstar‖ := by field_simp [hL.ne']
      _ ≤ r := hy_norm
  have hconv_yz := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun w _ ↦ (hdiff w).hasGradientAt)).mp hf y (mem_univ y) z (mem_univ z)
  have hquad_xz : f z ≤ f xstar + (innerSL ℝ (gradient f xstar)) (z - xstar) +
      L / 2 * ‖z - xstar‖ ^ 2 := by
    refine le_add_fderiv_add_div_two (convex_closedBall xstar r)
      (fun u _ ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hdiff u).hasGradientAt).hasFDerivWithinAt)
      (fun u hu v hv ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hL.le (norm_nonneg _)) fun w ↦ ?_) hz_mem hxstar_mem
    rw [show (innerSL ℝ (gradient f u) - innerSL ℝ (gradient f v)) w =
      ⟪gradient f u - gradient f v, w⟫ by simp [inner_sub_left], Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_sub_rev] using hLip v hv u hu) (norm_nonneg w))
  simp only [hg_star, map_zero, zero_apply, add_zero] at hquad_xz
  have hinner : ⟪gradient f y, z - y⟫ =
      ⟪gradient f y, xstar - y⟫ + (1 / L) * ‖gradient f y‖ ^ 2 := by
    rw [show z - y = (xstar - y) + (1 / L) • gradient f y by simp [z]; abel,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hznorm : L / 2 * ‖z - xstar‖ ^ 2 = (1 / (2 * L)) * ‖gradient f y‖ ^ 2 := by
    rw [hzx, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; field_simp [hL.ne']
  rw [show 1 / L = 2 * (1 / (2 * L)) by field_simp [hL.ne']] at hinner; linarith

end ClosedBallBregman

section AFFGDEnergyAndGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_sub_minimizer_succ_sub {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hgd : IsGDSeq f α x) (xstar : E) (k : ℕ) :
    ‖x (k + 1) - xstar‖ ^ 2 - ‖x k - xstar‖ ^ 2 =
      -2 * α k * ⟪gradient f (x k), x k - xstar⟫ + (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
  rw [show x (k + 1) - xstar = (x k - xstar) - α k • gradient f (x k) by
    rw [isGDSeq_iff.mp hgd k]; abel, norm_sub_sq_real, inner_smul_right,
    real_inner_comm (x k - xstar), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma sq_mul_norm_gradient_le_of_bounds {f : E → ℝ} {α γ : ℕ → ℝ} {x : ℕ → E} {k : ℕ}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) (hgd : IsGDSeq f α x)
    (hγk : γ k ∈ Ioo (0 : ℝ) 1) (hα_nonneg : 0 ≤ α k)
    (hα_L : seqLocalSmoothness f x k * α k ≤ γ k) :
    (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 ≤
      (2 * α k / (1 - (γ k) ^ 2)) * (optGap f x k - optGap f x (k + 1)) -
        ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 := by
  have hdiff_x : x k - x (k + 1) = α k • gradient f (x k) := by rw [isGDSeq_iff.mp hgd k]; abel
  have hnorm_step : ‖x (k + 1) - x k‖ ^ 2 = (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [← norm_neg, neg_sub, hdiff_x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hid : (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 =
      (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 -
        (α k) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 +
        2 * α k * ⟪gradient f (x (k + 1)), x k - x (k + 1)⟫ := by
    rw [hdiff_x, inner_smul_right, norm_sub_sq_real]; ring
  have hgrad_diff : ‖gradient f (x (k + 1)) - gradient f (x k)‖ =
      seqLocalSmoothness f x k * ‖x (k + 1) - x k‖ := by
    by_cases heq : x (k + 1) = x k
    · simp [heq]
    · rw [seqLocalSmoothness_apply, localSmoothnessEst_apply,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))]
  have hL_sq : (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 ≤
      (γ k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 =
      (seqLocalSmoothness f x k * α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 by
      rw [hgrad_diff, mul_pow]; ring]
    have hnn := mul_nonneg (seqLocalSmoothness_nonneg f x k) hα_nonneg
    exact mul_le_mul_of_nonneg_right (by nlinarith [hα_L, hγk.1]) (sq_nonneg _)
  have hconv_mul : 2 * α k * ⟪gradient f (x (k + 1)), x k - x (k + 1)⟫ ≤
      2 * α k * (optGap f x k - optGap f x (k + 1)) := mul_le_mul_of_nonneg_left (by
    have h1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hdiff z).hasGradientAt)).mp hf (x (k + 1)) (mem_univ _) (x k) (mem_univ _)
    rw [optGap_apply, optGap_apply]; linarith) (by positivity)
  have hden : 0 < 1 - (γ k) ^ 2 := by nlinarith [hγk.1, hγk.2]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, le_div_iff₀' hden, ← hnorm_step]
  linarith

/-- **One-step AFFGD energy inequality** under relaxed stepsize bounds and a convex set $D_k$
containing $\overline{B}(x^\star, \|x_k - x^\star\|)$ on which $\nabla f$ is $L_{D_k}$-Lipschitz.
-/
theorem affgd_energy_step_of_bounds {f : E → ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} {D_k : Set E} {L_Dk : ℝ} {k : ℕ} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hγk : γ k ∈ Ioo (0 : ℝ) 1) (hα_nonneg : 0 ≤ α k)
    (hα_L : seqLocalSmoothness f x k * α k ≤ γ k)
    (hD_sub : Metric.closedBall xstar ‖x k - xstar‖ ⊆ D_k) (hLD_pos : 0 < L_Dk)
    (hLip : ∀ u ∈ D_k, ∀ v ∈ D_k, ‖gradient f v - gradient f u‖ ≤ L_Dk * ‖v - u‖) :
    ‖x (k + 1) - xstar‖ ^ 2 - ‖x k - xstar‖ ^ 2 ≤
      -(2 * α k / (1 - (γ k) ^ 2)) * optGap f x (k + 1) +
        (2 * α k / (1 - (γ k) ^ 2) - 2 * α k) * optGap f x k -
        affgdDissipation f x α γ L_Dk k := by
  have hbreg := bregman_lower_bound_of_lipschitzOn_closedBall hf hdiff hxstar hLD_pos
    (by rw [Metric.mem_closedBall, dist_eq_norm])
    (fun u hu v hv ↦ hLip u (hD_sub hu) v (hD_sub hv))
  rw [show xstar - x k = -(x k - xstar) by abel, inner_neg_right] at hbreg
  have hinner_le : -2 * α k * ⟪gradient f (x k), x k - xstar⟫ ≤
      -2 * α k * optGap f x k - (α k / L_Dk) * ‖gradient f (x k)‖ ^ 2 := by
    rw [optGap_eq_sub_of_mem_minimizerSet hxstar]
    have hmul := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 2 * α k)
    have hcancel : 2 * α k * (1 / (2 * L_Dk) * ‖gradient f (x k)‖ ^ 2) =
        (α k / L_Dk) * ‖gradient f (x k)‖ ^ 2 := by field_simp [hLD_pos.ne']
    linarith
  have hpyth := norm_sub_minimizer_succ_sub hgd xstar k
  have hsq := sq_mul_norm_gradient_le_of_bounds hf hdiff hgd hγk hα_nonneg hα_L
  rw [affgdDissipation_apply]; linarith

private lemma affgd_energy_step_convex_of_bounds {f : E → ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} {k : ℕ} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) (hγk : γ k ∈ Ioo (0 : ℝ) 1)
    (hα_nonneg : 0 ≤ α k) (hα_L : seqLocalSmoothness f x k * α k ≤ γ k) :
    ‖x (k + 1) - xstar‖ ^ 2 - ‖x k - xstar‖ ^ 2 ≤
      -(2 * α k / (1 - (γ k) ^ 2)) * optGap f x (k + 1) +
        (2 * α k / (1 - (γ k) ^ 2) - 2 * α k) * optGap f x k := by
  have hconv_star := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hdiff z).hasGradientAt)).mp hf (x k) (mem_univ _) xstar (mem_univ _)
  rw [show xstar - x k = -(x k - xstar) by abel, inner_neg_right] at hconv_star
  have hmul_gap := mul_le_mul_of_nonneg_left (show optGap f x k ≤ ⟪gradient f (x k), x k - xstar⟫
    by rw [optGap_eq_sub_of_mem_minimizerSet hxstar]; linarith) (by positivity : 0 ≤ 2 * α k)
  have hpyth := norm_sub_minimizer_succ_sub hgd xstar k
  have hsq := sq_mul_norm_gradient_le_of_bounds hf hdiff hgd hγk hα_nonneg hα_L
  have hden : 0 < 1 - (γ k) ^ 2 := by nlinarith [hγk.1, hγk.2]
  have hdiss_nn : 0 ≤ ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    positivity
  linarith

/-- **One-step adaptive Lyapunov decrease** under relaxed
stepsize bounds and a local Lipschitz constant $L_{D_k} > 0$ on $D_k \supseteq
\overline{B}(x^\star, \|x_k - x^\star\|)$. -/
theorem lyapunovAFFGD_sub_le_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} {D_k : Set E} {L_Dk : ℝ} {k : ℕ} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_nonneg : 0 ≤ α k) (hα_L : seqLocalSmoothness f x k * α k ≤ γ k)
    (hD_sub : Metric.closedBall xstar ‖x k - xstar‖ ⊆ D_k) (hLD_pos : 0 < L_Dk)
    (hLip : ∀ u ∈ D_k, ∀ v ∈ D_k, ‖gradient f v - gradient f u‖ ≤ L_Dk * ‖v - u‖) :
    lyapunovAFFGD f x α_init γ_init α γ xstar (k + 1) -
      lyapunovAFFGD f x α_init γ_init α γ xstar k ≤
        -(2 * (γ k) ^ 2 / (1 - (γ k) ^ 2)) * (affgdBound2 α_init γ_init α γ k - α k) *
          optGap f x k - affgdDissipation f x α γ L_Dk k := by
  have henergy := affgd_energy_step_of_bounds hf hdiff hxstar hgd (hγ k) hα_nonneg hα_L
    hD_sub hLD_pos hLip
  have hγ_prev := prevGamma_mem_Ioo hγ_init hγ k
  have hcoeff : (2 * α k / (1 - (γ k) ^ 2) - 2 * α k -
      2 * prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2)) * optGap f x k =
      -(2 * (γ k) ^ 2 / (1 - (γ k) ^ 2)) * (affgdBound2 α_init γ_init α γ k - α k) *
        optGap f x k := by
    rw [affgdBound2_apply]; field_simp [(by nlinarith [(hγ k).1, (hγ k).2] : 1 - (γ k) ^ 2 ≠ 0),
      (by nlinarith [hγ_prev.1, hγ_prev.2] : 1 - (prevGamma γ_init γ k) ^ 2 ≠ 0), (hγ k).1.ne']
    ring
  rw [lyapunovAFFGD_apply, lyapunovAFFGD_apply, prevAlpha_succ, prevGamma_succ]; linarith

private lemma sum_Ico_one_eq_sum_range (α : ℕ → ℝ) :
    ∀ m : ℕ, ∑ i ∈ Finset.Ico 1 (m + 1), α i = ∑ j ∈ Finset.range m, α (j + 1)
  | 0 => by simp
  | m + 1 => by
    rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_range_succ, sum_Ico_one_eq_sum_range α m, add_comm]

/-- **Last-iterate optimality-gap bound (sharp $k \ge 1$ form)** under relaxed stepsize bounds,
valid in any real Hilbert space without finite-dimensionality. -/
theorem optGap_le_affgd_sharp_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_pos : ∀ j : ℕ, 0 < α j) (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) {k : ℕ} (hk : 1 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0) /
        (2 * α 0 / (1 - (γ 0) ^ 2) + 2 * ∑ i ∈ Finset.Ico 1 k, α i) := by
  let c : ℕ → ℝ := fun j ↦ 2 * α j / (1 - (γ j) ^ 2)
  let d : ℕ → ℝ := fun j ↦ c j - 2 * α j; let w : ℕ → ℝ := fun j ↦ c j - d (j + 1)
  have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := fun j ↦ by
    have hb2 := hα_b2 (j + 1); rw [affgdBound2_apply, prevAlpha_succ, prevGamma_succ] at hb2
    have h1 : 0 < 1 - (γ j) ^ 2 := by nlinarith [(hγ j).1, (hγ j).2]
    have h2 : 0 < 1 - (γ (j + 1)) ^ 2 := by nlinarith [(hγ (j + 1)).1, (hγ (j + 1)).2]
    rw [show w j = (2 * (γ (j + 1)) ^ 2 / (1 - (γ (j + 1)) ^ 2)) *
        ((α j / (γ (j + 1)) ^ 2) * ((1 - (γ (j + 1)) ^ 2) / (1 - (γ j) ^ 2)) - α (j + 1)) by
      dsimp only [w, d, c]; field_simp [h1.ne', h2.ne', (hγ (j + 1)).1.ne']; ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hb2)
  have hstep_all : ∀ j : ℕ, (‖x (j + 1) - xstar‖ ^ 2 - ‖x j - xstar‖ ^ 2) +
      (c j * optGap f x (j + 1) - d j * optGap f x j) ≤ 0 := fun j ↦ by
    have he := affgd_energy_step_convex_of_bounds hf hdiff hxstar hgd (hγ j)
      (hα_pos j).le (hα_L j); dsimp only [d, c]; linarith
  have hsum_all : ∀ m : ℕ, (‖x (m + 1) - xstar‖ ^ 2 - ‖x 0 - xstar‖ ^ 2) +
      (c m * optGap f x (m + 1) + ∑ j ∈ Finset.range m, w j * optGap f x (j + 1) -
        d 0 * optGap f x 0) ≤ 0 := fun m ↦ by
    induction m with
    | zero => simpa using hstep_all 0
    | succ m ih => have := hstep_all (m + 1); rw [Finset.sum_range_succ]; dsimp only [w]; linarith
  have hcoef_tele : ∀ m : ℕ, c m + ∑ j ∈ Finset.range m, w j =
      c 0 + 2 * ∑ j ∈ Finset.range m, α (j + 1) := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hw_m : w m = c m - c (m + 1) + 2 * α (m + 1) := by dsimp only [w, d, c]; ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hF_anti := optGap_antitone_of_bounds hf hdiff hgd hγ (fun j ↦ (hα_pos j).le) hα_L
  have hsum_F : (∑ j ∈ Finset.range m, w j) * optGap f x (m + 1) ≤
      ∑ j ∈ Finset.range m, w j * optGap f x (j + 1) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hF_anti (by have := Finset.mem_range.mp hj; omega)) (hw_nonneg j)
  have hden0 : 0 < 1 - (γ 0) ^ 2 := by nlinarith [(hγ 0).1, (hγ 0).2]
  have hden_pos : 0 < 2 * α 0 / (1 - (γ 0) ^ 2) + 2 * ∑ i ∈ Finset.Ico 1 (m + 1), α i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico 1 (m + 1)) ↦ (hα_pos i).le
    have := div_pos (mul_pos two_pos (hα_pos 0)) hden0; linarith
  have hd0_eq : d 0 = 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) := by
    dsimp only [d, c]; field_simp [hden0.ne']; ring
  have hsum_m := hsum_all m; have hnorm_nn : 0 ≤ ‖x (m + 1) - xstar‖ ^ 2 := sq_nonneg _
  refine (le_div_iff₀' hden_pos).mpr ?_
  rw [sum_Ico_one_eq_sum_range]; have hct := hcoef_tele m; dsimp only [c] at hct
  rw [← hct, ← hd0_eq]; linarith

/-- **Last-iterate optimality-gap bound (Theorem 2 Eq. `(16b)`, sharp $k \ge 1$ form)**
for AFFGD in any real Hilbert space. -/
theorem optGap_le_affgd_sharp {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (hxstar : xstar ∈ minimizerSet f)
    {k : ℕ} (hk : 1 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0) /
        (2 * α 0 / (1 - (γ 0) ^ 2) + 2 * ∑ i ∈ Finset.Ico 1 k, α i) :=
  optGap_le_affgd_sharp_of_bounds hsa.2.1 hsa.1.1 hxstar hgd
    (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1) (affgd_step_pos hstep)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep) hk

/-- **Last-iterate optimality-gap bound (Theorem 2 Eq. `(16b)`, $k \ge 2$)** under
relaxed stepsize bounds, valid in any real Hilbert space. -/
theorem optGap_le_affgd_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_pos : ∀ j : ℕ, 0 < α j) (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) {k : ℕ} (hk : 2 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0) /
        (2 * ∑ i ∈ Finset.Ico 1 k, α i) := by
  have hsum_pos : 0 < 2 * ∑ i ∈ Finset.Ico 1 k, α i := by
    have := Finset.single_le_sum (fun i _ ↦ (hα_pos i).le)
      (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩ : (1 : ℕ) ∈ Finset.Ico 1 k)
    linarith [hα_pos 1]
  have hden0 : 0 < 1 - (γ 0) ^ 2 := by nlinarith [(hγ 0).1, (hγ 0).2]
  have hc0_nn : 0 ≤ 2 * α 0 / (1 - (γ 0) ^ 2) :=
    div_nonneg (mul_nonneg two_pos.le (hα_pos 0).le) hden0.le
  have hnum_nn :
      0 ≤ ‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0 := by
    have := optGap_nonneg ⟨xstar, hxstar⟩ x 0; have := (hα_pos 0).le; positivity
  exact (optGap_le_affgd_sharp_of_bounds hf hdiff hxstar hgd hγ hα_pos hα_L hα_b2
    (k := k) (by omega)).trans (div_le_div_of_nonneg_left hnum_nn hsum_pos (by linarith))

/-- **Last-iterate optimality-gap bound (Theorem 2 Eq. `(16b)`, $k \ge 2$)** for AFFGD
in any real Hilbert space. -/
theorem optGap_le_affgd {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (hxstar : xstar ∈ minimizerSet f)
    {k : ℕ} (hk : 2 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0) /
        (2 * ∑ i ∈ Finset.Ico 1 k, α i) :=
  optGap_le_affgd_of_bounds hsa.2.1 hsa.1.1 hxstar hgd
    (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1) (affgd_step_pos hstep)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep) hk

/-- $\mathcal{O}(1/k)$ optimality-gap rate under relaxed bounds with uniform lower bound
$\alpha_{\min} \le \alpha_k$. -/
theorem optGap_affgd_linear_rate_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) :
    ∃ C α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, 2 ≤ k →
      optGap f x k ≤ C / (2 * α_min * ((k : ℝ) - 1)) := by
  obtain ⟨xstar, hxstar⟩ := hsa.2.2; obtain ⟨α_min, hα_min_pos, hα_min⟩ := hα_lb
  have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦ hα_min_pos.trans_le (hα_min j)
  let C := ‖x 0 - xstar‖ ^ 2 + 2 * α 0 * ((γ 0) ^ 2 / (1 - (γ 0) ^ 2)) * optGap f x 0
  have hC_nn : 0 ≤ C := by
    have : 0 < 1 - (γ 0) ^ 2 := by nlinarith [(hγ 0).1, (hγ 0).2]
    have := optGap_nonneg ⟨xstar, hxstar⟩ x 0; have := (hα_pos 0).le; positivity
  refine ⟨C, α_min, hα_min_pos, fun k hk ↦ ?_⟩
  have hsum_ge : α_min * ((k : ℝ) - 1) ≤ ∑ i ∈ Finset.Ico 1 k, α i :=
    (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one,
      mul_comm] : ∑ _i ∈ Finset.Ico 1 k, α_min = α_min * ((k : ℝ) - 1)).symm.trans_le
      (Finset.sum_le_sum fun i _ ↦ hα_min i)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  exact (optGap_le_affgd_of_bounds hsa.2.1 hsa.1.1 hxstar hgd hγ hα_pos hα_L hα_b2 hk).trans
    (div_le_div_of_nonneg_left hC_nn (by positivity) (by linarith))

/-- Asymptotic optimality-gap convergence $F_k \to 0$ under relaxed stepsize bounds. -/
theorem tendsto_optGap_affgd_zero_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) :
    Tendsto (optGap f x) atTop (𝓝 0) := by
  obtain ⟨_, α_min, hα_min_pos, hrate⟩ :=
    optGap_affgd_linear_rate_of_bounds hsa hgd hγ hα_lb hα_L hα_b2
  refine squeeze_zero' (Eventually.of_forall fun k ↦ optGap_nonneg hsa.2.2 x k)
    (eventually_atTop.mpr ⟨2, fun k hk ↦ hrate k hk⟩) (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity)))

end AFFGDEnergyAndGap

section AFFGDProperSpaceConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E]

/-- **One-step adaptive Lyapunov decrease** for AFFGD on a
proper real Hilbert space. -/
theorem lyapunovAFFGD_sub_le {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (hxstar : xstar ∈ minimizerSet f) (k : ℕ) :
    ∃ D_k : Set E, ∃ L_Dk : ℝ,
      x k ∈ D_k ∧ xstar ∈ D_k ∧ Convex ℝ D_k ∧ IsCompact D_k ∧ 0 < L_Dk ∧
        (∀ u ∈ D_k, ∀ v ∈ D_k, ‖gradient f v - gradient f u‖ ≤ L_Dk * ‖v - u‖) ∧
        lyapunovAFFGD f x α_init γ_init α γ xstar (k + 1) -
          lyapunovAFFGD f x α_init γ_init α γ xstar k ≤
            -(2 * (γ k) ^ 2 / (1 - (γ k) ^ 2)) * (affgdBound2 α_init γ_init α γ k - α k) *
              optGap f x k - affgdDissipation f x α γ L_Dk k := by
  let D_k := Metric.closedBall xstar ‖x k - xstar‖
  obtain ⟨L_Dk, hLD_pos, hLip⟩ := (isLocallySmooth_iff.mp hsa.1).2 D_k
    (convex_closedBall xstar _) (isCompact_closedBall xstar _)
  exact ⟨D_k, L_Dk, by simp [D_k, Metric.mem_closedBall, dist_eq_norm],
    Metric.mem_closedBall_self (norm_nonneg _), convex_closedBall xstar _,
    isCompact_closedBall xstar _, hLD_pos, hLip,
    lyapunovAFFGD_sub_le_of_bounds hsa.2.1 hsa.1.1 hxstar hgd (isAFFGDStepSeq_iff.mp hstep).2.1
      (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1) (affgd_step_pos hstep k).le
      (affgd_mul_seqLocalSmoothness_le hstep k) Subset.rfl hLD_pos hLip⟩

/-- Antitonicity of $V^{\mathrm{a}}_k(x^\star)$ under relaxed stepsize bounds. -/
theorem lyapunovAFFGD_antitone_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_nonneg : ∀ j : ℕ, 0 ≤ α j) (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j)
    (hxstar : xstar ∈ minimizerSet f) : Antitone (lyapunovAFFGD f x α_init γ_init α γ xstar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨L_Dk, hLD_pos, hLip⟩ := (isLocallySmooth_iff.mp hsa.1).2
    (Metric.closedBall xstar ‖x k - xstar‖) (convex_closedBall xstar _)
    (isCompact_closedBall xstar _)
  have hsub := lyapunovAFFGD_sub_le_of_bounds (α_init := α_init) (γ_init := γ_init)
    hsa.2.1 hsa.1.1 hxstar hgd hγ_init hγ (hα_nonneg k) (hα_L k) Subset.rfl hLD_pos hLip
  have hden_pos : 0 < 1 - (γ k) ^ 2 := by nlinarith [(hγ k).1, (hγ k).2]
  have hterm1 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (γ k) ^ 2 / (1 - (γ k) ^ 2))
    (sub_nonneg.mpr (hα_b2 k))) (optGap_nonneg ⟨xstar, hxstar⟩ x k)
  have hterm2 := affgdDissipation_nonneg f x (hα_nonneg k) hLD_pos (hγ k); linarith

/-- Antitonicity of the adaptive Lyapunov function $V^{\mathrm{a}}_k(x^\star)$ along AFFGD. -/
theorem lyapunovAFFGD_antitone {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (hxstar : xstar ∈ minimizerSet f) :
    Antitone (lyapunovAFFGD f x α_init γ_init α γ xstar) :=
  lyapunovAFFGD_antitone_of_bounds hsa hgd (isAFFGDStepSeq_iff.mp hstep).2.1
    (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1) (fun j ↦ (affgd_step_pos hstep j).le)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep) hxstar

/-- Uniform iterate distance bound $\|x_k - x^\star\| \le \sqrt{V^{\mathrm{a}}_0(x^\star)}$
under relaxed stepsize bounds. -/
theorem norm_sub_minimizer_le_affgd_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hα_init : 0 < α_init) (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_pos : ∀ j : ℕ, 0 < α j) (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j)
    (hxstar : xstar ∈ minimizerSet f) (k : ℕ) :
    ‖x k - xstar‖ ≤ Real.sqrt (lyapunovAFFGD f x α_init γ_init α γ xstar 0) := by
  have hle := lyapunovAFFGD_antitone_of_bounds hsa hgd hγ_init hγ
    (fun j ↦ (hα_pos j).le) hα_L hα_b2 hxstar (Nat.zero_le k)
  have hγp := prevGamma_mem_Ioo hγ_init hγ k; have hαp := prevAlpha_pos hα_init hα_pos k
  have hden : 0 < 1 - (prevGamma γ_init γ k) ^ 2 := by nlinarith [hγp.1, hγp.2]
  have hgap := optGap_nonneg ⟨xstar, hxstar⟩ x k
  have hterm := mul_nonneg (div_nonneg (mul_nonneg two_pos.le hαp.le) hden.le) hgap
  rw [← Real.sqrt_sq (norm_nonneg (x k - xstar))]
  exact Real.sqrt_le_sqrt (by rw [lyapunovAFFGD_apply] at hle; linarith)

/-- Uniform iterate distance bound $\|x_k - x^\star\| \le \sqrt{V^{\mathrm{a}}_0(x^\star)}$
along AFFGD. -/
theorem norm_sub_minimizer_le_affgd {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ) (hxstar : xstar ∈ minimizerSet f) (k : ℕ) :
    ‖x k - xstar‖ ≤ Real.sqrt (lyapunovAFFGD f x α_init γ_init α γ xstar 0) :=
  norm_sub_minimizer_le_affgd_of_bounds hsa hgd (isAFFGDStepSeq_iff.mp hstep).1
    (isAFFGDStepSeq_iff.mp hstep).2.1 (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_pos hstep) (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)
    hxstar k

private lemma exists_gamma_bounds_of_limsup_liminf {γ : ℕ → ℝ}
    (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) (hlimsup : Filter.limsup γ atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ γ_min γ_max : ℝ, 0 < γ_min ∧ γ_max < 1 ∧ ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max := by
  have h_ub : ∀ᶠ y in Filter.map γ atTop, y ≤ 1 :=
    eventually_map.mpr (Eventually.of_forall fun k : ℕ ↦ (hγ k).2.le)
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop γ :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k : ℕ ↦ (hγ k).1.le)⟩
  obtain ⟨u, hu_gt, hu_lt⟩ := exists_between <| lt_of_le_of_ne
    (limsup_le_of_le hbdd_below.isCoboundedUnder_le (Eventually.of_forall fun k ↦ (hγ k).2.le))
    hlimsup
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hu_gt ⟨1, h_ub⟩)
  obtain ⟨v, hv_pos, hv_lt⟩ := exists_between <| lt_of_le_of_ne (le_liminf_of_le
    ⟨1, fun a ha ↦ let ⟨_, hy1, hy2⟩ := (ha.and h_ub).exists; hy1.trans hy2⟩
    (Eventually.of_forall fun k ↦ (hγ k).1.le)) (Ne.symm hliminf)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hv_lt hbdd_below)
  let s := (Finset.range (max N₁ N₂ + 1)).image γ
  have hs_ne : s.Nonempty := ⟨γ 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  refine ⟨min v (s.min' hs_ne), max u (s.max' hs_ne),
    lt_min hv_pos ((Finset.lt_min'_iff s hs_ne).mpr fun y hy ↦
      by rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact (hγ k).1),
    max_lt hu_lt ((Finset.max'_lt_iff s hs_ne).mpr fun y hy ↦
      by rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact (hγ k).2),
    fun k ↦ ⟨?_, ?_⟩⟩
  · exact if hk : N₂ ≤ k then (min_le_left _ _).trans (hN₂ k hk).le else (min_le_right _ _).trans
      (Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  · exact if hk : N₁ ≤ k then (hN₁ k hk).le.trans (le_max_left _ _) else (Finset.le_max' s _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))).trans (le_max_right _ _)

omit [ProperSpace E] in
private lemma affgd_ratio_step {f : E → ℝ} {x : ℕ → E} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {c₀ γ_min L_star : ℝ} {k : ℕ} (hc₀_pos : 0 < c₀) (hc₀_b1 : c₀ ≤ γ_min / L_star)
    (hL_star_pos : 0 < L_star) (hγk : γ k ∈ Ioo (0 : ℝ) 1) (hγk_min : γ_min ≤ γ k)
    (hγ_prev : prevGamma γ_init γ k ∈ Ioo (0 : ℝ) 1)
    (hprev : c₀ ≤ prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2))
    (hLk_le : seqLocalSmoothness f x k ≤ L_star)
    (hα_law : α k = if seqLocalSmoothness f x k = 0 then affgdBound2 α_init γ_init α γ k
      else min (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k)) :
    c₀ ≤ α k / (1 - (γ k) ^ 2) := by
  have hdenk : 0 < 1 - (γ k) ^ 2 := by nlinarith [hγk.1, hγk.2]
  have hb2_ge : c₀ ≤ affgdBound2 α_init γ_init α γ k / (1 - (γ k) ^ 2) := by
    rw [affgdBound2_apply, show ((prevAlpha α_init α k / (γ k) ^ 2) *
        ((1 - (γ k) ^ 2) / (1 - (prevGamma γ_init γ k) ^ 2))) / (1 - (γ k) ^ 2) =
      (prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2)) / (γ k) ^ 2 by
      field_simp [hdenk.ne', (by nlinarith [hγ_prev.1, hγ_prev.2] :
        1 - (prevGamma γ_init γ k) ^ 2 ≠ 0), hγk.1.ne']]
    exact hprev.trans ((le_div_iff₀ (sq_pos_of_pos hγk.1)).mpr
      (by nlinarith [hγk.1, hγk.2, hc₀_pos]))
  rw [hα_law]; split_ifs with hL0
  · exact hb2_ge
  · rcases le_total (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k) with h12 | h21
    · rw [min_eq_left h12, affgdBound1_apply]
      have hb1_ge := hc₀_b1.trans <| (div_le_div_of_nonneg_right hγk_min hL_star_pos.le).trans
        (div_le_div_of_nonneg_left hγk.1.le
          (lt_of_le_of_ne (seqLocalSmoothness_nonneg f x k) (Ne.symm hL0)) hLk_le)
      exact hb1_ge.trans ((le_div_iff₀ hdenk).mpr (by nlinarith [sq_nonneg (γ k)]))
    · rw [min_eq_right h21]; exact hb2_ge

/-- **Uniform positive lower bound on AFFGD stepsizes**: under
`Filter.limsup γ atTop ≠ 1` and `Filter.liminf γ atTop ≠ 0`, there exists $\alpha_{\min} > 0$
such that $\alpha_{\min} \le \alpha_k$ for all $k \in \mathbb{N}$. -/
theorem affgd_step_ge_of_limsup_liminf {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k := by
  obtain ⟨xstar, hxstar⟩ := hsa.2.2
  obtain ⟨hα_init, hγ_init, hk_law⟩ := isAFFGDStepSeq_iff.mp hstep
  have hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 := fun k ↦ (hk_law k).1
  obtain ⟨γ_min, γ_max, hγ_min_pos, hγ_max_lt, hγ_bounds⟩ :=
    exists_gamma_bounds_of_limsup_liminf hγ hlimsup hliminf
  let D_star := Metric.closedBall xstar (Real.sqrt (lyapunovAFFGD f x α_init γ_init α γ xstar 0))
  have hD_mem : ∀ k : ℕ, x k ∈ D_star := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_minimizer_le_affgd hsa hgd hstep hxstar k
  obtain ⟨L_star, hL_star_pos, hLip_star⟩ := (isLocallySmooth_iff.mp hsa.1).2 D_star
    (convex_closedBall xstar _) (isCompact_closedBall xstar _)
  have hLk_le : ∀ k : ℕ, seqLocalSmoothness f x k ≤ L_star := fun k ↦ by
    rw [seqLocalSmoothness_apply, localSmoothnessEst_apply]
    by_cases heq : x (k + 1) = x k
    · simp [heq, hL_star_pos.le]
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr heq))).mpr
        (hLip_star (x k) (hD_mem k) (x (k + 1)) (hD_mem (k + 1)))
  let c₀ := min (α_init / (1 - γ_init ^ 2)) (γ_min / L_star)
  have hc₀_pos : 0 < c₀ := lt_min
    (div_pos hα_init (by nlinarith [hγ_init.1, hγ_init.2])) (div_pos hγ_min_pos hL_star_pos)
  have hratio : ∀ k : ℕ, c₀ ≤ α k / (1 - (γ k) ^ 2) := fun k ↦ by
    induction k with
    | zero =>
      exact affgd_ratio_step hc₀_pos (min_le_right _ _) hL_star_pos (hγ 0) (hγ_bounds 0).1
        (prevGamma_mem_Ioo hγ_init hγ 0)
        (by simpa only [prevAlpha_zero, prevGamma_zero] using min_le_left _ _)
        (hLk_le 0) (hk_law 0).2
    | succ m ih =>
      exact affgd_ratio_step hc₀_pos (min_le_right _ _) hL_star_pos (hγ (m + 1))
        (hγ_bounds (m + 1)).1 (prevGamma_mem_Ioo hγ_init hγ (m + 1))
        (by simpa only [prevAlpha_succ, prevGamma_succ] using ih)
        (hLk_le (m + 1)) (hk_law (m + 1)).2
  have hγ_max_pos : 0 < γ_max := hγ_min_pos.trans_le ((hγ_bounds 0).1.trans (hγ_bounds 0).2)
  have h1_max_pos : 0 < 1 - γ_max ^ 2 := by nlinarith
  refine ⟨c₀ * (1 - γ_max ^ 2), mul_pos hc₀_pos h1_max_pos, fun k ↦ ?_⟩
  have hdenk : 0 < 1 - (γ k) ^ 2 := by nlinarith [(hγ k).1, (hγ k).2]
  have hden_ge : 1 - γ_max ^ 2 ≤ 1 - (γ k) ^ 2 := by nlinarith [(hγ k).1, (hγ_bounds k).2]
  exact (mul_le_mul_of_nonneg_right (hratio k) h1_max_pos.le).trans <|
    (mul_le_mul_of_nonneg_left hden_ge (hc₀_pos.trans_le (hratio k)).le).trans_eq
      (div_mul_cancel₀ _ hdenk.ne')

/-- $\mathcal{O}(1/k)$ optimality-gap rate for AFFGD under `limsup γ ≠ 1` and `liminf γ ≠ 0`. -/
theorem optGap_affgd_linear_rate_of_limsup_liminf {f : E → ℝ} {α_init γ_init : ℝ}
    {α γ : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ C α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, 2 ≤ k →
      optGap f x k ≤ C / (2 * α_min * ((k : ℝ) - 1)) :=
  optGap_affgd_linear_rate_of_bounds hsa hgd (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_ge_of_limsup_liminf hsa hgd hstep hlimsup hliminf)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)

/-- Asymptotic optimality-gap convergence $F_k \to 0$ for AFFGD. -/
theorem tendsto_optGap_affgd_zero_of_limsup_liminf {f : E → ℝ} {α_init γ_init : ℝ}
    {α γ : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    Tendsto (optGap f x) atTop (𝓝 0) :=
  tendsto_optGap_affgd_zero_of_bounds hsa hgd (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_ge_of_limsup_liminf hsa hgd hstep hlimsup hliminf)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)

/-- **Gradient-norm convergence** under relaxed stepsize bounds
with a uniform positive stepsize lower bound $\alpha_{\min} \le \alpha_k$. -/
theorem tendsto_norm_gradient_affgd_zero_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x) (hα_init : 0 < α_init)
    (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨xstar, hxstar⟩ := hsa.2.2; obtain ⟨α_min, hα_min_pos, hα_min⟩ := hα_lb
  have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦ hα_min_pos.trans_le (hα_min j)
  let R := Real.sqrt (lyapunovAFFGD f x α_init γ_init α γ xstar 0)
  obtain ⟨L_star, hL_star_pos, hLip_star⟩ := (isLocallySmooth_iff.mp hsa.1).2
    (Metric.closedBall xstar R) (convex_closedBall xstar R) (isCompact_closedBall xstar R)
  have hstep_dec : ∀ k : ℕ, (α_min / L_star) * ‖gradient f (x k)‖ ^ 2 ≤
      lyapunovAFFGD f x α_init γ_init α γ xstar k -
        lyapunovAFFGD f x α_init γ_init α γ xstar (k + 1) := fun k ↦ by
    have hly := lyapunovAFFGD_sub_le_of_bounds (α_init := α_init) (γ_init := γ_init)
      hsa.2.1 hsa.1.1 hxstar hgd hγ_init hγ (hα_pos k).le (hα_L k)
      (Metric.closedBall_subset_closedBall
        (norm_sub_minimizer_le_affgd_of_bounds hsa hgd hα_init hγ_init hγ hα_pos hα_L hα_b2
          hxstar k)) hL_star_pos hLip_star
    have hden_k : 0 < 1 - (γ k) ^ 2 := by nlinarith [(hγ k).1, (hγ k).2]
    have h1 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (γ k) ^ 2 / (1 - (γ k) ^ 2))
      (sub_nonneg.mpr (hα_b2 k))) (optGap_nonneg ⟨xstar, hxstar⟩ x k)
    have h2 : 0 ≤ ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 := by positivity
    have h3 : (α_min / L_star) * ‖gradient f (x k)‖ ^ 2 ≤
        (α k / L_star) * ‖gradient f (x k)‖ ^ 2 := by gcongr; exact hα_min k
    rw [affgdDissipation_apply] at hly; linarith
  have hsumb := summable_of_sum_range_le (fun k ↦ by positivity) (show ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (α_min / L_star) * ‖gradient f (x k)‖ ^ 2 ≤
        lyapunovAFFGD f x α_init γ_init α γ xstar 0 from fun n ↦ by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep_dec k
    rw [Finset.sum_range_sub' (fun k ↦ lyapunovAFFGD f x α_init γ_init α γ xstar k) n] at hsum
    have hVn_nn := lyapunovAFFGD_nonneg (x := x) hxstar hα_init hγ_init hγ hα_pos n; linarith)
  have htend_sq : Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) := by
    have h := hsumb.tendsto_atTop_zero.const_mul (L_star / α_min)
    rw [show (fun k : ℕ ↦ (L_star / α_min) * ((α_min / L_star) * ‖gradient f (x k)‖ ^ 2)) =
      fun k : ℕ ↦ ‖gradient f (x k)‖ ^ 2 by
      ext k; field_simp [hα_min_pos.ne', hL_star_pos.ne'], mul_zero] at h; exact h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp htend_sq

/-- **Gradient-norm convergence** for AFFGD. -/
theorem tendsto_norm_gradient_affgd_zero_of_limsup_liminf {f : E → ℝ} {α_init γ_init : ℝ}
    {α γ : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_affgd_zero_of_bounds hsa hgd (isAFFGDStepSeq_iff.mp hstep).1
    (isAFFGDStepSeq_iff.mp hstep).2.1 (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_ge_of_limsup_liminf hsa hgd hstep hlimsup hliminf)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)

/-- Every cluster point of `(x k)` belongs to `minimizerSet f` under relaxed stepsize bounds. -/
theorem clusterSet_affgd_subset_minimizerSet_of_bounds {f : E → ℝ} {α_init γ_init : ℝ}
    {α γ : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hα_init : 0 < α_init) (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) :
    Optimization.clusterSet x ⊆ minimizerSet f := by
  intro y hy
  obtain ⟨L_y, hLy_pos, hLip_y⟩ := (isLocallySmooth_iff.mp hsa.1).2
    (Metric.closedBall y 1) (convex_closedBall y 1) (isCompact_closedBall y 1)
  have hgrad_cont_y : ContinuousAt (gradient f) y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / L_y), lt_min zero_lt_one (div_pos hε hLy_pos), fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    have hz_mem : z ∈ Metric.closedBall y 1 :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.le.trans (min_le_left _ _))
    have hlip := hLip_y y (Metric.mem_closedBall_self zero_le_one) z hz_mem
    calc ‖gradient f z - gradient f y‖ ≤ L_y * ‖z - y‖ := hlip
      _ < L_y * (ε / L_y) := mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) hLy_pos
      _ = ε := mul_div_cancel₀ ε hLy_pos.ne'
  have hg_zero : gradient f y = 0 := norm_eq_zero.mp <| eq_of_nhds_neBot
    ((MapClusterPt.continuousAt_comp (f := fun z ↦ ‖gradient f z‖)
      (hgrad_cont_y.norm)
      (Optimization.mem_clusterSet_iff.mp hy)).clusterPt.mono
      (tendsto_norm_gradient_affgd_zero_of_bounds hsa hgd hα_init hγ_init hγ hα_lb hα_L hα_b2))
  intro z _; simpa [hg_zero] using (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun w _ ↦ (hsa.1.1 w).hasGradientAt)).mp hsa.2.1 y (mem_univ y) z (mem_univ z)

/-- Every cluster point of an AFFGD sequence belongs to `minimizerSet f`. -/
theorem clusterSet_affgd_subset_minimizerSet {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    Optimization.clusterSet x ⊆ minimizerSet f :=
  clusterSet_affgd_subset_minimizerSet_of_bounds hsa hgd (isAFFGDStepSeq_iff.mp hstep).1
    (isAFFGDStepSeq_iff.mp hstep).2.1 (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_ge_of_limsup_liminf hsa hgd hstep hlimsup hliminf)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)

/-- **Global iterate convergence via Opial cancellation on `lyapunovAFFGD`** under relaxed
stepsize bounds: there exists $x_\infty \in X^\star$ such that $x_k \to x_\infty$. -/
theorem tendsto_affgd_minimizer_of_bounds {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x) (hα_init : 0 < α_init)
    (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j)
    (hα_b2 : ∀ j : ℕ, α j ≤ affgdBound2 α_init γ_init α γ j) :
    ∃ x_inf ∈ minimizerSet f, Tendsto x atTop (𝓝 x_inf) := by
  obtain ⟨xstar, hxstar⟩ := hsa.2.2
  have hα_pos : ∀ j : ℕ, 0 < α j := let ⟨_, hmin, hge⟩ := hα_lb; fun j ↦ hmin.trans_le (hge j)
  have hD_mem : ∀ k : ℕ, x k ∈ Metric.closedBall xstar
      (Real.sqrt (lyapunovAFFGD f x α_init γ_init α γ xstar 0)) := fun k ↦
    Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact norm_sub_minimizer_le_affgd_of_bounds hsa hgd hα_init hγ_init hγ hα_pos hα_L hα_b2
        hxstar k)
  obtain ⟨x_inf, hx_inf_clust⟩ := Optimization.clusterSet_nonempty_of_isCompact
    (isCompact_closedBall xstar _) (Eventually.of_forall hD_mem)
  have hsub := clusterSet_affgd_subset_minimizerSet_of_bounds hsa hgd hα_init hγ_init hγ hα_lb
    hα_L hα_b2
  have hx_inf_min : x_inf ∈ minimizerSet f := hsub hx_inf_clust
  have hlim : ∀ z ∈ minimizerSet f, Tendsto (lyapunovAFFGD f x α_init γ_init α γ z) atTop
      (𝓝 (⨅ k, lyapunovAFFGD f x α_init γ_init α γ z k)) := fun z hz ↦
    tendsto_atTop_ciInf (lyapunovAFFGD_antitone_of_bounds hsa hgd hγ_init hγ
      (fun j ↦ (hα_pos j).le) hα_L hα_b2 hz)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact lyapunovAFFGD_nonneg hz hα_init hγ_init hγ hα_pos k⟩
  have hsing : Optimization.clusterSet x = {x_inf} := by
    ext y; refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx_inf_clust⟩
    have hL : Tendsto (fun k : ℕ ↦ ‖x k - y‖ ^ 2 - ‖x k - x_inf‖ ^ 2) atTop
        (𝓝 ((⨅ k, lyapunovAFFGD f x α_init γ_init α γ y k) -
          (⨅ k, lyapunovAFFGD f x α_init γ_init α γ x_inf k))) := by
      rw [show (fun k : ℕ ↦ ‖x k - y‖ ^ 2 - ‖x k - x_inf‖ ^ 2) = fun k : ℕ ↦
        lyapunovAFFGD f x α_init γ_init α γ y k - lyapunovAFFGD f x α_init γ_init α γ x_inf k by
        ext k; rw [lyapunovAFFGD_apply, lyapunovAFFGD_apply]; ring]
      exact (hlim y (hsub hy)).sub (hlim x_inf hx_inf_min)
    let φ : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 - ‖z - x_inf‖ ^ 2
    have hφ_cont : Continuous φ := ((continuous_id.sub continuous_const).norm.pow 2).sub
      ((continuous_id.sub continuous_const).norm.pow 2)
    have hpt {p : E} (hp : p ∈ Optimization.clusterSet x) :
        φ p = (⨅ k, lyapunovAFFGD f x α_init γ_init α γ y k) -
          (⨅ k, lyapunovAFFGD f x α_init γ_init α γ x_inf k) :=
      eq_of_nhds_neBot (((Optimization.mem_clusterSet_iff.mp hp).continuousAt_comp
        hφ_cont.continuousAt).clusterPt.mono hL)
    have h1 := hpt hy; have h2 := hpt hx_inf_clust
    dsimp only [φ] at h1 h2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at h1
    rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, norm_sub_rev] at h2
    exact mem_singleton_iff.mpr
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
  exact ⟨x_inf, hx_inf_min, (Optimization.clusterSet_eq_singleton_iff_tendsto_of_isCompact
    (isCompact_closedBall xstar _) (Eventually.of_forall hD_mem)).mp hsing⟩

/-- **Global iterate convergence**: under `Filter.limsup γ atTop ≠ 1` and
`Filter.liminf γ atTop ≠ 0`, every AFFGD sequence converges to a global minimizer
$x_\infty \in X^\star$. -/
theorem tendsto_affgd_minimizer {f : E → ℝ} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} {x : ℕ → E}
    (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hstep : IsAFFGDStepSeq f x α_init γ_init α γ)
    (hlimsup : Filter.limsup γ atTop ≠ 1) (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ x_inf ∈ minimizerSet f, Tendsto x atTop (𝓝 x_inf) :=
  tendsto_affgd_minimizer_of_bounds hsa hgd (isAFFGDStepSeq_iff.mp hstep).1
    (isAFFGDStepSeq_iff.mp hstep).2.1 (fun j ↦ ((isAFFGDStepSeq_iff.mp hstep).2.2 j).1)
    (affgd_step_ge_of_limsup_liminf hsa hgd hstep hlimsup hliminf)
    (affgd_mul_seqLocalSmoothness_le hstep) (affgd_le_bound2 hstep)

end AFFGDProperSpaceConvergence

section AFFGDNonVacuity

private lemma half_sq_gradient (t : ℝ) :
    gradient (fun s : ℝ ↦ s ^ 2 / 2) t = t := by
  have hf_eq : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ ‖s‖ ^ 2 / 2 := by
    ext s; simp [Real.norm_eq_abs, sq_abs]
  have hbase : TauCeti.HasLipschitzGrad 1 (fun s : ℝ ↦ s ^ 2 / 2) id := by
    rw [hf_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  exact ((hbase.hasFDerivAt t).hasGradientAt.gradient).trans
    ((InnerProductSpace.toDual ℝ ℝ).symm_apply_apply t)

private lemma half_sq_zero_mem_minimizerSet :
    (0 : ℝ) ∈ minimizerSet (fun t : ℝ ↦ t ^ 2 / 2) := by
  rw [mem_minimizerSet_iff]
  intro y _
  norm_num
  positivity

private lemma half_sq_isStandingAssumption :
    IsStandingAssumption (fun t : ℝ ↦ t ^ 2 / 2) := by
  have hf_eq : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
    ext t; simp [Real.norm_eq_abs, sq_abs]
  have hbase : TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id := by
    rw [hf_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hsmooth :
      TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2)
        (gradient (fun t : ℝ ↦ t ^ 2 / 2)) := by
    refine ⟨hbase.nonneg, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · rw [half_sq_gradient t]; exact hbase.hasFDerivAt t
    · rw [half_sq_gradient t₁, half_sq_gradient t₂]; exact hbase.lipschitz t₁ t₂
  have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  exact ⟨isLocallySmooth_of_hasLipschitzGrad one_pos hsmooth, hconv,
    ⟨0, half_sq_zero_mem_minimizerSet⟩⟩

private lemma half_sq_localSmoothnessEst_eq_one {y x : ℝ} (hyx : y ≠ x) :
    localSmoothnessEst (fun t : ℝ ↦ t ^ 2 / 2) y x = 1 := by
  rw [localSmoothnessEst_apply, half_sq_gradient y, half_sq_gradient x]
  exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))

/-- **Joint non-vacuity witness** on `ℝ` for the AFFGD convergence hypotheses with
$f(t) = t^2 / 2$, $\alpha_{\mathrm{init}} = 1/2$, $\gamma_{\mathrm{init}} = 1/2$,
$\gamma_k = 1/2$, $\alpha_k = 1/2$, $x_k = (1/2)^k$, and $x^\star = 0$. -/
theorem affgd_nonvacuous :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let α_init : ℝ := 1 / 2
    let γ_init : ℝ := 1 / 2
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let xstar : ℝ := 0
    IsStandingAssumption f ∧ xstar ∈ minimizerSet f ∧ x 0 ≠ xstar ∧
      IsGDSeq f α x ∧ IsAFFGDStepSeq f x α_init γ_init α γ ∧
      Filter.limsup γ atTop ≠ 1 ∧ Filter.liminf γ atTop ≠ 0 := by
  intro f α_init γ_init γ α x xstar
  have hgd : IsGDSeq f α x := by
    intro k
    simp only [f, α, x, half_sq_gradient, smul_eq_mul]
    rw [pow_succ']
    ring
  have hL : ∀ k : ℕ, seqLocalSmoothness f x k = 1 := fun k ↦ by
    rw [seqLocalSmoothness_apply]
    refine half_sq_localSmoothnessEst_eq_one ?_
    simp only [x]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [pow_succ']
    linarith
  have hstep : IsAFFGDStepSeq f x α_init γ_init α γ := by
    rw [isAFFGDStepSeq_iff]
    refine ⟨by norm_num [α_init], by norm_num [γ_init], fun k ↦ ⟨by norm_num [γ], ?_⟩⟩
    have hLk : seqLocalSmoothness f x k = 1 := hL k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hLk]; exact one_ne_zero))]
    have hb1 : affgdBound1 f x γ k = 1 / 2 := by
      rw [affgdBound1_apply, hLk]
      norm_num [γ]
    have hb2 : affgdBound2 α_init γ_init α γ k = 2 := by
      rw [affgdBound2_apply]
      cases k <;>
        norm_num [prevAlpha_zero, prevAlpha_succ, prevGamma_zero, prevGamma_succ,
          α_init, γ_init, α, γ]
    rw [hb1, hb2]
    norm_num [α]
  refine ⟨half_sq_isStandingAssumption, half_sq_zero_mem_minimizerSet, by norm_num [x, xstar],
    hgd, hstep, ?_, ?_⟩
  · rw [Filter.limsup_const]
    norm_num [γ]
  · rw [Filter.liminf_const]
    norm_num [γ]

private lemma quartic_hasGradientAt (t : ℝ) :
    HasGradientAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
    simpa [show (4 : ℝ) * t ^ 3 / 4 = t ^ 3 by ring] using (hasDerivAt_pow 4 t).div_const 4
  exact hd.hasGradientAt

private lemma quartic_gradient (t : ℝ) :
    gradient (fun s : ℝ ↦ s ^ 4 / 4) t = t ^ 3 :=
  (quartic_hasGradientAt t).gradient

/-- **Non-globally-smooth standing-assumption witness** on `ℝ`: the quartic function
$f(t) = t^4 / 4$ satisfies `IsStandingAssumption f` with global minimizer $0 \in X^\star$,
whereas $\nabla f(t) = t^3$ is not globally Lipschitz for any $L \in \mathbb{R}$. -/
theorem isStandingAssumption_quartic_and_not_globally_smooth :
    let f : ℝ → ℝ := fun t ↦ t ^ 4 / 4
    IsStandingAssumption f ∧ (0 : ℝ) ∈ minimizerSet f ∧
      ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L f (gradient f) := by
  intro f
  have hloc : IsLocallySmooth f :=
    isLocallySmooth_of_contDiff_two ((contDiff_id.pow 4).div_const 4)
  have hconv : ConvexOn ℝ univ f := by
    refine (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun t _ ↦ quartic_hasGradientAt t)).mpr fun x _ y _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have h1 : 0 ≤ (y - x) ^ 2 * ((y + x) ^ 2 + 2 * x ^ 2) := by positivity
    linarith
  have hmin : (0 : ℝ) ∈ minimizerSet f := by
    rw [mem_minimizerSet_iff]
    intro y _
    dsimp only [f]
    norm_num
    positivity
  have hnot_lip : ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L f (gradient f) := by
    rintro ⟨L, hLip⟩
    let t : ℝ := max (|L| + 2) 2
    have ht2 : 2 ≤ t := le_max_right _ 2
    have htL : |L| + 2 ≤ t := le_max_left _ 2
    have ht_pos : 0 < t := by linarith
    have hL_lt : L < t := (le_abs_self L).trans_lt (by linarith)
    have hbound := hLip.lipschitz t 0
    rw [quartic_gradient t, quartic_gradient 0, zero_pow (by decide : 3 ≠ 0),
      sub_zero, sub_zero, Real.norm_of_nonneg (pow_nonneg ht_pos.le 3),
      Real.norm_of_nonneg ht_pos.le] at hbound
    have hlt : L * t < t ^ 3 := by
      have ht_sq : 1 < t ^ 2 := by nlinarith
      nlinarith
    linarith
  exact ⟨⟨hloc, hconv, ⟨0, hmin⟩⟩, hmin, hnot_lip⟩

end AFFGDNonVacuity

end Papers.arxiv_2508_19100
