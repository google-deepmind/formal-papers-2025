module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18638.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Lyapunov and Weak Convergence Theorems

Formalization of the Lyapunov dissipation lemma and weak convergence theorem of Section 3 of
Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`):
- Lyapunov inner-product dissipation inequality (Lemma 3.4),
- Monotonicity of $\|x(t) - \bar{x}\|^2$, $L^2$-integrability of $\|x(t) - y(t)\|$, and asymptotic
  regularity $\lim_{t \to +\infty} \|x(t) - y(t)\| = 0$ (Lemma 3.5),
- Weak convergence of both trajectories $x(t)$ and
  $y(t) = \mathrm{prox}_{\lambda h}(x(t) - \lambda \mathcal{T}x(t))$ to a solution in
  $S^{MVI(\mathcal{T}; h; \mathcal{C})}$ (Theorem 3.6).

## Main declarations

* Lemma 3.4: `inner_fbfVectorField_sub_le`, `inner_deriv_sub_le_of_hasDerivAt`,
  `ae_inner_deriv_sub_le`.
* Lemma 3.5: `antitoneOn_norm_sub_sq`, `norm_sub_le_initial`,
  `exists_tendsto_norm_sub`, `integrableOn_norm_sub_fbfAuxMap_sq`,
  `tendsto_norm_sub_fbfAuxMap_zero`.
* Weak convergence (Theorem 3.6): `weakClusterPoint_mem_mviSolutionSet`,
  `exists_mem_mviSolutionSet_tendsto_toWeakSpace`.

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`):
  - Lemma 3.4: `inner_fbfVectorField_sub_le`, `inner_deriv_sub_le_of_hasDerivAt`,
    `ae_inner_deriv_sub_le`.
  - Lemma 3.5: `antitoneOn_norm_sub_sq`, `norm_sub_le_initial`,
    `exists_tendsto_norm_sub`, `integrableOn_norm_sub_fbfAuxMap_sq`,
    `tendsto_norm_sub_fbfAuxMap_zero`.
  - Theorem 3.6 (Weak convergence): `weakClusterPoint_mem_mviSolutionSet`,
    `exists_mem_mviSolutionSet_tendsto_toWeakSpace`.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

/-! ### 1. Lyapunov Dissipation Inequality (Lemma 3.4) -/

section LyapunovDissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lemma 3.4 (pointwise vector-field form): Under `(C_1)`–`(C_4)`, for every
$x \in \mathcal{H}$, $\bar{x} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$, and $\lambda > 0$,
$\langle V(x), x - \bar{x} \rangle \le -[1 - \lambda(1 + \beta^2)] \|x - y(x)\|^2$. -/
theorem inner_fbfVectorField_sub_le {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C) (x : H) :
    ⟪fbfVectorField h T lam x, x - xBar⟫_ℝ ≤
      -(1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x - fbfAuxMap h T lam x‖ ^ 2 := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  set y : H := fbfAuxMap h T lam x
  have hy_C : y ∈ C := fbfAuxMap_mem hA hlam x
  have hy_bot : h y ≠ ⊥ := fbfAuxMap_ne_bot hA lam x
  have hy_top : h y ≠ ⊤ := fbfAuxMap_ne_top hA hlam x
  have hgen : 0 ≤ ⟪T y, y - xBar⟫_ℝ + ((h y).toReal - (h xBar).toReal) :=
    hA.2.2.2.2.2.2.2.2.2.2.2 y hy_C xBar hxBar hy_bot hy_top hxBar.2.1 hxBar.2.2.1
  have hprox := inner_sub_proximalOp_le hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hlam (x - (lam : ℝ) • T x) hxBar.2.2.1
  change ⟪x - (lam : ℝ) • T x - y, xBar - y⟫_ℝ ≤
    (lam : ℝ) * ((h xBar).toReal - (h y).toReal) at hprox
  have hcomb : 0 ≤ ⟪x - y - (lam : ℝ) • (T x - T y), y - xBar⟫_ℝ := by
    have h1 : ⟪x - (lam : ℝ) • T x - y, y - xBar⟫_ℝ =
        -⟪x - (lam : ℝ) • T x - y, xBar - y⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    have h2 : x - y - (lam : ℝ) • (T x - T y) =
        (x - (lam : ℝ) • T x - y) + (lam : ℝ) • T y := by
      module
    rw [h2, inner_add_left, h1, real_inner_smul_left]
    have hmul_gen : 0 ≤ (lam : ℝ) * (⟪T y, y - xBar⟫_ℝ + ((h y).toReal - (h xBar).toReal)) :=
      mul_nonneg hlam_pos.le hgen
    linarith
  have hsplit : ⟪x - y - (lam : ℝ) • (T x - T y), y - xBar⟫_ℝ =
      ⟪x - y - (lam : ℝ) • (T x - T y), y - x⟫_ℝ - ⟪fbfVectorField h T lam x, x - xBar⟫_ℝ := by
    have hyx : y - xBar = (y - x) + (x - xBar) := by abel
    have hV : fbfVectorField h T lam x = -(x - y - (lam : ℝ) • (T x - T y)) := by
      simp only [fbfVectorField_def]
      change y - x + (lam : ℝ) • (T x - T y) = -(x - y - (lam : ℝ) • (T x - T y))
      module
    rw [hyx, inner_add_right, hV, inner_neg_left]
    ring
  have hbound1 : ⟪fbfVectorField h T lam x, x - xBar⟫_ℝ ≤
      -‖x - y‖ ^ 2 + (lam : ℝ) * ⟪T x - T y, x - y⟫_ℝ := by
    have hrewrite : ⟪x - y - (lam : ℝ) • (T x - T y), y - x⟫_ℝ =
        -‖x - y‖ ^ 2 + (lam : ℝ) * ⟪T x - T y, x - y⟫_ℝ := by
      have hyx : y - x = -(x - y) := by abel
      rw [hyx, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
      ring
    linarith
  have hlip_inner : ⟪T x - T y, x - y⟫_ℝ ≤ (1 + β ^ 2) * ‖x - y‖ ^ 2 := by
    have hcs : ⟪T x - T y, x - y⟫_ℝ ≤ ‖T x - T y‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hlip : ‖T x - T y‖ ≤ β * ‖x - y‖ := by
      have h1 := hA.2.2.2.2.2.1.dist_le_mul x y
      simpa [dist_eq_norm, max_eq_left hA.2.2.2.2.1.le] using h1
    have hmul : ‖T x - T y‖ * ‖x - y‖ ≤ β * ‖x - y‖ ^ 2 := by
      calc ‖T x - T y‖ * ‖x - y‖ ≤ (β * ‖x - y‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = β * ‖x - y‖ ^ 2 := by ring
    have hβ_le : β ≤ 1 + β ^ 2 := by nlinarith [sq_nonneg (β - 1 / 2)]
    have hmul2 : β * ‖x - y‖ ^ 2 ≤ (1 + β ^ 2) * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hβ_le (sq_nonneg _)
    linarith
  have hmul3 : (lam : ℝ) * ⟪T x - T y, x - y⟫_ℝ ≤
      (lam : ℝ) * ((1 + β ^ 2) * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_inner lam.coe_nonneg
  calc ⟪fbfVectorField h T lam x, x - xBar⟫_ℝ
      ≤ -‖x - y‖ ^ 2 + (lam : ℝ) * ⟪T x - T y, x - y⟫_ℝ := hbound1
    _ ≤ -‖x - y‖ ^ 2 + (lam : ℝ) * ((1 + β ^ 2) * ‖x - y‖ ^ 2) := by linarith
    _ = -(1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x - y‖ ^ 2 := by ring

/-- Lemma 3.4: At any differentiability point $t$ of a solution $x$,
$\langle \dot{x}(t), x(t) - \bar{x} \rangle \le -[1 - \lambda(1 + \beta^2)] \|x(t) - y(t)\|^2$. -/
theorem inner_deriv_sub_le_of_hasDerivAt {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x : ℝ → H} {t : ℝ} (ht : HasDerivAt x (fbfVectorField h T lam (x t)) t) :
    ⟪deriv x t, x t - xBar⟫_ℝ ≤
      -(1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
  rw [ht.deriv]
  exact inner_fbfVectorField_sub_le hA hlam hxBar (x t)

/-- Lemma 3.4 (a.e. form for strong global solutions): For any strong global
solution $x$, the dissipation inequality holds for almost every $t \in [0, +\infty)$. -/
theorem ae_inner_deriv_sub_le {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      ⟪deriv x t, x t - xBar⟫_ℝ ≤
        -(1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
  filter_upwards [hx.2.1] with t ht
  exact inner_deriv_sub_le_of_hasDerivAt hA hlam hxBar ht

end LyapunovDissipation

/-! ### 2. Monotonicity, Boundedness, $L^2$-Integrability, and Asymptotic Regularity (Lemma 3.5) -/

section BoundednessAndAsymptoticRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma locallyAC_trajectory_Icc {h : H → EReal} {T : H → H} {lam : ℝ≥0} {x₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval x a b := by
  have hρ : 0 < b + 1 := by linarith
  refine (hx.1 (b + 1) hρ).mono ?_
  rw [uIcc_of_le hab, uIcc_of_le hρ.le]
  exact Icc_subset_Icc ha (by linarith)

private lemma locallyAC_trajectory_sub_const {h : H → EReal} {T : H → H} {lam : ℝ≥0} {x₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) (xBar : H) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t - xBar) a b := by
  have hx_ab := locallyAC_trajectory_Icc hx ha hab
  have hc_ab : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ xBar) a b :=
    (LipschitzWith.const xBar).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hx_ab.sub hc_ab

variable [CompleteSpace H]

private lemma ae_deriv_norm_sub_sq_le {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ ‖x s - xBar‖ ^ 2) t ≤
        -2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
  filter_upwards [hx.2.1] with t ht
  have hsub : HasDerivAt (fun s ↦ x s - xBar) (fbfVectorField h T lam (x t)) t := by
    simpa using ht.sub_const xBar
  have hnorm_sq : HasDerivAt (fun s ↦ ‖x s - xBar‖ ^ 2)
      (2 * ⟪fbfVectorField h T lam (x t), x t - xBar⟫_ℝ) t := by
    have hinner := HasDerivAt.inner ℝ hsub hsub
    have hrewrite : (fun s ↦ ⟪x s - xBar, x s - xBar⟫_ℝ) = (fun s ↦ ‖x s - xBar‖ ^ 2) :=
      funext fun s ↦ real_inner_self_eq_norm_sq _
    rw [hrewrite, real_inner_comm] at hinner
    convert hinner using 1
    ring
  rw [hnorm_sq.deriv]
  have hdiss := inner_fbfVectorField_sub_le hA hlam hxBar (x t)
  linarith

/-- Lemma 3.5 (part 1): Under `(C_1)`–`(C_4)` and
$0 < \lambda < \frac{1}{1 + \beta^2}$, the Lyapunov function $t \mapsto \|x(t) - \bar{x}\|^2$ is
nonincreasing on $[0, +\infty)$ for every $\bar{x} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$. -/
theorem antitoneOn_norm_sub_sq {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    AntitoneOn (fun t ↦ ‖x t - xBar‖ ^ 2) (Set.Ici 0) := by
  have hβ : 0 < β := hA.2.2.2.2.1
  have hcoeff_pos : 0 < 1 - (lam : ℝ) * (1 + β ^ 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    linarith
  have hφ_ac : ∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ‖x t - xBar‖ ^ 2) a b :=
    fun a b ha hab ↦ locallyAC_norm_sq (locallyAC_trajectory_sub_const hx xBar) a b ha hab
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ ‖x s - xBar‖ ^ 2) t ≤ (0 : ℝ) := by
    filter_upwards [ae_deriv_norm_sub_sq_le hA hlam hxBar hx] with t ht
    have hnonpos : -2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
        ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤ 0 := by
      have : 0 ≤ 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
        positivity
      linarith
    exact ht.trans hnonpos
  have hant := ODE.antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le
    hφ_ac (locallyIntegrableOn_const 0) hae
  simpa using hant

/-- Lemma 3.5 (part 2): Every strong global trajectory satisfies
$\|x(t) - \bar{x}\| \le \|x_0 - \bar{x}\|$ for all $t \ge 0$, hence is bounded on $[0, +\infty)$. -/
theorem norm_sub_le_initial {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - xBar‖ ≤ ‖x₀ - xBar‖ := by
  have hant := antitoneOn_norm_sub_sq hA hlam hlam_lt hxBar hx
  have hsq : ‖x t - xBar‖ ^ 2 ≤ ‖x 0 - xBar‖ ^ 2 := hant le_rfl ht ht
  rw [hx.2.2] at hsq
  nlinarith [norm_nonneg (x t - xBar), norm_nonneg (x₀ - xBar)]

/-- Lemma 3.5 (part 3): $\lim_{t \to +\infty} \|x(t) - \bar{x}\|$ exists for
every $\bar{x} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$. -/
theorem exists_tendsto_norm_sub {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∃ L : ℝ, Tendsto (fun t ↦ ‖x t - xBar‖) atTop (𝓝 L) := by
  have hant := antitoneOn_norm_sub_sq hA hlam hlam_lt hxBar hx
  have hbdd : BddBelow ((fun t ↦ ‖x t - xBar‖ ^ 2) '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨t, -, rfl⟩; exact sq_nonneg _⟩
  have hne : ((fun t ↦ ‖x t - xBar‖ ^ 2) '' Set.Ici 0).Nonempty :=
    ⟨‖x 0 - xBar‖ ^ 2, 0, le_rfl, rfl⟩
  set L₂ : ℝ := sInf ((fun t ↦ ‖x t - xBar‖ ^ 2) '' Set.Ici 0)
  have hlim_sq : Tendsto (fun t ↦ ‖x t - xBar‖ ^ 2) atTop (𝓝 L₂) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hant ht₁ (ht₁.trans ht) ht).trans_lt hlt
  refine ⟨Real.sqrt L₂, ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto L₂).comp hlim_sq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma continuousOn_norm_sub_fbfAuxMap_sq {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) (Icc 0 b) := by
  have hx_cont : ContinuousOn x (Icc 0 b) := by
    simpa [uIcc_of_le hb] using (locallyAC_trajectory_Icc hx le_rfl hb).continuousOn
  have hy_lip := lipschitzWith_fbfAuxMap hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hlam hA.2.2.2.2.2.1
  have hy_cont : ContinuousOn (fun t ↦ fbfAuxMap h T lam (x t)) (Icc 0 b) :=
    hy_lip.continuous.comp_continuousOn hx_cont
  exact ((hx_cont.sub hy_cont).norm).pow 2

/-- Lemma 3.5 (part 4): The residual $\|x(t) - y(t)\|^2$ is integrable on
$[0, +\infty)$ with integral bound
$\int_0^{+\infty} \|x(t) - y(t)\|^2\,dt \le
\frac{1}{2(1 - \lambda(1 + \beta^2))} \|x_0 - \bar{x}\|^2$. -/
theorem integrableOn_norm_sub_fbfAuxMap_sq {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {xBar : H} (hxBar : xBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    IntegrableOn (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) (Set.Ici 0) ∧
      ∫ t in Set.Ici 0, ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤
        ‖x₀ - xBar‖ ^ 2 / (2 * (1 - (lam : ℝ) * (1 + β ^ 2))) := by
  have hβ : 0 < β := hA.2.2.2.2.1
  set c : ℝ := 2 * (1 - (lam : ℝ) * (1 + β ^ 2))
  have hc_pos : 0 < c := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    dsimp only [c]; linarith
  have hφ_ac : ∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ‖x t - xBar‖ ^ 2) a b :=
    fun a b ha hab ↦ locallyAC_norm_sq (locallyAC_trajectory_sub_const hx xBar) a b ha hab
  have hae := ae_deriv_norm_sub_sq_le hA hlam hxBar hx
  have hinterval_bound : ∀ b : ℝ, 0 ≤ b →
      ∫ t in (0 : ℝ)..b, ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤ ‖x₀ - xBar‖ ^ 2 / c := by
    intro b hb
    have hcont := continuousOn_norm_sub_fbfAuxMap_sq hA hlam hx hb
    have hint_f : IntervalIntegrable (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (hcont.integrableOn_Icc)
    have hint_cf :
        IntervalIntegrable (fun t ↦ c * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) volume 0 b :=
      hint_f.const_mul c
    have hac0b := hφ_ac 0 b le_rfl hb
    have hae_neg : ∀ᵐ t ∂volume.restrict (Icc 0 b),
        c * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤ -deriv (fun s ↦ ‖x s - xBar‖ ^ 2) t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hae] with t ht
      dsimp only [c] at ht ⊢
      linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict hb hint_cf
      hac0b.intervalIntegrable_deriv.neg hae_neg
    simp only [Pi.neg_apply, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_neg, hac0b.integral_deriv_eq_sub, hx.2.2] at hmono
    have hle : c * ∫ t in (0 : ℝ)..b, ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤ ‖x₀ - xBar‖ ^ 2 := by
      linarith [sq_nonneg ‖x b - xBar‖]
    exact (le_div_iff₀' hc_pos).mpr hle
  let bseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_top : Tendsto bseq atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hfi : ∀ n : ℕ,
      IntegrableOn (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) (Ioc 0 (bseq n)) volume := by
    intro n
    have hb_nonneg : 0 ≤ bseq n := by dsimp only [bseq]; positivity
    exact ((continuousOn_norm_sub_fbfAuxMap_sq hA hlam hx hb_nonneg).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hnorm_bound : ∀ᶠ n in atTop,
      (∫ t in (0 : ℝ)..bseq n, ‖‖x t - fbfAuxMap h T lam (x t)‖ ^ 2‖) ≤ ‖x₀ - xBar‖ ^ 2 / c := by
    refine Eventually.of_forall fun n ↦ ?_
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hinterval_bound (bseq n) (by dsimp only [bseq]; positivity)
  have hint_ioi : IntegrableOn (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) (Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖x₀ - xBar‖ ^ 2 / c) 0 hfi hb_top
      hnorm_bound
  have hint_ici : IntegrableOn (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2) (Set.Ici 0) :=
    hint_ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hint_ici, ?_⟩
  have htend := intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_id
  have hlim_le : ∫ t in Ioi 0, ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 ≤ ‖x₀ - xBar‖ ^ 2 / c :=
    le_of_tendsto htend ((eventually_ge_atTop (0 : ℝ)).mono fun b hb ↦ hinterval_bound b hb)
  rwa [integral_Ici_eq_integral_Ioi]

/-- Lemma 3.5 (part 5): Under `(C_1)`–`(C_4)` and
$0 < \lambda < \frac{1}{1 + \beta^2}$, $\lim_{t \to +\infty} \|x(t) - y(t)\| = 0$. -/
theorem tendsto_norm_sub_fbfAuxMap_zero {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    Tendsto (fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖) atTop (𝓝 0) := by
  have hβ : 0 < β := hA.2.2.2.2.1
  obtain ⟨xBar, hxBar⟩ := hA.2.2.2.1
  have hint_ici := (integrableOn_norm_sub_fbfAuxMap_sq hA hlam hlam_lt hxBar hx).1
  set ψ : ℝ → ℝ := fun t ↦ ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2
  have hψ_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval ψ a b := by
    intro a b ha hab
    have hsub_ac : ∀ u v, 0 ≤ u → u ≤ v →
        AbsolutelyContinuousOnInterval (fun t ↦ x t - fbfAuxMap h T lam (x t)) u v :=
      fun u v hu huv ↦ (locallyAC_trajectory_Icc hx hu huv).sub
        (locallyAC_fbfAuxMap hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1
          hlam hA.2.2.2.2.2.1 hx.1 u v hu huv)
    exact locallyAC_norm_sq hsub_ac a b ha hab
  have hψ_lp : MemLp ψ 1 (volume.restrict (Set.Ici 0)) :=
    memLp_one_iff_integrable.mpr hint_ici
  set L : ℝ := 1 + (lam : ℝ) * β
  set C_rate : ℝ := 2 * L * (1 + L)
  have hC_nonneg : 0 ≤ C_rate := by dsimp only [C_rate, L]; positivity
  have hω_lr : MemLp (fun t ↦ C_rate * ψ t) 1 (volume.restrict (Set.Ici 0)) :=
    hψ_lp.const_mul C_rate
  have hy_lip := lipschitzWith_fbfAuxMap hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hlam hA.2.2.2.2.2.1
  have hV_bound : ∀ u : H, ‖fbfVectorField h T lam u‖ ≤ L * ‖u - fbfAuxMap h T lam u‖ := by
    intro u
    set yu : H := fbfAuxMap h T lam u
    have hrew : fbfVectorField h T lam u = -(u - yu) + (lam : ℝ) • (T u - T yu) := by
      simp only [fbfVectorField_def]
      change yu - u + (lam : ℝ) • (T u - T yu) = -(u - yu) + (lam : ℝ) • (T u - T yu)
      module
    rw [hrew]
    have hTlip : ‖T u - T yu‖ ≤ β * ‖u - yu‖ := by
      have h1 := hA.2.2.2.2.2.1.dist_le_mul u yu
      simpa [dist_eq_norm, max_eq_left hβ.le] using h1
    calc ‖-(u - yu) + (lam : ℝ) • (T u - T yu)‖
        ≤ ‖-(u - yu)‖ + ‖(lam : ℝ) • (T u - T yu)‖ := norm_add_le _ _
      _ = ‖u - yu‖ + (lam : ℝ) * ‖T u - T yu‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg lam.coe_nonneg]
      _ ≤ ‖u - yu‖ + (lam : ℝ) * (β * ‖u - yu‖) := by gcongr
      _ = L * ‖u - yu‖ := by dsimp only [L]; ring
  have hderiv_bound : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv ψ t ≤ C_rate * ψ t := by
    filter_upwards [hx.2.1, ae_differentiableAt_Ici_of_locallyAC hψ_ac] with t hxt hψt
    have hnhds_ne : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy
    have hslope_ψ : Tendsto (fun s ↦ (s - t)⁻¹ * (ψ s - ψ t)) (𝓝[>] t) (𝓝 (deriv ψ t)) := by
      have h1 : Tendsto (fun s ↦ slope ψ t s) (𝓝[>] t) (𝓝 (deriv ψ t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hψt.hasDerivAt).mono_left hnhds_ne
      simp only [slope_def_field, div_eq_inv_mul] at h1
      exact h1
    have hslope_x : Tendsto (fun s ↦ ‖(s - t)⁻¹ • (x s - x t)‖) (𝓝[>] t)
        (𝓝 ‖fbfVectorField h T lam (x t)‖) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hxt).norm.mono_left hnhds_ne
      simpa [slope_def_module] using h1
    have hcont_ψ : ContinuousAt (fun s ↦ ‖x s - fbfAuxMap h T lam (x s)‖) t := by
      have hxt_cont : ContinuousAt x t := hxt.continuousAt
      have hyt_cont : ContinuousAt (fun s ↦ fbfAuxMap h T lam (x s)) t :=
        hy_lip.continuous.continuousAt.comp hxt_cont
      exact (hxt_cont.sub hyt_cont).norm
    have hrhs_tend : Tendsto (fun s ↦ (‖x s - fbfAuxMap h T lam (x s)‖ +
          ‖x t - fbfAuxMap h T lam (x t)‖) * (1 + L) * ‖(s - t)⁻¹ • (x s - x t)‖)
        (𝓝[>] t) (𝓝 ((‖x t - fbfAuxMap h T lam (x t)‖ +
          ‖x t - fbfAuxMap h T lam (x t)‖) * (1 + L) * ‖fbfVectorField h T lam (x t)‖)) :=
      ((hcont_ψ.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds |>.mul_const
        (1 + L)).mul hslope_x
    have hev_le : ∀ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (ψ s - ψ t) ≤
        (‖x s - fbfAuxMap h T lam (x s)‖ + ‖x t - fbfAuxMap h T lam (x t)‖) * (1 + L) *
          ‖(s - t)⁻¹ • (x s - x t)‖ := by
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : t < s)
      have hst_pos : 0 < s - t := sub_pos.mpr hs
      set ds := ‖x s - fbfAuxMap h T lam (x s)‖
      set dt := ‖x t - fbfAuxMap h T lam (x t)‖
      have hdiff_sq : ψ s - ψ t = (ds + dt) * (ds - dt) := by
        dsimp only [ψ, ds, dt]; ring
      have hdiff_norm : ds - dt ≤ (1 + L) * ‖x s - x t‖ := by
        have htri1 : ds - dt ≤ ‖(x s - fbfAuxMap h T lam (x s)) -
            (x t - fbfAuxMap h T lam (x t))‖ := norm_sub_norm_le _ _
        have htri2 : ‖(x s - fbfAuxMap h T lam (x s)) - (x t - fbfAuxMap h T lam (x t))‖ ≤
            ‖x s - x t‖ + ‖fbfAuxMap h T lam (x s) - fbfAuxMap h T lam (x t)‖ := by
          rw [show (x s - fbfAuxMap h T lam (x s)) - (x t - fbfAuxMap h T lam (x t)) =
              (x s - x t) - (fbfAuxMap h T lam (x s) - fbfAuxMap h T lam (x t)) by module]
          exact norm_sub_le _ _
        have hylip : ‖fbfAuxMap h T lam (x s) - fbfAuxMap h T lam (x t)‖ ≤ L * ‖x s - x t‖ := by
          have h1 := hy_lip.dist_le_mul (x s) (x t)
          simpa [dist_eq_norm, L, max_eq_left hβ.le] using h1
        linarith
      have hstep1 : ψ s - ψ t ≤ (ds + dt) * ((1 + L) * ‖x s - x t‖) := by
        rw [hdiff_sq]
        exact mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
      calc (s - t)⁻¹ * (ψ s - ψ t)
          ≤ (s - t)⁻¹ * ((ds + dt) * ((1 + L) * ‖x s - x t‖)) :=
            mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hst_pos.le)
        _ = (ds + dt) * (1 + L) * ((s - t)⁻¹ * ‖x s - x t‖) := by ring
        _ = (ds + dt) * (1 + L) * ‖(s - t)⁻¹ • (x s - x t)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le)]
    have hlim_le := le_of_tendsto_of_tendsto hslope_ψ hrhs_tend hev_le
    have hV_t := hV_bound (x t)
    have hnonneg_pref : 0 ≤ (‖x t - fbfAuxMap h T lam (x t)‖ +
        ‖x t - fbfAuxMap h T lam (x t)‖) * (1 + L) := by positivity
    calc deriv ψ t
        ≤ (‖x t - fbfAuxMap h T lam (x t)‖ + ‖x t - fbfAuxMap h T lam (x t)‖) *
            (1 + L) * ‖fbfVectorField h T lam (x t)‖ := hlim_le
      _ ≤ (‖x t - fbfAuxMap h T lam (x t)‖ + ‖x t - fbfAuxMap h T lam (x t)‖) *
            (1 + L) * (L * ‖x t - fbfAuxMap h T lam (x t)‖) :=
          mul_le_mul_of_nonneg_left hV_t hnonneg_pref
      _ = C_rate * ψ t := by dsimp only [C_rate, ψ]; ring
  have hψ_zero : Tendsto ψ atTop (𝓝 0) :=
    tendsto_zero_of_quasiFejer_lp le_rfl ENNReal.one_ne_top le_rfl hψ_ac
      (fun t _ ↦ sq_nonneg _) hψ_lp hω_lr hderiv_bound
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hψ_zero
  simpa only [Function.comp_def, ψ, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end BoundednessAndAsymptoticRegularity

/-! ### 3. Weak Convergence of FBF Trajectories (Theorem 3.6) -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma tendsto_toWeakSpace_sub_of_tendsto_norm_zero {ι : Type*} {l : Filter ι}
    {u v : ι → H} {cBar : H}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) l (𝓝 (toWeakSpace ℝ H cBar)))
    (hdiff : Tendsto (fun i ↦ ‖u i - v i‖) l (𝓝 0)) :
    Tendsto (fun i ↦ toWeakSpace ℝ H (v i)) l (𝓝 (toWeakSpace ℝ H cBar)) := by
  have hdiff_vec : Tendsto (fun i ↦ v i - u i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_sub_rev] using hdiff
  have hdiff_weak : Tendsto (fun i ↦ toWeakSpace ℝ H (v i - u i)) l (𝓝 0) := by
    have hcont := (toWeakSpaceCLM ℝ H).continuous.tendsto (0 : H)
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, map_zero] using
      hcont.comp hdiff_vec
  have hsum : Tendsto (fun i ↦ toWeakSpace ℝ H (u i) + toWeakSpace ℝ H (v i - u i)) l
      (𝓝 (toWeakSpace ℝ H cBar + 0)) := hu.add hdiff_weak
  simpa only [← map_add, add_sub_cancel, add_zero] using hsum

omit [CompleteSpace H] in
private lemma tendsto_eval_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι}
    {u : ι → H} {cBar : H}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) l (𝓝 (toWeakSpace ℝ H cBar)))
    (f : StrongDual ℝ H) :
    Tendsto (fun i ↦ f (u i)) l (𝓝 (f cBar)) := by
  let f' : StrongDual ℝ (WeakSpace ℝ H) :=
    { toLinearMap := (f : H →ₗ[ℝ] ℝ).comp ((toWeakSpace ℝ H).symm : WeakSpace ℝ H →ₗ[ℝ] H)
      cont := WeakBilin.eval_continuous (topDualPairing ℝ H).flip f }
  exact (f'.continuous.tendsto (toWeakSpace ℝ H cBar)).comp hu

/-- Any weak sequential cluster point of $x(t)$ as $t \to +\infty$ belongs to
$S^{MVI(\mathcal{T}; h; \mathcal{C})}$. -/
theorem weakClusterPoint_mem_mviSolutionSet {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVIConvergenceAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x)
    {t : ℕ → ℝ} {cBar : H} (ht_top : Tendsto t atTop atTop)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H cBar))) :
    cBar ∈ mviSolutionSet T h C := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hLyap := hA.toLyapunov
  have hβ : 0 < β := hLyap.2.2.2.2.1
  have hres_zero : Tendsto (fun n ↦ ‖x (t n) - fbfAuxMap h T lam (x (t n))‖) atTop (𝓝 0) :=
    (tendsto_norm_sub_fbfAuxMap_zero hLyap hlam hlam_lt hx).comp ht_top
  have hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (fbfAuxMap h T lam (x (t n)))) atTop
      (𝓝 (toWeakSpace ℝ H cBar)) :=
    tendsto_toWeakSpace_sub_of_tendsto_norm_zero hx_weak hres_zero
  have hy_mem_C : ∀ n, fbfAuxMap h T lam (x (t n)) ∈ C :=
    fun n ↦ fbfAuxMap_mem hLyap hlam (x (t n))
  have hcBar_C : cBar ∈ C := by
    have hcl_weak : IsClosed (toWeakSpace ℝ H '' C) := by
      rw [← hLyap.2.1.closure_eq, hLyap.2.2.1.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem_cl : toWeakSpace ℝ H cBar ∈ closure (toWeakSpace ℝ H '' C) :=
      mem_closure_of_tendsto hy_weak (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hy_mem_C n))
    rw [hcl_weak.closure_eq] at hmem_cl
    obtain ⟨z, hzC, hz_eq⟩ := hmem_cl
    exact (toWeakSpace ℝ H).injective hz_eq ▸ hzC
  have hcBar_bot : h cBar ≠ ⊥ := hLyap.2.2.2.2.2.2.1.ne_bot cBar
  have hcBar_top : h cBar ≠ ⊤ := hLyap.2.2.2.2.2.2.2.2.2.2.1 cBar hcBar_C
  have hy_bdd : IsBounded (range fun n ↦ fbfAuxMap h T lam (x (t n))) :=
    hy_weak.isBounded_range_of_toWeakSpace
  obtain ⟨R_y, hR_y⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hminty : ∀ w ∈ C, 0 ≤ ⟪T w, w - cBar⟫_ℝ + ((h w).toReal - (h cBar).toReal) := by
    intro w hw
    have hw_top : h w ≠ ⊤ := hLyap.2.2.2.2.2.2.2.2.2.2.1 w hw
    by_contra! hlt
    set δ : ℝ := -(⟪T w, w - cBar⟫_ℝ + ((h w).toReal - (h cBar).toReal))
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_eq : (h cBar).toReal - (h w).toReal - ⟪T w, w - cBar⟫_ℝ = δ := by
      dsimp only [δ]; ring
    have hr_lt : (((h cBar).toReal - δ / 4 : ℝ) : EReal) < h cBar := by
      conv_rhs => rw [← EReal.coe_toReal hcBar_top hcBar_bot]
      rw [EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨ℓ, c₀, hminor, hℓ_eq⟩ := TauCeti.exists_affine_le_of_lt
      hLyap.2.2.2.2.2.2.2.1 hLyap.2.2.2.2.2.2.2.2.1 hLyap.2.2.2.2.2.2.1.ne_bot hr_lt
    have hℓ_gt : (h cBar).toReal - δ / 2 < ℓ cBar + c₀ := by linarith
    have hℓ_tend : Tendsto (fun n ↦ ℓ (fbfAuxMap h T lam (x (t n))) + c₀) atTop
        (𝓝 (ℓ cBar + c₀)) :=
      (tendsto_eval_of_tendsto_toWeakSpace hy_weak ℓ).add tendsto_const_nhds
    have hev_h : ∀ᶠ n in atTop,
        (h cBar).toReal - δ / 2 < (h (fbfAuxMap h T lam (x (t n)))).toReal := by
      filter_upwards [hℓ_tend.eventually (Ioi_mem_nhds hℓ_gt)] with n hn
      have hy_top_n := fbfAuxMap_ne_top hLyap hlam (x (t n))
      have hy_bot_n := fbfAuxMap_ne_bot hLyap lam (x (t n))
      have hle_n := hminor (fbfAuxMap h T lam (x (t n)))
      rw [← EReal.coe_toReal hy_top_n hy_bot_n, EReal.coe_le_coe_iff] at hle_n
      linarith
    have hT_tend : Tendsto (fun n ↦ ⟪T w, w - x (t n)⟫_ℝ) atTop (𝓝 ⟪T w, w - cBar⟫_ℝ) := by
      have hw_eval := tendsto_eval_of_tendsto_toWeakSpace hx_weak (innerSL ℝ (T w))
      have hrew : (fun n ↦ ⟪T w, w - x (t n)⟫_ℝ) =
          (fun n ↦ ⟪T w, w⟫_ℝ - (innerSL ℝ (T w)) (x (t n))) := by
        ext n; simp [inner_sub_right]
      rw [hrew]
      simpa [inner_sub_right] using tendsto_const_nhds.sub hw_eval
    have hev_inner : ∀ᶠ n in atTop,
        ⟪T w, w - x (t n)⟫_ℝ < ⟪T w, w - cBar⟫_ℝ + δ / 4 :=
      hT_tend.eventually (Iio_mem_nhds (by linarith))
    have hbound_w : ∀ n, ‖w - fbfAuxMap h T lam (x (t n))‖ ≤ ‖w‖ + R_y := fun n ↦
      (norm_sub_le _ _).trans (by
        have hle := add_le_add_right (hR_y _ (mem_range_self n)) ‖w‖
        linarith)
    have hterm1 : Tendsto (fun n ↦ ⟪fbfAuxMap h T lam (x (t n)) - x (t n),
        w - fbfAuxMap h T lam (x (t n))⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa only [zero_mul] using hres_zero.mul_const (‖w‖ + R_y))
      calc ‖⟪fbfAuxMap h T lam (x (t n)) - x (t n), w - fbfAuxMap h T lam (x (t n))⟫_ℝ‖
          ≤ ‖fbfAuxMap h T lam (x (t n)) - x (t n)‖ * ‖w - fbfAuxMap h T lam (x (t n))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖x (t n) - fbfAuxMap h T lam (x (t n))‖ * (‖w‖ + R_y) := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hbound_w n) (norm_nonneg _)
    have hterm3 : Tendsto (fun n ↦ ⟪T (x (t n)),
        x (t n) - fbfAuxMap h T lam (x (t n))⟫_ℝ) atTop (𝓝 0) := by
      have hT_bdd : ∃ M_T : ℝ, 0 ≤ M_T ∧ ∀ n, ‖T (x (t n))‖ ≤ M_T := by
        obtain ⟨R_x, hR_x⟩ := isBounded_iff_forall_norm_le.mp
          hx_weak.isBounded_range_of_toWeakSpace
        refine ⟨‖T 0‖ + β * max R_x 0, by positivity, fun n ↦ ?_⟩
        have hlip0 : ‖T (x (t n)) - T 0‖ ≤ β * ‖x (t n)‖ := by
          have h1 := hLyap.2.2.2.2.2.1.dist_le_mul (x (t n)) 0
          simpa [dist_eq_norm, Real.coe_toNNReal β hβ.le, sub_zero] using h1
        have hnorm_n : ‖x (t n)‖ ≤ max R_x 0 :=
          (hR_x _ (mem_range_self n)).trans (le_max_left _ _)
        have htri : ‖T (x (t n))‖ ≤ ‖T 0‖ + ‖T (x (t n)) - T 0‖ := by
          simpa [sub_add_cancel] using norm_add_le (T 0) (T (x (t n)) - T 0)
        nlinarith
      obtain ⟨M_T, hM_T, hT_le⟩ := hT_bdd
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa only [mul_zero] using hres_zero.const_mul M_T)
      calc ‖⟪T (x (t n)), x (t n) - fbfAuxMap h T lam (x (t n))⟫_ℝ‖
          ≤ ‖T (x (t n))‖ * ‖x (t n) - fbfAuxMap h T lam (x (t n))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ M_T * ‖x (t n) - fbfAuxMap h T lam (x (t n))‖ :=
            mul_le_mul_of_nonneg_right (hT_le n) (norm_nonneg _)
    have hev_t1 : ∀ᶠ n in atTop,
        ⟪fbfAuxMap h T lam (x (t n)) - x (t n), w - fbfAuxMap h T lam (x (t n))⟫_ℝ <
          (lam : ℝ) * (δ / 8) :=
      hterm1.eventually (Iio_mem_nhds (mul_pos hlam_pos (by linarith)))
    have hev_t3 : ∀ᶠ n in atTop,
        ⟪T (x (t n)), x (t n) - fbfAuxMap h T lam (x (t n))⟫_ℝ < δ / 8 :=
      hterm3.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨n, hn_h, hn_in, hn_t1, hn_t3⟩ :=
      (hev_h.and (hev_inner.and (hev_t1.and hev_t3))).exists
    set xn := x (t n)
    set yn := fbfAuxMap h T lam xn
    have hprox := inner_sub_proximalOp_le hLyap.2.2.2.2.2.2.1 hLyap.2.2.2.2.2.2.2.1
      hLyap.2.2.2.2.2.2.2.2.1 hlam (xn - (lam : ℝ) • T xn) hw_top
    change ⟪xn - (lam : ℝ) • T xn - yn, w - yn⟫_ℝ ≤
      (lam : ℝ) * ((h w).toReal - (h yn).toReal) at hprox
    have hmono_T : ⟪T xn, w - xn⟫_ℝ ≤ ⟪T w, w - xn⟫_ℝ := by
      have hm := hA.2.1 xn trivial w trivial
      rw [inner_sub_left] at hm
      have hneg1 : ⟪T xn, xn - w⟫_ℝ = -⟪T xn, w - xn⟫_ℝ := by
        rw [← inner_neg_right]; congr 1; abel
      have hneg2 : ⟪T w, xn - w⟫_ℝ = -⟪T w, w - xn⟫_ℝ := by
        rw [← inner_neg_right]; congr 1; abel
      linarith
    have hstep10 : (lam : ℝ) * ((h yn).toReal - (h w).toReal) ≤
        ⟪yn - xn, w - yn⟫_ℝ + (lam : ℝ) * ⟪T w, w - xn⟫_ℝ +
          (lam : ℝ) * ⟪T xn, xn - yn⟫_ℝ := by
      have hsplit_inner : ⟪xn - (lam : ℝ) • T xn - yn, w - yn⟫_ℝ =
          -⟪yn - xn, w - yn⟫_ℝ - (lam : ℝ) * ⟪T xn, w - xn⟫_ℝ -
            (lam : ℝ) * ⟪T xn, xn - yn⟫_ℝ := by
        have h1 : xn - (lam : ℝ) • T xn - yn = -(yn - xn) - (lam : ℝ) • T xn := by module
        have h2 : w - yn = (w - xn) + (xn - yn) := by abel
        rw [h1, inner_sub_left, inner_neg_left, real_inner_smul_left, h2, inner_add_right,
          inner_add_right]
        ring
      have hlam_mono : (lam : ℝ) * ⟪T xn, w - xn⟫_ℝ ≤ (lam : ℝ) * ⟪T w, w - xn⟫_ℝ :=
        mul_le_mul_of_nonneg_left hmono_T lam.coe_nonneg
      linarith
    have hcomb_contra : (lam : ℝ) * (δ / 2) < (lam : ℝ) * (δ / 2) := by
      have hlam_h : (lam : ℝ) * (δ / 2) <
          (lam : ℝ) * ((h yn).toReal - (h w).toReal - ⟪T w, w - cBar⟫_ℝ) :=
        mul_lt_mul_of_pos_left (by linarith [hn_h, hδ_eq]) hlam_pos
      have hlam_in : (lam : ℝ) * ⟪T w, w - xn⟫_ℝ < (lam : ℝ) * (⟪T w, w - cBar⟫_ℝ + δ / 4) :=
        mul_lt_mul_of_pos_left hn_in hlam_pos
      have hlam_t3 : (lam : ℝ) * ⟪T xn, xn - yn⟫_ℝ < (lam : ℝ) * (δ / 8) :=
        mul_lt_mul_of_pos_left hn_t3 hlam_pos
      ring_nf at hstep10 hn_t1 hlam_h hlam_in hlam_t3 ⊢
      linarith
    exact lt_irrefl _ hcomb_contra
  refine ⟨hcBar_C, hcBar_bot, hcBar_top, fun z hz _ _ ↦ ?_⟩
  have h_all : ∀ σ : ℝ, 0 < σ → σ < 1 →
      0 ≤ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal) := by
    intro σ hσ0 hσ1
    set yσ : H := σ • z + (1 - σ) • cBar
    have hyσ_C : yσ ∈ C :=
      hLyap.2.2.1 hz hcBar_C hσ0.le (sub_nonneg.mpr hσ1.le) (add_sub_cancel _ _)
    have hyσ_top : h yσ ≠ ⊤ := hLyap.2.2.2.2.2.2.2.2.2.2.1 yσ hyσ_C
    have hyσ_bot : h yσ ≠ ⊥ := hLyap.2.2.2.2.2.2.1.ne_bot yσ
    have hconv_on := TauCeti.convexOn_toReal hLyap.2.2.2.2.2.2.2.1 hLyap.2.2.2.2.2.2.1.ne_bot
    have hz_dom : z ∈ {u | h u ≠ ⊤} := hLyap.2.2.2.2.2.2.2.2.2.2.1 z hz
    have hcBar_dom : cBar ∈ {u | h u ≠ ⊤} := hcBar_top
    have hconv_ineq : (h yσ).toReal ≤ σ * (h z).toReal + (1 - σ) * (h cBar).toReal := by
      have := hconv_on.2 hz_dom hcBar_dom hσ0.le (sub_nonneg.mpr hσ1.le) (add_sub_cancel _ _)
      simpa only [smul_eq_mul, yσ] using this
    have hminty_yσ := hminty yσ hyσ_C
    have hyσ_sub : yσ - cBar = σ • (z - cBar) := by
      dsimp only [yσ]; module
    rw [hyσ_sub, inner_smul_right] at hminty_yσ
    have hmul_σ : 0 ≤ σ * (⟪T yσ, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul_σ hσ0
  have htend_σ : Tendsto (fun σ : ℝ ↦
      ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))
      (𝓝[>] 0) (𝓝 (⟪T cBar, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))) := by
    have hcurve : Continuous (fun σ : ℝ ↦ σ • z + (1 - σ) • cBar) :=
      (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
        continuous_const)
    have h0 : (0 : ℝ) • z + (1 - (0 : ℝ)) • cBar = cBar := by simp
    have hT_cont : ContinuousAt T ((0 : ℝ) • z + (1 - (0 : ℝ)) • cBar) := by
      simpa only [h0] using hLyap.2.2.2.2.2.1.continuous.continuousAt (x := cBar)
    have hcomp : ContinuousAt (fun σ : ℝ ↦ T (σ • z + (1 - σ) • cBar)) (0 : ℝ) :=
      ContinuousAt.comp hT_cont hcurve.continuousAt
    have hinner_cont : ContinuousAt
        (fun σ : ℝ ↦ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ) (0 : ℝ) :=
      hcomp.inner continuousAt_const
    have hsum_cont : ContinuousAt
        (fun σ : ℝ ↦ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))
        (0 : ℝ) :=
      hinner_cont.add continuousAt_const
    simpa only [h0] using hsum_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_σ : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      0 ≤ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with σ hσ0 hσ1
    exact h_all σ hσ0 hσ1
  exact ge_of_tendsto htend_σ hev_σ

/-- Theorem 3.6 (Weak convergence of FBF trajectories): Under standing Assumptions 3.1
(`HasMVIConvergenceAssumptions`) and $0 < \lambda < \frac{1}{1 + \beta^2}$, there exists a point
$\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$ such that both trajectories $x(t)$ and
$y(t) = \mathrm{prox}_{\lambda h}(x(t) - \lambda \mathcal{T}x(t))$ converge weakly to $\bar{c}$
as $t \to +\infty$. -/
theorem exists_mem_mviSolutionSet_tendsto_toWeakSpace {C : Set H} {h : H → EReal} {T : H → H}
    {β : ℝ} (hA : HasMVIConvergenceAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∃ cBar ∈ mviSolutionSet T h C,
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H cBar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (fbfAuxMap h T lam (x t))) atTop
        (𝓝 (toWeakSpace ℝ H cBar)) := by
  have hLyap := hA.toLyapunov
  obtain ⟨cBar, hcBar, hx_weak⟩ := tendsto_toWeakSpace_of_opial hLyap.2.2.2.1
    (fun xBar hxBar ↦ exists_tendsto_norm_sub hLyap hlam hlam_lt hxBar hx)
    (fun t z ht hz ↦ weakClusterPoint_mem_mviSolutionSet hA hlam hlam_lt hx ht hz)
  have hres_zero := tendsto_norm_sub_fbfAuxMap_zero hLyap hlam hlam_lt hx
  have hy_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (fbfAuxMap h T lam (x t))) atTop
      (𝓝 (toWeakSpace ℝ H cBar)) :=
    tendsto_toWeakSpace_sub_of_tendsto_norm_zero hx_weak hres_zero
  exact ⟨cBar, hcBar, hx_weak, hy_weak⟩

end WeakConvergence

end Papers.arxiv_2511_18638
