module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashvi Srivastava, Justin Eilertsen,
   Victoria Booth, Santiago Schnell, "Accuracy versus Predominance: Reassessing the validity of
   the quasi-steady-state approximation", arXiv:2501.06406 (v2),
   https://arxiv.org/abs/2501.06406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06406.Defs
public import Papers.arxiv_2501_06406.PhasePlaneDynamics
public import Papers.arxiv_2501_06406.StandardQSSATrapping
public import PaperLib.Analysis.ODE.Antifunnel
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Slow-Product Trapping Region $\Gamma_{SP}$, Theorems 3--4, and Predominance Analysis

Formalization of Section 5, Section 5.1, Appendix C, Appendix D, and Figures 4--6 parameter
witnesses in
Srivastava, Eilertsen, Booth, and Schnell, *"Accuracy versus Predominance: Reassessing the
validity of the quasi-steady-state approximation"* (`arXiv:2501.06406v2`,
`arXiv:2501.06406`).

## Main declarations

1. **Slow-product curve ordering & substitution**: `gammaSP_zero`, `sStar_pos_iff`,
   `sStar_nonpos_iff`, `gammaSP_sub_gammaC_eq`, `gammaC_lt_gammaSP_iff`, `gammaC_le_gammaSP_iff`,
   `gammaSP_at_sStar`, `gammaSP_lt_gammaC_of_le_vanSlyke`, `gammaSP_le_gammaC_of_le_vanSlyke`,
   `gammaImproved_sub_gammaSP_eq`, `gammaSP_lt_gammaImproved`, `gammaSP_lt_gammaS`,
   `tendsto_gammaImproved_sub_gammaSP_atTop`, `gammaSP_pos_iff`, `gammaSP_neg_iff`,
   `mmDs_on_gammaSP`, `spQSSARate_neg`, `mmDs_on_gammaSP_neg`, `mmDc_on_gammaSP`.
2. **Appendix C derivative, quartic criterion, and strong inwardness**: `hasDerivAt_gammaSP`,
   `contDiffOn_gammaSP`, `appendixC_quartic_pos_of_lt_eight`, `appendixC_quartic_eq_eight`,
   `appendixC_quartic_factorization`, `appendixC_quartic_neg_witness_of_gt_eight`,
   `gammaSP_inward_eq`, `gammaSP_inward_gt_zero`, `gammaSP_inward_nonneg_of_le_eight`,
   `gammaSP_inward_neg_witness_of_gt_eight`, `gammaSP_deriv_mul_add_pos`.
3. **Appendix D origin slope inequality**: `gammaSP_deriv_zero`,
   `gammaSP_deriv_zero_lt_slowSlope`, `gammaC_deriv_zero`,
   `gammaSP_deriv_zero_sub_gammaC_deriv_zero`.
4. **Positive invariance of $\Gamma_{SP}$, Theorem 3 disproof & repairs**:
   `isPositivelyInvariant_regionGammaSP`, `thm3_counterexample_witness`,
   `thm3_unconditional_crossing_disproof`, `thm3_hypotheses_nonvacuous`,
   `thm3_crossing_gammaSP_of_gammaSP_pos`, `thm3_eventual_trapping_gammaSP`,
   `thm3_crossing_gammaSP_of_vanSlyke_lt`.
5. **Theorem 4, slow manifold localization, Section 5.1 predominance, and Figures 4--6**:
   `gammaSP_strongUpperFence`, `isNarrowingAntifunnel_gammaSP`,
   `existsUnique_slowManifold_gammaSP_Ici`, `existsUnique_slowManifold_gammaSP_Ioi`,
   `slowManifold_gammaSP_eq_gamma0`, `thm_slowproduct_slowManifold`,
   `slowManifold_mem_max_gammaC_gammaSP`, `predominance_rate_chain_of_mem_regionGammaSP`,
   `predominance_rate_chain_traj`, `origin_slope_error_comparison`, `fig4_parameters_witness`,
   `fig5_parameters_witness`, `fig6_parameters_witness`.

## Source correspondence

- `sm145_6-preprint.tex`: `\label{sec:trapping_spQSS}` (`L924-1097`), `\label{sec:revisiting_RS}`
  (`L1100-1132`), `\label{sec:appendix_trapping2}` (`L1289-1356`), and
  `\label{sec:appendix_crossing_slowproduct}` (`L1358-1406`).

## Formalization Notes

- `sm145_6-preprint.tex` (`arXiv:2501.06406v2`, Theorem 3 / `\label{thm:trapping_slowproduct}`,
  `L1007-1013`): asserts a finite crossing time $t_{\mathrm{cross\_sp}} > 0$ from `(s₀, 0)`
  whenever $e_0 < 8 K_S$. For $e_0 < K$ and $\gamma_{SP}(s_0) \le 0$ (e.g. `(1, 1, 10, 1, 1)`),
  the trajectory starts in $\Gamma_{SP}$ and satisfies $\gamma_{SP}(s(t)) < 0 < c(t)$ for all
  $t > 0$, never crossing $\gamma_{SP}$ (`thm3_unconditional_crossing_disproof`). Trapping holds
  unconditionally (`thm3_eventual_trapping_gammaSP`), and crossing holds when
  $\gamma_{SP}(s_0) > 0$ (`thm3_crossing_gammaSP_of_gammaSP_pos`).
- `sm145_6-preprint.tex` (`L1363`): Appendix D assumes $k_2 < k_1 e_0$ for $\gamma_{SP}'(0) < m$,
  whereas `gammaSP_deriv_zero_lt_slowSlope` holds unconditionally for all
  $k_1, k_{-1}, k_2, e_0 > 0$.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Filter Real Set
open scoped Topology

/-! ## 1. Slow-Product Curve Relations, Ordering, and Substitution Identities -/

/-- Value $\gamma_{SP}(0) = 0$. -/
theorem gammaSP_zero (k₁ km₁ k₂ e₀ : ℝ) : gammaSP k₁ km₁ k₂ e₀ 0 = 0 := by simp

/-- Positivity equivalence $s^* > 0 \iff K < e_0$ (`\eqref{eq:sp_intersection}`). -/
theorem sStar_pos_iff {k₁ km₁ k₂ e₀ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    0 < sStar k₁ km₁ k₂ e₀ ↔ vanSlykeConst k₁ k₂ < e₀ := by
  rw [sStar_def, mul_pos_iff_of_pos_left (div_pos hkm₁ hk₂), sub_pos]

/-- Nonpositivity equivalence $s^* \le 0 \iff e_0 \le K$. -/
theorem sStar_nonpos_iff {k₁ km₁ k₂ e₀ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    sStar k₁ km₁ k₂ e₀ ≤ 0 ↔ e₀ ≤ vanSlykeConst k₁ k₂ := by
  rw [← not_lt, sStar_pos_iff hkm₁ hk₂, not_lt]

/-- Exact difference identity $\gamma_{SP}(s) - \gamma_c(s)$ factored around $s^* - s$. -/
theorem gammaSP_sub_gammaC_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 ≤ s) :
    gammaSP k₁ km₁ k₂ e₀ s - gammaC k₁ km₁ k₂ e₀ s =
      vanSlykeConst k₁ k₂ ^ 2 * e₀ * s * (sStar k₁ km₁ k₂ e₀ - s) /
        ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
          (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) := by
  rw [gammaSP_apply, gammaC_apply, kmConst_def, sStar_def, vanSlykeConst_def, ksConst_def]
  field_simp [hk₁.ne', hk₂.ne', show km₁ / k₁ + s ≠ 0 by positivity,
    show (km₁ + k₂) / k₁ + s ≠ 0 by positivity,
    show km₁ / k₁ * e₀ + (km₁ / k₁ + s) ^ 2 ≠ 0 by positivity]; ring

/-- Strict ordering $\gamma_c(s) < \gamma_{SP}(s) \iff s < s^*$ for $s > 0$ and $e_0 > 0$. -/
theorem gammaC_lt_gammaSP_iff {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaC k₁ km₁ k₂ e₀ s < gammaSP k₁ km₁ k₂ e₀ s ↔ s < sStar k₁ km₁ k₂ e₀ := by
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  rw [← sub_pos, gammaSP_sub_gammaC_eq hk₁ hkm₁ hk₂ he₀.le hs.le,
    div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Non-strict ordering $\gamma_c(s) \le \gamma_{SP}(s) \iff s \le s^*$ for $s > 0$ and
$e_0 > 0$. -/
theorem gammaC_le_gammaSP_iff {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaC k₁ km₁ k₂ e₀ s ≤ gammaSP k₁ km₁ k₂ e₀ s ↔ s ≤ sStar k₁ km₁ k₂ e₀ := by
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  rw [← sub_nonneg, gammaSP_sub_gammaC_eq hk₁ hkm₁ hk₂ he₀.le hs.le,
    le_div_iff₀ (by positivity), zero_mul, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- Intersection equality $\gamma_{SP}(s^*) = \gamma_c(s^*)$ when $s^* \ge 0$. -/
theorem gammaSP_at_sStar {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀)
    (hs : 0 ≤ sStar k₁ km₁ k₂ e₀) :
    gammaSP k₁ km₁ k₂ e₀ (sStar k₁ km₁ k₂ e₀) = gammaC k₁ km₁ k₂ e₀ (sStar k₁ km₁ k₂ e₀) := by
  rw [← sub_eq_zero, gammaSP_sub_gammaC_eq hk₁ hkm₁ hk₂ he₀ hs, sub_self, mul_zero, zero_div]

/-- When $e_0 \le K$ ($s^* \le 0$), $\gamma_{SP}(s) < \gamma_c(s)$ for all $s > 0$. -/
theorem gammaSP_lt_gammaC_of_le_vanSlyke {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hle : e₀ ≤ vanSlykeConst k₁ k₂) (hs : 0 < s) :
    gammaSP k₁ km₁ k₂ e₀ s < gammaC k₁ km₁ k₂ e₀ s := by
  rw [← not_le, gammaC_le_gammaSP_iff hk₁ hkm₁ hk₂ he₀ hs]
  linarith [(sStar_nonpos_iff hkm₁ hk₂).mpr hle]

/-- When $e_0 \le K$, $\gamma_{SP}(s) \le \gamma_c(s)$ for all $s \ge 0$. -/
theorem gammaSP_le_gammaC_of_le_vanSlyke {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hle : e₀ ≤ vanSlykeConst k₁ k₂) (hs : 0 ≤ s) :
    gammaSP k₁ km₁ k₂ e₀ s ≤ gammaC k₁ km₁ k₂ e₀ s :=
  hs.eq_or_lt.elim (fun h ↦ by subst h; simp)
    fun h ↦ (gammaSP_lt_gammaC_of_le_vanSlyke hk₁ hkm₁ hk₂ he₀ hle h).le

/-- Exact difference identity $\gamma(s) - \gamma_{SP}(s)$. -/
theorem gammaImproved_sub_gammaSP_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 ≤ s) :
    gammaImproved k₁ km₁ k₂ e₀ s - gammaSP k₁ km₁ k₂ e₀ s =
      vanSlykeConst k₁ k₂ ^ 2 * e₀ * s *
          (e₀ * s + (ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s)) /
        ((ksConst k₁ km₁ + s) * (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) *
          (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) := by
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [gammaImproved_apply, gammaSP_apply]; field_simp [show ksConst k₁ km₁ + s ≠ 0 by linarith,
    show ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0 by positivity,
    show kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0 by positivity]
  rw [kmConst_eq_add]; ring

/-- Strict ordering $\gamma_{SP}(s) < \gamma(s)$ for all $s > 0$ and $e_0 > 0$. -/
theorem gammaSP_lt_gammaImproved {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaSP k₁ km₁ k₂ e₀ s < gammaImproved k₁ km₁ k₂ e₀ s := by
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  rw [← sub_pos, gammaImproved_sub_gammaSP_eq hk₁ hkm₁ hk₂ he₀.le hs.le]; positivity

/-- Strict ordering $\gamma_{SP}(s) < \gamma_s(s)$ for all $s > 0$ and $e_0 > 0$. -/
theorem gammaSP_lt_gammaS {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaSP k₁ km₁ k₂ e₀ s < gammaS k₁ km₁ e₀ s :=
  (gammaSP_lt_gammaImproved hk₁ hkm₁ hk₂ he₀ hs).trans
    (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).2

/-- Vanishing vertical width $|\gamma(s) - \gamma_{SP}(s)| \to 0$ as $s \to \infty$. -/
theorem tendsto_gammaImproved_sub_gammaSP_atTop {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) :
    Tendsto (fun s ↦ |gammaImproved k₁ km₁ k₂ e₀ s - gammaSP k₁ km₁ k₂ e₀ s|) atTop (𝓝 0) := by
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  let C : ℝ :=
    vanSlykeConst k₁ k₂ ^ 2 * e₀ * (e₀ / kmConst k₁ km₁ k₂ + 1) / kmConst k₁ km₁ k₂
  have htop : Tendsto (fun s : ℝ ↦ C * s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [gammaImproved_sub_gammaSP_eq hk₁ hkm₁ hk₂ he₀ hs.le, abs_of_nonneg (by positivity)]
  set u := ksConst k₁ km₁ + s; set v := kmConst k₁ km₁ k₂ + s
  have hu : 0 < u := add_pos hks hs; have hv : 0 < v := add_pos hkm hs
  have hsuv : s * kmConst k₁ km₁ k₂ ≤ u * v := by
    dsimp only [u, v]; nlinarith [hks.le, hkm.le, hs.le]
  have he₀s : e₀ * s ≤ e₀ / kmConst k₁ km₁ k₂ * (u * v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hkm]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsuv he₀
  have hnum : vanSlykeConst k₁ k₂ ^ 2 * e₀ * s * (e₀ * s + u * v) ≤
      vanSlykeConst k₁ k₂ ^ 2 * e₀ * s * ((e₀ / kmConst k₁ km₁ k₂ + 1) * (u * v)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hden : u * s ^ 2 * (kmConst k₁ km₁ k₂ * v) ≤
      u * (ksConst k₁ km₁ * e₀ + u ^ 2) * (kmConst k₁ km₁ k₂ * e₀ + v ^ 2) := by
    have h1 : s ^ 2 ≤ ksConst k₁ km₁ * e₀ + u ^ 2 := by
      dsimp only [u]; nlinarith [hks.le, he₀, hs.le]
    have h2 : kmConst k₁ km₁ k₂ * v ≤ kmConst k₁ km₁ k₂ * e₀ + v ^ 2 := by
      dsimp only [v]; nlinarith [hkm.le, he₀, hs.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hu.le) h2 (by positivity) (by positivity)
  calc vanSlykeConst k₁ k₂ ^ 2 * e₀ * s * (e₀ * s + u * v) /
        (u * (ksConst k₁ km₁ * e₀ + u ^ 2) * (kmConst k₁ km₁ k₂ * e₀ + v ^ 2))
      ≤ vanSlykeConst k₁ k₂ ^ 2 * e₀ * s * ((e₀ / kmConst k₁ km₁ k₂ + 1) * (u * v)) /
          (u * s ^ 2 * (kmConst k₁ km₁ k₂ * v)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = C * s⁻¹ := by
        dsimp only [C]; field_simp [hkm.ne', hs.ne', hu.ne', hv.ne']

private lemma gammaSP_eq_div {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaSP k₁ km₁ k₂ e₀ s =
      e₀ * s * (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 -
          vanSlykeConst k₁ k₂ * (ksConst k₁ km₁ + s)) /
        ((ksConst k₁ km₁ + s) * (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) := by
  have hks := ksConst_pos hk₁ hkm₁; rw [gammaSP_apply]
  field_simp [show ksConst k₁ km₁ + s ≠ 0 by linarith,
    show ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0 by positivity]

/-- Positivity characterization for $\gamma_{SP}(s)$ when $s > 0$ and $e_0 > 0$. -/
theorem gammaSP_pos_iff {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs : 0 < s) :
    0 < gammaSP k₁ km₁ k₂ e₀ s ↔
      vanSlykeConst k₁ k₂ * (ksConst k₁ km₁ + s) <
        ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 := by
  have hks := ksConst_pos hk₁ hkm₁
  rw [gammaSP_eq_div hk₁ hkm₁ he₀ hs, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Negativity characterization for $\gamma_{SP}(s)$ when $s > 0$ and $e_0 > 0$. -/
theorem gammaSP_neg_iff {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaSP k₁ km₁ k₂ e₀ s < 0 ↔
      ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 <
        vanSlykeConst k₁ k₂ * (ksConst k₁ km₁ + s) := by
  have hks := ksConst_pos hk₁ hkm₁
  rw [gammaSP_eq_div hk₁ hkm₁ he₀ hs, div_lt_iff₀ (by positivity), zero_mul]
  exact ⟨fun h ↦ by linarith [neg_of_mul_neg_right h (show 0 ≤ e₀ * s by positivity)],
    fun h ↦ mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩

/-- Exact substitution identity $\dot{s}(s, \gamma_{SP}(s)) = \mathrm{spQSSARate}(s)$ in
Appendix C. -/
theorem mmDs_on_gammaSP {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0) :
    mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) = spQSSARate k₁ km₁ k₂ e₀ s := by
  rw [mmDs_eq_ks hk₁, gammaSP_apply, spQSSARate_apply, vanSlykeConst_def]
  field_simp [hk₁, hks]; ring

/-- Strict negativity of `spQSSARate` for positive parameters and $s > 0$. -/
theorem spQSSARate_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    spQSSARate k₁ km₁ k₂ e₀ s < 0 := by
  have hks := ksConst_pos hk₁ hkm₁; rw [spQSSARate_apply, neg_div]
  exact neg_lt_zero.mpr (div_pos (by positivity) (by positivity))

/-- Strict negativity of $\dot{s}(s, \gamma_{SP}(s))$ for positive parameters and $s > 0$. -/
theorem mmDs_on_gammaSP_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) < 0 := by
  have hks := ksConst_pos hk₁ hkm₁; rw [mmDs_on_gammaSP hk₁.ne' (by linarith)]
  exact spQSSARate_neg hk₁ hkm₁ hk₂ he₀ hs

/-- Exact substitution identity for $\dot{c}(s, \gamma_{SP}(s))$ in Appendix C. -/
theorem mmDc_on_gammaSP {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) =
      -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) +
        k₂ * e₀ * (kmConst k₁ km₁ k₂ + s) * s /
          (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by
  rw [mmDc_eq_km hk₁, gammaSP_apply, kmConst_eq_add k₁ km₁ k₂, vanSlykeConst_def]
  field_simp [hk₁, hks]; ring

/-! ## 2. Appendix C: Derivative, Quartic Criterion `e₀ < 8 K_S`, and Strong Inwardness -/

/-- Exact derivative of the slow-product QSS curve $\gamma_{SP}(s)$ matching Appendix C. -/
theorem hasDerivAt_gammaSP {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0) :
    let D := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2
    HasDerivAt (gammaSP k₁ km₁ k₂ e₀)
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 - k₂ * e₀ / (k₁ * D) +
        2 * k₂ * e₀ * (ksConst k₁ km₁ + s) * s / (k₁ * D ^ 2)) s := by
  intro D
  have h1 : HasDerivAt (fun x ↦ e₀ * x / (ksConst k₁ km₁ + x))
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) s := by
    simpa only [gammaS_def] using hasDerivAt_gammaS (k₁ := k₁) (km₁ := km₁) (e₀ := e₀) hks
  have hnum : HasDerivAt (fun x ↦ vanSlykeConst k₁ k₂ * e₀ * x) (vanSlykeConst k₁ k₂ * e₀) s := by
    simpa using (hasDerivAt_id s).const_mul (vanSlykeConst k₁ k₂ * e₀)
  have hD_d : HasDerivAt (fun x ↦ ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + x) ^ 2)
      (2 * (ksConst k₁ km₁ + s)) s :=
    ((((hasDerivAt_id s).const_add _).pow 2).const_add _).congr_deriv (by dsimp; ring)
  rw [gammaSP_def]; refine (h1.sub (hnum.div hD_d hD)).congr_deriv ?_
  rw [vanSlykeConst_def]
  set D' : ℝ := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2
  have hD' : D' ≠ 0 := hD
  change ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 -
      ((k₂ / k₁) * e₀ * D' - (k₂ / k₁) * e₀ * s * (2 * (ksConst k₁ km₁ + s))) / D' ^ 2 =
    ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 - k₂ * e₀ / (k₁ * D') +
      2 * k₂ * e₀ * (ksConst k₁ km₁ + s) * s / (k₁ * D' ^ 2)
  field_simp [hk₁, hks, hD']; ring

/-- Smoothness (`ContDiffOn ℝ 1`) of `gammaSP` on `[0, ∞)`. -/
theorem contDiffOn_gammaSP {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 ≤ e₀) :
    ContDiffOn ℝ 1 (gammaSP k₁ km₁ k₂ e₀) (Ici 0) := by
  have hks := ksConst_pos hk₁ hkm₁; rw [gammaSP_def]
  exact ((contDiff_const.mul contDiff_id).contDiffOn.div (contDiff_const.add contDiff_id).contDiffOn
    fun s hs ↦ by dsimp; linarith [mem_Ici.mp hs]).sub
    ((contDiff_const.mul contDiff_id).contDiffOn.div
      (contDiff_const.add ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
      fun s hs ↦ by have : 0 ≤ s := mem_Ici.mp hs; dsimp; positivity)

/-- Appendix C quartic positivity for $0 < \eta < 8$:
$\eta^2 x^4 - \eta^2 x^3 + \eta x + 1 > 0$ for all $x \in \mathbb{R}$. -/
theorem appendixC_quartic_pos_of_lt_eight {η : ℝ} (hη₀ : 0 < η) (hη₈ : η < 8) (x : ℝ) :
    0 < η ^ 2 * x ^ 4 - η ^ 2 * x ^ 3 + η * x + 1 := by
  rw [show η ^ 2 * x ^ 4 - η ^ 2 * x ^ 3 + η * x + 1 =
    (η * x ^ 2 - η * x / 2 - 1) ^ 2 + (η * (8 - η) / 4) * x ^ 2 by ring]
  exact (eq_or_ne x 0).elim (fun hx ↦ by subst hx; norm_num) fun hx ↦ add_pos_of_nonneg_of_pos
    (sq_nonneg _)
    (mul_pos (div_pos (mul_pos hη₀ (by linarith)) (by norm_num)) (sq_pos_of_ne_zero hx))

/-- Appendix C critical case $\eta = 8$: the quartic is a perfect square vanishing on $(0, 1)$. -/
theorem appendixC_quartic_eq_eight :
    (∀ x : ℝ, 64 * x ^ 4 - 64 * x ^ 3 + 8 * x + 1 = (8 * x ^ 2 - 4 * x - 1) ^ 2) ∧
      ∃ x ∈ Ioo (0 : ℝ) 1, 64 * x ^ 4 - 64 * x ^ 3 + 8 * x + 1 = 0 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h2 : Real.sqrt 3 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun _ ↦ by ring, (1 + Real.sqrt 3) / 4, ⟨by linarith, by linarith⟩, ?_⟩
  set x := (1 + Real.sqrt 3) / 4
  rw [show 64 * x ^ 4 - 64 * x ^ 3 + 8 * x + 1 = (8 * x ^ 2 - 4 * x - 1) ^ 2 by ring,
    show 8 * x ^ 2 - 4 * x - 1 = 0 by dsimp only [x]; ring_nf; linarith, sq, mul_zero]

/-- Appendix C quartic factorization for $\eta > 8$. -/
theorem appendixC_quartic_factorization {η : ℝ} (hη : 8 < η) (x : ℝ) :
    let r := Real.sqrt ((η - 8) / η)
    let ηPlus := -1 / 2 + r / 2
    let ηMinus := -1 / 2 - r / 2
    x ^ 4 - x ^ 3 + x / η + 1 / η ^ 2 =
      (x ^ 2 + ηPlus * x - 1 / η) * (x ^ 2 + ηMinus * x - 1 / η) := by
  intro r ηPlus ηMinus; have hη_pos : 0 < η := by linarith
  rw [show (x ^ 2 + ηPlus * x - 1 / η) * (x ^ 2 + ηMinus * x - 1 / η) =
      (x ^ 2 - x / 2 - 1 / η) ^ 2 - (r ^ 2 / 4) * x ^ 2 by dsimp only [ηPlus, ηMinus]; ring,
    show r ^ 2 = (η - 8) / η from Real.sq_sqrt (div_nonneg (by linarith) hη_pos.le)]
  field_simp [hη_pos.ne']; ring

/-- Sharpness witness for $\eta > 8$: the Appendix C quartic takes strictly negative values on
$(0, 1)$. -/
theorem appendixC_quartic_neg_witness_of_gt_eight {η : ℝ} (hη : 8 < η) :
    ∃ x ∈ Ioo (0 : ℝ) 1, η ^ 2 * x ^ 4 - η ^ 2 * x ^ 3 + η * x + 1 < 0 := by
  obtain ⟨_, x₀, hx₀_mem, hx₀_zero⟩ := appendixC_quartic_eq_eight
  refine ⟨x₀, hx₀_mem, ?_⟩
  rw [show η ^ 2 * x₀ ^ 4 - η ^ 2 * x₀ ^ 3 + η * x₀ + 1 =
    (η ^ 2 / 64) * (64 * x₀ ^ 4 - 64 * x₀ ^ 3 + 8 * x₀ + 1) +
      (1 - η ^ 2 / 64) + η * x₀ * (1 - η / 8) by ring, hx₀_zero, mul_zero, zero_add]
  nlinarith [mul_pos (show 0 < η by linarith) hx₀_mem.1]

/-- Exact Appendix C inwardness identity for
$\dot{c}(s, \gamma_{SP}(s)) - \gamma_{SP}'(s) \dot{s}(s, \gamma_{SP}(s))$. -/
theorem gammaSP_inward_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0) :
    let D := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2
    mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) -
        deriv (gammaSP k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) =
      (k₂ ^ 2 * e₀ * s / (k₁ * D ^ 3)) *
        ((ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 -
          ksConst k₁ km₁ * e₀ ^ 2 * s) := by
  intro D
  rw [mmDc_on_gammaSP hk₁ hks, mmDs_on_gammaSP hk₁ hks, spQSSARate_apply,
    (hasDerivAt_gammaSP hk₁ hks hD).deriv, kmConst_eq_add k₁ km₁ k₂, vanSlykeConst_def]
  set D' : ℝ := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2
  have hD' : D' ≠ 0 := hD
  change -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) +
      k₂ * e₀ * (ksConst k₁ km₁ + k₂ / k₁ + s) * s / D' -
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 - k₂ * e₀ / (k₁ * D') +
        2 * k₂ * e₀ * (ksConst k₁ km₁ + s) * s / (k₁ * D' ^ 2)) *
        (-(k₂ * e₀ * s * (ksConst k₁ km₁ + s)) / D') =
    (k₂ ^ 2 * e₀ * s / (k₁ * D' ^ 3)) *
      ((ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 - ksConst k₁ km₁ * e₀ ^ 2 * s)
  field_simp [hk₁, hks, hD']; dsimp only [D']; ring

private lemma appendixC_poly_pos_of_lt_eight {k₁ km₁ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hlt : e₀ < 8 * ksConst k₁ km₁)
    (hs : 0 ≤ s) :
    0 < (ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 -
      ksConst k₁ km₁ * e₀ ^ 2 * s := by
  have hks := ksConst_pos hk₁ hkm₁
  rcases eq_or_lt_of_le hs with rfl | _
  · simp only [add_zero, mul_zero, sub_zero]; positivity
  · set η := e₀ / ksConst k₁ km₁; set u := ksConst k₁ km₁ + s; set x := ksConst k₁ km₁ / u
    have hu : 0 < u := by dsimp [u]; linarith
    rw [show (ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 -
          ksConst k₁ km₁ * e₀ ^ 2 * s = u ^ 4 * (η ^ 2 * x ^ 4 - η ^ 2 * x ^ 3 + η * x + 1) by
      dsimp only [η, x, u]; field_simp [hks.ne', hu.ne']; ring]
    exact mul_pos (pow_pos hu 4)
      (appendixC_quartic_pos_of_lt_eight (div_pos he₀ hks) ((div_lt_iff₀ hks).mpr hlt) x)

/-- Strict inwardness `\eqref{eq:ineq1_SP}` along $\gamma_{SP}$ for $s > 0$ when
$e_0 < 8 K_S$. -/
theorem gammaSP_inward_gt_zero {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (hs : 0 < s) :
    0 < mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) -
      deriv (gammaSP k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) := by
  have hks := ksConst_pos hk₁ hkm₁; rw [gammaSP_inward_eq hk₁.ne' (by linarith) (by positivity)]
  exact mul_pos (by positivity) (appendixC_poly_pos_of_lt_eight hk₁ hkm₁ he₀ hlt hs.le)

/-- Nonnegative inwardness along $\gamma_{SP}$ in the critical range $e_0 \le 8 K_S$ for
$s \ge 0$. -/
theorem gammaSP_inward_nonneg_of_le_eight {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hle : e₀ ≤ 8 * ksConst k₁ km₁) (hs : 0 ≤ s) :
    0 ≤ mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) -
      deriv (gammaSP k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) := by
  have hks := ksConst_pos hk₁ hkm₁; rw [gammaSP_inward_eq hk₁.ne' (by linarith) (by positivity)]
  refine mul_nonneg (by positivity) ?_
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [show (ksConst k₁ km₁ + s) ^ 4 + 8 * ksConst k₁ km₁ * (ksConst k₁ km₁ + s) ^ 3 -
        ksConst k₁ km₁ * (8 * ksConst k₁ km₁) ^ 2 * s =
      ((ksConst k₁ km₁ + s) ^ 2 + 4 * ksConst k₁ km₁ * (ksConst k₁ km₁ + s) -
        8 * ksConst k₁ km₁ ^ 2) ^ 2 by ring]; exact sq_nonneg _
  · exact (appendixC_poly_pos_of_lt_eight hk₁ hkm₁ he₀ hlt hs).le

/-- Sharpness of $e_0 < 8 K_S$: whenever $e_0 > 8 K_S$, inwardness along $\gamma_{SP}$ fails
(becomes strictly negative) at some $s > 0$. -/
theorem gammaSP_inward_neg_witness_of_gt_eight {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hgt : 8 * ksConst k₁ km₁ < e₀) :
    ∃ s > 0, mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) -
      deriv (gammaSP k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) < 0 := by
  have hks := ksConst_pos hk₁ hkm₁; set η := e₀ / ksConst k₁ km₁
  obtain ⟨x, hx_mem, hq_neg⟩ :=
    appendixC_quartic_neg_witness_of_gt_eight ((lt_div_iff₀ hks).mpr hgt)
  let s := ksConst k₁ km₁ * (1 / x - 1)
  have hs_pos : 0 < s := mul_pos hks (sub_pos.mpr ((one_lt_div hx_mem.1).mpr hx_mem.2))
  refine ⟨s, hs_pos, ?_⟩
  rw [gammaSP_inward_eq hk₁.ne' (by linarith : ksConst k₁ km₁ + s ≠ 0) (by positivity),
    show (ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 - ksConst k₁ km₁ * e₀ ^ 2 * s =
        (ksConst k₁ km₁ + s) ^ 4 * (η ^ 2 * x ^ 4 - η ^ 2 * x ^ 3 + η * x + 1) by
      dsimp only [s, η]; field_simp [hx_mem.1.ne', hks.ne']; ring]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (pow_pos (by linarith) 4) hq_neg)

/-- Unconditional positivity of $\gamma_{SP}'(s)(K_S + s) + (K_M + s)$ for $s \ge 0$ when
$e_0 < 8 K_S$, ensuring barrier derivative monotonicity below $c = \gamma_{SP}(s)$. -/
theorem gammaSP_deriv_mul_add_pos {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (hs : 0 ≤ s) :
    0 < deriv (gammaSP k₁ km₁ k₂ e₀) s * (ksConst k₁ km₁ + s) + (kmConst k₁ km₁ k₂ + s) := by
  have hks := ksConst_pos hk₁ hkm₁; have hK := vanSlykeConst_pos hk₁ hk₂
  have hKs : 0 < ksConst k₁ km₁ + s := by linarith
  set D := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2; have hD : 0 < D := by positivity
  rw [(hasDerivAt_gammaSP hk₁.ne' hKs.ne' hD.ne').deriv,
    show (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 - k₂ * e₀ / (k₁ * D) +
          2 * k₂ * e₀ * (ksConst k₁ km₁ + s) * s / (k₁ * D ^ 2)) * (ksConst k₁ km₁ + s) +
        (kmConst k₁ km₁ k₂ + s) =
      ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) + (ksConst k₁ km₁ + s) +
        vanSlykeConst k₁ k₂ / D ^ 2 *
          ((ksConst k₁ km₁ + s) ^ 4 + e₀ * (ksConst k₁ km₁ + s) ^ 3 -
            ksConst k₁ km₁ * e₀ ^ 2 * s) by
      rw [kmConst_eq_add k₁ km₁ k₂, vanSlykeConst_def]
      dsimp only [D]; field_simp [hk₁.ne', hKs.ne', hD.ne']; ring]
  have hpoly := appendixC_poly_pos_of_lt_eight hk₁ hkm₁ he₀ hlt hs; positivity

/-! ## 3. Appendix D: Origin Slope Inequality `\eqref{eq:ineq_slowp_slope}` -/

/-- Exact origin derivative $\gamma_{SP}'(0)$ in both Appendix D (`L1371`) and Section 5 (`L1035`)
algebraic forms. -/
theorem gammaSP_deriv_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : k₁ ≠ 0) (hkm₁ : km₁ ≠ 0) (hsum : k₁ * e₀ + km₁ ≠ 0) :
    deriv (gammaSP k₁ km₁ k₂ e₀) 0 =
        k₁ * e₀ / km₁ - k₂ * k₁ * e₀ / (km₁ * (k₁ * e₀ + km₁)) ∧
      deriv (gammaSP k₁ km₁ k₂ e₀) 0 =
        k₁ * e₀ / km₁ - k₂ * e₀ / (km₁ * (ksConst k₁ km₁ + e₀)) := by
  have hks_ne : ksConst k₁ km₁ ≠ 0 := by rw [ksConst_def]; exact div_ne_zero hkm₁ hk₁
  have hKe : ksConst k₁ km₁ + e₀ ≠ 0 := fun h ↦ hsum <| by
    rw [ksConst_def] at h; field_simp [hk₁] at h; linear_combination h
  have hD0 : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + 0) ^ 2 ≠ 0 :=
    fun h ↦ mul_ne_zero hks_ne hKe (by linear_combination h)
  have hD_eq : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + 0) ^ 2 =
      km₁ * (k₁ * e₀ + km₁) / k₁ ^ 2 := by
    rw [ksConst_def, add_zero]; field_simp [hk₁]
  have hks_eq : ksConst k₁ km₁ + e₀ = (k₁ * e₀ + km₁) / k₁ := by
    rw [ksConst_def]; field_simp [hk₁]; ring
  have h0 : deriv (gammaSP k₁ km₁ k₂ e₀) 0 =
      k₁ * e₀ / km₁ - k₂ * k₁ * e₀ / (km₁ * (k₁ * e₀ + km₁)) := by
    rw [(hasDerivAt_gammaSP hk₁ (by rwa [add_zero]) hD0).deriv]
    rw [add_zero] at hD_eq
    rw [add_zero, mul_zero, zero_div, add_zero, hD_eq, ksConst_def]
    field_simp [hk₁, hkm₁, hsum]
  refine ⟨h0, ?_⟩
  rw [h0, hks_eq]; field_simp [hk₁, hkm₁, hsum]

/-- Unconditional origin slope inequality $\gamma_{SP}'(0) < m$ (`\eqref{eq:ineq_slowp_slope}`)
from Appendix D, holding for all positive `k₁, km₁, k₂, e₀`. -/
theorem gammaSP_deriv_zero_lt_slowSlope {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    deriv (gammaSP k₁ km₁ k₂ e₀) 0 < slowSlope k₁ km₁ k₂ e₀ := by
  set A := k₁ * e₀ + km₁; set D := originDisc k₁ km₁ k₂ e₀; let B := A ^ 2 - k₂ * (k₁ * e₀ - km₁)
  have hD := originDisc_pos hk₁ hkm₁ k₂ he₀; have hA : 0 < A := by positivity
  rw [(gammaSP_deriv_zero hk₁.ne' hkm₁.ne' hA.ne').1, slowSlope_def]
  have hid : 2 * km₁ * A * ((-km₁ - k₂ + k₁ * e₀ + Real.sqrt D) / (2 * km₁) -
      (k₁ * e₀ / km₁ - k₂ * k₁ * e₀ / (km₁ * A))) = A * Real.sqrt D - B := by
    dsimp only [A, B]; field_simp [hkm₁.ne', hA.ne']; ring
  have hnum : 0 < A * Real.sqrt D - B := (le_or_gt B 0).elim
    (fun hB ↦ by linarith [mul_pos hA (Real.sqrt_pos.mpr hD)]) fun hB ↦ by
      have hsq : (A * Real.sqrt D) ^ 2 - B ^ 2 = 4 * k₁ * km₁ * k₂ ^ 2 * e₀ := by
        rw [mul_pow, Real.sq_sqrt hD.le]; dsimp only [D, A, B]; rw [originDisc_def]; ring
      linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) (show B ^ 2 < (A * Real.sqrt D) ^ 2 by
        linarith [show 0 < 4 * k₁ * km₁ * k₂ ^ 2 * e₀ by positivity])]
  linarith [pos_of_mul_pos_right (show 0 < 2 * km₁ * A * _ by rw [hid]; exact hnum) (by positivity)]

/-- Origin derivative of the $c$-nullcline $\gamma_c'(0) = e_0 / K_M$. -/
theorem gammaC_deriv_zero {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    deriv (gammaC k₁ km₁ k₂ e₀) 0 = e₀ / kmConst k₁ km₁ k₂ := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [(hasDerivAt_gammaC (by linarith : kmConst k₁ km₁ k₂ + 0 ≠ 0)).deriv, add_zero, sq,
    mul_div_mul_left _ _ hkm.ne']

/-- Exact difference of origin derivatives $\gamma_{SP}'(0) - \gamma_c'(0)$, showing
$\gamma_{SP}'(0) > \gamma_c'(0) \iff e_0 > K$. -/
theorem gammaSP_deriv_zero_sub_gammaC_deriv_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    deriv (gammaSP k₁ km₁ k₂ e₀) 0 - deriv (gammaC k₁ km₁ k₂ e₀) 0 =
      vanSlykeConst k₁ k₂ * e₀ * (e₀ - vanSlykeConst k₁ k₂) /
        (ksConst k₁ km₁ * kmConst k₁ km₁ k₂ * (ksConst k₁ km₁ + e₀)) := by
  rw [(gammaSP_deriv_zero hk₁.ne' hkm₁.ne' (by positivity)).2, gammaC_deriv_zero hk₁ hkm₁ hk₂,
    ksConst_def, kmConst_def, vanSlykeConst_def]
  field_simp [hk₁.ne', hkm₁.ne', (by positivity : km₁ + k₂ ≠ 0),
    (by positivity : km₁ / k₁ + e₀ ≠ 0)]; ring

/-! ## 4. Positive Invariance of $\Gamma_{SP}$, Theorem 3 Disproof & Sharp Repairs -/

private lemma mm_fence_invariant {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_diff : ∀ s > 0, DifferentiableAt ℝ f s)
    (hf_mul : ∀ s > 0, 0 < deriv f s * (ksConst k₁ km₁ + s) + (kmConst k₁ km₁ k₂ + s))
    {σ : ℝ} (hf_inw : ∀ s > 0,
      0 < σ * (mmDc k₁ km₁ k₂ e₀ (s, f s) - deriv f s * mmDs k₁ km₁ e₀ (s, f s)))
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs_pos : ∀ t ≥ 0, 0 < (x t).1) (hinit : 0 ≤ σ * ((x 0).2 - f (x 0).1)) :
    ∀ t ≥ 0, 0 ≤ σ * ((x t).2 - f (x t).1) := by
  intro t ht; let g : ℝ → ℝ := fun τ ↦ σ * ((x τ).2 - f (x τ).1)
  let g' : ℝ → ℝ := fun τ ↦
    σ * (mmDc k₁ km₁ k₂ e₀ (x τ) - deriv f (x τ).1 * mmDs k₁ km₁ e₀ (x τ))
  have hx_sub : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hg_cont : ContinuousOn g (Icc 0 t) := continuousOn_const.mul <|
    (continuous_snd.comp_continuousOn hx_sub).fun_sub
      (hf_cont.comp (continuous_fst.comp_continuousOn hx_sub) fun τ hτ ↦ (hs_pos τ hτ.1).le)
  refine ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc (g' := g') hg_cont hinit
    (fun τ hτ ↦ ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv (mmField_snd k₁ km₁ k₂ e₀ (x τ))).fun_sub
      ((hf_diff (x τ).1 (hs_pos τ hτ.1)).hasDerivAt.comp_hasDerivWithinAt τ
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
          (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv
          (mmField_fst k₁ km₁ k₂ e₀ (x τ))))).const_mul σ)
    (fun τ hτ hlt ↦ ?_) t ⟨ht, le_rfl⟩
  have hsτ := hs_pos τ hτ.1
  have hdiff : g' τ - σ * (mmDc k₁ km₁ k₂ e₀ ((x τ).1, f (x τ).1) -
      deriv f (x τ).1 * mmDs k₁ km₁ e₀ ((x τ).1, f (x τ).1)) = k₁ * (-g τ) *
      (deriv f (x τ).1 * (ksConst k₁ km₁ + (x τ).1) + (kmConst k₁ km₁ k₂ + (x τ).1)) := by
    dsimp only [g, g']; rw [show x τ = ((x τ).1, (x τ).2) from rfl]
    simp only [mmDs_eq_ks hk₁.ne', mmDc_eq_km hk₁.ne']; ring
  linarith [hf_inw (x τ).1 hsτ, mul_pos (mul_pos hk₁ (neg_pos.mpr hlt)) (hf_mul (x τ).1 hsτ)]

/-- Positive invariance of the slow-product trapping region
$\Gamma_{SP} = \{(s, c) \in \mathbb{R}^2_{\ge 0} : \gamma_{SP}(s) \le c \le \gamma(s)\}$
whenever $e_0 < 8 K_S$. -/
theorem isPositivelyInvariant_regionGammaSP {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGammaSP k₁ km₁ k₂ e₀) := by
  intro x hx hx0 t ht; rw [mem_regionGammaSP_iff] at hx0 ⊢
  rcases eq_or_lt_of_le hx0.1 with hs0 | hs0_pos
  · have hc0 : (x 0).2 = 0 := by
      have := hx0.2.2; rw [← hs0, gammaSP_zero, gammaImproved_zero] at this; linarith
    have hxt : x t = (0, 0) :=
      (mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le le_rfl le_rfl he₀.le
        ((Prod.ext hs0.symm hc0 : x 0 = (0, 0)) ▸ hx) ht).trans
        (mmTraj_eq_of_isGlobalForwardODESol (y := fun _ ↦ (0, 0)) hk₁.le hkm₁.le hk₂.le le_rfl
          le_rfl he₀.le ⟨rfl, fun _ _ ↦ mem_univ _, fun τ _ ↦ by
            rw [show mmField k₁ km₁ k₂ e₀ (0, 0) = (0, 0) by simp [mmField_apply]]
            exact hasDerivWithinAt_const τ (Ici 0) (0, 0)⟩ ht).symm
    rw [hxt, gammaSP_zero, gammaImproved_zero]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
    have hce₀ : (x 0).2 ≤ e₀ := hx0.2.2.2.trans ((gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁
      hk₂ he₀ hs0_pos).2.trans (by rw [gammaS_apply, div_lt_iff₀ (by linarith)]; nlinarith)).le
    have hteq := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le hx0.1 hx0.2.1 hce₀ hx
    have hs_pos : ∀ τ ≥ 0, 0 < (x τ).1 := fun τ hτ ↦
      hteq hτ ▸ (mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs0_pos hx0.2.1 hce₀).1 τ hτ
    have hlo := mm_fence_invariant (σ := 1) hk₁ (contDiffOn_gammaSP hk₁ hkm₁ he₀.le).continuousOn
      (fun s hs ↦ (hasDerivAt_gammaSP hk₁.ne' (by linarith) (by positivity)).differentiableAt)
      (fun s hs ↦ gammaSP_deriv_mul_add_pos hk₁ hkm₁ hk₂ he₀ hlt hs.le)
      (fun s hs ↦ by simpa only [one_mul] using gammaSP_inward_gt_zero hk₁ hkm₁ hk₂ he₀ hlt hs)
      hx hs_pos (by simpa only [one_mul, sub_nonneg] using hx0.2.2.1) t ht
    have hhi := mm_fence_invariant (σ := -1) hk₁
      (contDiffOn_gammaImproved hk₁ hkm₁ hk₂ he₀.le).continuousOn
      (fun s hs ↦ (hasDerivAt_gammaImproved hk₁.ne' (by linarith)
        (by positivity)).differentiableAt)
      (fun s hs ↦ gammaImproved_deriv_mul_add_pos hk₁ hkm₁ hk₂ he₀ hs.le)
      (fun s hs ↦ by simpa [neg_pos] using gammaImproved_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs)
      hx hs_pos (by simpa [sub_nonneg] using hx0.2.2.2) t ht
    exact ⟨(hs_pos t ht).le,
      hteq ht ▸ mmTraj_nonneg_snd hk₁.le hkm₁.le hk₂.le hx0.1 hx0.2.1 hce₀ ht,
      by simpa only [one_mul, sub_nonneg] using hlo, by simpa [sub_nonneg] using hhi⟩

/-- Concrete counterexample witness to the literal finite-crossing claim of Theorem 3: at
`(k₁, km₁, k₂, e₀, s₀) = (1, 1, 10, 1, 1)` (satisfying all Theorem 3 hypotheses including
`e₀ < 8 K_S`), the trajectory starts in $\Gamma_{SP}$ and satisfies $\gamma_{SP}(s(t)) < 0 < c(t)$
for all $t > 0$, so it never crosses $\gamma_{SP}$. -/
theorem thm3_counterexample_witness :
    let traj := mmTraj 1 1 10 1 1 0
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) < 8 * ksConst 1 1 ∧
      traj 0 ∈ regionGammaSP 1 1 10 1 ∧ gammaSP 1 1 10 1 1 < 0 ∧
      ∀ t > 0, gammaSP 1 1 10 1 (traj t).1 < 0 ∧ 0 < (traj t).2 ∧
        (traj t).2 ≠ gammaSP 1 1 10 1 (traj t).1 := by
  intro traj; have hk₁ : (0 : ℝ) < 1 := zero_lt_one; have hk₂ : (0 : ℝ) < 10 := by norm_num
  have hks_eq : ksConst 1 1 = 1 := by rw [ksConst_def]; norm_num
  have hK_eq : vanSlykeConst 1 10 = 10 := by rw [vanSlykeConst_def]; norm_num
  have hneg : ∀ s ∈ Ioc (0 : ℝ) 1, gammaSP 1 1 10 1 s < 0 := fun s hs ↦ by
    rw [gammaSP_neg_iff hk₁ hk₁ hk₁ hs.1, hks_eq, hK_eq]; nlinarith [hs.1, hs.2]
  refine ⟨hk₁, hk₁, hk₂, hk₁, hk₁, by rw [hks_eq]; norm_num, ?_, hneg 1 ⟨hk₁, le_rfl⟩,
    fun t ht ↦ ?_⟩
  · rw [mem_regionGammaSP_iff]; dsimp only [traj]; rw [mmTraj_zero]
    exact ⟨zero_le_one, le_rfl, (hneg 1 ⟨hk₁, le_rfl⟩).le,
      ((gammaC_lt_gammaImproved_lt_gammaS hk₁ hk₁ hk₂ hk₁ hk₁).1.le.trans' (by
        rw [gammaC_apply]; exact div_nonneg (mul_nonneg hk₁.le hk₁.le)
          (add_pos (kmConst_pos hk₁ hk₁ hk₂) hk₁).le))⟩
  · have hpos := mmTraj_pos_of_pos (e₀ := 1) (c₀ := 0) hk₁ hk₁ hk₂.le hk₁ hk₁ le_rfl hk₁.le
    have hgam := hneg (traj t).1 ⟨hpos.1 t ht.le, by
      linarith [mmTraj_sum_le (k₁ := 1) (km₁ := 1) (k₂ := 10) (e₀ := 1) (s₀ := 1) (c₀ := 0)
        hk₁.le hk₁.le hk₂.le hk₁.le le_rfl hk₁.le ht.le, (hpos.2 t ht).1]⟩
    exact ⟨hgam, (hpos.2 t ht).1, ne_of_gt (hgam.trans (hpos.2 t ht).1)⟩

/-- **Case-2 Source Disproof of Theorem 3**: the literal
unconditional crossing claim from `(s₀, 0)` under `e₀ < 8 K_S` is false under the paper's
standing positive-parameter hypotheses (witnessed by `thm3_counterexample_witness`). -/
theorem thm3_unconditional_crossing_disproof :
    ¬ (∀ {k₁ km₁ k₂ e₀ s₀ : ℝ},
      0 < k₁ → 0 < km₁ → 0 < k₂ → 0 < e₀ → 0 < s₀ → e₀ < 8 * ksConst k₁ km₁ →
        ∃ t_cross_sp > (0 : ℝ),
          let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
          (traj t_cross_sp).2 = gammaSP k₁ km₁ k₂ e₀ (traj t_cross_sp).1 ∧
            ∀ t ≥ t_cross_sp, traj t ∈ regionGammaSP k₁ km₁ k₂ e₀) := by
  intro hall; have hw := thm3_counterexample_witness
  obtain ⟨t, ht_pos, hcross, _⟩ := hall hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
  exact (hw.2.2.2.2.2.2.2.2 t ht_pos).2.2 hcross

/-- Joint satisfiability witness for Theorem 3's standing hypotheses together with
$\gamma_{SP}(s_0) > 0$, realized at Figure 5 parameters `(1, 1, 1, 6, 2)`. -/
theorem thm3_hypotheses_nonvacuous :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 6 ∧ (0 : ℝ) < 2 ∧
      (6 : ℝ) < 8 * ksConst 1 1 ∧ 0 < gammaSP 1 1 1 6 2 := by
  have hks : ksConst 1 1 = 1 := by rw [ksConst_def]; norm_num
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by rw [hks]; norm_num,
    by rw [gammaSP_pos_iff zero_lt_one zero_lt_one (by norm_num) (by norm_num), hks,
      vanSlykeConst_def]; norm_num⟩

/-- **Sharp Repair 1 of Theorem 3 (Crossing when $\gamma_{SP}(s_0) > 0$)**: whenever
$e_0 < 8 K_S$ and $\gamma_{SP}(s_0) > 0$, every trajectory starting at `(s₀, 0)` crosses
$\gamma_{SP}$ at some $t_{\mathrm{cross\_sp}} > 0$ and remains in $\Gamma_{SP}$ for all
$t \ge t_{\mathrm{cross\_sp}}$. -/
theorem thm3_crossing_gammaSP_of_gammaSP_pos {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (hgam₀ : 0 < gammaSP k₁ km₁ k₂ e₀ s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∃ t_cross_sp > (0 : ℝ),
      (traj t_cross_sp).2 = gammaSP k₁ km₁ k₂ e₀ (traj t_cross_sp).1 ∧
      (∀ t ∈ Ico 0 t_cross_sp, (traj t).2 < gammaSP k₁ km₁ k₂ e₀ (traj t).1) ∧
      ∀ t ≥ t_cross_sp, traj t ∈ regionGammaSP k₁ km₁ k₂ e₀ := by
  intro traj
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  have hks := ksConst_pos hk₁ hkm₁
  let g : ℝ → ℝ := fun t ↦ (traj t).2 - gammaSP k₁ km₁ k₂ e₀ (traj t).1
  have hex_ge : ∃ t ≥ (0 : ℝ), 0 ≤ g t := by
    by_contra hall; push Not at hall
    have hgam_deriv : HasDerivAt (gammaSP k₁ km₁ k₂ e₀) (deriv (gammaSP k₁ km₁ k₂ e₀) 0) 0 :=
      (hasDerivAt_gammaSP hk₁.ne' (by linarith) (by positivity)).differentiableAt.hasDerivAt
    have hgam_slope : Tendsto (fun u ↦ gammaSP k₁ km₁ k₂ e₀ u / u) (𝓝[>] 0)
        (𝓝 (deriv (gammaSP k₁ km₁ k₂ e₀) 0)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hgam_deriv).mono_left
        (nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ by simp [slope_def_field]
    have hs_within : Tendsto (fun t ↦ (traj t).1) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.comp
        (tendsto_mmTraj_zero hk₁ hkm₁.le hk₂ he₀ hs₀.le le_rfl he₀.le),
        (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hpos.1 t ht⟩
    exact (gammaSP_deriv_zero_lt_slowSlope hk₁ hkm₁ hk₂ he₀).not_ge <|
      le_of_tendsto_of_tendsto (tendsto_slope_mmTraj_atTop hk₁ hkm₁ hk₂ he₀ hs₀).1
        (hgam_slope.comp hs_within) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (div_lt_div_of_pos_right (sub_lt_zero.mp (hall t ht)) (hpos.1 t ht)).le)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 ≤ g t}
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).fun_sub
      ((contDiffOn_gammaSP hk₁ hkm₁ he₀.le).continuousOn.comp
        (continuous_fst.comp_continuousOn hx.continuousOn) fun t ht ↦ (hpos.1 t ht).le)
  have hmem : sInf S ∈ S := ((show S = Ici 0 ∩ g ⁻¹' Ici 0 by ext; rfl) ▸
    hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem
    hex_ge ⟨0, fun _ h ↦ h.1⟩
  have ht_pos : 0 < sInf S := lt_of_le_of_ne hmem.1 fun h0 ↦ by
    have hm := h0 ▸ hmem; dsimp [S, g, traj] at hm; rw [mmTraj_zero] at hm; linarith
  have hbelow : ∀ t ∈ Ico 0 (sInf S), (traj t).2 < gammaSP k₁ km₁ k₂ e₀ (traj t).1 := fun t ht ↦
    not_le.mp fun hge ↦
      not_le_of_gt ht.2 (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht.1, sub_nonneg.mpr hge⟩)
  have hgt_eq : g (sInf S) = 0 := le_antisymm (by
    have : (𝓝[Ioo 0 (sInf S)] (sInf S)).NeBot := nhdsWithin_Ioo_eq_nhdsLT ht_pos ▸ inferInstance
    exact le_of_tendsto ((hg_cont (sInf S) hmem.1).mono_left
      (nhdsWithin_mono (sInf S) (s := Ioo 0 (sInf S)) fun _ h ↦ h.1.le))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (sub_lt_zero.mpr (hbelow t ⟨ht.1.le, ht.2⟩)).le)) hmem.2
  refine ⟨sInf S, ht_pos, sub_eq_zero.mp hgt_eq, hbelow, fun t ht ↦ ?_⟩
  have hs_pos := hpos.1 (sInf S) hmem.1
  simpa [traj, sub_add_cancel] using isPositivelyInvariant_regionGammaSP hk₁ hkm₁ hk₂ he₀ hlt
    (fun u ↦ traj (u + sInf S)) (by simpa only [zero_add] using hx.shift hmem.1)
    (by simpa only [zero_add] using mem_regionGammaSP_iff.mpr ⟨hs_pos.le,
      (hpos.2 (sInf S) ht_pos).1.le, (sub_eq_zero.mp hgt_eq).symm.le,
      (sub_eq_zero.mp hgt_eq).le.trans (gammaSP_lt_gammaImproved hk₁ hkm₁ hk₂ he₀ hs_pos).le⟩)
    (t - sInf S) (sub_nonneg.mpr ht)

/-- **Sharp Repair 2 of Theorem 3 (Unconditional eventual trapping in $\Gamma_{SP}$)**: for ALL
positive parameters with $e_0 < 8 K_S$, every trajectory starting at `(s₀, 0)` eventually enters
and remains in $\Gamma_{SP}$. -/
theorem thm3_eventual_trapping_gammaSP {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) :
    ∃ t₀ ≥ (0 : ℝ), ∀ t ≥ t₀, mmTraj k₁ km₁ k₂ e₀ s₀ 0 t ∈ regionGammaSP k₁ km₁ k₂ e₀ := by
  rcases le_or_gt (gammaSP k₁ km₁ k₂ e₀ s₀) 0 with hle | hpos
  · exact ⟨0, le_rfl, isPositivelyInvariant_regionGammaSP hk₁ hkm₁ hk₂ he₀ hlt _
      (by simpa using isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le)
      (mem_regionGammaSP_iff.mpr (by rw [mmTraj_zero]; exact ⟨hs₀.le, le_rfl, hle,
        ((gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs₀).1.le.trans' (by
          rw [gammaC_apply]; exact div_nonneg (mul_nonneg he₀.le hs₀.le)
            (add_pos (kmConst_pos hk₁ hkm₁ hk₂) hs₀).le))⟩))⟩
  · obtain ⟨tc, htc_pos, _, _, htrap⟩ :=
      thm3_crossing_gammaSP_of_gammaSP_pos hk₁ hkm₁ hk₂ he₀ hs₀ hlt hpos
    exact ⟨tc, htc_pos.le, htrap⟩

/-- **Sharp Repair 3 of Theorem 3 ($e_0 > K$ and $s_0 \le s^*$ corollary)**: when $K < e_0 < 8 K_S$
and $s_0 \le s^*$, $\gamma_{SP}(s_0) > 0$ holds automatically, guaranteeing crossing at some
$t_{\mathrm{cross\_sp}} > 0$ and trapping in $\Gamma_{SP}$. -/
theorem thm3_crossing_gammaSP_of_vanSlyke_lt {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (hK_lt : vanSlykeConst k₁ k₂ < e₀)
    (hs₀_le : s₀ ≤ sStar k₁ km₁ k₂ e₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∃ t_cross_sp > (0 : ℝ),
      (traj t_cross_sp).2 = gammaSP k₁ km₁ k₂ e₀ (traj t_cross_sp).1 ∧
      (∀ t ∈ Ico 0 t_cross_sp, (traj t).2 < gammaSP k₁ km₁ k₂ e₀ (traj t).1) ∧
      ∀ t ≥ t_cross_sp, traj t ∈ regionGammaSP k₁ km₁ k₂ e₀ := by
  have hs_star := (sStar_pos_iff hkm₁ hk₂).mpr hK_lt; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hgamC : 0 < gammaC k₁ km₁ k₂ e₀ s₀ := by rw [gammaC_apply]; positivity
  refine thm3_crossing_gammaSP_of_gammaSP_pos hk₁ hkm₁ hk₂ he₀ hs₀ hlt
    (hs₀_le.eq_or_lt.elim (fun h ↦ by
        rw [h, gammaSP_at_sStar hk₁ hkm₁ hk₂ he₀.le hs_star.le]; exact h ▸ hgamC)
      fun h ↦ hgamC.trans ((gammaC_lt_gammaSP_iff hk₁ hkm₁ hk₂ he₀ hs₀).mpr h))

/-! ## 5. Theorem 4, Slow Manifold Localization, Section 5.1 Predominance, and Figures 4--6 -/

/-- $\gamma_{SP}$ is a $C^1$ strong upper fence (`ODE.IsStrongUpperFenceOn`) for `mmSlope` on
`[a, ∞)` whenever $a > 0$ and $e_0 < 8 K_S$. -/
theorem gammaSP_strongUpperFence {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (ha : 0 < a) :
    ODE.IsStrongUpperFenceOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) (gammaSP k₁ km₁ k₂ e₀) := by
  have hks := ksConst_pos hk₁ hkm₁
  refine ODE.IsStrongUpperFenceOn.of_hasDerivAt
    ((contDiffOn_gammaSP hk₁ hkm₁ he₀.le).mono (Ici_subset_Ici.mpr ha.le)) (uniqueDiffOn_Ici a)
    (fun s hs ↦ hasDerivAt_gammaSP hk₁.ne' (by linarith [ha.trans_le (mem_Ici.mp hs)])
      (by have := ha.trans_le (mem_Ici.mp hs); positivity)) fun s hs ↦ by
    have hs_pos := ha.trans_le (mem_Ici.mp hs)
    rw [← (hasDerivAt_gammaSP hk₁.ne' (by linarith) (by positivity)).deriv,
      ← mmDc_div_mmDs_eq_mmSlope hk₁.ne',
      div_lt_iff_of_neg (mmDs_on_gammaSP_neg hk₁ hkm₁ hk₂ he₀ hs_pos)]
    exact sub_pos.mp (gammaSP_inward_gt_zero hk₁ hkm₁ hk₂ he₀ hlt hs_pos)

/-- $(\gamma_{SP}, \gamma)$ forms a narrowing anti-funnel (`ODE.IsNarrowingAntifunnel`) for
$c'(s) = \mathrm{mmSlope}(s, c)$ on `[a, ∞)` for every $a > 0$ when $e_0 < 8 K_S$. -/
theorem isNarrowingAntifunnel_gammaSP {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (ha : 0 < a) :
    ODE.IsNarrowingAntifunnel (mmSlope k₁ km₁ k₂ e₀) a ⊤
      (gammaSP k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀) :=
  ⟨WithTop.coe_lt_top a,
    ⟨by simpa only [ODE.antifunnelInterval_top] using
        (gammaImproved_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha).isLowerFenceOn,
      by simpa only [ODE.antifunnelInterval_top] using
        (gammaSP_strongUpperFence hk₁ hkm₁ hk₂ he₀ hlt ha).isUpperFenceOn,
      fun s hs ↦ gammaSP_lt_gammaImproved hk₁ hkm₁ hk₂ he₀
        (ha.trans_le (by rwa [ODE.antifunnelInterval_top] at hs))⟩,
    by rw [ODE.antifunnelFilter_top]
       exact tendsto_gammaImproved_sub_gammaSP_atTop hk₁ hkm₁ hk₂ he₀.le⟩

private lemma mmSlope_antifunnelRegion_sub {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0}
    IsOpen U ∧
      ODE.antifunnelRegion S (gammaSP k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀) ⊆ U :=
  ⟨isOpen_ne_fun ((continuous_const.mul continuous_fst).sub
      ((continuous_const.add continuous_fst).mul continuous_snd)) continuous_const,
    fun _ hp ↦ (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ (hS (ODE.mem_antifunnelRegion_iff.mp hp).1)
      ((ODE.mem_antifunnelRegion_iff.mp hp).2.2.trans_lt (gammaC_lt_gammaImproved_lt_gammaS
        hk₁ hkm₁ hk₂ he₀ (hS (ODE.mem_antifunnelRegion_iff.mp hp).1)).2)).ne'⟩

/-- Existence and uniqueness of the slow manifold $S_0^\varepsilon$ inside $\Gamma_{SP}$ on
`[a, ∞)` for any $a > 0$ when $e_0 < 8 K_S$. -/
theorem existsUnique_slowManifold_gammaSP_Ici {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (ha : 0 < a) :
    ∃ y : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) y ∧
      (∀ s ∈ Ici a, gammaSP k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) z →
        (∀ s ∈ Ici a, gammaSP k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ici a) := by
  have hIoi : ODE.antifunnelInterval a ⊤ ⊆ Ioi 0 := fun s hs ↦
    ha.trans_le (by rwa [ODE.antifunnelInterval_top] at hs)
  have ⟨hU_open, hU_sub⟩ := mmSlope_antifunnelRegion_sub hk₁ hkm₁ hk₂ he₀ hIoi
  have hnarrow := isNarrowingAntifunnel_gammaSP hk₁ hkm₁ hk₂ he₀ hlt ha
  simpa only [ODE.antifunnelInterval_top] using
    ODE.existsUnique_narrowing_antifunnel_solution (WithTop.coe_lt_top a)
      ((ODE.antifunnelInterval_top a).symm ▸ gammaImproved_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha)
      ((ODE.antifunnelInterval_top a).symm ▸ gammaSP_strongUpperFence hk₁ hkm₁ hk₂ he₀ hlt ha)
      hnarrow.2.1.2.2 hnarrow.2.2 hU_open hU_sub contDiffOn_mmSlope fun s hs _ hc ↦
        deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le (hIoi hs)
          (hc.2.trans (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ (hIoi hs)).2)

/-- Global existence and uniqueness of the slow manifold $S_0^\varepsilon$ inside $\Gamma_{SP}$ on
`(0, ∞)` when $e_0 < 8 K_S$. -/
theorem existsUnique_slowManifold_gammaSP_Ioi {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) :
    ∃ y : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s) ∧
      (∀ s ∈ Ioi 0, gammaSP k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt z (mmSlope k₁ km₁ k₂ e₀ s (z s)) s) →
        (∀ s ∈ Ioi 0, gammaSP k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ioi 0) := by
  have ⟨hU_open, hU_sub⟩ := mmSlope_antifunnelRegion_sub hk₁ hkm₁ hk₂ he₀ Subset.rfl
  exact ODE.existsUnique_Ioi_antifunnel_solution
    ((contDiffOn_gammaImproved hk₁ hkm₁ hk₂ he₀.le).mono Ioi_subset_Ici_self)
    ((contDiffOn_gammaSP hk₁ hkm₁ he₀.le).mono Ioi_subset_Ici_self)
    (fun s hs ↦ by
      rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', lt_div_iff_of_neg (mmDs_on_gammaImproved_neg
        hk₁ hkm₁ hk₂ he₀ hs)]
      exact sub_lt_zero.mp (gammaImproved_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs))
    (fun s hs ↦ by
      rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', div_lt_iff_of_neg (mmDs_on_gammaSP_neg
        hk₁ hkm₁ hk₂ he₀ hs)]
      exact sub_pos.mp (gammaSP_inward_gt_zero hk₁ hkm₁ hk₂ he₀ hlt hs))
    (fun s hs ↦ gammaSP_lt_gammaImproved hk₁ hkm₁ hk₂ he₀ hs)
    (tendsto_gammaImproved_sub_gammaSP_atTop hk₁ hkm₁ hk₂ he₀.le) hU_open hU_sub contDiffOn_mmSlope
    fun s hs _ hc ↦ deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le hs
      (hc.2.trans_lt (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).2)

/-- Whenever $e_0 < 8 K_S$, the unique slow manifold inside $\Gamma_{SP}$ (Theorem 4) coincides
on $(0, \infty)$ with the unique slow manifold inside $\Gamma_0$ (Theorem 2). -/
theorem slowManifold_gammaSP_eq_gamma0 {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) {y₀ y : ℝ → ℝ}
    (hy₀_sol : ∀ s ∈ Ioi 0, HasDerivAt y₀ (mmSlope k₁ km₁ k₂ e₀ s (y₀ s)) s)
    (hy₀_mem : ∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s ≤ y₀ s ∧ y₀ s ≤ gammaImproved k₁ km₁ k₂ e₀ s)
    (hy_sol : ∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s)
    (hy_mem : ∀ s ∈ Ioi 0, gammaSP k₁ km₁ k₂ e₀ s ≤ y s ∧ y s ≤ gammaImproved k₁ km₁ k₂ e₀ s) :
    EqOn y y₀ (Ioi 0) := by
  obtain ⟨y₂, hy₂_sol, hy₂_mem, hy₂_uniq⟩ := existsUnique_slowManifold_gamma0_Ioi hk₁ hkm₁ hk₂ he₀
  have hy₀_eq := hy₂_uniq y₀ hy₀_sol hy₀_mem
  suffices h : EqOn y y₂ (Ioi 0) from fun s hs ↦ (h hs).trans (hy₀_eq hs).symm
  rcases le_or_gt e₀ (vanSlykeConst k₁ k₂) with hle | hK_lt
  · obtain ⟨_, _, _, hy₄_uniq⟩ := existsUnique_slowManifold_gammaSP_Ioi hk₁ hkm₁ hk₂ he₀ hlt
    exact fun s hs ↦ (hy₄_uniq y hy_sol hy_mem hs).trans (hy₄_uniq y₂ hy₂_sol (fun s hs ↦
      ⟨(gammaSP_lt_gammaC_of_le_vanSlyke hk₁ hkm₁ hk₂ he₀ hle hs).le.trans (hy₂_mem s hs).1.le,
        (hy₂_mem s hs).2.le⟩) hs).symm
  · have hs_star : 0 < sStar k₁ km₁ k₂ e₀ := (sStar_pos_iff hkm₁ hk₂).mpr hK_lt
    obtain ⟨_, _, _, hy_a_uniq⟩ :=
      existsUnique_slowManifold_gammaSP_Ici hk₁ hkm₁ hk₂ he₀ hlt hs_star
    have hy₂_Ici := hy_a_uniq y₂ (fun s hs ↦ (hy₂_sol s (hs_star.trans_le hs)).hasDerivWithinAt)
      fun s hs ↦ ⟨(not_lt.mp ((not_congr (gammaC_lt_gammaSP_iff hk₁ hkm₁ hk₂ he₀
        (hs_star.trans_le hs))).mpr (not_lt.mpr hs))).trans
        (hy₂_mem s (hs_star.trans_le hs)).1.le, (hy₂_mem s (hs_star.trans_le hs)).2.le⟩
    have hy_Ici := hy_a_uniq y (fun s hs ↦ (hy_sol s (hs_star.trans_le hs)).hasDerivWithinAt)
      fun s hs ↦ hy_mem s (hs_star.trans_le hs)
    refine hy₂_uniq y hy_sol fun s hs ↦ (lt_or_ge s (sStar k₁ km₁ k₂ e₀)).elim
      (fun hlt_s ↦ ⟨((gammaC_lt_gammaSP_iff hk₁ hkm₁ hk₂ he₀ hs).mpr hlt_s).le.trans
        (hy_mem s hs).1, (hy_mem s hs).2⟩)
      fun hge_s ↦ (hy₂_Ici hge_s).trans (hy_Ici hge_s).symm ▸
        ⟨(hy₂_mem s hs).1.le, (hy₂_mem s hs).2.le⟩

/-- **Theorem 4**: whenever $e_0 < 8 K_S$, $\Gamma_{SP}$ is a positively invariant narrowing
anti-funnel containing a unique slow manifold $S_0^\varepsilon$ on $(0, \infty)$ that lies
strictly in $(\max(\gamma_c(s), \gamma_{SP}(s)), \gamma(s))$ and approaches the origin
tangentially with slope `slowSlope k₁ km₁ k₂ e₀`. -/
theorem thm_slowproduct_slowManifold {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGammaSP k₁ km₁ k₂ e₀) ∧
      (∀ a > 0, ODE.IsNarrowingAntifunnel (mmSlope k₁ km₁ k₂ e₀) a ⊤
        (gammaSP k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀)) ∧
      ∃ y : ℝ → ℝ,
        (∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s) ∧
        (∀ s ∈ Ioi 0, gammaSP k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
        (∀ s ∈ Ioi 0, max (gammaC k₁ km₁ k₂ e₀ s) (gammaSP k₁ km₁ k₂ e₀ s) < y s ∧
          y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
        Tendsto (fun s ↦ y s / s) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
        Tendsto (deriv y) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
        ∀ z : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt z (mmSlope k₁ km₁ k₂ e₀ s (z s)) s) →
          (∀ s ∈ Ioi 0, gammaSP k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
          EqOn z y (Ioi 0) := by
  obtain ⟨y, hy_sol, hy_mem, hy_uniq⟩ := existsUnique_slowManifold_gammaSP_Ioi hk₁ hkm₁ hk₂ he₀ hlt
  obtain ⟨_, _, y₀, hy₀_sol, hy₀_mem, hy₀_slope, hy₀_deriv, _⟩ :=
    thm_trapping_gamma_0 hk₁ hkm₁ hk₂ he₀
  have heq := slowManifold_gammaSP_eq_gamma0 hk₁ hkm₁ hk₂ he₀ hlt hy₀_sol
    (fun s hs ↦ ⟨(hy₀_mem s hs).1.le, (hy₀_mem s hs).2.le⟩) hy_sol
    (fun s hs ↦ ⟨(hy_mem s hs).1.le, (hy_mem s hs).2.le⟩)
  exact ⟨isPositivelyInvariant_regionGammaSP hk₁ hkm₁ hk₂ he₀ hlt,
    fun a ha ↦ isNarrowingAntifunnel_gammaSP hk₁ hkm₁ hk₂ he₀ hlt ha, y, hy_sol, hy_mem,
    fun s hs ↦ ⟨max_lt (heq hs ▸ (hy₀_mem s hs).1) (hy_mem s hs).1, (hy_mem s hs).2⟩,
    hy₀_slope.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by dsimp only; rw [heq hs]),
    hy₀_deriv.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦
      EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ (heq hu).symm)),
    hy_uniq⟩

/-- Corollary of `slowManifold_gammaSP_eq_gamma0`: when $e_0 < 8 K_S$, the unique slow manifold
inside $\Gamma_0$ also lies strictly above $\max(\gamma_c(s), \gamma_{SP}(s))$ for all
$s > 0$. -/
theorem slowManifold_mem_max_gammaC_gammaSP {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) {y : ℝ → ℝ}
    (hy_sol : ∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s)
    (hy_mem : ∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s ≤ y s ∧ y s ≤ gammaImproved k₁ km₁ k₂ e₀ s) :
    ∀ s ∈ Ioi 0, max (gammaC k₁ km₁ k₂ e₀ s) (gammaSP k₁ km₁ k₂ e₀ s) < y s ∧
      y s < gammaImproved k₁ km₁ k₂ e₀ s := by
  obtain ⟨_, _, y₄, hy₄_sol, hy₄_mem, hy₄_max, _, _, _⟩ :=
    thm_slowproduct_slowManifold hk₁ hkm₁ hk₂ he₀ hlt
  have heq := slowManifold_gammaSP_eq_gamma0 hk₁ hkm₁ hk₂ he₀ hlt hy_sol hy_mem hy₄_sol
    fun s hs ↦ ⟨(hy₄_mem s hs).1.le, (hy₄_mem s hs).2.le⟩
  exact fun s hs ↦ heq hs ▸ hy₄_max s hs

/-! ### Section 5.1: Revisiting the Reich--Sel'kov Condition & Predominance -/

/-- Pointwise substrate rate predominance chain (`sm145_6-preprint.tex`, `L1114`): at any
$(s, c) \in \Gamma_{SP}$ with $s \le s^*$,
$$\mathrm{sQSSARate}(s) \le \mathrm{spQSSARate}(s) \le \dot{s}(s, c)
  \le \mathrm{improvedQSSARate}(s).$$ -/
theorem predominance_rate_chain_of_mem_regionGammaSP {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    {p : ℝ × ℝ} (hp : p ∈ regionGammaSP k₁ km₁ k₂ e₀) (hs_le : p.1 ≤ sStar k₁ km₁ k₂ e₀) :
    sQSSARate k₁ km₁ k₂ e₀ p.1 ≤ spQSSARate k₁ km₁ k₂ e₀ p.1 ∧
      spQSSARate k₁ km₁ k₂ e₀ p.1 ≤ (mmField k₁ km₁ k₂ e₀ p).1 ∧
      (mmField k₁ km₁ k₂ e₀ p).1 ≤ improvedQSSARate k₁ km₁ k₂ e₀ p.1 := by
  rw [mem_regionGammaSP_iff] at hp
  rcases eq_or_lt_of_le hp.1 with hs0 | hs_pos
  · rw [← hs0, gammaSP_zero, gammaImproved_zero] at hp
    rw [show p = (0, 0) from Prod.ext hs0.symm (by linarith [hp.2.2.1, hp.2.2.2])]
    simp [mmField_fst, mmDs_apply, sQSSARate_apply, spQSSARate_apply, improvedQSSARate_apply]
  · have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
    have hmono : ∀ {c₁ c₂}, c₁ ≤ c₂ → mmDs k₁ km₁ e₀ (p.1, c₁) ≤ mmDs k₁ km₁ e₀ (p.1, c₂) :=
      fun _ ↦ by
        rw [mmDs_eq_ks hk₁.ne', mmDs_eq_ks hk₁.ne']
        nlinarith [mul_pos hk₁ (by linarith : 0 < ksConst k₁ km₁ + p.1)]
    rw [mmField_fst, ← mmDs_on_gammaC hk₁.ne' e₀ (by linarith),
      ← mmDs_on_gammaSP hk₁.ne' (by linarith),
      ← mmDs_on_gammaImproved hk₁.ne' (by linarith) (by positivity)]
    exact ⟨hmono ((gammaC_le_gammaSP_iff hk₁ hkm₁ hk₂ he₀ hs_pos).mpr hs_le),
      hmono hp.2.2.1, hmono hp.2.2.2⟩

/-- Trajectory predominance rate chain (`L1110-1116`): when $e_0 < 8 K_S$ and
$\gamma_{SP}(s_0) > 0$, after crossing into $\Gamma_{SP}$ at $t_{\mathrm{cross\_sp}} > 0$ the
rate chain holds whenever $s(t) \le s^*$ (and unconditionally for all $t \ge t_{\mathrm{cross\_sp}}$
when $s_0 \le s^*$). -/
theorem predominance_rate_chain_traj {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (hlt : e₀ < 8 * ksConst k₁ km₁) (hgam₀ : 0 < gammaSP k₁ km₁ k₂ e₀ s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∃ t_cross_sp > (0 : ℝ),
      (∀ t ≥ t_cross_sp, traj t ∈ regionGammaSP k₁ km₁ k₂ e₀) ∧
      (∀ t ≥ t_cross_sp, (traj t).1 ≤ sStar k₁ km₁ k₂ e₀ →
        sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ spQSSARate k₁ km₁ k₂ e₀ (traj t).1 ∧
        spQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤ improvedQSSARate k₁ km₁ k₂ e₀ (traj t).1) ∧
      (s₀ ≤ sStar k₁ km₁ k₂ e₀ → ∀ t ≥ t_cross_sp,
        sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ spQSSARate k₁ km₁ k₂ e₀ (traj t).1 ∧
        spQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤ improvedQSSARate k₁ km₁ k₂ e₀ (traj t).1) := by
  intro traj
  obtain ⟨tc, htc_pos, _, _, htrap⟩ :=
    thm3_crossing_gammaSP_of_gammaSP_pos hk₁ hkm₁ hk₂ he₀ hs₀ hlt hgam₀
  refine ⟨tc, htc_pos, htrap, fun t ht hs_le ↦
      predominance_rate_chain_of_mem_regionGammaSP hk₁ hkm₁ hk₂ he₀ (htrap t ht) hs_le,
    fun hs₀_le t ht ↦ predominance_rate_chain_of_mem_regionGammaSP hk₁ hkm₁ hk₂ he₀ (htrap t ht)
      ?_⟩
  linarith [mmTraj_sum_le hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le (htc_pos.le.trans ht),
    mmTraj_nonneg_snd hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le (htc_pos.le.trans ht)]

/-- Origin tangent error comparison (`L1118-1122`): for $K < e_0$, the slow-product tangent
slope $\gamma_{SP}'(0)$ lies strictly closer to the slow eigenspace slope $m$ than $\gamma_c'(0)$;
for $e_0 < K$, the standard QSSA tangent slope $\gamma_c'(0)$ is strictly closer to $m$. -/
theorem origin_slope_error_comparison {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    (vanSlykeConst k₁ k₂ < e₀ →
      deriv (gammaC k₁ km₁ k₂ e₀) 0 < deriv (gammaSP k₁ km₁ k₂ e₀) 0 ∧
      deriv (gammaSP k₁ km₁ k₂ e₀) 0 < slowSlope k₁ km₁ k₂ e₀ ∧
      slowSlope k₁ km₁ k₂ e₀ - deriv (gammaSP k₁ km₁ k₂ e₀) 0 <
        slowSlope k₁ km₁ k₂ e₀ - deriv (gammaC k₁ km₁ k₂ e₀) 0) ∧
    (e₀ < vanSlykeConst k₁ k₂ →
      deriv (gammaSP k₁ km₁ k₂ e₀) 0 < deriv (gammaC k₁ km₁ k₂ e₀) 0 ∧
      deriv (gammaC k₁ km₁ k₂ e₀) 0 < slowSlope k₁ km₁ k₂ e₀ ∧
      slowSlope k₁ km₁ k₂ e₀ - deriv (gammaC k₁ km₁ k₂ e₀) 0 <
        slowSlope k₁ km₁ k₂ e₀ - deriv (gammaSP k₁ km₁ k₂ e₀) 0) := by
  have hdiff := gammaSP_deriv_zero_sub_gammaC_deriv_zero hk₁ hkm₁ hk₂ he₀
  have hks := ksConst_pos hk₁ hkm₁; have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hsp_lt := gammaSP_deriv_zero_lt_slowSlope hk₁ hkm₁ hk₂ he₀
  have hc_lt : deriv (gammaC k₁ km₁ k₂ e₀) 0 < slowSlope k₁ km₁ k₂ e₀ :=
    (gammaC_deriv_zero hk₁ hkm₁ hk₂).symm ▸ div_kmConst_lt_slowSlope hk₁ hkm₁ hk₂ he₀
  refine ⟨fun hK_lt ↦ ?_, fun he_lt ↦ ?_⟩
  · have := hdiff ▸ div_pos (mul_pos (mul_pos hK he₀) (sub_pos.mpr hK_lt)) (by positivity)
    exact ⟨by linarith, hsp_lt, by linarith⟩
  · have := hdiff ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hK he₀)
      (sub_neg.mpr he_lt)) (by positivity)
    exact ⟨by linarith, hc_lt, by linarith⟩

private lemma fig4_pos_panel {k₁ k₂ s₀ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hs₀ : 0 < s₀) (hs : sStar k₁ 1 k₂ 6 = s₀) :
    sStar k₁ 1 k₂ 6 = s₀ ∧ gammaSP k₁ 1 k₂ 6 s₀ = gammaC k₁ 1 k₂ 6 s₀ ∧
      (∀ s ∈ Ioo 0 s₀, gammaC k₁ 1 k₂ 6 s < gammaSP k₁ 1 k₂ 6 s) ∧
      ∀ s > s₀, gammaSP k₁ 1 k₂ 6 s < gammaC k₁ 1 k₂ 6 s :=
  ⟨hs, hs ▸ gammaSP_at_sStar hk₁ zero_lt_one hk₂ (by norm_num) (hs.symm ▸ hs₀.le),
    fun _ h ↦ (gammaC_lt_gammaSP_iff hk₁ zero_lt_one hk₂ (by norm_num) h.1).mpr (hs ▸ h.2),
    fun s h ↦ not_le.mp <| (gammaC_le_gammaSP_iff hk₁ zero_lt_one hk₂ (by norm_num)
      (by linarith)).not.mpr (by linarith [hs])⟩

/-- Figure 4 parameter witness (`\label{fig:slow_product_movement_panel}`, `L937-941`): verifies
the intersection substrate `sStar` and ordering between $\gamma_{SP}$ and $\gamma_c$ across all
four panels (`km₁ = 1, e₀ = 6`). -/
theorem fig4_parameters_witness :
    (sStar (1 / 10) 1 1 6 = -4 ∧ ∀ s > 0, gammaSP (1 / 10) 1 1 6 s < gammaC (1 / 10) 1 1 6 s) ∧
    (sStar (1 / 10) 1 (3 / 5) 6 = 0 ∧
      ∀ s > 0, gammaSP (1 / 10) 1 (3 / 5) 6 s < gammaC (1 / 10) 1 (3 / 5) 6 s) ∧
    (sStar 1 1 1 6 = 5 ∧ gammaSP 1 1 1 6 5 = gammaC 1 1 1 6 5 ∧
      (∀ s ∈ Ioo 0 5, gammaC 1 1 1 6 s < gammaSP 1 1 1 6 s) ∧
      ∀ s > 5, gammaSP 1 1 1 6 s < gammaC 1 1 1 6 s) ∧
    (sStar 1 1 (2 / 5) 6 = 14 ∧ gammaSP 1 1 (2 / 5) 6 14 = gammaC 1 1 (2 / 5) 6 14 ∧
      (∀ s ∈ Ioo 0 14, gammaC 1 1 (2 / 5) 6 s < gammaSP 1 1 (2 / 5) 6 s) ∧
      ∀ s > 14, gammaSP 1 1 (2 / 5) 6 s < gammaC 1 1 (2 / 5) 6 s) :=
  ⟨⟨by rw [sStar_def, vanSlykeConst_def]; norm_num, fun _ hs ↦ gammaSP_lt_gammaC_of_le_vanSlyke
      (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by rw [vanSlykeConst_def]; norm_num) hs⟩,
    ⟨by rw [sStar_def, vanSlykeConst_def]; norm_num, fun _ hs ↦ gammaSP_lt_gammaC_of_le_vanSlyke
      (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by rw [vanSlykeConst_def]; norm_num)
      hs⟩,
    fig4_pos_panel zero_lt_one zero_lt_one (by norm_num)
      (by rw [sStar_def, vanSlykeConst_def]; norm_num),
    fig4_pos_panel zero_lt_one (by norm_num) (by norm_num)
      (by rw [sStar_def, vanSlykeConst_def]; norm_num)⟩

/-- Figure 5 parameter witness (`\label{fig:slow_product_solutions}`, `L993-994`): for
`k₁ = km₁ = k₂ = 1`, `e₀ = 6`, we have `s* = 5`, `e₀ < 8 K_S`, and every trajectory starting at
`(s₀, 0)` with `s₀ ∈ {2, 6, 12}` satisfies `0 < γ_SP(s₀)` and crosses into `Γ_SP`. -/
theorem fig5_parameters_witness :
    sStar 1 1 1 6 = 5 ∧ (6 : ℝ) < 8 * ksConst 1 1 ∧
      ∀ s₀ ∈ ({2, 6, 12} : Set ℝ), 0 < gammaSP 1 1 1 6 s₀ ∧
        let traj := mmTraj 1 1 1 6 s₀ 0
        ∃ t_cross_sp > (0 : ℝ),
          (traj t_cross_sp).2 = gammaSP 1 1 1 6 (traj t_cross_sp).1 ∧
          (∀ t ∈ Ico 0 t_cross_sp, (traj t).2 < gammaSP 1 1 1 6 (traj t).1) ∧
          ∀ t ≥ t_cross_sp, traj t ∈ regionGammaSP 1 1 1 6 := by
  have hks : ksConst 1 1 = 1 := by rw [ksConst_def]; norm_num
  have hK : vanSlykeConst 1 1 = 1 := by rw [vanSlykeConst_def]; norm_num
  refine ⟨by rw [sStar_def, hK]; norm_num, by rw [hks]; norm_num, fun s₀ hs₀ ↦ ?_⟩
  have hs₀_pos : 0 < s₀ := by rcases hs₀ with rfl | rfl | rfl <;> norm_num
  have hgam : 0 < gammaSP 1 1 1 6 s₀ := by
    rw [gammaSP_pos_iff zero_lt_one zero_lt_one (by norm_num) hs₀_pos, hks, hK]; nlinarith
  exact ⟨hgam, thm3_crossing_gammaSP_of_gammaSP_pos zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) hs₀_pos (by rw [hks]; norm_num) hgam⟩

/-- Figure 6 parameter witness (`\label{fig:standard_fails}`, `L1084-1086`): both panels satisfy
the Reich--Sel'kov condition `ε_RS < 1`; Left (`k₁ = 1, km₁ = 100, k₂ = 10, e₀ = 6`) satisfies
`e₀ < K`, `γ_SP < γ_c`, and sQSSA origin predominance; Right (`k₂ = 4`) satisfies `K < e₀ < 8 K_S`,
`γ_c < γ_SP` on `(0, 50)`, spQSSA origin predominance, and the trajectory from `(9, 0)` enters
`Γ_SP` and obeys the Section 5.1 predominance rate chain for all `t ≥ t_cross_sp`. -/
theorem fig6_parameters_witness :
    (epsRS 1 100 10 6 = 6 / 110 ∧ epsRS 1 100 10 6 < 1 ∧ (6 : ℝ) < vanSlykeConst 1 10 ∧
      sStar 1 100 10 6 = -40 ∧ (∀ s > 0, gammaSP 1 100 10 6 s < gammaC 1 100 10 6 s) ∧
      slowSlope 1 100 10 6 - deriv (gammaC 1 100 10 6) 0 <
        slowSlope 1 100 10 6 - deriv (gammaSP 1 100 10 6) 0) ∧
    (epsRS 1 100 4 6 = 6 / 104 ∧ epsRS 1 100 4 6 < 1 ∧ vanSlykeConst 1 4 < 6 ∧
      (6 : ℝ) < 8 * ksConst 1 100 ∧ sStar 1 100 4 6 = 50 ∧
      (∀ s ∈ Ioo 0 50, gammaC 1 100 4 6 s < gammaSP 1 100 4 6 s) ∧
      slowSlope 1 100 4 6 - deriv (gammaSP 1 100 4 6) 0 <
        slowSlope 1 100 4 6 - deriv (gammaC 1 100 4 6) 0 ∧
      let traj := mmTraj 1 100 4 6 9 0
      ∃ t_cross_sp > (0 : ℝ), ∀ t ≥ t_cross_sp,
        traj t ∈ regionGammaSP 1 100 4 6 ∧
        sQSSARate 1 100 4 6 (traj t).1 ≤ spQSSARate 1 100 4 6 (traj t).1 ∧
        spQSSARate 1 100 4 6 (traj t).1 ≤ (mmField 1 100 4 6 (traj t)).1 ∧
        (mmField 1 100 4 6 (traj t)).1 ≤ improvedQSSARate 1 100 4 6 (traj t).1) := by
  have hKL : (6 : ℝ) < vanSlykeConst 1 10 := by rw [vanSlykeConst_def]; norm_num
  have hKR : vanSlykeConst 1 4 < 6 := by rw [vanSlykeConst_def]; norm_num
  have hksR : ksConst 1 100 = 100 := by rw [ksConst_def]; norm_num
  have hsR : sStar 1 100 4 6 = 50 := by rw [sStar_def, vanSlykeConst_def]; norm_num
  have heL : epsRS 1 100 10 6 = 6 / 110 := by rw [epsRS_def, kmConst_def]; norm_num
  have heR : epsRS 1 100 4 6 = 6 / 104 := by rw [epsRS_def, kmConst_def]; norm_num
  have hgamR : 0 < gammaSP 1 100 4 6 9 := by
    rw [gammaSP_pos_iff zero_lt_one (by norm_num) (by norm_num) (by norm_num), hksR,
      vanSlykeConst_def]; norm_num
  obtain ⟨tc, htc_pos, htrap, _, hchain⟩ := predominance_rate_chain_traj zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hksR]; norm_num) hgamR
  refine ⟨⟨heL, by linarith, hKL, by rw [sStar_def, vanSlykeConst_def]; norm_num,
      fun _ hs ↦ gammaSP_lt_gammaC_of_le_vanSlyke zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) hKL.le hs,
      ((origin_slope_error_comparison zero_lt_one (by norm_num) (by norm_num)
        (by norm_num)).2 hKL).2.2⟩,
    ⟨heR, by linarith, hKR, by rw [hksR]; norm_num, hsR,
      fun _ hs ↦ (gammaC_lt_gammaSP_iff zero_lt_one (by norm_num) (by norm_num) (by norm_num)
        hs.1).mpr (hsR ▸ hs.2),
      ((origin_slope_error_comparison zero_lt_one (by norm_num) (by norm_num)
        (by norm_num)).1 hKR).2.2,
      tc, htc_pos, fun t ht ↦ ⟨htrap t ht, hchain (by rw [hsR]; norm_num) t ht⟩⟩⟩

end

end Papers.arxiv_2501_06406

end
