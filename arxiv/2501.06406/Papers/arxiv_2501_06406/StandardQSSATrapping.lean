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
public import Papers.arxiv_2501_06406.CalderSiegelAntifunnel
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Standard QSSA Trapping Region $\Gamma_0$, Theorem 2, Proposition 2, and Error Bounds

Formalization of the Kumar--Josi\'c improved lower fence $\gamma(s)$ (`gammaImproved`), the
Appendix B inwardness calculation, positive invariance and narrowing anti-funnel structure of
$\Gamma_0$ (Theorem 2), Figure 3 monotonicity and trapping
witness, Proposition 2, the `\eqref{sbound}` / `\eqref{EST}`
alternating series error bounds, comparison with `\eqref{ESW}`, and the high-enzyme bound
`\eqref{sbound2}` in Srivastava, Eilertsen, Booth, and Schnell, *"Accuracy versus Predominance:
Reassessing the validity of the quasi-steady-state approximation"* (`arXiv:2501.06406v2`,
`arXiv:2501.06406`).

## Main declarations

1. **Appendix B evaluation, derivative, and strong inwardness**: `gammaImproved_zero`,
   `mmDs_on_gammaImproved`, `improvedQSSARate_neg`, `mmDs_on_gammaImproved_neg`,
   `mmDc_on_gammaImproved`, `hasDerivAt_gammaImproved`, `contDiffOn_gammaImproved`,
   `delta_gammaImproved_eq`, `delta_gammaImproved_pos`, `gammaImproved_inward_eq`,
   `gammaImproved_inward_lt_zero`, `gammaImproved_deriv_mul_add_pos`.
2. **Positive invariance of $\Gamma_0$, anti-funnel, Theorem 2, and Figure 3**:
   `regionGamma0_subset_regionGamma`, `isPositivelyInvariant_regionGamma0`,
   `mmTraj_mem_regionGamma0_of_ge_tCross`, `gammaImproved_strongLowerFence`,
   `tendsto_gammaImproved_sub_gammaC_atTop`, `isNarrowingAntifunnel_gamma0`,
   `existsUnique_slowManifold_gamma0_Ici`, `existsUnique_slowManifold_gamma0_Ioi`,
   `thm_trapping_gamma_0`, `fig3_parameters_witness`.
3. **Proposition 2, `\eqref{sbound}`, `\eqref{EST}`, and `\eqref{ESW}` comparison**:
   `mmDs_bound_of_mem_regionGamma0`, `prop_substratebound`, `prop_substratebound_deriv`,
   `improvedQSSARate_eq_sQSSARate_div_one_add_phi`, `prop_substratebound_sbound`,
   `antitoneOn_phiBound`, `strictAntiOn_phiBound`, `phiBound_zero_eq_epsRS`, `phiBound_le_epsRS`,
   `isGreatest_phiBound_Icc`, `isGreatest_phiBound_Icc_zero`, `substratebound_on_subinterval`,
   `hasSum_alternating_epsRS`, `tsum_alternating_epsRS`, `substratebound_EST`,
   `tendsto_phiBound_atTop`, `sbound_beats_ESW_at_high_e₀`.
4. **High-enzyme bound `\eqref{sbound2}`**: `isGreatest_phiBound_Icc_e₀`,
   `muBound_pos_and_lt_inv_epsRS`, `hasSum_alternating_inv_epsRS`,
   `tsum_alternating_inv_epsRS`, `substratebound_sbound2`.

## Source correspondence

- `sm145_6-preprint.tex`, `\label{sec:appendix_trapping1}` (`L1229-1287`):
  `mmDs_on_gammaImproved`, `mmDc_on_gammaImproved`, `hasDerivAt_gammaImproved`,
  `delta_gammaImproved_eq`, `delta_gammaImproved_pos`, `gammaImproved_inward_eq`,
  `gammaImproved_inward_lt_zero`.
- `sm145_6-preprint.tex`, `\label{sec:trapping}` (`L667-755`):
  `isPositivelyInvariant_regionGamma0`, `mmTraj_mem_regionGamma0_of_ge_tCross`,
  `isNarrowingAntifunnel_gamma0`, `existsUnique_slowManifold_gamma0_Ici`,
  `existsUnique_slowManifold_gamma0_Ioi`, `thm_trapping_gamma_0`, `fig3_parameters_witness`.
- `sm145_6-preprint.tex`, `\label{sec:trapping_sqss}` (`L764-830`):
  `prop_substratebound`, `prop_substratebound_deriv`,
  `improvedQSSARate_eq_sQSSARate_div_one_add_phi`, `prop_substratebound_sbound`,
  `substratebound_on_subinterval`, `substratebound_EST`, `tendsto_phiBound_atTop`,
  `sbound_beats_ESW_at_high_e₀`.
- `sm145_6-preprint.tex`, `\label{sec:trapping_rQSS}` (`L890-905`):
  `isGreatest_phiBound_Icc_e₀`, `muBound_pos_and_lt_inv_epsRS`, `hasSum_alternating_inv_epsRS`,
  `substratebound_sbound2`.

## Formalization Notes

None for the $\Gamma_0$ trapping, Proposition 2, `\eqref{sbound}`/`\eqref{EST}`, and
`\eqref{sbound2}` results formalized here.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Filter Real Set
open scoped Topology

/-! ## 1. Appendix B: Evaluation, Derivative, and Strong Inwardness of $\gamma(s)$ -/

/-- Value $\gamma(0) = 0$. -/
theorem gammaImproved_zero (k₁ km₁ k₂ e₀ : ℝ) : gammaImproved k₁ km₁ k₂ e₀ 0 = 0 := by simp

/-- Exact substitution identity for $\dot{s}(s, \gamma(s))$: equals `improvedQSSARate`. -/
theorem mmDs_on_gammaImproved {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0) :
    mmDs k₁ km₁ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) = improvedQSSARate k₁ km₁ k₂ e₀ s := by
  rw [mmDs_eq_ks hk₁, gammaImproved_apply, improvedQSSARate_apply, vanSlykeConst_def]
  set D : ℝ := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
  have hD_ne : D ≠ 0 := hD
  change -k₁ * e₀ * s +
      k₁ * (ksConst k₁ km₁ + s) *
        (e₀ * s / (ksConst k₁ km₁ + s) -
          k₂ / k₁ * e₀ * s * (kmConst k₁ km₁ k₂ + s) / ((ksConst k₁ km₁ + s) * D)) =
    -(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) / D
  field_simp [hk₁, hks, hD_ne]
  ring

/-- Strict negativity of `improvedQSSARate` for positive parameters and substrate $s > 0$. -/
theorem improvedQSSARate_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    improvedQSSARate k₁ km₁ k₂ e₀ s < 0 := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [improvedQSSARate_apply, neg_div]
  exact neg_lt_zero.mpr (div_pos (by positivity) (by positivity))

/-- Strict negativity of $\dot{s}(s, \gamma(s))$ for positive parameters and $s > 0$. -/
theorem mmDs_on_gammaImproved_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDs k₁ km₁ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) < 0 := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [mmDs_on_gammaImproved hk₁.ne' (by linarith) (by positivity)]
  exact improvedQSSARate_neg hk₁ hkm₁ hk₂ he₀ hs

/-- Exact substitution identity for $\dot{c}(s, \gamma(s))$ in Appendix B. -/
theorem mmDc_on_gammaImproved {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) =
      -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) +
        k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 /
          ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) := by
  have hadd := kmConst_eq_add k₁ km₁ k₂
  rw [mmDc_eq_km hk₁, gammaImproved_apply, hadd, vanSlykeConst_def]
  set D : ℝ := (ksConst k₁ km₁ + k₂ / k₁) * e₀ + (ksConst k₁ km₁ + k₂ / k₁ + s) ^ 2
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    rw [← vanSlykeConst_def, ← hadd]
    exact hD
  change k₁ * e₀ * s -
      k₁ * (ksConst k₁ km₁ + k₂ / k₁ + s) *
        (e₀ * s / (ksConst k₁ km₁ + s) -
          k₂ / k₁ * e₀ * s * (ksConst k₁ km₁ + k₂ / k₁ + s) / ((ksConst k₁ km₁ + s) * D)) =
    -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) +
      k₂ * e₀ * s * (ksConst k₁ km₁ + k₂ / k₁ + s) ^ 2 / ((ksConst k₁ km₁ + s) * D)
  field_simp [hk₁, hks, hD_ne]
  ring

/-- Derivative of the improved lower fence $\gamma(s)$ (`gammaImproved`) matching Appendix B. -/
theorem hasDerivAt_gammaImproved {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0) :
    let D := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
    HasDerivAt (gammaImproved k₁ km₁ k₂ e₀)
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 -
        k₂ * ksConst k₁ km₁ * e₀ * (kmConst k₁ km₁ k₂ + s) /
          (k₁ * (ksConst k₁ km₁ + s) ^ 2 * D) -
        k₂ * e₀ * s / (k₁ * (ksConst k₁ km₁ + s) * D) +
        2 * k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 /
          (k₁ * (ksConst k₁ km₁ + s) * D ^ 2)) s := by
  intro D
  have h1 : HasDerivAt (fun x ↦ e₀ * x / (ksConst k₁ km₁ + x))
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) s := by
    simpa only [gammaS_def] using hasDerivAt_gammaS (k₁ := k₁) (km₁ := km₁) (e₀ := e₀) hks
  have hnum : HasDerivAt
      (fun x ↦ vanSlykeConst k₁ k₂ * e₀ * x * (kmConst k₁ km₁ k₂ + x))
      (vanSlykeConst k₁ k₂ * e₀ * (kmConst k₁ km₁ k₂ + 2 * s)) s := by
    have ha : HasDerivAt (fun x ↦ vanSlykeConst k₁ k₂ * e₀ * x)
        (vanSlykeConst k₁ k₂ * e₀) s := by
      simpa using (hasDerivAt_id s).const_mul (vanSlykeConst k₁ k₂ * e₀)
    have hb : HasDerivAt (fun x ↦ kmConst k₁ km₁ k₂ + x) 1 s :=
      (hasDerivAt_id s).const_add (kmConst k₁ km₁ k₂)
    refine (ha.mul hb).congr_deriv ?_; ring
  have hD_deriv : HasDerivAt
      (fun x ↦ kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + x) ^ 2)
      (2 * (kmConst k₁ km₁ k₂ + s)) s := by
    have hlin : HasDerivAt (fun x ↦ kmConst k₁ km₁ k₂ + x) 1 s :=
      (hasDerivAt_id s).const_add (kmConst k₁ km₁ k₂)
    have hsq : HasDerivAt (fun x ↦ (kmConst k₁ km₁ k₂ + x) ^ 2)
        (2 * (kmConst k₁ km₁ k₂ + s)) s :=
      ((hlin.mul hlin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)).congr_deriv (by ring)
    exact hsq.const_add (kmConst k₁ km₁ k₂ * e₀)
  have hden : HasDerivAt
      (fun x ↦ (ksConst k₁ km₁ + x) *
        (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + x) ^ 2))
      (D + (ksConst k₁ km₁ + s) * (2 * (kmConst k₁ km₁ k₂ + s))) s := by
    have hks_d : HasDerivAt (fun x ↦ ksConst k₁ km₁ + x) 1 s :=
      (hasDerivAt_id s).const_add (ksConst k₁ km₁)
    refine (hks_d.mul hD_deriv).congr_deriv ?_; dsimp only [D]; ring
  have hden_ne : (ksConst k₁ km₁ + s) * D ≠ 0 := mul_ne_zero hks hD
  rw [gammaImproved_def]
  refine (h1.sub (hnum.div hden hden_ne)).congr_deriv ?_
  rw [vanSlykeConst_def]
  change ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 -
      ((k₂ / k₁) * e₀ * (kmConst k₁ km₁ k₂ + 2 * s) * ((ksConst k₁ km₁ + s) * D) -
        (k₂ / k₁) * e₀ * s * (kmConst k₁ km₁ k₂ + s) *
          (D + (ksConst k₁ km₁ + s) * (2 * (kmConst k₁ km₁ k₂ + s)))) /
        ((ksConst k₁ km₁ + s) * D) ^ 2 =
    ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 -
      k₂ * ksConst k₁ km₁ * e₀ * (kmConst k₁ km₁ k₂ + s) /
        (k₁ * (ksConst k₁ km₁ + s) ^ 2 * D) -
      k₂ * e₀ * s / (k₁ * (ksConst k₁ km₁ + s) * D) +
      2 * k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 /
        (k₁ * (ksConst k₁ km₁ + s) * D ^ 2)
  have hD_ne : D ≠ 0 := hD
  field_simp [hk₁, hks, hD_ne]
  ring

/-- Smoothness (`ContDiffOn ℝ 1`) of `gammaImproved` on `[0, ∞)` for positive rate constants and
nonnegative enzyme concentration `e₀`. -/
theorem contDiffOn_gammaImproved {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) :
    ContDiffOn ℝ 1 (gammaImproved k₁ km₁ k₂ e₀) (Ici 0) := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [gammaImproved_def]
  have h1 : ContDiffOn ℝ 1 (fun s ↦ e₀ * s / (ksConst k₁ km₁ + s)) (Ici 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn.div
      (contDiff_const.add contDiff_id).contDiffOn
      fun s hs ↦ by linarith [mem_Ici.mp hs]
  have h2 : ContDiffOn ℝ 1
      (fun s ↦ vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) /
        ((ksConst k₁ km₁ + s) *
          (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2))) (Ici 0) :=
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.add contDiff_id)).contDiffOn.div
      ((contDiff_const.add contDiff_id).mul
        (contDiff_const.add ((contDiff_const.add contDiff_id).pow 2))).contDiffOn
      fun s hs ↦ by
        have hs' : 0 ≤ s := mem_Ici.mp hs
        exact mul_ne_zero (by linarith) (by positivity)
  exact h1.sub h2

/-- Appendix B exact algebraic identity for
$\delta(s) = K_M e_0 - (K_M + s)(K_S + s)\gamma'(s)$. -/
theorem delta_gammaImproved_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    let D := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
    kmConst k₁ km₁ k₂ * e₀ -
        (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) * deriv (gammaImproved k₁ km₁ k₂ e₀) s =
      (k₂ * e₀ / (k₁ * (ksConst k₁ km₁ + s) * D ^ 2)) *
        ((kmConst k₁ km₁ k₂ * e₀) ^ 2 * s +
          2 * (kmConst k₁ km₁ k₂ * e₀) * (kmConst k₁ km₁ k₂ + s) ^ 2 * s +
          (k₂ / k₁) * (kmConst k₁ km₁ k₂ + s) ^ 3 * s +
          ksConst k₁ km₁ * (kmConst k₁ km₁ k₂ + s) ^ 2 * D +
          kmConst k₁ km₁ k₂ * e₀ * (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) * s) := by
  intro D
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hks_ne : ksConst k₁ km₁ + s ≠ 0 := by linarith
  have hD_ne : D ≠ 0 := by dsimp only [D]; positivity
  rw [(hasDerivAt_gammaImproved hk₁.ne' hks_ne hD_ne).deriv]
  have hadd := kmConst_eq_add k₁ km₁ k₂
  rw [vanSlykeConst_def] at hadd
  dsimp only [D]
  rw [hadd]
  field_simp [hk₁.ne', hks_ne, hD_ne]
  ring

/-- Strict positivity of $\delta(s) = K_M e_0 - (K_M + s)(K_S + s)\gamma'(s)$ for all $s \ge 0$. -/
theorem delta_gammaImproved_pos {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    0 < kmConst k₁ km₁ k₂ * e₀ -
      (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) * deriv (gammaImproved k₁ km₁ k₂ e₀) s := by
  rw [delta_gammaImproved_eq hk₁ hkm₁ hk₂ he₀ hs]
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hD : 0 < kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 := by positivity
  have hfac : 0 < k₂ * e₀ /
      (k₁ * (ksConst k₁ km₁ + s) *
        (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) ^ 2) := by positivity
  have hterm : 0 < ksConst k₁ km₁ * (kmConst k₁ km₁ k₂ + s) ^ 2 *
      (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) := by positivity
  have hrest : 0 ≤ (kmConst k₁ km₁ k₂ * e₀) ^ 2 * s +
      2 * (kmConst k₁ km₁ k₂ * e₀) * (kmConst k₁ km₁ k₂ + s) ^ 2 * s +
      (k₂ / k₁) * (kmConst k₁ km₁ k₂ + s) ^ 3 * s +
      kmConst k₁ km₁ k₂ * e₀ * (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) * s := by
    positivity
  exact mul_pos hfac (by linarith)

/-- Exact Appendix B inwardness identity for $\dot{c}(s, \gamma(s)) - \gamma'(s)\dot{s}(s,
\gamma(s))$. -/
theorem gammaImproved_inward_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hks : ksConst k₁ km₁ + s ≠ 0)
    (hD : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) -
        deriv (gammaImproved k₁ km₁ k₂ e₀) s *
          mmDs k₁ km₁ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) =
      -(k₂ * e₀ * s) /
          ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) *
        (kmConst k₁ km₁ k₂ * e₀ -
          (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) *
            deriv (gammaImproved k₁ km₁ k₂ e₀) s) := by
  rw [mmDc_on_gammaImproved hk₁ hks hD, mmDs_on_gammaImproved hk₁ hks hD, improvedQSSARate_apply]
  set D : ℝ := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
  have hD_ne : D ≠ 0 := hD
  change -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) +
      k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 / ((ksConst k₁ km₁ + s) * D) -
      deriv (gammaImproved k₁ km₁ k₂ e₀) s * (-(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) / D) =
    -(k₂ * e₀ * s) / ((ksConst k₁ km₁ + s) * D) *
      (kmConst k₁ km₁ k₂ * e₀ -
        (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s) * deriv (gammaImproved k₁ km₁ k₂ e₀) s)
  field_simp [hks, hD_ne]
  dsimp only [D]
  ring

/-- Strict inwardness `\eqref{eq:ineq1}` along the improved lower fence $\gamma(s)$ for all
$s > 0$. -/
theorem gammaImproved_inward_lt_zero {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) -
        deriv (gammaImproved k₁ km₁ k₂ e₀) s *
          mmDs k₁ km₁ e₀ (s, gammaImproved k₁ km₁ k₂ e₀ s) < 0 := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hks_ne : ksConst k₁ km₁ + s ≠ 0 := by linarith
  have hD_pos : 0 < kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 := by positivity
  rw [gammaImproved_inward_eq hk₁.ne' hks_ne hD_pos.ne']
  have hpref : -(k₂ * e₀ * s) /
      ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2)) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos (by positivity) (by positivity))
  exact mul_neg_of_neg_of_pos hpref (delta_gammaImproved_pos hk₁ hkm₁ hk₂ he₀ hs.le)

/-- Unconditional positivity of $\gamma'(s)(K_S + s) + (K_M + s)$ for all $s \ge 0$, which ensures
monotonicity of the barrier derivative above $c = \gamma(s)$ without assuming $\gamma'(s) \ge 0$. -/
theorem gammaImproved_deriv_mul_add_pos {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    0 < deriv (gammaImproved k₁ km₁ k₂ e₀) s * (ksConst k₁ km₁ + s) +
      (kmConst k₁ km₁ k₂ + s) := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hks_pos : 0 < ksConst k₁ km₁ + s := by linarith
  have hkm_pos : 0 < kmConst k₁ km₁ k₂ + s := by linarith
  set D := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  rw [(hasDerivAt_gammaImproved hk₁.ne' hks_pos.ne' hD_pos.ne').deriv]
  have hid :
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 -
        k₂ * ksConst k₁ km₁ * e₀ * (kmConst k₁ km₁ k₂ + s) /
          (k₁ * (ksConst k₁ km₁ + s) ^ 2 * D) -
        k₂ * e₀ * s / (k₁ * (ksConst k₁ km₁ + s) * D) +
        2 * k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 /
          (k₁ * (ksConst k₁ km₁ + s) * D ^ 2)) * (ksConst k₁ km₁ + s) +
        (kmConst k₁ km₁ k₂ + s) =
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s)) *
          ((kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s)) / D) +
        (kmConst k₁ km₁ k₂ ^ 2 * e₀ + ksConst k₁ km₁ * e₀ * s +
          (kmConst k₁ km₁ k₂ + s) ^ 3) / D +
        2 * vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 / D ^ 2 := by
    have hadd := kmConst_eq_add k₁ km₁ k₂
    rw [vanSlykeConst_def] at hadd ⊢
    dsimp only [D]
    rw [hadd]
    field_simp [hk₁.ne', hks_pos.ne', hD_pos.ne']
    ring
  rw [hid]
  have h1 : 0 ≤ (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s)) *
      ((kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) * (ksConst k₁ km₁ + s)) / D) := by
    positivity
  have h2 : 0 < (kmConst k₁ km₁ k₂ ^ 2 * e₀ + ksConst k₁ km₁ * e₀ * s +
      (kmConst k₁ km₁ k₂ + s) ^ 3) / D := by positivity
  have h3 : 0 ≤ 2 * vanSlykeConst k₁ k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s) ^ 2 / D ^ 2 := by
    positivity
  linarith

/-! ## 2. Positive Invariance of $\Gamma_0$, Anti-Funnel, Theorem 2, and Figure 3 -/

/-- Inclusion $\Gamma_0 \subseteq \Gamma$ for positive rate constants and $e_0 \ge 0$. -/
theorem regionGamma0_subset_regionGamma {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) :
    regionGamma0 k₁ km₁ k₂ e₀ ⊆ regionGamma k₁ km₁ k₂ e₀ := by
  intro p hp
  rw [mem_regionGamma0_iff] at hp
  rw [mem_regionGamma_iff]
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hgam_le : gammaImproved k₁ km₁ k₂ e₀ p.1 ≤ gammaS k₁ km₁ e₀ p.1 := by
    rw [gammaImproved_apply, gammaS_apply, sub_le_self_iff]
    exact div_nonneg (by have := hp.1; positivity) (by have := hp.1; positivity)
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hgam_le⟩

private lemma gammaImproved_lt_e₀ {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    gammaImproved k₁ km₁ k₂ e₀ s < e₀ := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have h1 : gammaImproved k₁ km₁ k₂ e₀ s ≤ gammaS k₁ km₁ e₀ s := by
    rw [gammaImproved_apply, gammaS_apply, sub_le_self_iff]
    exact div_nonneg (by positivity) (by positivity)
  have h2 : gammaS k₁ km₁ e₀ s < e₀ := by
    rw [gammaS_apply, div_lt_iff₀ (by linarith)]
    nlinarith
  exact h1.trans_lt h2

private lemma le_gammaImproved_of_init {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs_pos : ∀ t ≥ 0, 0 < (x t).1) (hinit : (x 0).2 ≤ gammaImproved k₁ km₁ k₂ e₀ (x 0).1) :
    ∀ t ≥ 0, (x t).2 ≤ gammaImproved k₁ km₁ k₂ e₀ (x t).1 := by
  intro t ht
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  let g : ℝ → ℝ := fun τ ↦ gammaImproved k₁ km₁ k₂ e₀ (x τ).1 - (x τ).2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((contDiffOn_gammaImproved hk₁ hkm₁ hk₂ he₀.le).continuousOn.comp
      (continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      fun τ hτ ↦ (hs_pos τ hτ.1).le).fun_sub
      (continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
  have hg_deriv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt g
      (deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 * mmDs k₁ km₁ e₀ (x τ) -
        mmDc k₁ km₁ k₂ e₀ (x τ)) (Ici τ) τ := fun τ hτ ↦ by
    have hd1 : HasDerivWithinAt (fun u ↦ (x u).1) (mmDs k₁ km₁ e₀ (x τ)) (Ici τ) τ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv (mmField_fst k₁ km₁ k₂ e₀ (x τ))
    have hd2 : HasDerivWithinAt (fun u ↦ (x u).2) (mmDc k₁ km₁ k₂ e₀ (x τ)) (Ici τ) τ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv (mmField_snd k₁ km₁ k₂ e₀ (x τ))
    have hsτ := hs_pos τ hτ.1
    have hgam_d := hasDerivAt_gammaImproved (k₁ := k₁) (km₁ := km₁) (k₂ := k₂) (e₀ := e₀)
      (s := (x τ).1) hk₁.ne' (by linarith) (by positivity)
    exact ((hgam_d.congr_deriv hgam_d.deriv.symm).comp_hasDerivWithinAt τ hd1).fun_sub hd2
  have hg_sign : ∀ τ ∈ Ico 0 t, g τ < 0 →
      0 ≤ deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 * mmDs k₁ km₁ e₀ (x τ) -
        mmDc k₁ km₁ k₂ e₀ (x τ) := fun τ hτ hlt ↦ by
    have hsτ := hs_pos τ hτ.1
    have hinw := gammaImproved_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hsτ
    have hc_gt : gammaImproved k₁ km₁ k₂ e₀ (x τ).1 < (x τ).2 := sub_lt_zero.mp hlt
    have hdiff : (deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 * mmDs k₁ km₁ e₀ (x τ) -
          mmDc k₁ km₁ k₂ e₀ (x τ)) -
        (deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 *
            mmDs k₁ km₁ e₀ ((x τ).1, gammaImproved k₁ km₁ k₂ e₀ (x τ).1) -
          mmDc k₁ km₁ k₂ e₀ ((x τ).1, gammaImproved k₁ km₁ k₂ e₀ (x τ).1)) =
        ((x τ).2 - gammaImproved k₁ km₁ k₂ e₀ (x τ).1) * k₁ *
          (deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 * (ksConst k₁ km₁ + (x τ).1) +
            (kmConst k₁ km₁ k₂ + (x τ).1)) := by
      rw [show x τ = ((x τ).1, (x τ).2) from rfl]
      simp only [mmDs_eq_ks hk₁.ne', mmDc_eq_km hk₁.ne']
      ring
    have hpos : 0 < ((x τ).2 - gammaImproved k₁ km₁ k₂ e₀ (x τ).1) * k₁ *
        (deriv (gammaImproved k₁ km₁ k₂ e₀) (x τ).1 * (ksConst k₁ km₁ + (x τ).1) +
          (kmConst k₁ km₁ k₂ + (x τ).1)) :=
      mul_pos (mul_pos (sub_pos.mpr hc_gt) hk₁)
        (gammaImproved_deriv_mul_add_pos hk₁ hkm₁ hk₂ he₀ hsτ.le)
    linarith
  have hres := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hg_cont (sub_nonneg.mpr hinit)
    hg_deriv hg_sign t ⟨ht, le_rfl⟩
  exact sub_nonneg.mp hres

/-- Positive invariance of the standard QSSA trapping region
$\Gamma_0 = \{(s, c) \in \mathbb{R}^2_{\ge 0} : \gamma_c(s) \le c \le \gamma(s)\}$
under `mmField`. -/
theorem isPositivelyInvariant_regionGamma0 {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGamma0 k₁ km₁ k₂ e₀) := by
  intro x hx hx0 t ht
  rw [mem_regionGamma0_iff] at hx0 ⊢
  rcases eq_or_lt_of_le hx0.1 with hs0 | hs0_pos
  · have hc0 : (x 0).2 = 0 := by
      have h1 := hx0.2.2.1; have h2 := hx0.2.2.2
      rw [← hs0, gammaC_zero] at h1; rw [← hs0, gammaImproved_zero] at h2; linarith
    have hx0_eq : x 0 = (0, 0) := Prod.ext hs0.symm hc0
    have hconst : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (0, 0) (fun _ ↦ (0, 0)) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun τ _ ↦ by
        rw [show mmField k₁ km₁ k₂ e₀ (0, 0) = (0, 0) by
          simp [mmField_apply, mmDs_apply, mmDc_apply]]
        exact hasDerivWithinAt_const τ (Ici 0) (0, 0)⟩
    have h1 := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le le_rfl le_rfl he₀.le
      (hx0_eq ▸ hx) ht
    have h2 := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le le_rfl le_rfl he₀.le
      hconst ht
    have hxt : x t = (0, 0) := h1.trans h2.symm
    rw [hxt, gammaC_zero, gammaImproved_zero]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hx0_gam : x 0 ∈ regionGamma k₁ km₁ k₂ e₀ :=
      regionGamma0_subset_regionGamma hk₁ hkm₁ hk₂ he₀.le (mem_regionGamma0_iff.mpr hx0)
    have hgam_t := mem_regionGamma_iff.mp
      (isPositivelyInvariant_regionGamma hk₁ hkm₁ hk₂ he₀ x hx hx0_gam t ht)
    have hce₀ : (x 0).2 ≤ e₀ := hx0.2.2.2.trans (gammaImproved_lt_e₀ hk₁ hkm₁ hk₂ he₀ hx0.1).le
    have htraj_eq := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le
      hx0.1 hx0.2.1 hce₀ hx
    have hs_pos : ∀ τ ≥ 0, 0 < (x τ).1 := fun τ hτ ↦ by
      rw [htraj_eq hτ]
      exact (mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs0_pos hx0.2.1 hce₀).1 τ hτ
    exact ⟨hgam_t.1, hgam_t.2.1, hgam_t.2.2.1,
      le_gammaImproved_of_init hk₁ hkm₁ hk₂ he₀ hx hs_pos hx0.2.2.2 t ht⟩

/-- Every trajectory `mmTraj` starting at `(s₀, 0)` with `s₀ > 0` enters and remains in
`regionGamma0 k₁ km₁ k₂ e₀` for all `t ≥ tCross k₁ km₁ k₂ e₀ s₀`. -/
theorem mmTraj_mem_regionGamma0_of_ge_tCross {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      mmTraj k₁ km₁ k₂ e₀ s₀ 0 t ∈ regionGamma0 k₁ km₁ k₂ e₀ := by
  let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
  let tc := tCross k₁ km₁ k₂ e₀ s₀
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have hcross := tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  have htc_mem : traj tc ∈ regionGamma0 k₁ km₁ k₂ e₀ := by
    have hstc_pos : 0 < (traj tc).1 := hpos.1 tc hcross.1.le
    rw [mem_regionGamma0_iff]
    exact ⟨hstc_pos.le, (hpos.2 tc hcross.1).1.le, hcross.2.1.symm.le,
      hcross.2.1.le.trans (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hstc_pos).1.le⟩
  have hsh : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (traj (0 + tc))
      (fun u ↦ traj (u + tc)) := by simpa only [zero_add] using hx.shift hcross.1.le
  intro t ht
  simpa [traj, tc, sub_add_cancel] using
    isPositivelyInvariant_regionGamma0 hk₁ hkm₁ hk₂ he₀ (fun u ↦ traj (u + tc)) hsh
      (by simpa only [zero_add] using htc_mem) (t - tc) (sub_nonneg.mpr ht)

/-- $\gamma$ (`gammaImproved`) is a $C^1$ strong lower fence (`ODE.IsStrongLowerFenceOn`) for
`mmSlope` on `[a, ∞)` whenever $a > 0$. -/
theorem gammaImproved_strongLowerFence {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ODE.IsStrongLowerFenceOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) (gammaImproved k₁ km₁ k₂ e₀) := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  refine ODE.IsStrongLowerFenceOn.of_hasDerivAt
    ((contDiffOn_gammaImproved hk₁ hkm₁ hk₂ he₀.le).mono (Ici_subset_Ici.mpr ha.le))
    (uniqueDiffOn_Ici a)
    (fun s hs ↦ hasDerivAt_gammaImproved hk₁.ne'
      (by have := ha.trans_le (mem_Ici.mp hs); linarith)
      (by have := ha.trans_le (mem_Ici.mp hs); positivity))
    fun s hs ↦ ?_
  have hs_pos : 0 < s := ha.trans_le (mem_Ici.mp hs)
  have hgam_d := hasDerivAt_gammaImproved (k₁ := k₁) (km₁ := km₁) (k₂ := k₂) (e₀ := e₀) (s := s)
    hk₁.ne' (by linarith) (by positivity)
  rw [← hgam_d.deriv, ← mmDc_div_mmDs_eq_mmSlope hk₁.ne',
    lt_div_iff_of_neg (mmDs_on_gammaImproved_neg hk₁ hkm₁ hk₂ he₀ hs_pos)]
  exact sub_lt_zero.mp (gammaImproved_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs_pos)

/-- Vanishing vertical width $|\gamma(s) - \gamma_c(s)| \to 0$ as $s \to \infty$. -/
theorem tendsto_gammaImproved_sub_gammaC_atTop {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) :
    Tendsto (fun s ↦ |gammaImproved k₁ km₁ k₂ e₀ s - gammaC k₁ km₁ k₂ e₀ s|) atTop (𝓝 0) := by
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  let C : ℝ := vanSlykeConst k₁ k₂ * e₀ ^ 2 / kmConst k₁ km₁ k₂
  have htop : Tendsto (fun s : ℝ ↦ C * s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [gammaImproved_sub_gammaC_eq hk₁ hkm₁ hk₂ he₀ hs.le,
    abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  have hden1 : s ≤ ksConst k₁ km₁ + s := by linarith
  have hden2 : s ≤ kmConst k₁ km₁ k₂ + s := by linarith
  have hden3 : kmConst k₁ km₁ k₂ ^ 2 ≤
      kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 := by nlinarith
  have hden_lb : kmConst k₁ km₁ k₂ ^ 2 * s ^ 2 ≤
      (ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
        (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) := by
    have h12 : s * s ≤ (ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) :=
      mul_le_mul hden1 hden2 hs.le (by linarith)
    calc kmConst k₁ km₁ k₂ ^ 2 * s ^ 2
        = (s * s) * kmConst k₁ km₁ k₂ ^ 2 := by ring
      _ ≤ (ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
            (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2) :=
          mul_le_mul h12 hden3 (sq_nonneg _) (by positivity)
  calc vanSlykeConst k₁ k₂ * kmConst k₁ km₁ k₂ * e₀ ^ 2 * s /
        ((ksConst k₁ km₁ + s) * (kmConst k₁ km₁ k₂ + s) *
          (kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2))
      ≤ vanSlykeConst k₁ k₂ * kmConst k₁ km₁ k₂ * e₀ ^ 2 * s /
          (kmConst k₁ km₁ k₂ ^ 2 * s ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
    _ = C * s⁻¹ := by
        dsimp only [C]
        field_simp [hkm.ne', hs.ne']

/-- $(\gamma_c, \gamma)$ forms a narrowing anti-funnel (`ODE.IsNarrowingAntifunnel`) for
$c'(s) = \mathrm{mmSlope}(s, c)$ on `[a, ∞)` for every $a > 0$. -/
theorem isNarrowingAntifunnel_gamma0 {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ODE.IsNarrowingAntifunnel (mmSlope k₁ km₁ k₂ e₀) a ⊤
      (gammaC k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀) := by
  refine ⟨WithTop.coe_lt_top a,
    ⟨by simpa only [ODE.antifunnelInterval_top] using
        (gammaImproved_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha).isLowerFenceOn,
      by simpa only [ODE.antifunnelInterval_top] using
        (gammaC_strongUpperFence hk₁ hkm₁ hk₂ he₀ ha).isUpperFenceOn,
      fun s hs ↦ ?_⟩, ?_⟩
  · rw [ODE.antifunnelInterval_top] at hs
    exact (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ (ha.trans_le hs)).1
  · rw [ODE.antifunnelFilter_top]
    exact tendsto_gammaImproved_sub_gammaC_atTop hk₁ hkm₁ hk₂ he₀.le

/-- Existence and uniqueness of the slow manifold $S_0^\varepsilon$ inside $\Gamma_0$ on
`[a, ∞)` for any $a > 0$ via the Hubbard--West narrowing anti-funnel theorem. -/
theorem existsUnique_slowManifold_gamma0_Ici {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ∃ y : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) y ∧
      (∀ s ∈ Ici a, gammaC k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) z →
        (∀ s ∈ Ici a, gammaC k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ici a) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_const.mul continuous_fst).sub
      ((continuous_const.add continuous_fst).mul continuous_snd))
    continuous_const
  have hU_sub : ODE.antifunnelRegion (ODE.antifunnelInterval a ⊤)
      (gammaC k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀) ⊆ U := by
    intro p hp
    rw [ODE.mem_antifunnelRegion_iff, ODE.antifunnelInterval_top] at hp
    have hs_pos : 0 < p.1 := ha.trans_le hp.1
    have hp_lt := hp.2.2.trans_lt (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs_pos).2
    exact (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs_pos hp_lt).ne'
  have hnarrow := isNarrowingAntifunnel_gamma0 hk₁ hkm₁ hk₂ he₀ ha
  simpa only [ODE.antifunnelInterval_top] using
    ODE.existsUnique_narrowing_antifunnel_solution (WithTop.coe_lt_top a)
      (by simpa only [ODE.antifunnelInterval_top] using
        gammaImproved_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha)
      (by simpa only [ODE.antifunnelInterval_top] using
        gammaC_strongUpperFence hk₁ hkm₁ hk₂ he₀ ha)
      hnarrow.2.1.2.2 hnarrow.2.2 hU_open hU_sub contDiffOn_mmSlope
      fun s hs c hc ↦ by
        rw [ODE.antifunnelInterval_top] at hs
        have hs_pos : 0 < s := ha.trans_le hs
        exact deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le hs_pos
          (hc.2.trans (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs_pos).2)

/-- Global existence and uniqueness of the slow manifold $S_0^\varepsilon$ inside $\Gamma_0$ on
`(0, ∞)` by exhausting $(0, \infty) = \bigcup_{a > 0} [a, \infty)$. -/
theorem existsUnique_slowManifold_gamma0_Ioi {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ∃ y : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s) ∧
      (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt z (mmSlope k₁ km₁ k₂ e₀ s (z s)) s) →
        (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ioi 0) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_const.mul continuous_fst).sub
      ((continuous_const.add continuous_fst).mul continuous_snd))
    continuous_const
  have hU_sub : ODE.antifunnelRegion (Ioi 0)
      (gammaC k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀) ⊆ U := by
    intro p hp
    rw [ODE.mem_antifunnelRegion_iff] at hp
    have hp_lt := hp.2.2.trans_lt (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hp.1).2
    exact (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hp.1 hp_lt).ne'
  refine ODE.existsUnique_Ioi_antifunnel_solution
    ((contDiffOn_gammaImproved hk₁ hkm₁ hk₂ he₀.le).mono Ioi_subset_Ici_self)
    ((contDiffOn_gammaC hk₁ hkm₁ hk₂ e₀).mono Ioi_subset_Ici_self)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (fun s hs ↦ (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).1)
    (tendsto_gammaImproved_sub_gammaC_atTop hk₁ hkm₁ hk₂ he₀.le) hU_open hU_sub contDiffOn_mmSlope
    fun s hs c hc ↦ deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le hs
      (hc.2.trans_lt (gammaC_lt_gammaImproved_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).2)
  · have hs_pos : 0 < s := hs
    rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne',
      lt_div_iff_of_neg (mmDs_on_gammaImproved_neg hk₁ hkm₁ hk₂ he₀ hs_pos)]
    exact sub_lt_zero.mp (gammaImproved_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs_pos)
  · have hs_pos : 0 < s := hs
    have hkm := kmConst_pos hk₁ hkm₁ hk₂
    have hden : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
    rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', mmDc_on_gammaC hk₁.ne' e₀ hden, zero_div,
      (hasDerivAt_gammaC hden).deriv]
    positivity

/-- **Theorem 2**: $\Gamma_0$ is a positively invariant narrowing
anti-funnel containing a unique slow manifold $S_0^\varepsilon$ on $(0, \infty)$ that approaches
the origin tangentially with slope `slowSlope k₁ km₁ k₂ e₀`. -/
theorem thm_trapping_gamma_0 {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGamma0 k₁ km₁ k₂ e₀) ∧
      (∀ a > 0, ODE.IsNarrowingAntifunnel (mmSlope k₁ km₁ k₂ e₀) a ⊤
        (gammaC k₁ km₁ k₂ e₀) (gammaImproved k₁ km₁ k₂ e₀)) ∧
      ∃ y : ℝ → ℝ,
        (∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s) ∧
        (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s < y s ∧ y s < gammaImproved k₁ km₁ k₂ e₀ s) ∧
        Tendsto (fun s ↦ y s / s) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
        Tendsto (deriv y) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
        ∀ z : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt z (mmSlope k₁ km₁ k₂ e₀ s (z s)) s) →
          (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ gammaImproved k₁ km₁ k₂ e₀ s) →
          EqOn z y (Ioi 0) := by
  obtain ⟨y, hy_sol, hy_mem, hy_uniq⟩ := existsUnique_slowManifold_gamma0_Ioi hk₁ hkm₁ hk₂ he₀
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hy_slope := tendsto_slope_phaseCurve_of_hasDerivAt hk₁ hkm₁ hk₂ he₀ zero_lt_one
    (fun s hs ↦ hy_sol s hs.1) fun s hs ↦ by
      have hgamC_nn : 0 ≤ gammaC k₁ km₁ k₂ e₀ s := by
        rw [gammaC_apply]
        exact div_nonneg (mul_nonneg he₀.le hs.1.le) (by linarith [hs.1])
      exact regionGamma0_subset_regionGamma hk₁ hkm₁ hk₂ he₀.le
        (mem_regionGamma0_iff.mpr ⟨hs.1.le, hgamC_nn.trans (hy_mem s hs.1).1.le,
          (hy_mem s hs.1).1.le, (hy_mem s hs.1).2.le⟩)
  exact ⟨isPositivelyInvariant_regionGamma0 hk₁ hkm₁ hk₂ he₀,
    fun a ha ↦ isNarrowingAntifunnel_gamma0 hk₁ hkm₁ hk₂ he₀ ha,
    y, hy_sol, hy_mem, hy_slope.1, hy_slope.2, hy_uniq⟩

/-- Figure 3 parameter witness: for
`k₁ = km₁ = k₂ = 1`, `e₀ = 6`, the curves $\gamma_c, \gamma, \gamma_s$ are strictly increasing on
`[0, ∞)` with $\gamma_c(s) < \gamma(s) < \gamma_s(s)$ for all $s > 0$, and every trajectory
starting at `(s₀, 0)` with `s₀ ∈ {1, 2, 3, 4, 5, 6}` crosses into and stays in $\Gamma_0$ for
all $t \ge t_{\mathrm{cross}} > 0$. -/
theorem fig3_parameters_witness :
    StrictMonoOn (gammaC 1 1 1 6) (Ici 0) ∧
      StrictMonoOn (gammaImproved 1 1 1 6) (Ici 0) ∧
      StrictMonoOn (gammaS 1 1 6) (Ici 0) ∧
      (∀ s > 0, gammaC 1 1 1 6 s < gammaImproved 1 1 1 6 s ∧
        gammaImproved 1 1 1 6 s < gammaS 1 1 6 s) ∧
      ∀ s₀ ∈ ({1, 2, 3, 4, 5, 6} : Set ℝ),
        0 < tCross 1 1 1 6 s₀ ∧
          ∀ t ≥ tCross 1 1 1 6 s₀, mmTraj 1 1 1 6 s₀ 0 t ∈ regionGamma0 1 1 1 6 := by
  have hk₁ : (0 : ℝ) < 1 := zero_lt_one
  have he₀ : (0 : ℝ) < 6 := by norm_num
  have hks_eq : ksConst 1 1 = 1 := by rw [ksConst_def]; norm_num
  have hkm_eq : kmConst 1 1 1 = 2 := by rw [kmConst_def]; norm_num
  have hgammaC_mono : StrictMonoOn (gammaC 1 1 1 6) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (contDiffOn_gammaC hk₁ hk₁ hk₁ 6).continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have hden : kmConst 1 1 1 + s ≠ 0 := by rw [hkm_eq]; linarith
    rw [(hasDerivAt_gammaC hden).deriv, hkm_eq]
    positivity
  have hgammaS_mono : StrictMonoOn (gammaS 1 1 6) (Ici 0) := by
    have hcont : ContinuousOn (gammaS 1 1 6) (Ici 0) := by
      rw [gammaS_def]
      exact (continuousOn_const.fun_mul continuousOn_id).div
        (continuousOn_const.fun_add continuousOn_id)
        fun s hs ↦ by rw [hks_eq]; linarith [mem_Ici.mp hs]
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have hden : ksConst 1 1 + s ≠ 0 := by rw [hks_eq]; linarith
    rw [(hasDerivAt_gammaS hden).deriv, hks_eq]
    positivity
  have hgammaI_mono : StrictMonoOn (gammaImproved 1 1 1 6) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (contDiffOn_gammaImproved hk₁ hk₁ hk₁ he₀.le).continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have hden1 : ksConst 1 1 + s ≠ 0 := by rw [hks_eq]; linarith
    have hden2 : kmConst 1 1 1 * 6 + (kmConst 1 1 1 + s) ^ 2 ≠ 0 := by rw [hkm_eq]; positivity
    rw [(hasDerivAt_gammaImproved hk₁.ne' hden1 hden2).deriv, hks_eq, hkm_eq]
    set D : ℝ := 2 * 6 + (2 + s) ^ 2
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hnum_eq :
        1 * 6 / (1 + s) ^ 2 - 1 * 1 * 6 * (2 + s) / (1 * (1 + s) ^ 2 * D) -
          1 * 6 * s / (1 * (1 + s) * D) +
          2 * 1 * 6 * s * (2 + s) ^ 2 / (1 * (1 + s) * D ^ 2) =
        6 * (D * (14 + 2 * s) + 2 * s * (1 + s) * (2 + s) ^ 2) / ((1 + s) ^ 2 * D ^ 2) := by
      dsimp only [D]
      field_simp [show (1 : ℝ) + s ≠ 0 by linarith, hD_pos.ne']
      ring
    rw [hnum_eq]
    positivity
  refine ⟨hgammaC_mono, hgammaI_mono, hgammaS_mono,
    fun s hs ↦ gammaC_lt_gammaImproved_lt_gammaS hk₁ hk₁ hk₁ he₀ hs, fun s₀ hs₀ ↦ ?_⟩
  have hs₀_pos : 0 < s₀ := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs₀
    rcases hs₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨(tCross_spec hk₁ hk₁ hk₁ he₀ hs₀_pos).1,
    mmTraj_mem_regionGamma0_of_ge_tCross hk₁ hk₁ hk₂_one he₀ hs₀_pos⟩
where
  hk₂_one : (0 : ℝ) < 1 := zero_lt_one

/-! ## 3. Proposition 2, `\eqref{sbound}`, `\eqref{EST}`, and `\eqref{ESW}` Comparison -/

/-- Pointwise rate bound `sQSSARate(s) ≤ mmDs(s, c) ≤ improvedQSSARate(s)` at any point
`(s, c) ∈ Γ_0`. -/
theorem mmDs_bound_of_mem_regionGamma0 {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    {p : ℝ × ℝ} (hp : p ∈ regionGamma0 k₁ km₁ k₂ e₀) :
    sQSSARate k₁ km₁ k₂ e₀ p.1 ≤ (mmField k₁ km₁ k₂ e₀ p).1 ∧
      (mmField k₁ km₁ k₂ e₀ p).1 ≤ improvedQSSARate k₁ km₁ k₂ e₀ p.1 := by
  rw [mem_regionGamma0_iff] at hp
  have hp1 : 0 ≤ p.1 := hp.1
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hkm_den : kmConst k₁ km₁ k₂ + p.1 ≠ 0 := by linarith
  have hks_den : ksConst k₁ km₁ + p.1 ≠ 0 := by linarith
  have hD_den : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + p.1) ^ 2 ≠ 0 := by positivity
  have hcoeff : 0 < k₁ * (ksConst k₁ km₁ + p.1) := by positivity
  rw [mmField_fst, ← mmDs_on_gammaC hk₁.ne' e₀ hkm_den,
    ← mmDs_on_gammaImproved hk₁.ne' hks_den hD_den]
  have hmono : ∀ c₁ c₂ : ℝ, c₁ ≤ c₂ →
      mmDs k₁ km₁ e₀ (p.1, c₁) ≤ mmDs k₁ km₁ e₀ (p.1, c₂) := fun c₁ c₂ hle ↦ by
    rw [mmDs_eq_ks hk₁.ne', mmDs_eq_ks hk₁.ne']
    nlinarith
  exact ⟨hmono _ _ hp.2.2.1, by simpa using hmono _ _ hp.2.2.2⟩

/-- **Proposition 2** (`\label{prop:substratebound}`, `\eqref{eq:substratebound}`): for the
Michaelis--Menten system with initial condition `(s, c)(0) = (s₀, 0)` and `s₀ > 0`,
$$-\frac{k_2 e_0 s}{K_M + s} \le \dot{s} \le -\frac{k_2 e_0 s (K_M + s)}{K_M e_0 + (K_M + s)^2}$$
holds for all $t \ge t_{\mathrm{cross}}$. -/
theorem prop_substratebound {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤ improvedQSSARate k₁ km₁ k₂ e₀ (traj t).1 :=
  fun t ht ↦ mmDs_bound_of_mem_regionGamma0 hk₁ hkm₁ hk₂ he₀
    (mmTraj_mem_regionGamma0_of_ge_tCross hk₁ hkm₁ hk₂ he₀ hs₀ t ht)

/-- Derivative form of Proposition 2 (`\eqref{eq:substratebound}`) directly bounding
$\frac{d}{dt} s(t)$ for all $t \ge t_{\mathrm{cross}}$. -/
theorem prop_substratebound_deriv {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ deriv (fun τ ↦ (traj τ).1) t ∧
        deriv (fun τ ↦ (traj τ).1) t ≤ improvedQSSARate k₁ km₁ k₂ e₀ (traj t).1 := by
  intro traj t ht
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have ht_pos : 0 < t := (tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀).1.trans_le ht
  have hd : HasDerivAt (fun τ ↦ (traj τ).1) (mmField k₁ km₁ k₂ e₀ (traj t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht_pos)
  rw [hd.deriv]
  exact prop_substratebound hk₁ hkm₁ hk₂ he₀ hs₀ t ht

/-- Factorized identity relating `improvedQSSARate` and `sQSSARate` via `phiBound`
(`\eqref{sbound}`). -/
theorem improvedQSSARate_eq_sQSSARate_div_one_add_phi {k₁ km₁ k₂ e₀ s : ℝ}
    (hkm : kmConst k₁ km₁ k₂ + s ≠ 0)
    (hD : kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2 ≠ 0) :
    improvedQSSARate k₁ km₁ k₂ e₀ s =
      sQSSARate k₁ km₁ k₂ e₀ s * (1 / (1 + phiBound k₁ km₁ k₂ e₀ s)) := by
  rw [improvedQSSARate_apply, sQSSARate_apply, phiBound_apply]
  set D : ℝ := kmConst k₁ km₁ k₂ * e₀ + (kmConst k₁ km₁ k₂ + s) ^ 2
  have hD_ne : D ≠ 0 := hD
  have h1 : 1 + kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + s) ^ 2 =
      D / (kmConst k₁ km₁ k₂ + s) ^ 2 := by
    dsimp only [D]
    field_simp [hkm]
    ring
  rw [h1]
  change -(k₂ * e₀ * s * (kmConst k₁ km₁ k₂ + s)) / D =
    -(k₂ * e₀ * s) / (kmConst k₁ km₁ k₂ + s) *
      (1 / (D / (kmConst k₁ km₁ k₂ + s) ^ 2))
  field_simp [hkm, hD_ne]

/-- Proposition 2 rewritten in the local error-factor form `\eqref{sbound}` using `phiBound`. -/
theorem prop_substratebound_sbound {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤
          sQSSARate k₁ km₁ k₂ e₀ (traj t).1 *
            (1 / (1 + phiBound k₁ km₁ k₂ e₀ (traj t).1)) := by
  intro traj t ht
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have ht_nn : 0 ≤ t := (tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀).1.le.trans ht
  have hs_nn : 0 ≤ (traj t).1 := mmTraj_nonneg_fst hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le ht_nn
  have hb := prop_substratebound hk₁ hkm₁ hk₂ he₀ hs₀ t ht
  rw [improvedQSSARate_eq_sQSSARate_div_one_add_phi (by linarith) (by positivity)] at hb
  exact hb

/-- Nonincreasing monotonicity of $\varphi(s) = K_M e_0 / (K_M + s)^2$ on `[0, ∞)`. -/
theorem antitoneOn_phiBound {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) :
    AntitoneOn (phiBound k₁ km₁ k₂ e₀) (Ici 0) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁' : 0 ≤ s₁ := mem_Ici.mp hs₁
  rw [phiBound_apply, phiBound_apply]
  exact div_le_div_of_nonneg_left (mul_nonneg hkm.le he₀) (by positivity) (by nlinarith)

/-- Strict decrease of $\varphi(s) = K_M e_0 / (K_M + s)^2$ on `[0, ∞)` when $e_0 > 0$. -/
theorem strictAntiOn_phiBound {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    StrictAntiOn (phiBound k₁ km₁ k₂ e₀) (Ici 0) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁' : 0 ≤ s₁ := mem_Ici.mp hs₁
  rw [phiBound_apply, phiBound_apply]
  exact div_lt_div_of_pos_left (mul_pos hkm he₀) (by positivity) (by nlinarith)

/-- Value $\varphi(0) = e_0 / K_M = \varepsilon_{RS}$. -/
theorem phiBound_zero_eq_epsRS {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (e₀ : ℝ) :
    phiBound k₁ km₁ k₂ e₀ 0 = epsRS k₁ km₁ k₂ e₀ := by
  have hkm := (kmConst_pos hk₁ hkm₁ hk₂).ne'
  rw [phiBound_apply, epsRS_def, add_zero, sq, mul_div_mul_left _ _ hkm]

/-- Global upper bound $\varphi(s) \le \varepsilon_{RS}$ for all $s \ge 0$. -/
theorem phiBound_le_epsRS {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 ≤ s) :
    phiBound k₁ km₁ k₂ e₀ s ≤ epsRS k₁ km₁ k₂ e₀ := by
  rw [← phiBound_zero_eq_epsRS hk₁ hkm₁ hk₂ e₀]
  exact antitoneOn_phiBound hk₁ hkm₁ hk₂ he₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs

/-- On any subinterval `[a, b] ⊆ [0, ∞)`, the maximum of $\varphi$ is attained at `a`. -/
theorem isGreatest_phiBound_Icc {k₁ km₁ k₂ e₀ a b : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsGreatest (phiBound k₁ km₁ k₂ e₀ '' Icc a b) (phiBound k₁ km₁ k₂ e₀ a) := by
  refine ⟨⟨a, ⟨le_rfl, hab⟩, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact antitoneOn_phiBound hk₁ hkm₁ hk₂ he₀ ha (ha.trans hs.1) hs.1

/-- On `[0, s₀]`, the maximum of $\varphi$ equals $\varepsilon_{RS}$. -/
theorem isGreatest_phiBound_Icc_zero {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀) :
    IsGreatest (phiBound k₁ km₁ k₂ e₀ '' Icc 0 s₀) (epsRS k₁ km₁ k₂ e₀) := by
  rw [← phiBound_zero_eq_epsRS hk₁ hkm₁ hk₂ e₀]
  exact isGreatest_phiBound_Icc hk₁ hkm₁ hk₂ he₀ le_rfl hs₀

/-- Subinterval substrate depletion bound: on any `[a, b] ⊆ [0, s₀]`, whenever `t ≥ tCross` and
`(traj t).1 ∈ [a, b]`, the upper bound uses `phiBound a = max_{s ∈ [a, b]} φ(s)`. -/
theorem substratebound_on_subinterval {k₁ km₁ k₂ e₀ s₀ a b : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀, (traj t).1 ∈ Icc a b →
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤
          sQSSARate k₁ km₁ k₂ e₀ (traj t).1 *
            (1 / (1 + phiBound k₁ km₁ k₂ e₀ a)) := by
  intro traj t ht hmem
  have _ := hab.trans hb
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hb0 := prop_substratebound_sbound hk₁ hkm₁ hk₂ he₀ hs₀ t ht
  have hs_nn : 0 ≤ (traj t).1 := ha.trans hmem.1
  have hphi_le : phiBound k₁ km₁ k₂ e₀ (traj t).1 ≤ phiBound k₁ km₁ k₂ e₀ a :=
    antitoneOn_phiBound hk₁ hkm₁ hk₂ he₀.le ha hs_nn hmem.1
  have hphi_nn : 0 ≤ phiBound k₁ km₁ k₂ e₀ (traj t).1 := by
    rw [phiBound_apply]; positivity
  have hinv_le : 1 / (1 + phiBound k₁ km₁ k₂ e₀ a) ≤
      1 / (1 + phiBound k₁ km₁ k₂ e₀ (traj t).1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsQ_nonpos : sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ 0 := by
    rw [sQSSARate_apply, neg_div]
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by linarith))
  exact ⟨hb0.1, hb0.2.trans (mul_le_mul_of_nonpos_left hinv_le hsQ_nonpos)⟩

/-- Alternating geometric series expansion $\sum_{j=0}^\infty (-1)^j \varepsilon_{RS}^j =
\frac{1}{1 + \varepsilon_{RS}}$ for $\varepsilon_{RS} < 1$. -/
theorem hasSum_alternating_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (heps : epsRS k₁ km₁ k₂ e₀ < 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * epsRS k₁ km₁ k₂ e₀ ^ j)
      (1 / (1 + epsRS k₁ km₁ k₂ e₀)) := by
  have hpos := epsRS_pos hk₁ hkm₁ hk₂ he₀
  have habs : |-(epsRS k₁ km₁ k₂ e₀)| < 1 := by
    rw [abs_neg, abs_of_pos hpos]; exact heps
  have hsum := hasSum_geometric_of_abs_lt_one habs
  have heq_fn : (fun j : ℕ ↦ (-epsRS k₁ km₁ k₂ e₀) ^ j) =
      fun j : ℕ ↦ (-1 : ℝ) ^ j * epsRS k₁ km₁ k₂ e₀ ^ j := by
    funext j; rw [← mul_pow, neg_one_mul]
  rw [heq_fn, sub_neg_eq_add, ← one_div] at hsum
  exact hsum

/-- `tsum` evaluation of the alternating geometric series in `\eqref{EST}`. -/
theorem tsum_alternating_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (heps : epsRS k₁ km₁ k₂ e₀ < 1) :
    ∑' j : ℕ, (-1 : ℝ) ^ j * epsRS k₁ km₁ k₂ e₀ ^ j = 1 / (1 + epsRS k₁ km₁ k₂ e₀) :=
  (hasSum_alternating_epsRS hk₁ hkm₁ hk₂ he₀ heps).tsum_eq

/-- Asymptotic Reich--Sel'kov bound `\eqref{EST}`: when $\varepsilon_{RS} < 1$, for all
$t \ge t_{\mathrm{cross}}$,
$$-\frac{k_2 e_0 s}{K_M + s} \le \dot{s} \le
  -\frac{k_2 e_0 s}{K_M + s} \sum_{j=0}^\infty (-1)^j \varepsilon_{RS}^j.$$ -/
theorem substratebound_EST {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    (heps : epsRS k₁ km₁ k₂ e₀ < 1) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤
          sQSSARate k₁ km₁ k₂ e₀ (traj t).1 *
            ∑' j : ℕ, (-1 : ℝ) ^ j * epsRS k₁ km₁ k₂ e₀ ^ j := by
  intro traj t ht
  rw [tsum_alternating_epsRS hk₁ hkm₁ hk₂ he₀ heps, ← phiBound_zero_eq_epsRS hk₁ hkm₁ hk₂ e₀]
  have ht_nn : 0 ≤ t := (tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀).1.le.trans ht
  have hs_nn : 0 ≤ (traj t).1 := mmTraj_nonneg_fst hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le ht_nn
  have hs_le : (traj t).1 ≤ s₀ := by
    have hsum := mmTraj_sum_le hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le ht_nn
    have hc_nn := mmTraj_nonneg_snd hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le ht_nn
    linarith
  exact substratebound_on_subinterval hk₁ hkm₁ hk₂ he₀ hs₀ le_rfl hs₀.le le_rfl t ht ⟨hs_nn, hs_le⟩

/-- Vanishing error function $\varphi(s) \to 0$ as $s \to \infty$, demonstrating accuracy of
`\eqref{sbound}` at large substrate even when $\varepsilon_{RS} \ge 1$. -/
theorem tendsto_phiBound_atTop {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (e₀ : ℝ) :
    Tendsto (phiBound k₁ km₁ k₂ e₀) atTop (𝓝 0) := by
  have _ := kmConst_pos hk₁ hkm₁ hk₂
  have hinv : Tendsto (fun s : ℝ ↦ (kmConst k₁ km₁ k₂ + s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (kmConst k₁ km₁ k₂) tendsto_id)
  have hsq : Tendsto (fun s : ℝ ↦ kmConst k₁ km₁ k₂ * e₀ * ((kmConst k₁ km₁ k₂ + s)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    simpa only [sq, mul_zero] using (hinv.mul hinv).const_mul (kmConst k₁ km₁ k₂ * e₀)
  exact hsq.congr fun s ↦ by rw [phiBound_apply, div_eq_mul_inv, inv_pow]

/-- Comparison with `\eqref{ESW}` at high enzyme concentrations ($K_M \le e_0$, i.e.,
$\varepsilon_{RS} \ge 1$): the ESW upper bound $-(1 - m)\frac{k_2 e_0 s}{K_M + s}$ becomes
strictly positive for every $s > 0$, whereas `improvedQSSARate` remains strictly negative. -/
theorem sbound_beats_ESW_at_high_e₀ {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hhigh : kmConst k₁ km₁ k₂ ≤ e₀) (hs : 0 < s) :
    improvedQSSARate k₁ km₁ k₂ e₀ s < 0 ∧
      0 < -(1 - slowSlope k₁ km₁ k₂ e₀) *
        (k₂ * e₀ * s / (kmConst k₁ km₁ k₂ + s)) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hm_gt : 1 < slowSlope k₁ km₁ k₂ e₀ := by
    have h1 : 1 ≤ e₀ / kmConst k₁ km₁ k₂ := (one_le_div hkm).mpr hhigh
    exact h1.trans_lt (div_kmConst_lt_slowSlope hk₁ hkm₁ hk₂ he₀)
  refine ⟨improvedQSSARate_neg hk₁ hkm₁ hk₂ he₀ hs, ?_⟩
  have hfac : 0 < -(1 - slowSlope k₁ km₁ k₂ e₀) := by linarith
  exact mul_pos hfac (div_pos (by positivity) (by linarith))

/-! ## 4. Section 4.2: High-Enzyme Bound `\eqref{sbound2}` -/

/-- On `[e₀, s₀]` with `e₀ ≤ s₀`, the maximum of $\varphi$ equals
$\mu = \varepsilon_{RS} / (1 + \varepsilon_{RS})^2$. -/
theorem isGreatest_phiBound_Icc_e₀ {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs₀ : e₀ ≤ s₀) :
    IsGreatest (phiBound k₁ km₁ k₂ e₀ '' Icc e₀ s₀) (muBound k₁ km₁ k₂ e₀) := by
  rw [← phiBound_at_e₀ hk₁ hkm₁ hk₂ e₀]
  exact isGreatest_phiBound_Icc hk₁ hkm₁ hk₂ he₀ he₀ hs₀

/-- Positivity and strict upper bound $0 < \mu < \varepsilon_{RS}^{-1}$ from `\eqref{sbound2}`. -/
theorem muBound_pos_and_lt_inv_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    0 < muBound k₁ km₁ k₂ e₀ ∧ muBound k₁ km₁ k₂ e₀ < (epsRS k₁ km₁ k₂ e₀)⁻¹ := by
  have heps := epsRS_pos hk₁ hkm₁ hk₂ he₀
  rw [muBound_def]
  refine ⟨div_pos heps (by positivity), ?_⟩
  rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) heps]
  nlinarith

/-- Alternating geometric series expansion $\sum_{j=0}^\infty (-1)^j \varepsilon_{RS}^{-j} =
\frac{1}{1 + \varepsilon_{RS}^{-1}}$ when $1 < \varepsilon_{RS}$. -/
theorem hasSum_alternating_inv_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (heps : 1 < epsRS k₁ km₁ k₂ e₀) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (epsRS k₁ km₁ k₂ e₀)⁻¹ ^ j)
      (1 / (1 + (epsRS k₁ km₁ k₂ e₀)⁻¹)) := by
  have hpos := epsRS_pos hk₁ hkm₁ hk₂ he₀
  have hinv_pos : 0 < (epsRS k₁ km₁ k₂ e₀)⁻¹ := inv_pos.mpr hpos
  have hinv_lt : (epsRS k₁ km₁ k₂ e₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ heps
  have habs : |-(epsRS k₁ km₁ k₂ e₀)⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos hinv_pos]; exact hinv_lt
  have hsum := hasSum_geometric_of_abs_lt_one habs
  have heq_fn : (fun j : ℕ ↦ (-(epsRS k₁ km₁ k₂ e₀)⁻¹) ^ j) =
      fun j : ℕ ↦ (-1 : ℝ) ^ j * (epsRS k₁ km₁ k₂ e₀)⁻¹ ^ j := by
    funext j; rw [← mul_pow, neg_one_mul]
  rw [heq_fn, sub_neg_eq_add] at hsum
  rw [one_div]
  exact hsum

/-- `tsum` evaluation of the inverse-$\varepsilon_{RS}$ alternating series in `\eqref{sbound2}`. -/
theorem tsum_alternating_inv_epsRS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (heps : 1 < epsRS k₁ km₁ k₂ e₀) :
    ∑' j : ℕ, (-1 : ℝ) ^ j * (epsRS k₁ km₁ k₂ e₀)⁻¹ ^ j =
      1 / (1 + (epsRS k₁ km₁ k₂ e₀)⁻¹) :=
  (hasSum_alternating_inv_epsRS hk₁ hkm₁ hk₂ he₀ heps).tsum_eq

/-- High-enzyme substrate depletion bound `\eqref{sbound2}`: when $1 < \varepsilon_{RS}$ and
$e_0 \le s_0$, for all $t \ge t_{\mathrm{cross}}$ with $s(t) \in [e_0, s_0]$,
$$-\frac{k_2 e_0 s}{K_M + s} \le \dot{s}
  \le -\frac{k_2 e_0 s}{K_M + s}\frac{1}{1 + \mu}
  \le -\frac{k_2 e_0 s}{K_M + s}\frac{1}{1 + \varepsilon_{RS}^{-1}}
  = -\frac{k_2 e_0 s}{K_M + s} \sum_{j=0}^\infty (-1)^j \varepsilon_{RS}^{-j}.$$ -/
theorem substratebound_sbound2 {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hs₀ : e₀ ≤ s₀) (heps : 1 < epsRS k₁ km₁ k₂ e₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀, (traj t).1 ∈ Icc e₀ s₀ →
      let s := (traj t).1
      sQSSARate k₁ km₁ k₂ e₀ s ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤
          sQSSARate k₁ km₁ k₂ e₀ s * (1 / (1 + muBound k₁ km₁ k₂ e₀)) ∧
        sQSSARate k₁ km₁ k₂ e₀ s * (1 / (1 + muBound k₁ km₁ k₂ e₀)) ≤
          sQSSARate k₁ km₁ k₂ e₀ s * (1 / (1 + (epsRS k₁ km₁ k₂ e₀)⁻¹)) ∧
        sQSSARate k₁ km₁ k₂ e₀ s * (1 / (1 + (epsRS k₁ km₁ k₂ e₀)⁻¹)) =
          sQSSARate k₁ km₁ k₂ e₀ s *
            ∑' j : ℕ, (-1 : ℝ) ^ j * (epsRS k₁ km₁ k₂ e₀)⁻¹ ^ j := by
  intro traj t ht hmem s
  have hs₀_pos : 0 < s₀ := he₀.trans_le hs₀
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hsub := substratebound_on_subinterval hk₁ hkm₁ hk₂ he₀ hs₀_pos he₀.le hs₀ le_rfl t ht hmem
  rw [phiBound_at_e₀ hk₁ hkm₁ hk₂ e₀] at hsub
  obtain ⟨hmu_pos, hmu_lt⟩ := muBound_pos_and_lt_inv_epsRS hk₁ hkm₁ hk₂ he₀
  have hinv_le : 1 / (1 + (epsRS k₁ km₁ k₂ e₀)⁻¹) ≤ 1 / (1 + muBound k₁ km₁ k₂ e₀) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hs_pos : 0 < s := he₀.trans_le hmem.1
  have hsQ_nonpos : sQSSARate k₁ km₁ k₂ e₀ s ≤ 0 := by
    rw [sQSSARate_apply, neg_div]
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by linarith))
  refine ⟨hsub.1, hsub.2, mul_le_mul_of_nonpos_left hinv_le hsQ_nonpos, ?_⟩
  rw [tsum_alternating_inv_epsRS hk₁ hkm₁ hk₂ he₀ heps]

end

end Papers.arxiv_2501_06406

end
