module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2509_10124.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Response Regimes, Invariance, Blowup, and Global Amplitude

This module formalizes the qualitative and quantitative dynamics of the adaptive weight equation
Eq. (7) from *Turing patterns on adaptive networks* (`arXiv:2509.10124v2`) under
standard Lean axioms:

1. **Four-panel sign and stability regimes**:
   derivatives at the equilibrium weights `0`, `w₁*`, `w₂*` and drift signs across `(0, w₁*)`,
   `(w₁*, w₂*)`, and `(w₂*, ∞)` for the quadratic and cubic adaptive responses, together with
   direct sign statements on
   `adaptiveWeightRHS` and `localAmplitude`.
2. **Positive invariance of `(0, w₁*)` and `(w₁*, w₂*)` (Footnotes 2 & 3)**: Grönwall uniqueness
   on time-reversed trajectories combined with the intermediate value theorem proves that weights
   initialized inside `(0, w₁*)` (for quadratic or cubic response) or `(w₁*, w₂*)` (for cubic
   response) remain strictly inside those intervals for all `t ≥ 0`.
3. **Finite-time blowup above `w₁*` and exponential convergence inside `(0, w₁*)` (Footnote 2)**:
   when `A_{loc}(t) - A* ≥ ε > 0`, quadratic weights initialized above `w₁*` cannot exist
   globally on `[0, ∞)` (proved via the logarithmic barrier `log ((w(t) - w₁*) / w(t))`), while
   weights in `(0, w₁*)` converge exponentially toward `w₁*` when `A* - A_{loc}(t) ≥ ε > 0` and
   toward `0` when `A_{loc}(t) - A* ≥ ε > 0`.
4. **Global-amplitude adaptive system (Appendix B)**:
   the coupled system driven by `globalAmplitude`, its homogeneous stationary equilibrium, and
   strict positivity of `globalAmplitude` away from `(u*, v*)`.

## Main declarations

- `quadratic_panel_a_regime`, `quadratic_panel_c_regime`, `cubic_panel_b_regime`,
  `cubic_panel_d_regime`
- `adaptiveWeightRHS_quadratic_pos_of_localAmplitude_lt`,
  `adaptiveWeightRHS_quadratic_neg_of_lt_localAmplitude`,
  `adaptiveWeightRHS_cubic_splits_at_first_of_lt_localAmplitude`,
  `adaptiveWeightRHS_cubic_attracts_to_first_of_localAmplitude_lt`
- `quadratic_mem_Ioo_of_mem_Ioo_zero`, `cubic_mem_Ioo_left_of_mem_Ioo_zero`,
  `cubic_mem_Ioo_right_of_mem_Ioo_zero`, `adaptiveRDTrajectory_quadratic_weights_mem_Ioo`,
  `adaptiveRDTrajectory_cubic_weights_mem_Ioo_left`,
  `adaptiveRDTrajectory_cubic_weights_mem_Ioo_right`
- `quadratic_no_global_solution_above_eq`, `adaptiveRDTrajectory_quadratic_no_global_above_eq`,
  `adaptiveRDTrajectory_forward_above_eq_witness`, `quadratic_tendsto_eq_upper_bound`,
  `quadratic_tendsto_zero_upper_bound`
- `globalAdaptiveWeightRHS`, `IsGlobalAdaptiveRDTrajectory`,
  `stationary_homogeneous_global_trajectory`, `globalAmplitude_pos_of_ne`

## Source correspondence

- `MainDocument.tex` Subsection 2.1, Fig. 2, Eq. (5), Eq. (6), Eq. (7).
- `MainDocument.tex` Section 3, Eq. (18), Eq. (20), Footnote 2 (`MainDocument.tex:293`),
  Footnote 3 (`MainDocument.tex:337`).
- `MainDocument.tex` Appendix B.

## Formalization Notes

None for the definitions and theorems in this module.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators

public section

section FourPanelRegimes

theorem deriv_quadraticResponse_at_zero (w₁Star : ℝ) :
    deriv (quadraticResponse w₁Star) 0 = w₁Star := by
  rw [(hasDerivAt_quadraticResponse w₁Star 0).deriv]
  ring

theorem quadraticResponse_neg_of_pos_lt {w₁Star w : ℝ} (h0 : 0 < w₁Star) (hw : w₁Star < w) :
    quadraticResponse w₁Star w < 0 := by
  rw [quadraticResponse_def]
  exact mul_neg_of_pos_of_neg (lt_trans h0 hw) (sub_neg.mpr hw)

theorem hasDerivAt_quadratic_drift (w₁Star AStar Aloc w : ℝ) :
    HasDerivAt (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x)
      ((AStar - Aloc) * (w₁Star - 2 * w)) w :=
  (hasDerivAt_quadraticResponse w₁Star w).const_mul (AStar - Aloc)

theorem deriv_quadratic_drift_at_zero (w₁Star AStar Aloc : ℝ) :
    deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) 0 =
      (AStar - Aloc) * w₁Star := by
  rw [(hasDerivAt_quadratic_drift w₁Star AStar Aloc 0).deriv]
  ring

theorem deriv_quadratic_drift_at_eq (w₁Star AStar Aloc : ℝ) :
    deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) w₁Star =
      -(AStar - Aloc) * w₁Star := by
  rw [(hasDerivAt_quadratic_drift w₁Star AStar Aloc w₁Star).deriv]
  ring

/-- Panel a) of Fig. 2: for `k(w) = w(w₁* - w)` with `w₁* > 0` and
`A_{loc} < A*`, the drift is positive on `(0, w₁*)` and negative on `(w₁*, ∞)`, making `0`
unstable and `w₁*` linearly stable. -/
theorem quadratic_panel_a_regime {w₁Star AStar Aloc : ℝ} (hw₁ : 0 < w₁Star) (hA : Aloc < AStar) :
    (∀ w ∈ Set.Ioo 0 w₁Star, 0 < (AStar - Aloc) * quadraticResponse w₁Star w) ∧
    (∀ w ∈ Set.Ioi w₁Star, (AStar - Aloc) * quadraticResponse w₁Star w < 0) ∧
    0 < deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) 0 ∧
    deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) w₁Star < 0 := by
  refine ⟨fun w hw ↦ quadratic_drift_pos_of_lt hw.1 hw.2 hA,
    fun w hw ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hA) (quadraticResponse_neg_of_pos_lt hw₁ hw),
    ?_, ?_⟩
  · rw [deriv_quadratic_drift_at_zero]
    exact mul_pos (sub_pos.mpr hA) hw₁
  · rw [deriv_quadratic_drift_at_eq]
    have hpos : 0 < (AStar - Aloc) * w₁Star := mul_pos (sub_pos.mpr hA) hw₁
    linarith

/-- Panel c) of Fig. 2: for `k(w) = w(w₁* - w)` with `w₁* > 0` and
`A* < A_{loc}`, the drift is negative on `(0, w₁*)` and positive on `(w₁*, ∞)`, making `0`
linearly stable and `w₁*` unstable. -/
theorem quadratic_panel_c_regime {w₁Star AStar Aloc : ℝ} (hw₁ : 0 < w₁Star) (hA : AStar < Aloc) :
    (∀ w ∈ Set.Ioo 0 w₁Star, (AStar - Aloc) * quadraticResponse w₁Star w < 0) ∧
    (∀ w ∈ Set.Ioi w₁Star, 0 < (AStar - Aloc) * quadraticResponse w₁Star w) ∧
    deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) 0 < 0 ∧
    0 < deriv (fun x ↦ (AStar - Aloc) * quadraticResponse w₁Star x) w₁Star := by
  refine ⟨fun w hw ↦ quadratic_drift_neg_of_gt hw.1 hw.2 hA,
    fun w hw ↦ mul_pos_of_neg_of_neg (sub_neg.mpr hA) (quadraticResponse_neg_of_pos_lt hw₁ hw),
    ?_, ?_⟩
  · rw [deriv_quadratic_drift_at_zero]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hA) hw₁
  · rw [deriv_quadratic_drift_at_eq]
    have hneg : (AStar - Aloc) * w₁Star < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hA) hw₁
    linarith

theorem adaptiveWeightRHS_quadratic_pos_of_localAmplitude_lt {V : Type*} (G : SimpleGraph V)
    {uStar vStar AStar w₁Star : ℝ} {u v : V → ℝ} {w : V → V → ℝ} {i j : V}
    (hadj : G.Adj i j) (hA : localAmplitude uStar vStar (u i) (u j) (v i) (v j) < AStar)
    (hw : w i j ∈ Set.Ioo 0 w₁Star) :
    0 < adaptiveWeightRHS G uStar vStar AStar (quadraticResponse w₁Star) u v w i j := by
  classical
  rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
  exact quadratic_drift_pos_of_lt hw.1 hw.2 hA

theorem adaptiveWeightRHS_quadratic_neg_of_lt_localAmplitude {V : Type*} (G : SimpleGraph V)
    {uStar vStar AStar w₁Star : ℝ} {u v : V → ℝ} {w : V → V → ℝ} {i j : V}
    (hadj : G.Adj i j) (hA : AStar < localAmplitude uStar vStar (u i) (u j) (v i) (v j))
    (hw : w i j ∈ Set.Ioo 0 w₁Star) :
    adaptiveWeightRHS G uStar vStar AStar (quadraticResponse w₁Star) u v w i j < 0 := by
  classical
  rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
  exact quadratic_drift_neg_of_gt hw.1 hw.2 hA

theorem deriv_cubicResponse_at_zero (w₁Star w₂Star : ℝ) :
    deriv (cubicResponse w₁Star w₂Star) 0 = w₁Star * w₂Star := by
  rw [(hasDerivAt_cubicResponse w₁Star w₂Star 0).deriv]
  ring

theorem deriv_cubicResponse_at_second (w₁Star w₂Star : ℝ) :
    deriv (cubicResponse w₁Star w₂Star) w₂Star = w₂Star * (w₂Star - w₁Star) := by
  rw [(hasDerivAt_cubicResponse w₁Star w₂Star w₂Star).deriv]
  ring

theorem cubicResponse_pos_of_gt_second {w₁Star w₂Star w : ℝ}
    (h01 : 0 < w₁Star) (h12 : w₁Star < w₂Star) (h2 : w₂Star < w) :
    0 < cubicResponse w₁Star w₂Star w := by
  rw [cubicResponse_def]
  have hw0 : 0 < w := lt_trans (lt_trans h01 h12) h2
  have hw1 : w₁Star < w := lt_trans h12 h2
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hw0 (sub_neg.mpr hw1)) (sub_neg.mpr h2)

theorem hasDerivAt_cubic_drift (w₁Star w₂Star AStar Aloc w : ℝ) :
    HasDerivAt (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x)
      ((AStar - Aloc) *
        ((w₁Star - w) * (w₂Star - w) - w * (w₂Star - w) - w * (w₁Star - w))) w :=
  (hasDerivAt_cubicResponse w₁Star w₂Star w).const_mul (AStar - Aloc)

theorem deriv_cubic_drift_at_zero (w₁Star w₂Star AStar Aloc : ℝ) :
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) 0 =
      (AStar - Aloc) * (w₁Star * w₂Star) := by
  rw [(hasDerivAt_cubic_drift w₁Star w₂Star AStar Aloc 0).deriv]
  ring

theorem deriv_cubic_drift_at_first (w₁Star w₂Star AStar Aloc : ℝ) :
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₁Star =
      -(AStar - Aloc) * (w₁Star * (w₂Star - w₁Star)) := by
  rw [(hasDerivAt_cubic_drift w₁Star w₂Star AStar Aloc w₁Star).deriv]
  ring

theorem deriv_cubic_drift_at_second (w₁Star w₂Star AStar Aloc : ℝ) :
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₂Star =
      (AStar - Aloc) * (w₂Star * (w₂Star - w₁Star)) := by
  rw [(hasDerivAt_cubic_drift w₁Star w₂Star AStar Aloc w₂Star).deriv]
  ring

/-- Panel b) of Fig. 2: for `k(w) = w(w₁* - w)(w₂* - w)` with
`0 < w₁* < w₂*` and `A_{loc} < A*`, the drift is positive on `(0, w₁*)` and `(w₂*, ∞)` and
negative on `(w₁*, w₂*)`, making `w₁*` linearly stable and `0`, `w₂*` unstable. -/
theorem cubic_panel_b_regime {w₁Star w₂Star AStar Aloc : ℝ}
    (h01 : 0 < w₁Star) (h12 : w₁Star < w₂Star) (hA : Aloc < AStar) :
    (∀ w ∈ Set.Ioo 0 w₁Star, 0 < (AStar - Aloc) * cubicResponse w₁Star w₂Star w) ∧
    (∀ w ∈ Set.Ioo w₁Star w₂Star, (AStar - Aloc) * cubicResponse w₁Star w₂Star w < 0) ∧
    (∀ w ∈ Set.Ioi w₂Star, 0 < (AStar - Aloc) * cubicResponse w₁Star w₂Star w) ∧
    0 < deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) 0 ∧
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₁Star < 0 ∧
    0 < deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₂Star := by
  have h02 : 0 < w₂Star := lt_trans h01 h12
  refine ⟨fun w hw ↦ mul_pos (sub_pos.mpr hA) (cubicResponse_pos_of_mem_Ioo_left hw.1 hw.2 h12),
    fun w hw ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hA)
      (cubicResponse_neg_of_mem_Ioo_right h01 hw.1 hw.2),
    fun w hw ↦ mul_pos (sub_pos.mpr hA) (cubicResponse_pos_of_gt_second h01 h12 hw),
    ?_, ?_, ?_⟩
  · rw [deriv_cubic_drift_at_zero]
    exact mul_pos (sub_pos.mpr hA) (mul_pos h01 h02)
  · rw [deriv_cubic_drift_at_first]
    have hpos : 0 < (AStar - Aloc) * (w₁Star * (w₂Star - w₁Star)) :=
      mul_pos (sub_pos.mpr hA) (mul_pos h01 (sub_pos.mpr h12))
    linarith
  · rw [deriv_cubic_drift_at_second]
    exact mul_pos (sub_pos.mpr hA) (mul_pos h02 (sub_pos.mpr h12))

/-- Panel d) of Fig. 2: for `k(w) = w(w₁* - w)(w₂* - w)` with
`0 < w₁* < w₂*` and `A* < A_{loc}`, the drift is negative on `(0, w₁*)` and `(w₂*, ∞)` and
positive on `(w₁*, w₂*)`, making `0` and `w₂*` linearly stable and `w₁*` unstable. -/
theorem cubic_panel_d_regime {w₁Star w₂Star AStar Aloc : ℝ}
    (h01 : 0 < w₁Star) (h12 : w₁Star < w₂Star) (hA : AStar < Aloc) :
    (∀ w ∈ Set.Ioo 0 w₁Star, (AStar - Aloc) * cubicResponse w₁Star w₂Star w < 0) ∧
    (∀ w ∈ Set.Ioo w₁Star w₂Star, 0 < (AStar - Aloc) * cubicResponse w₁Star w₂Star w) ∧
    (∀ w ∈ Set.Ioi w₂Star, (AStar - Aloc) * cubicResponse w₁Star w₂Star w < 0) ∧
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) 0 < 0 ∧
    0 < deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₁Star ∧
    deriv (fun x ↦ (AStar - Aloc) * cubicResponse w₁Star w₂Star x) w₂Star < 0 := by
  have h02 : 0 < w₂Star := lt_trans h01 h12
  refine ⟨fun w hw ↦ (cubic_drift_repels_from_first h01 h12 hA).1 hw,
    fun w hw ↦ (cubic_drift_repels_from_first h01 h12 hA).2 hw,
    fun w hw ↦ mul_neg_of_neg_of_pos (sub_neg.mpr hA) (cubicResponse_pos_of_gt_second h01 h12 hw),
    ?_, ?_, ?_⟩
  · rw [deriv_cubic_drift_at_zero]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hA) (mul_pos h01 h02)
  · rw [deriv_cubic_drift_at_first]
    have hneg : (AStar - Aloc) * (w₁Star * (w₂Star - w₁Star)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hA) (mul_pos h01 (sub_pos.mpr h12))
    linarith
  · rw [deriv_cubic_drift_at_second]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hA) (mul_pos h02 (sub_pos.mpr h12))

theorem adaptiveWeightRHS_cubic_splits_at_first_of_lt_localAmplitude {V : Type*}
    (G : SimpleGraph V) {uStar vStar AStar w₁Star w₂Star : ℝ} {u v : V → ℝ}
    {w : V → V → ℝ} {i j : V} (hadj : G.Adj i j) (h01 : 0 < w₁Star)
    (h12 : w₁Star < w₂Star) (hA : AStar < localAmplitude uStar vStar (u i) (u j) (v i) (v j)) :
    (w i j ∈ Set.Ioo 0 w₁Star →
      adaptiveWeightRHS G uStar vStar AStar (cubicResponse w₁Star w₂Star) u v w i j < 0) ∧
    (w i j ∈ Set.Ioo w₁Star w₂Star →
      0 < adaptiveWeightRHS G uStar vStar AStar (cubicResponse w₁Star w₂Star) u v w i j) := by
  classical
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    exact (cubic_drift_repels_from_first h01 h12 hA).1 hw
  · rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    exact (cubic_drift_repels_from_first h01 h12 hA).2 hw

theorem adaptiveWeightRHS_cubic_attracts_to_first_of_localAmplitude_lt {V : Type*}
    (G : SimpleGraph V) {uStar vStar AStar w₁Star w₂Star : ℝ} {u v : V → ℝ}
    {w : V → V → ℝ} {i j : V} (hadj : G.Adj i j) (h01 : 0 < w₁Star)
    (h12 : w₁Star < w₂Star) (hA : localAmplitude uStar vStar (u i) (u j) (v i) (v j) < AStar) :
    (w i j ∈ Set.Ioo 0 w₁Star →
      0 < adaptiveWeightRHS G uStar vStar AStar (cubicResponse w₁Star w₂Star) u v w i j) ∧
    (w i j ∈ Set.Ioo w₁Star w₂Star →
      adaptiveWeightRHS G uStar vStar AStar (cubicResponse w₁Star w₂Star) u v w i j < 0) := by
  classical
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    exact (cubic_panel_b_regime h01 h12 hA).1 (w i j) hw
  · rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    exact (cubic_panel_b_regime h01 h12 hA).2.1 (w i j) hw

end FourPanelRegimes

section PositiveInvariance

private theorem noncrossing_equilibrium_of_local_lipschitz {r w k : ℝ → ℝ} {c : ℝ}
    (hr : ContinuousOn r (Set.Ici 0))
    (hlip : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |k x| ≤ L * |x - c|)
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * k (w t)) t)
    (hw₀ : w 0 ≠ c) {t : ℝ} (ht : 0 ≤ t) : w t ≠ c := by
  intro hwt
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun s hs ↦
    (hderiv s hs.1).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨Mr, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr.mono fun _ hs ↦ hs.1)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hMr0 : 0 ≤ Mr := le_trans (norm_nonneg (r 0)) (hMr 0 ⟨le_rfl, ht⟩)
  have hMw0 : 0 ≤ Mw := le_trans (norm_nonneg (w 0)) (hMw 0 ⟨le_rfl, ht⟩)
  obtain ⟨L, _, hL⟩ := hlip Mw hMw0
  let g : ℝ → ℝ := fun s ↦ w (t - s) - c
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (hw_cont.comp (continuous_const.sub continuous_id).continuousOn fun _ (hs : _ ∈ Set.Icc 0 t) ↦
      ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩).sub continuousOn_const
  have hg_zero : g 0 = 0 := by simp [g, hwt]
  have hg_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt g (-(r (t - s) * k (w (t - s)))) (Set.Ici s) s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      convert (hasDerivAt_id s).neg.const_add t using 1; ext u; simp [sub_eq_add_neg]
    have hcomp : HasDerivAt g (-(r (t - s) * k (w (t - s)))) s := by
      simpa only [g, Function.comp_apply, mul_neg_one] using
        ((hderiv (t - s) (sub_nonneg.mpr (le_of_lt hs.2))).comp s hsub).sub_const c
    exact hcomp.hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico 0 t, ‖-(r (t - s) * k (w (t - s)))‖ ≤ (Mr * L) * ‖g s‖ := by
    intro s hs
    have hmem : t - s ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr (le_of_lt hs.2), sub_le_self t hs.1⟩
    rw [Real.norm_eq_abs, abs_neg, abs_mul, Real.norm_eq_abs]
    calc
      |r (t - s)| * |k (w (t - s))| ≤ Mr * (L * |w (t - s) - c|) :=
        mul_le_mul (by simpa [Real.norm_eq_abs] using hMr (t - s) hmem)
          (hL (w (t - s)) (by simpa [Real.norm_eq_abs] using hMw (t - s) hmem))
          (abs_nonneg _) hMr0
      _ = (Mr * L) * |g s| := by simp [g, mul_assoc]
  have hgt : g t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hg_cont hg_deriv hg_zero hg_bound t ⟨ht, le_rfl⟩
  simp only [g, sub_self, sub_eq_zero] at hgt
  exact hw₀ hgt

private theorem mem_Ioo_of_noncrossing_endpoints {w : ℝ → ℝ} {a b t : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 t)) (ht : 0 ≤ t) (hw₀ : w 0 ∈ Set.Ioo a b)
    (hna : ∀ s ∈ Set.Icc 0 t, w s ≠ a) (hnb : ∀ s ∈ Set.Icc 0 t, w s ≠ b) :
    w t ∈ Set.Ioo a b := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc' ht hw_cont ⟨hle, le_of_lt hw₀.1⟩
    exact hna s hs hws
  · by_contra hge; push Not at hge
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc ht hw_cont ⟨le_of_lt hw₀.2, hge⟩
    exact hnb s hs hws

private theorem quadraticResponse_lipschitz_zero (w₁Star M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |quadraticResponse w₁Star x| ≤ L * |x - 0| := by
  refine ⟨|w₁Star| + M, by positivity, fun x hx ↦ ?_⟩
  rw [quadraticResponse_def, sub_zero, abs_mul, mul_comm |x|]
  exact mul_le_mul_of_nonneg_right
    (le_trans (abs_sub w₁Star x) (add_le_add_right hx |w₁Star|)) (abs_nonneg x)

private theorem quadraticResponse_lipschitz_eq (w₁Star M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |quadraticResponse w₁Star x| ≤ L * |x - w₁Star| := by
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have heq : quadraticResponse w₁Star x = -x * (x - w₁Star) := by rw [quadraticResponse_def]; ring
  rw [heq, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem mem_Ioo_of_local_lipschitz_endpoints {r w k : ℝ → ℝ} {a b t : ℝ}
    (hr : ContinuousOn r (Set.Ici 0))
    (hlipa : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |k x| ≤ L * |x - a|)
    (hlipb : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |k x| ≤ L * |x - b|)
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * k (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo a b) (ht : 0 ≤ t) :
    w t ∈ Set.Ioo a b :=
  mem_Ioo_of_noncrossing_endpoints
    (fun s hs ↦ (hderiv s hs.1).differentiableAt.continuousAt.continuousWithinAt) ht hw₀
    (fun _ hs ↦ noncrossing_equilibrium_of_local_lipschitz hr hlipa hderiv (ne_of_gt hw₀.1) hs.1)
    (fun _ hs ↦ noncrossing_equilibrium_of_local_lipschitz hr hlipb hderiv (ne_of_lt hw₀.2) hs.1)

private theorem quadratic_mem_Ioo_of_mem_Ioo_zero_on {r w : ℝ → ℝ} {w₁Star : ℝ}
    (hr : ContinuousOn r (Set.Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * quadraticResponse w₁Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo 0 w₁Star :=
  mem_Ioo_of_local_lipschitz_endpoints hr
    (quadraticResponse_lipschitz_zero w₁Star) (quadraticResponse_lipschitz_eq w₁Star) hderiv hw₀ ht

/-- Positive invariance of `(0, w₁*)` for the quadratic adaptive weight equation (Footnote 2,
`MainDocument.tex:293`). -/
theorem quadratic_mem_Ioo_of_mem_Ioo_zero {r w : ℝ → ℝ} {w₁Star : ℝ}
    (hr : Continuous r)
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * quadraticResponse w₁Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo 0 w₁Star :=
  quadratic_mem_Ioo_of_mem_Ioo_zero_on hr.continuousOn hderiv hw₀ ht

private theorem cubicResponse_lipschitz_zero (w₁Star w₂Star M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |cubicResponse w₁Star w₂Star x| ≤ L * |x - 0| := by
  refine ⟨(|w₁Star| + M) * (|w₂Star| + M), by positivity, fun x hx ↦ ?_⟩
  rw [cubicResponse_def, sub_zero, mul_assoc, abs_mul, mul_comm |x|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  rw [abs_mul]
  exact mul_le_mul (le_trans (abs_sub w₁Star x) (add_le_add_right hx |w₁Star|))
    (le_trans (abs_sub w₂Star x) (add_le_add_right hx |w₂Star|)) (abs_nonneg _) (by positivity)

private theorem cubicResponse_lipschitz_first (w₁Star w₂Star M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |cubicResponse w₁Star w₂Star x| ≤ L * |x - w₁Star| := by
  refine ⟨M * (|w₂Star| + M), by positivity, fun x hx ↦ ?_⟩
  have heq : cubicResponse w₁Star w₂Star x = (-x * (w₂Star - x)) * (x - w₁Star) := by
    rw [cubicResponse_def]; ring
  rw [heq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_mul, abs_neg]
  exact mul_le_mul hx (le_trans (abs_sub w₂Star x) (add_le_add_right hx |w₂Star|))
    (abs_nonneg _) hM

private theorem cubicResponse_lipschitz_second (w₁Star w₂Star M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x| ≤ M → |cubicResponse w₁Star w₂Star x| ≤ L * |x - w₂Star| := by
  obtain ⟨L, hL0, hL⟩ := cubicResponse_lipschitz_first w₂Star w₁Star M hM
  refine ⟨L, hL0, fun x hx ↦ ?_⟩
  have hcomm : cubicResponse w₁Star w₂Star x = cubicResponse w₂Star w₁Star x := by
    simp only [cubicResponse_def]; ring
  rw [hcomm]
  exact hL x hx

private theorem cubic_mem_Ioo_left_of_mem_Ioo_zero_on {r w : ℝ → ℝ} {w₁Star w₂Star : ℝ}
    (hr : ContinuousOn r (Set.Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * cubicResponse w₁Star w₂Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo 0 w₁Star :=
  mem_Ioo_of_local_lipschitz_endpoints hr (cubicResponse_lipschitz_zero w₁Star w₂Star)
    (cubicResponse_lipschitz_first w₁Star w₂Star) hderiv hw₀ ht

/-- Positive invariance of `(0, w₁*)` for the cubic adaptive weight equation (Footnote 3,
`MainDocument.tex:337`): weights initialized below `w₁*` remain confined to `(0, w₁*)`. -/
theorem cubic_mem_Ioo_left_of_mem_Ioo_zero {r w : ℝ → ℝ} {w₁Star w₂Star : ℝ}
    (hr : Continuous r)
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * cubicResponse w₁Star w₂Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo 0 w₁Star :=
  cubic_mem_Ioo_left_of_mem_Ioo_zero_on hr.continuousOn hderiv hw₀ ht

private theorem cubic_mem_Ioo_right_of_mem_Ioo_zero_on {r w : ℝ → ℝ} {w₁Star w₂Star : ℝ}
    (hr : ContinuousOn r (Set.Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * cubicResponse w₁Star w₂Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo w₁Star w₂Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo w₁Star w₂Star :=
  mem_Ioo_of_local_lipschitz_endpoints hr (cubicResponse_lipschitz_first w₁Star w₂Star)
    (cubicResponse_lipschitz_second w₁Star w₂Star) hderiv hw₀ ht

/-- Positive invariance of `(w₁*, w₂*)` for the cubic adaptive weight equation (Footnote 3,
`MainDocument.tex:337`). -/
theorem cubic_mem_Ioo_right_of_mem_Ioo_zero {r w : ℝ → ℝ} {w₁Star w₂Star : ℝ}
    (hr : Continuous r)
    (hderiv : ∀ t ≥ 0, HasDerivAt w (r t * cubicResponse w₁Star w₂Star (w t)) t)
    (hw₀ : w 0 ∈ Set.Ioo w₁Star w₂Star) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Set.Ioo w₁Star w₂Star :=
  cubic_mem_Ioo_right_of_mem_Ioo_zero_on hr.continuousOn hderiv hw₀ ht

private theorem continuousOn_edge_local_drive {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar : ℝ} {k : ℝ → ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k u v w) (i j : V) :
    ContinuousOn
      (fun t ↦ AStar - localAmplitude uStar vStar (u t i) (u t j) (v t i) (v t j))
      (Set.Ici 0) := by
  have ⟨hu_d, hv_d, _⟩ :=
    (isAdaptiveRDTrajectory_def G f g D_u D_v uStar vStar AStar k u v w).mp htraj
  have hu_cont : ∀ m : V, ContinuousOn (fun t ↦ u t m) (Set.Ici 0) := fun m t ht ↦
    (hu_d t ht m).differentiableAt.continuousAt.continuousWithinAt
  have hv_cont : ∀ m : V, ContinuousOn (fun t ↦ v t m) (Set.Ici 0) := fun m t ht ↦
    (hv_d t ht m).differentiableAt.continuousAt.continuousWithinAt
  have hamp : ContinuousOn
      (fun t ↦ localAmplitude uStar vStar (u t i) (u t j) (v t i) (v t j)) (Set.Ici 0) := by
    have hfun : (fun t ↦ localAmplitude uStar vStar (u t i) (u t j) (v t i) (v t j)) =
        fun t ↦ ((u t i - uStar) ^ 2 + (u t j - uStar) ^ 2 +
          (v t i - vStar) ^ 2 + (v t j - vStar) ^ 2) / 4 := by
      ext t
      exact localAmplitude_def uStar vStar (u t i) (u t j) (v t i) (v t j)
    rw [hfun]
    have hui := hu_cont i
    have huj := hu_cont j
    have hvi := hv_cont i
    have hvj := hv_cont j
    fun_prop
  exact continuousOn_const.sub hamp

private theorem adaptiveRDTrajectory_edge_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar : ℝ} {k : ℝ → ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k u v w)
    {i j : V} (hadj : G.Adj i j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ w s i j)
      ((AStar - localAmplitude uStar vStar (u t i) (u t j) (v t i) (v t j)) * k (w t i j)) t := by
  classical
  have ⟨_, _, hw_d⟩ :=
    (isAdaptiveRDTrajectory_def G f g D_u D_v uStar vStar AStar k u v w).mp htraj
  have hd := hw_d t ht i j
  rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h] at hd
  exact hd

theorem adaptiveRDTrajectory_quadratic_weights_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar w₁Star : ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar
      (quadraticResponse w₁Star) u v w)
    {i j : V} (hadj : G.Adj i j) (hw₀ : w 0 i j ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t i j ∈ Set.Ioo 0 w₁Star :=
  quadratic_mem_Ioo_of_mem_Ioo_zero_on (w := fun s ↦ w s i j)
    (continuousOn_edge_local_drive htraj i j)
    (fun _ hs ↦ adaptiveRDTrajectory_edge_hasDerivAt htraj hadj hs) hw₀ ht

theorem adaptiveRDTrajectory_cubic_weights_mem_Ioo_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar w₁Star w₂Star : ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar
      (cubicResponse w₁Star w₂Star) u v w)
    {i j : V} (hadj : G.Adj i j) (hw₀ : w 0 i j ∈ Set.Ioo 0 w₁Star) {t : ℝ} (ht : 0 ≤ t) :
    w t i j ∈ Set.Ioo 0 w₁Star :=
  cubic_mem_Ioo_left_of_mem_Ioo_zero_on (w := fun s ↦ w s i j) (w₂Star := w₂Star)
    (continuousOn_edge_local_drive htraj i j)
    (fun _ hs ↦ adaptiveRDTrajectory_edge_hasDerivAt htraj hadj hs) hw₀ ht

theorem adaptiveRDTrajectory_cubic_weights_mem_Ioo_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar w₁Star w₂Star : ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar
      (cubicResponse w₁Star w₂Star) u v w)
    {i j : V} (hadj : G.Adj i j) (hw₀ : w 0 i j ∈ Set.Ioo w₁Star w₂Star) {t : ℝ} (ht : 0 ≤ t) :
    w t i j ∈ Set.Ioo w₁Star w₂Star :=
  cubic_mem_Ioo_right_of_mem_Ioo_zero_on (w := fun s ↦ w s i j)
    (continuousOn_edge_local_drive htraj i j)
    (fun _ hs ↦ adaptiveRDTrajectory_edge_hasDerivAt htraj hadj hs) hw₀ ht

end PositiveInvariance

section BlowupAndConvergence

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Ioo 0 b, 0 ≤ f' s) :
    MonotoneOn f (Set.Icc 0 b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun s hs ↦ (hf s hs).differentiableAt.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_)
  rw [interior_Icc] at hs
  rw [(hf s (Set.Ioo_subset_Icc_self hs)).deriv]
  exact hf' s hs

private theorem antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Ioo 0 b, f' s ≤ 0) :
    AntitoneOn f (Set.Icc 0 b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    (fun s hs ↦ (hf s hs).differentiableAt.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_)
  rw [interior_Icc] at hs
  rw [(hf s (Set.Ioo_subset_Icc_self hs)).deriv]
  exact hf' s hs

private theorem quadratic_stays_above_eq_of_repelling {w₁Star AStar ε : ℝ} {Aloc w : ℝ → ℝ}
    (hw₁ : 0 < w₁Star) (hw₀ : w₁Star < w 0) (hε : 0 < ε)
    (hAloc : ∀ t ≥ 0, ε ≤ Aloc t - AStar)
    (hderiv : ∀ t ≥ 0, HasDerivAt w ((AStar - Aloc t) * quadraticResponse w₁Star (w t)) t)
    {t : ℝ} (ht : 0 ≤ t) : w₁Star < w t := by
  by_contra hle; push Not at hle
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun s hs ↦
    (hderiv s hs.1).differentiableAt.continuousAt.continuousWithinAt
  let S : Set ℝ := Set.Icc 0 t ∩ {s | w s = w₁Star}
  have hS_ne : S.Nonempty :=
    let ⟨s, hs, hws⟩ := intermediate_value_Icc' ht hw_cont ⟨hle, le_of_lt hw₀⟩; ⟨s, hs, hws⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have ht₁_mem : sInf S ∈ S := hS_comp.sInf_mem hS_ne
  set t₁ := sInf S
  have ht₁_eq : w t₁ = w₁Star := ht₁_mem.2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
    have heq := ht₁_eq; rw [← h] at heq; linarith
  have habove : ∀ s ∈ Set.Ico 0 t₁, w₁Star < w s := by
    intro s hs; by_contra hs_le; push Not at hs_le
    obtain ⟨u, hu, hwu⟩ := intermediate_value_Icc' hs.1
      (hw_cont.mono (Set.Icc_subset_Icc_right (le_trans (le_of_lt hs.2) ht₁_mem.1.2)))
      ⟨hs_le, le_of_lt hw₀⟩
    have ht₁_le : t₁ ≤ u := csInf_le hS_comp.bddBelow
      ⟨⟨hu.1, le_trans hu.2 (le_trans (le_of_lt hs.2) ht₁_mem.1.2)⟩, hwu⟩
    linarith [hu.2, hs.2]
  have hmono : MonotoneOn w (Set.Icc 0 t₁) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ ?_)
    rw [quadraticResponse_def]
    have hws : w₁Star < w s := habove s ⟨le_of_lt hs.1, hs.2⟩
    have hA_neg : AStar - Aloc s ≤ -ε := by linarith [hAloc s (le_of_lt hs.1)]
    have hquad_neg : w s * (w₁Star - w s) < 0 :=
      mul_neg_of_pos_of_neg (lt_trans hw₁ hws) (sub_neg.mpr hws)
    nlinarith
  have hle01 : w 0 ≤ w t₁ :=
    hmono ⟨le_rfl, le_of_lt ht₁_pos⟩ ⟨le_of_lt ht₁_pos, le_rfl⟩ (le_of_lt ht₁_pos)
  linarith

/-- Finite-time blowup for the quadratic adaptive weight equation initialized above `w₁*`
(Footnote 2, `MainDocument.tex:293`): if `w(0) > w₁* > 0` and `A_{loc}(t) - A* ≥ ε > 0` for all
`t ≥ 0`, no global differentiable solution exists on `[0, ∞)`. -/
theorem quadratic_no_global_solution_above_eq {w₁Star AStar ε : ℝ} {Aloc w : ℝ → ℝ}
    (hw₁ : 0 < w₁Star) (hw₀ : w₁Star < w 0) (hε : 0 < ε)
    (hAloc : ∀ t ≥ 0, ε ≤ Aloc t - AStar)
    (hderiv : ∀ t ≥ 0, HasDerivAt w ((AStar - Aloc t) * quadraticResponse w₁Star (w t)) t) :
    False := by
  have habove : ∀ t ≥ 0, w₁Star < w t :=
    fun t ht ↦ quadratic_stays_above_eq_of_repelling hw₁ hw₀ hε hAloc hderiv ht
  let z : ℝ → ℝ := fun t ↦ Real.log (w t - w₁Star) - Real.log (w t)
  have hz_neg : ∀ t ≥ 0, z t < 0 := by
    intro t ht
    have hwt : w₁Star < w t := habove t ht
    have hpos : 0 < w t - w₁Star := sub_pos.mpr hwt
    have hlt : w t - w₁Star < w t := by linarith
    have hlog : Real.log (w t - w₁Star) < Real.log (w t) := Real.log_lt_log hpos hlt
    linarith [show z t = Real.log (w t - w₁Star) - Real.log (w t) from rfl]
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z ((Aloc t - AStar) * w₁Star) t := by
    intro t ht
    have hwt : w₁Star < w t := habove t ht
    have hsub_ne : w t - w₁Star ≠ 0 := sub_ne_zero.mpr (ne_of_gt hwt)
    have hw_ne : w t ≠ 0 := ne_of_gt (lt_trans hw₁ hwt)
    have h1 := (Real.hasDerivAt_log hsub_ne).comp t ((hderiv t ht).sub_const w₁Star)
    have h2 := (Real.hasDerivAt_log hw_ne).comp t (hderiv t ht)
    convert h1.sub h2 using 1
    · ext u
      rfl
    · rw [quadraticResponse_def]
      field_simp
      ring
  have hz₀_neg : z 0 < 0 := hz_neg 0 le_rfl
  have hrate : 0 < ε * w₁Star := mul_pos hε hw₁
  let T : ℝ := (-z 0 + 1) / (ε * w₁Star)
  have hT_pos : 0 < T := div_pos (by linarith) hrate
  have hslope : (ε * w₁Star) * (T - 0) ≤ z T - z 0 := by
    refine (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv
      (fun s hs ↦ (hz_deriv s hs.1).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hz_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) 0 ⟨le_rfl, le_of_lt hT_pos⟩ T ⟨le_of_lt hT_pos, le_rfl⟩ (le_of_lt hT_pos)
    rw [interior_Icc] at hs
    rw [(hz_deriv s (le_of_lt hs.1)).deriv]
    exact mul_le_mul_of_nonneg_right (hAloc s (le_of_lt hs.1)) (le_of_lt hw₁)
  have hmulT : (ε * w₁Star) * (T - 0) = -z 0 + 1 := by
    simp only [T, sub_zero]
    exact mul_div_cancel₀ _ (ne_of_gt hrate)
  have hzT : z T < 0 := hz_neg T (le_of_lt hT_pos)
  linarith

/-- No forward-time (`[0, ∞)`) trajectory of the coupled adaptive system with quadratic response
can persist when an edge weight starts above `w₁* > 0` and `A_{loc}(t) - A* ≥ ε > 0` for all
`t ≥ 0` (Footnote 2, `MainDocument.tex:293`). -/
theorem adaptiveRDTrajectory_quadratic_no_global_above_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f g : ℝ → ℝ → ℝ} {D_u D_v uStar vStar AStar w₁Star ε : ℝ}
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar
      (quadraticResponse w₁Star) u v w)
    {i j : V} (hadj : G.Adj i j) (hw₁ : 0 < w₁Star) (hw₀ : w₁Star < w 0 i j) (hε : 0 < ε)
    (hAloc : ∀ t ≥ 0,
      ε ≤ localAmplitude uStar vStar (u t i) (u t j) (v t i) (v t j) - AStar) :
    False :=
  quadratic_no_global_solution_above_eq (w := fun s ↦ w s i j) hw₁ hw₀ hε hAloc
    (fun t ht ↦ adaptiveRDTrajectory_edge_hasDerivAt htraj hadj (t := t) ht)

/-- Non-equilibrium forward-time (`[0, ∞)`) witness for the quadratic adaptive system: taking
`u ≡ u*`, `v ≡ v*`, `A* = 1`, `k = quadraticResponse 1`, and
`w_{ij}(t) = a_{ij} · 2 / (2 - exp (-t))` gives a forward-time (`t ≥ 0`) trajectory with
`w_{ij}(0) = 2 > 1` on adjacent nodes (its finite blowup at `t = -Real.log 2` lies in backward
time). -/
theorem adaptiveRDTrajectory_forward_above_eq_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar : ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) :
    let w : ℝ → V → V → ℝ := fun t i j ↦ if G.Adj i j then 2 / (2 - Real.exp (-t)) else 0
    IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar 1 (quadraticResponse 1)
      (fun _ _ ↦ uStar) (fun _ _ ↦ vStar) w ∧
    ∀ i j, G.Adj i j → 1 < w 0 i j := by
  intro w
  refine ⟨(isAdaptiveRDTrajectory_def G f g D_u D_v uStar vStar 1 (quadraticResponse 1)
    (fun _ _ ↦ uStar) (fun _ _ ↦ vStar) w).mpr
    ⟨fun t _ i ↦ ?_, fun t _ i ↦ ?_, fun t ht i j ↦ ?_⟩, fun i j hadj ↦ ?_⟩
  · have h0 : speciesURHS G f D_u (fun _ ↦ uStar) (fun _ ↦ vStar) (w t) i = 0 := by
      simp [speciesURHS_def, hf]
    rw [h0]
    exact hasDerivAt_const t uStar
  · have h0 : speciesVRHS G g D_v (fun _ ↦ uStar) (fun _ ↦ vStar) (w t) i = 0 := by
      simp [speciesVRHS_def, hg]
    rw [h0]
    exact hasDerivAt_const t vStar
  · by_cases hadj : G.Adj i j
    · have hfun : (fun s ↦ w s i j) = fun s ↦ 2 / (2 - Real.exp (-s)) := by
        ext s
        simp [w, hadj]
      rw [hfun]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      have hden_pos : 0 < 2 - Real.exp (-t) := by linarith
      have hden_ne : 2 - Real.exp (-t) ≠ 0 := ne_of_gt hden_pos
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        hneg.exp
      have hden : HasDerivAt (fun s : ℝ ↦ 2 - Real.exp (-s)) (0 - Real.exp (-t) * (-1)) t :=
        (hasDerivAt_const t 2).sub hexp
      have hq : HasDerivAt (fun s : ℝ ↦ 2 / (2 - Real.exp (-s)))
          ((0 * (2 - Real.exp (-t)) - 2 * (0 - Real.exp (-t) * (-1))) /
            (2 - Real.exp (-t)) ^ 2) t :=
        (hasDerivAt_const t 2).div hden hden_ne
      convert hq using 1
      rw [adaptiveWeightRHS_def, ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
        localAmplitude_self, sub_zero, one_mul, quadraticResponse_def]
      simp only [w, hadj, ↓reduceIte]
      field_simp [hden_ne]
      ring
    · have hfun : (fun s ↦ w s i j) = fun _ ↦ (0 : ℝ) := by
        ext s
        simp [w, hadj]
      rw [hfun, adaptiveWeightRHS_def, ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      exact hasDerivAt_const t 0
  · simp [w, hadj]
    norm_num

private theorem exp_decay_of_hasDerivAt_le {y y' : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ s ∈ Set.Icc 0 t, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Set.Ioo 0 t, y' s ≤ -c * y s) :
    y t ≤ y 0 * Real.exp (-c * t) := by
  let φ : ℝ → ℝ := fun s ↦ y s * Real.exp (c * s)
  have hφ_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ ((y' s + c * y s) * Real.exp (c * s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    convert (hy s hs).mul hexp using 1
    ring
  have hφ_le : φ t ≤ φ 0 :=
    antitoneOn_Icc_of_hasDerivAt_nonpos hφ_deriv (fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hy' s hs]) (Real.exp_nonneg _))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [φ, mul_zero, Real.exp_zero, mul_one] at hφ_le
  have hmul := mul_le_mul_of_nonneg_right hφ_le (Real.exp_nonneg (-c * t))
  calc
    y t = (y t * Real.exp (c * t)) * Real.exp (-c * t) := by
      rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ y 0 * Real.exp (-c * t) := hmul

/-- Exponential approach to `w₁*` inside `(0, w₁*)` when `A* - A_{loc}(t) ≥ ε > 0`
(`MainDocument.tex:295`). -/
theorem quadratic_tendsto_eq_upper_bound {w₁Star AStar ε : ℝ} {Aloc w : ℝ → ℝ}
    (hAloc_cont : Continuous Aloc) (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) (hε : 0 < ε)
    (hA : ∀ t ≥ 0, ε ≤ AStar - Aloc t)
    (hderiv : ∀ t ≥ 0, HasDerivAt w ((AStar - Aloc t) * quadraticResponse w₁Star (w t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    w₁Star - w t ≤ (w₁Star - w 0) * Real.exp (-ε * w 0 * t) := by
  have hinv : ∀ s ≥ 0, w s ∈ Set.Ioo 0 w₁Star :=
    fun s hs ↦ quadratic_mem_Ioo_of_mem_Ioo_zero (continuous_const.sub hAloc_cont) hderiv hw₀ hs
  have hmono : MonotoneOn w (Set.Icc 0 t) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ ?_)
    have hws := hinv s (le_of_lt hs.1)
    exact le_of_lt (mul_pos (lt_of_lt_of_le hε (hA s (le_of_lt hs.1)))
      (quadraticResponse_pos_of_mem_Ioo hws.1 hws.2))
  have hdec := exp_decay_of_hasDerivAt_le (y := fun s ↦ w₁Star - w s) (c := ε * w 0) ht
    (fun s hs ↦ by convert (hasDerivAt_const s w₁Star).sub (hderiv s hs.1) using 1)
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hws := hinv s hs0
      have hw0_le : w 0 ≤ w s := hmono ⟨le_rfl, ht⟩ ⟨hs0, le_of_lt hs.2⟩ hs0
      rw [quadraticResponse_def]
      have h1 : ε * w 0 ≤ (AStar - Aloc s) * w s :=
        mul_le_mul (hA s hs0) hw0_le (le_of_lt hw₀.1) (le_trans (le_of_lt hε) (hA s hs0))
      have h2 : 0 ≤ w₁Star - w s := sub_nonneg.mpr (le_of_lt hws.2)
      nlinarith)
  simpa only [neg_mul] using hdec

/-- Exponential decay toward `0` inside `(0, w₁*)` when `A_{loc}(t) - A* ≥ ε > 0`
(`MainDocument.tex:309`). -/
theorem quadratic_tendsto_zero_upper_bound {w₁Star AStar ε : ℝ} {Aloc w : ℝ → ℝ}
    (hAloc_cont : Continuous Aloc) (hw₀ : w 0 ∈ Set.Ioo 0 w₁Star) (hε : 0 < ε)
    (hA : ∀ t ≥ 0, ε ≤ Aloc t - AStar)
    (hderiv : ∀ t ≥ 0, HasDerivAt w ((AStar - Aloc t) * quadraticResponse w₁Star (w t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ w 0 * Real.exp (-ε * (w₁Star - w 0) * t) := by
  have hinv : ∀ s ≥ 0, w s ∈ Set.Ioo 0 w₁Star :=
    fun s hs ↦ quadratic_mem_Ioo_of_mem_Ioo_zero (continuous_const.sub hAloc_cont) hderiv hw₀ hs
  have hanti : AntitoneOn w (Set.Icc 0 t) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ ?_)
    have hws := hinv s (le_of_lt hs.1)
    have hneg : AStar - Aloc s < 0 := by linarith [hA s (le_of_lt hs.1)]
    exact le_of_lt (mul_neg_of_neg_of_pos hneg (quadraticResponse_pos_of_mem_Ioo hws.1 hws.2))
  have hdec := exp_decay_of_hasDerivAt_le (y := w) (c := ε * (w₁Star - w 0)) ht
    (fun s hs ↦ hderiv s hs.1)
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hws := hinv s hs0
      have hws_le : w s ≤ w 0 := hanti ⟨le_rfl, ht⟩ ⟨hs0, le_of_lt hs.2⟩ hs0
      rw [quadraticResponse_def]
      have h1 : ε * (w₁Star - w 0) ≤ (Aloc s - AStar) * (w₁Star - w s) :=
        mul_le_mul (hA s hs0) (sub_le_sub_left hws_le w₁Star)
          (sub_nonneg.mpr (le_of_lt hw₀.2)) (le_trans (le_of_lt hε) (hA s hs0))
      have h2 : 0 ≤ w s := le_of_lt hws.1
      nlinarith)
  simpa only [neg_mul] using hdec

end BlowupAndConvergence

section GlobalAmplitudeSystem

variable {V : Type*}

/-- Right-hand side of the link weight adaptation ODE driven by the global pattern amplitude
`A(u, v)` (Eq. (5), Appendix B). -/
noncomputable def globalAdaptiveWeightRHS [Fintype V] (G : SimpleGraph V)
    (uStar vStar AStar : ℝ) (k : ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact if G.Adj i j then (AStar - globalAmplitude uStar vStar u v) * k (w i j) else 0

theorem globalAdaptiveWeightRHS_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (uStar vStar AStar : ℝ) (k : ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) :
    globalAdaptiveWeightRHS G uStar vStar AStar k u v w i j =
      if G.Adj i j then (AStar - globalAmplitude uStar vStar u v) * k (w i j) else 0 := by
  unfold globalAdaptiveWeightRHS
  split_ifs <;> rfl

@[simp]
theorem globalAdaptiveWeightRHS_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (uStar vStar AStar : ℝ) (k : ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) :
    globalAdaptiveWeightRHS G uStar vStar AStar k u v w i j =
      if G.Adj i j then (AStar - globalAmplitude uStar vStar u v) * k (w i j) else 0 :=
  globalAdaptiveWeightRHS_def G uStar vStar AStar k u v w i j

/-- Solution trajectory predicate for the adaptive reaction-diffusion system driven by the
global pattern amplitude `A(u, v)` (Appendix B). -/
def IsGlobalAdaptiveRDTrajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) : Prop :=
  (∀ t i, HasDerivAt (fun s ↦ u s i) (speciesURHS G f D_u (u t) (v t) (w t) i) t) ∧
  (∀ t i, HasDerivAt (fun s ↦ v s i) (speciesVRHS G g D_v (u t) (v t) (w t) i) t) ∧
  (∀ t i j, HasDerivAt (fun s ↦ w s i j)
    (globalAdaptiveWeightRHS G uStar vStar AStar k (u t) (v t) (w t) i j) t)

theorem isGlobalAdaptiveRDTrajectory_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) :
    IsGlobalAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k u v w =
      ((∀ t i, HasDerivAt (fun s ↦ u s i) (speciesURHS G f D_u (u t) (v t) (w t) i) t) ∧
       (∀ t i, HasDerivAt (fun s ↦ v s i) (speciesVRHS G g D_v (u t) (v t) (w t) i) t) ∧
       (∀ t i j, HasDerivAt (fun s ↦ w s i j)
         (globalAdaptiveWeightRHS G uStar vStar AStar k (u t) (v t) (w t) i j) t)) := by
  unfold IsGlobalAdaptiveRDTrajectory
  rfl

/-- Existence of the stationary homogeneous equilibrium `(u*, v*, w₁*)` for the global-amplitude
adaptive system (Appendix B). -/
theorem stationary_homogeneous_global_trajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0) :
    IsGlobalAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k
      (fun _ _ ↦ uStar) (fun _ _ ↦ vStar) (fun _ _ _ ↦ w₁Star) := by
  classical
  refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, fun t i j ↦ ?_⟩
  · simpa [speciesURHS_def, hf] using hasDerivAt_const t uStar
  · simpa [speciesVRHS_def, hg] using hasDerivAt_const t vStar
  · simpa [hk] using hasDerivAt_const t w₁Star

theorem globalAmplitude_eq_sum_div [Fintype V] (uStar vStar : ℝ) (u v : V → ℝ) :
    globalAmplitude uStar vStar u v =
      (∑ i : V, ((u i - uStar) ^ 2 + (v i - vStar) ^ 2)) / (2 * (Fintype.card V : ℝ)) := by
  simp only [globalAmplitude_def, div_eq_mul_inv, ← Finset.sum_mul]

theorem globalAmplitude_pos_of_ne [Fintype V] [Nonempty V] {uStar vStar : ℝ} {u v : V → ℝ}
    (hne : u ≠ (fun _ ↦ uStar) ∨ v ≠ (fun _ ↦ vStar)) :
    0 < globalAmplitude uStar vStar u v := by
  have hex : ∃ i : V, 0 < ((u i - uStar) ^ 2 + (v i - vStar) ^ 2) / (2 * (Fintype.card V : ℝ)) := by
    have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rcases hne with hu | hv
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      refine ⟨i, div_pos ?_ (by positivity)⟩
      have hsq : 0 < (u i - uStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
      linarith [sq_nonneg (v i - vStar)]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      refine ⟨i, div_pos ?_ (by positivity)⟩
      have hsq : 0 < (v i - vStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
      linarith [sq_nonneg (u i - uStar)]
  obtain ⟨i₀, hi₀⟩ := hex
  rw [globalAmplitude_def]
  exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

end GlobalAmplitudeSystem

end

end Papers.arxiv_2509_10124
