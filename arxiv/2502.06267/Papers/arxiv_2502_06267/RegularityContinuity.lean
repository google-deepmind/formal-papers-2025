module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_06267.FirstOrder

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightLim

/-!
# Continuity of the Optimal Effort Profile and Perfect Active Support

This module formalizes the continuity regularity theory of the optimal cumulative effort profile
and the perfectness (absence of isolated points) of its active support on open continuity sets of
the periodic data for Gavish and Katriel, *"Optimal regulation in a periodic environment: insights
from a simple model"* (`arXiv:2502.06267v2`, Subsection 4.2) under standard Lean axioms.

## Main declarations

- `tendsto_firstOrderH_right`, `rightLim_firstOrderH_eq`,
  `rightLim_firstOrderH_eq_kernel_integral`, `tendsto_firstOrderH_left`, `leftLim_firstOrderH_eq`,
  `leftLim_firstOrderH_eq_kernel_integral`: one-sided limits of $h[\alpha]$.
- `hasDerivWithinAt_firstOrderPsi_Ici`, `hasDerivWithinAt_firstOrderPsi_Iic`: one-sided
  derivatives $\psi[\alpha]'(t\pm) = -h[\alpha](t\pm)$ of $\psi[\alpha]$.
- `optControl_firstOrderH_right_nonneg`, `optControl_firstOrderH_left_nonpos`,
  `optControl_firstOrderH_one_sided_nonneg_nonpos`, `optControl_exp_two_mul_le`,
  `optControl_le_exp_two_mul_leftLim`: one-sided sign conditions and exponential bounds on
  $\Omega(\alpha_{\mathrm{opt}})$.
- `regAuxRho`, `regAuxRho_eq_kernel_ratio`, `regAuxRho_add_period`,
  `firstOrderH_eq_zero_iff_eq_regAuxRho`: the auxiliary regularity function $\rho[\alpha](t)$, its
  Green's kernel ratio formula on $[0, T]$, quasi-periodicity, and zero-set equivalence.
- `optControl_continuousAt_of_mem_activeSupport`, `optControl_firstOrderH_eq_zero`,
  `optControl_eq_regAuxRho`, `optControl_stateOp_continuousAt_of_mem_activeSupport`,
  `optControl_continuousAt_and_eq_regAuxRho`: active-support continuity and
  $\alpha_{\mathrm{opt}}(t) = \rho[\alpha_{\mathrm{opt}}](t)$.
- `optControl_continuousAt_and_stateOp_continuousAt_of_isOpen`,
  `optControl_continuousOn_of_isOpen`, `optControl_accPt_activeSupport_of_isOpen`,
  `optControl_mem_closure_diff_singleton_of_isOpen`,
  `optControl_continuous_and_no_isolated_activeSupport`: open-set continuity and absence of
  isolated points in $U \cap \Omega(\alpha_{\mathrm{opt}})$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §4.2:
  `tendsto_firstOrderH_right`, `rightLim_firstOrderH_eq_kernel_integral`,
  `tendsto_firstOrderH_left`, `leftLim_firstOrderH_eq_kernel_integral`,
  `hasDerivWithinAt_firstOrderPsi_Ici`, `hasDerivWithinAt_firstOrderPsi_Iic`.
- `PeriodicControl_preprint.tex`, §4.2, Lemma `\label{lemma:htp}`:
  `optControl_firstOrderH_right_nonneg`, `optControl_firstOrderH_left_nonpos`,
  `optControl_firstOrderH_one_sided_nonneg_nonpos`, `optControl_exp_two_mul_le`,
  `optControl_le_exp_two_mul_leftLim`.
- `PeriodicControl_preprint.tex`, §4.2, Lemma `\label{lemma:ht0}`:
  `regAuxRho`, `regAuxRho_eq_kernel_ratio`, `regAuxRho_add_period`,
  `optControl_continuousAt_of_mem_activeSupport`, `optControl_firstOrderH_eq_zero`,
  `optControl_eq_regAuxRho`, `optControl_stateOp_continuousAt_of_mem_activeSupport`,
  `optControl_continuousAt_and_eq_regAuxRho`.
- `PeriodicControl_preprint.tex`, §4.2, Lemma `\label{lemma:perfect}`:
  `optControl_continuousAt_and_stateOp_continuousAt_of_isOpen`,
  `optControl_accPt_activeSupport_of_isOpen`,
  `optControl_continuous_and_no_isolated_activeSupport`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### One-sided limits of `PeriodicStieltjes`, `stateOp`, and `firstOrderH` -/

namespace PeriodicStieltjes

/-- Every cumulative effort profile converges from the right at `t` to `α t`. -/
lemma tendsto_right {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    Tendsto α (𝓝[>] t) (𝓝 (α t)) :=
  (α.right_continuous t).tendsto.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)

/-- Every cumulative effort profile converges from the right at `t` to `rightLim α t`. -/
lemma tendsto_rightLim {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    Tendsto α (𝓝[>] t) (𝓝 (rightLim α t)) :=
  α.rightLim_eq t ▸ α.tendsto_right t

/-- Every cumulative effort profile converges from the left at `t` to `leftLim α t`. -/
lemma tendsto_leftLim {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    Tendsto α (𝓝[<] t) (𝓝 (leftLim α t)) :=
  α.mono.tendsto_leftLim t

/-- Monotonicity inequality `leftLim α t ≤ α t` at every point `t`. -/
lemma leftLim_le {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) : leftLim α t ≤ α t :=
  α.mono.leftLim_le le_rfl

/-- A right-continuous monotone profile `α` is continuous at `t` iff `leftLim α t = α t`. -/
lemma continuousAt_iff_leftLim_eq {T : ℝ} (α : PeriodicStieltjes T) (t : ℝ) :
    ContinuousAt α t ↔ leftLim α t = α t := by
  rw [α.mono.continuousAt_iff_leftLim_eq_rightLim, α.rightLim_eq]

/-- If `α` is continuous at `t ∈ U ∩ α.activeSupport` for an open set `U`, then `t` is an
accumulation point of `U ∩ α.activeSupport` (hence not an isolated point). -/
lemma accPt_activeSupport_of_continuousAt {T : ℝ} (α : PeriodicStieltjes T) {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (htU : t ∈ U) (ht_supp : t ∈ α.activeSupport)
    (hcont : ContinuousAt α t) : AccPt t (𝓟 (U ∩ α.activeSupport)) := by
  by_contra hnot; rw [accPt_iff_nhds] at hnot; push Not at hnot
  obtain ⟨V, hV, hV_iso⟩ := hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hU.mem_nhds htU))
  have hsubL : Ioo (t - r) t ⊆ α.activeSupportᶜ := fun y hy hy_supp ↦ by
    have hyb : y ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hy.2.ne (hV_iso y ⟨(hball hyb).1, (hball hyb).2, hy_supp⟩)
  have hsubR : Ioo t (t + r) ⊆ α.activeSupportᶜ := fun y hy hy_supp ↦ by
    have hyb : y ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hy.1.ne' (hV_iso y ⟨(hball hyb).1, (hball hyb).2, hy_supp⟩)
  have hR_eq : α (t + r / 2) = α t :=
    α.eqOn_Ico_of_Ioo_subset_compl_activeSupport hsubR ⟨by linarith, by linarith⟩
  have hL_on := α.eqOn_Ico_of_Ioo_subset_compl_activeSupport hsubL
  have hL_eps : α (t - r / 2) = α (t - r) := hL_on ⟨by linarith, by linarith⟩
  have hL_lim : Tendsto α (𝓝[<] t) (𝓝 (α (t - r))) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.mpr <|
      mem_of_superset (Ioo_mem_nhds (by linarith : t - r < t) (by linarith : t < t + r))
        fun s hs hst ↦ (hL_on ⟨hs.1.le, hst⟩).symm
  have ht_eq := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hL_lim
  linarith [(α.mem_activeSupport_iff t).mp ht_supp (r / 2) (half_pos hr)]

end PeriodicStieltjes

private lemma c_exp_int {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b :=
  intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono

private lemma w_exp_int {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b :=
  intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono

/-- Continuity of `stateOp` at any continuity point of the cumulative effort profile `α`. -/
lemma stateOp_continuousAt_of_continuousAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ} (hcont : ContinuousAt α t) :
    ContinuousAt (stateOp T δ ηBar c α) t := by
  have hlin : ContinuousAt (fun s ↦ δ * s) t :=
    (continuous_const.mul continuous_id).continuousAt
  have hexp := ((Real.continuous_exp.continuousAt.comp (hcont.neg.sub hlin)).div_const
    (1 - Real.exp (-(ηBar + δ) * T)))
  rw [funext (stateOp_eq_forwardStateInt T δ ηBar c α)]
  exact hexp.mul (forwardStateInt_continuous (c_exp_int δ h α)).continuousAt

/-- Left-hand limit of `stateOp` at every point `t` for `α ∈ M(T)`. -/
lemma tendsto_stateOp_left {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    Tendsto (stateOp T δ ηBar c α) (𝓝[<] t)
      (𝓝 (Real.exp (-(leftLim α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        forwardStateInt T δ ηBar c α t)) := by
  have hlin : Tendsto (fun s ↦ δ * s) (𝓝[<] t) (𝓝 (δ * t)) :=
    ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
  have hexp := ((Real.continuous_exp.tendsto _).comp
    ((α.tendsto_leftLim t).neg.sub hlin)).div_const (1 - Real.exp (-(ηBar + δ) * T))
  rw [funext (stateOp_eq_forwardStateInt T δ ηBar c α)]
  exact hexp.mul
    (((forwardStateInt_continuous (c_exp_int δ h α)).tendsto t).mono_left nhdsWithin_le_nhds)

/-- Ratio identity between `forwardStateInt / backwardAdjointInt` and the ratio of Green's kernel
integrals on `[0, T]`. -/
lemma forwardStateInt_div_backwardAdjointInt_eq_kernel_ratio {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t =
      (∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) /
        (∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r))) := by
  have hT := h.period_pos
  have hden : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  rw [forwardStateInt_eq_kernel_integral hT hδ hη (c_exp_int δ h α 0 T) ht,
    backwardAdjointInt_eq_kernel_integral hT hδ hη (w_exp_int δ h α 0 T) ht,
    mul_div_mul_left _ _ hden]

/-- Right-hand limit of `firstOrderH` when `c` and `w` admit right-hand limits at `t`. -/
theorem tendsto_firstOrderH_right {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t cR wR : ℝ}
    (hcR : Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : Tendsto w (𝓝[>] t) (𝓝 wR)) :
    Tendsto (firstOrderH T δ ηBar c w α) (𝓝[>] t)
      (𝓝 (wR * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
            forwardStateInt T δ ηBar c α t -
          cR * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
            backwardAdjointInt T δ ηBar w α t)) := by
  have hlin : Tendsto (fun s ↦ δ * s) (𝓝[>] t) (𝓝 (δ * t)) :=
    ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
  have hexp_neg := (Real.continuous_exp.tendsto _).comp ((α.tendsto_right t).neg.sub hlin)
  have hexp_pos := (Real.continuous_exp.tendsto _).comp ((α.tendsto_right t).add hlin)
  have hfwd := ((forwardStateInt_continuous (T := T) (ηBar := ηBar)
    (c_exp_int δ h α)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  have hbwd := ((backwardAdjointInt_continuous (T := T) (ηBar := ηBar)
    (w_exp_int δ h α)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  rw [funext (firstOrderH_def T δ ηBar c w α)]
  exact (((hwR.mul hexp_neg).div_const _).mul hfwd).sub
    (((hcR.mul hexp_pos).div_const _).mul hbwd)

/-- Explicit formula for `rightLim (firstOrderH T δ ηBar c w α) t`. -/
theorem rightLim_firstOrderH_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t cR wR : ℝ}
    (hcR : Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : Tendsto w (𝓝[>] t) (𝓝 wR)) :
    rightLim (firstOrderH T δ ηBar c w α) t =
      wR * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t -
        cR * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          backwardAdjointInt T δ ηBar w α t :=
  rightLim_eq_of_tendsto (tendsto_firstOrderH_right h α hcR hwR)

/-- Green's kernel integral formula for `rightLim (firstOrderH T δ ηBar c w α) t` on `[0, T]`. -/
theorem rightLim_firstOrderH_eq_kernel_integral {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T)
    {t cR wR : ℝ} (ht : t ∈ Icc 0 T)
    (hcR : Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : Tendsto w (𝓝[>] t) (𝓝 wR)) :
    rightLim (firstOrderH T δ ηBar c w α) t =
      wR * Real.exp (-(rightLim α t) - δ * t) *
          (∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) -
        cR * Real.exp (rightLim α t + δ * t) *
          (∫ r in (0 : ℝ)..T,
            periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r))) := by
  have hT := h.period_pos; let D : ℝ := 1 - Real.exp (-(ηBar + δ) * T)
  have hden : D ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  rw [rightLim_firstOrderH_eq h α hcR hwR, α.rightLim_eq t,
    forwardStateInt_eq_kernel_integral hT hδ hη (c_exp_int δ h α 0 T) ht,
    backwardAdjointInt_eq_kernel_integral hT hδ hη (w_exp_int δ h α 0 T) ht]
  change wR * Real.exp (-(α t) - δ * t) / D * (D * _) -
      cR * Real.exp (α t + δ * t) / D * (D * _) = _
  field_simp [hden]

/-- Left-hand limit of `firstOrderH` when `c` and `w` admit left-hand limits at `t`. -/
theorem tendsto_firstOrderH_left {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t cL wL : ℝ}
    (hcL : Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : Tendsto w (𝓝[<] t) (𝓝 wL)) :
    Tendsto (firstOrderH T δ ηBar c w α) (𝓝[<] t)
      (𝓝 (wL * Real.exp (-(leftLim α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
            forwardStateInt T δ ηBar c α t -
          cL * Real.exp (leftLim α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
            backwardAdjointInt T δ ηBar w α t)) := by
  have hlin : Tendsto (fun s ↦ δ * s) (𝓝[<] t) (𝓝 (δ * t)) :=
    ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
  have hexp_neg := (Real.continuous_exp.tendsto _).comp ((α.tendsto_leftLim t).neg.sub hlin)
  have hexp_pos := (Real.continuous_exp.tendsto _).comp ((α.tendsto_leftLim t).add hlin)
  have hfwd := ((forwardStateInt_continuous (T := T) (ηBar := ηBar)
    (c_exp_int δ h α)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
  have hbwd := ((backwardAdjointInt_continuous (T := T) (ηBar := ηBar)
    (w_exp_int δ h α)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
  rw [funext (firstOrderH_def T δ ηBar c w α)]
  exact (((hwL.mul hexp_neg).div_const _).mul hfwd).sub
    (((hcL.mul hexp_pos).div_const _).mul hbwd)

/-- Explicit formula for `leftLim (firstOrderH T δ ηBar c w α) t`. -/
theorem leftLim_firstOrderH_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t cL wL : ℝ}
    (hcL : Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : Tendsto w (𝓝[<] t) (𝓝 wL)) :
    leftLim (firstOrderH T δ ηBar c w α) t =
      wL * Real.exp (-(leftLim α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t -
        cL * Real.exp (leftLim α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          backwardAdjointInt T δ ηBar w α t :=
  leftLim_eq_of_tendsto (tendsto_firstOrderH_left h α hcL hwL)

/-- Green's kernel integral formula for `leftLim (firstOrderH T δ ηBar c w α) t` on `[0, T]`. -/
theorem leftLim_firstOrderH_eq_kernel_integral {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T)
    {t cL wL : ℝ} (ht : t ∈ Icc 0 T)
    (hcL : Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : Tendsto w (𝓝[<] t) (𝓝 wL)) :
    leftLim (firstOrderH T δ ηBar c w α) t =
      wL * Real.exp (-(leftLim α t) - δ * t) *
          (∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) -
        cL * Real.exp (leftLim α t + δ * t) *
          (∫ r in (0 : ℝ)..T,
            periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r))) := by
  have hT := h.period_pos; let D : ℝ := 1 - Real.exp (-(ηBar + δ) * T)
  have hden : D ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  rw [leftLim_firstOrderH_eq h α hcL hwL,
    forwardStateInt_eq_kernel_integral hT hδ hη (c_exp_int δ h α 0 T) ht,
    backwardAdjointInt_eq_kernel_integral hT hδ hη (w_exp_int δ h α 0 T) ht]
  change wL * Real.exp (-(leftLim α t) - δ * t) / D * (D * _) -
      cL * Real.exp (leftLim α t + δ * t) / D * (D * _) = _
  field_simp [hden]

/-! ### One-sided derivatives of the potential `firstOrderPsi` -/

private lemma slope_primitive_sub_eq {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) {t s L : ℝ} (hne : s - t ≠ 0) :
    slope (fun x ↦ ∫ u in (0 : ℝ)..x, g u) t s - L = (s - t)⁻¹ * ∫ u in t..s, (g u - L) := by
  rw [slope_def_field, intervalIntegral.integral_interval_sub_left (hg 0 s) (hg 0 t),
    intervalIntegral.integral_sub (hg t s) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hne]

private lemma hasDerivWithinAt_primitive_Ici_of_tendsto {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) {t L : ℝ} (hlim : Tendsto g (𝓝[>] t) (𝓝 L)) :
    HasDerivWithinAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) L (Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun s hs_gt hs_dist ↦ ?_⟩
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_gt.out.ne'
  have hbd : ‖∫ u in t..s, (g u - L)‖ ≤ (ε / 2) * |s - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
      rw [uIoc_of_le hs_gt.out.le] at hu
      have hu_dist : dist u t < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt.out)] at hs_dist; linarith [hu.2]
      exact (Real.dist_eq (g u) L ▸ hball hu.1 hu_dist).le
  rw [Real.dist_eq, slope_primitive_sub_eq hg hne, abs_mul, abs_inv, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg _))).trans_lt ?_
  have habs : |s - t| ≠ 0 := abs_ne_zero.mpr hne
  rw [show |s - t|⁻¹ * (ε / 2 * |s - t|) = ε / 2 by field_simp [habs] ]
  exact half_lt_self hε

private lemma hasDerivWithinAt_primitive_Iic_of_tendsto {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) {t L : ℝ} (hlim : Tendsto g (𝓝[<] t) (𝓝 L)) :
    HasDerivWithinAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) L (Iic t) t := by
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun s hs_lt hs_dist ↦ ?_⟩
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_lt.out.ne
  have hae_ne : ∀ᵐ u : ℝ, u ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  have hbd : ‖∫ u in t..s, (g u - L)‖ ≤ (ε / 2) * |s - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (hae_ne.mono fun u hut hu ↦ by
      rw [uIoc_of_ge hs_lt.out.le] at hu
      have hu_lt : u < t := lt_of_le_of_ne hu.2 hut
      have hu_dist : dist u t < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt.out)] at hs_dist; linarith [hu.1]
      exact (Real.dist_eq (g u) L ▸ hball hu_lt hu_dist).le)
  rw [Real.dist_eq, slope_primitive_sub_eq hg hne, abs_mul, abs_inv, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg _))).trans_lt ?_
  have habs : |s - t| ≠ 0 := abs_ne_zero.mpr hne
  rw [show |s - t|⁻¹ * (ε / 2 * |s - t|) = ε / 2 by field_simp [habs] ]
  exact half_lt_self hε

/-- Right-hand derivative of `firstOrderPsi` when `firstOrderH` converges from the right at
`t`. -/
theorem hasDerivWithinAt_firstOrderPsi_Ici_of_tendsto {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t L : ℝ}
    (hlim : Tendsto (firstOrderH T δ ηBar c w α) (𝓝[>] t) (𝓝 L)) :
    HasDerivWithinAt (firstOrderPsi T δ ηBar c w α) (-L) (Ici t) t := by
  rw [funext (firstOrderPsi_def T δ ηBar c w α)]
  exact (hasDerivWithinAt_primitive_Ici_of_tendsto (firstOrderH_intervalIntegrable h α) hlim).neg

/-- Left-hand derivative of `firstOrderPsi` when `firstOrderH` converges from the left at `t`. -/
theorem hasDerivWithinAt_firstOrderPsi_Iic_of_tendsto {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t L : ℝ}
    (hlim : Tendsto (firstOrderH T δ ηBar c w α) (𝓝[<] t) (𝓝 L)) :
    HasDerivWithinAt (firstOrderPsi T δ ηBar c w α) (-L) (Iic t) t := by
  rw [funext (firstOrderPsi_def T δ ηBar c w α)]
  exact (hasDerivWithinAt_primitive_Iic_of_tendsto (firstOrderH_intervalIntegrable h α) hlim).neg

/-- Right-hand derivative `ψ[α]'(t+) = -h[α](t+)` when `c` and `w` admit right-hand limits at
`t`. -/
theorem hasDerivWithinAt_firstOrderPsi_Ici {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ}
    (hc : ∃ cR, Tendsto c (𝓝[>] t) (𝓝 cR)) (hw : ∃ wR, Tendsto w (𝓝[>] t) (𝓝 wR)) :
    HasDerivWithinAt (firstOrderPsi T δ ηBar c w α)
      (-rightLim (firstOrderH T δ ηBar c w α) t) (Ici t) t := by
  obtain ⟨cR, hcR⟩ := hc; obtain ⟨wR, hwR⟩ := hw
  rw [rightLim_firstOrderH_eq h α hcR hwR]
  exact hasDerivWithinAt_firstOrderPsi_Ici_of_tendsto h α (tendsto_firstOrderH_right h α hcR hwR)

/-- Left-hand derivative `ψ[α]'(t-) = -h[α](t-)` when `c` and `w` admit left-hand limits at
`t`. -/
theorem hasDerivWithinAt_firstOrderPsi_Iic {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ}
    (hc : ∃ cL, Tendsto c (𝓝[<] t) (𝓝 cL)) (hw : ∃ wL, Tendsto w (𝓝[<] t) (𝓝 wL)) :
    HasDerivWithinAt (firstOrderPsi T δ ηBar c w α)
      (-leftLim (firstOrderH T δ ηBar c w α) t) (Iic t) t := by
  obtain ⟨cL, hcL⟩ := hc; obtain ⟨wL, hwL⟩ := hw
  rw [leftLim_firstOrderH_eq h α hcL hwL]
  exact hasDerivWithinAt_firstOrderPsi_Iic_of_tendsto h α (tendsto_firstOrderH_left h α hcL hwL)

/-! ### One-sided sign conditions on `firstOrderH` and exponential bounds on active support -/

private lemma nonpos_of_isMaxOn_univ_hasDerivWithinAt_Ici {ψ : ℝ → ℝ} {t d : ℝ}
    (hmax : IsMaxOn ψ univ t) (hd : HasDerivWithinAt ψ d (Ici t) t) : d ≤ 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
  refine le_of_tendsto hd (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax (mem_univ s))) (sub_pos.mpr hs).le

private lemma nonneg_of_isMaxOn_univ_hasDerivWithinAt_Iic {ψ : ℝ → ℝ} {t d : ℝ}
    (hmax : IsMaxOn ψ univ t) (hd : HasDerivWithinAt ψ d (Iic t) t) : 0 ≤ d := by
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
  refine ge_of_tendsto hd (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (mem_univ s))) (sub_neg.mpr hs).le

/-- At any active support point `t ∈ Ω(α_opt)` where right-hand limits `c(t+), w(t+)` exist,
`h[α_opt](t+) ≥ 0`. -/
theorem optControl_firstOrderH_right_nonneg {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcR : ∃ cR, Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : ∃ wR, Tendsto w (𝓝[>] t) (𝓝 wR)) :
    0 ≤ rightLim (firstOrderH T δ ηBar c w (optControl T δ ηBar c w h hδ hη)) t := by
  have hmax := isMaxOn_univ_firstOrderPsi_of_isOptimal h hδ hη (optControl_isOptimal h hδ hη) ht
  linarith [nonpos_of_isMaxOn_univ_hasDerivWithinAt_Ici hmax
    (hasDerivWithinAt_firstOrderPsi_Ici h (optControl T δ ηBar c w h hδ hη) hcR hwR)]

/-- At any active support point `t ∈ Ω(α_opt)` where left-hand limits `c(t-), w(t-)` exist,
`h[α_opt](t-) ≤ 0`. -/
theorem optControl_firstOrderH_left_nonpos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcL : ∃ cL, Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : ∃ wL, Tendsto w (𝓝[<] t) (𝓝 wL)) :
    leftLim (firstOrderH T δ ηBar c w (optControl T δ ηBar c w h hδ hη)) t ≤ 0 := by
  have hmax := isMaxOn_univ_firstOrderPsi_of_isOptimal h hδ hη (optControl_isOptimal h hδ hη) ht
  linarith [nonneg_of_isMaxOn_univ_hasDerivWithinAt_Iic hmax
    (hasDerivWithinAt_firstOrderPsi_Iic h (optControl T δ ηBar c w h hδ hη) hcL hwL)]

/-- Combined one-sided sign conditions `h[α_opt](t+) ≥ 0` and `h[α_opt](t-) ≤ 0` at any active
support point `t ∈ Ω(α_opt)` where both one-sided limits of `c` and `w` exist. -/
theorem optControl_firstOrderH_one_sided_nonneg_nonpos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcR : ∃ cR, Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : ∃ wR, Tendsto w (𝓝[>] t) (𝓝 wR))
    (hcL : ∃ cL, Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : ∃ wL, Tendsto w (𝓝[<] t) (𝓝 wL)) :
    0 ≤ rightLim (firstOrderH T δ ηBar c w (optControl T δ ηBar c w h hδ hη)) t ∧
      leftLim (firstOrderH T δ ηBar c w (optControl T δ ηBar c w h hδ hη)) t ≤ 0 :=
  ⟨optControl_firstOrderH_right_nonneg h hδ hη ht hcR hwR,
   optControl_firstOrderH_left_nonpos h hδ hη ht hcL hwL⟩

private lemma switching_mul_pos_factor {δ t β cVal wVal A B D : ℝ}
    (hc : cVal ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    (wVal * Real.exp (-β - δ * t) / D * A - cVal * Real.exp (β + δ * t) / D * B) *
        (D * (cVal * B)⁻¹ * Real.exp (β - δ * t)) =
      Real.exp (-2 * δ * t) * (wVal / cVal) * (A / B) - Real.exp (2 * β) := by
  calc (wVal * Real.exp (-β - δ * t) / D * A - cVal * Real.exp (β + δ * t) / D * B) *
          (D * (cVal * B)⁻¹ * Real.exp (β - δ * t))
      = (Real.exp (-β - δ * t) * Real.exp (β - δ * t)) * ((wVal * A / D) * (D * (cVal * B)⁻¹)) -
          (Real.exp (β + δ * t) * Real.exp (β - δ * t)) *
            ((cVal * B / D) * (D * (cVal * B)⁻¹)) := by ring
    _ = Real.exp (-2 * δ * t) * (wVal / cVal) * (A / B) - Real.exp (2 * β) := by
      rw [← Real.exp_add, ← Real.exp_add, show -β - δ * t + (β - δ * t) = -2 * δ * t by ring,
        show β + δ * t + (β - δ * t) = 2 * β by ring]
      field_simp [hc, hB, hD]

/-- Right-hand exponential upper bound on `exp(2 * α_opt(t))` at any active support point
`t ∈ Ω(α_opt)` where right-hand limits `c(t+) = cR > 0` and `w(t+) = wR` exist. -/
theorem optControl_exp_two_mul_le {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t cR wR : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcR : Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : Tendsto w (𝓝[>] t) (𝓝 wR)) (hcR_pos : 0 < cR) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    Real.exp (2 * α_opt t) ≤
      Real.exp (-2 * δ * t) * (wR / cR) *
        (forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t) := by
  let α_opt := optControl T δ ηBar c w h hδ hη; have hT := h.period_pos
  have hD : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hB := backwardAdjointInt_pos (δ := δ) h α_opt (optControl_apply_period h hδ hη) t
  have hnn := optControl_firstOrderH_right_nonneg h hδ hη ht ⟨cR, hcR⟩ ⟨wR, hwR⟩
  rw [rightLim_firstOrderH_eq h α_opt hcR hwR] at hnn
  have hP := mul_pos (mul_pos hD (inv_pos.mpr (mul_pos hcR_pos hB)))
    (Real.exp_pos (α_opt t - δ * t))
  have hmul := mul_nonneg hnn hP.le
  rwa [switching_mul_pos_factor hcR_pos.ne' hB.ne' hD.ne', sub_nonneg] at hmul

/-- Left-hand exponential lower bound on `exp(2 * leftLim α_opt t)` at any active support point
`t ∈ Ω(α_opt)` where left-hand limits `c(t-) = cL > 0` and `w(t-) = wL` exist. -/
theorem optControl_le_exp_two_mul_leftLim {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t cL wL : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcL : Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : Tendsto w (𝓝[<] t) (𝓝 wL)) (hcL_pos : 0 < cL) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    Real.exp (-2 * δ * t) * (wL / cL) *
        (forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t) ≤
      Real.exp (2 * leftLim α_opt t) := by
  let α_opt := optControl T δ ηBar c w h hδ hη; have hT := h.period_pos
  have hD : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hB := backwardAdjointInt_pos (δ := δ) h α_opt (optControl_apply_period h hδ hη) t
  have hnp := optControl_firstOrderH_left_nonpos h hδ hη ht ⟨cL, hcL⟩ ⟨wL, hwL⟩
  rw [leftLim_firstOrderH_eq h α_opt hcL hwL] at hnp
  have hP := mul_pos (mul_pos hD (inv_pos.mpr (mul_pos hcL_pos hB)))
    (Real.exp_pos (leftLim α_opt t - δ * t))
  have hmul := mul_nonpos_of_nonpos_of_nonneg hnp hP.le
  rwa [switching_mul_pos_factor hcL_pos.ne' hB.ne' hD.ne', sub_nonpos] at hmul

/-- Green's kernel ratio form of the right-hand exponential upper bound on `[0, T]`. -/
theorem optControl_exp_two_mul_le_kernel_ratio {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t cR wR : ℝ}
    (ht0T : t ∈ Icc 0 T) (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcR : Tendsto c (𝓝[>] t) (𝓝 cR)) (hwR : Tendsto w (𝓝[>] t) (𝓝 wR)) (hcR_pos : 0 < cR) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    Real.exp (2 * α_opt t) ≤
      Real.exp (-2 * δ * t) * (wR / cR) *
        ((∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α_opt r + δ * r))) /
          (∫ r in (0 : ℝ)..T,
            periodicKernel T δ ηBar r t * (w r * Real.exp (-(α_opt r) - δ * r)))) := by
  dsimp only
  rw [← forwardStateInt_div_backwardAdjointInt_eq_kernel_ratio h hδ hη _ ht0T]
  exact optControl_exp_two_mul_le h hδ hη ht hcR hwR hcR_pos

/-- Green's kernel ratio form of the left-hand exponential lower bound on `[0, T]`. -/
theorem optControl_le_exp_two_mul_leftLim_kernel_ratio {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t cL wL : ℝ}
    (ht0T : t ∈ Icc 0 T) (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hcL : Tendsto c (𝓝[<] t) (𝓝 cL)) (hwL : Tendsto w (𝓝[<] t) (𝓝 wL)) (hcL_pos : 0 < cL) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    Real.exp (-2 * δ * t) * (wL / cL) *
        ((∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α_opt r + δ * r))) /
          (∫ r in (0 : ℝ)..T,
            periodicKernel T δ ηBar r t * (w r * Real.exp (-(α_opt r) - δ * r)))) ≤
      Real.exp (2 * leftLim α_opt t) := by
  dsimp only
  rw [← forwardStateInt_div_backwardAdjointInt_eq_kernel_ratio h hδ hη _ ht0T]
  exact optControl_le_exp_two_mul_leftLim h hδ hη ht hcL hwL hcL_pos

/-! ### Auxiliary regularity function `regAuxRho` and active-support continuity -/

/-- The auxiliary regularity function
`ρ[α](t) = (1/2) * ln((w(t) / c(t)) * (forwardStateInt(t) / backwardAdjointInt(t))) - δ * t`
characterizing `α_opt(t)` on active support points where `c, w` are continuous and positive. -/
def regAuxRho (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      Real.log ((w t / c t) *
        (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) -
    δ * t

lemma regAuxRho_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) :
    regAuxRho T δ ηBar c w α t =
      (1 / 2 : ℝ) *
          Real.log ((w t / c t) *
            (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) -
        δ * t := by rfl

/-- Green's kernel ratio formula for `regAuxRho` on `[0, T]`. -/
theorem regAuxRho_eq_kernel_ratio {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    regAuxRho T δ ηBar c w α t =
      (1 / 2 : ℝ) *
          Real.log ((w t / c t) *
            ((∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) /
              (∫ r in (0 : ℝ)..T,
                periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r))))) -
        δ * t := by
  rw [regAuxRho_def, forwardStateInt_div_backwardAdjointInt_eq_kernel_ratio h hδ hη α ht]

/-- Quasi-periodicity `regAuxRho(t + T) = regAuxRho(t) + T * ηBar` whenever `c(t) ≠ 0` and
`w(t) ≠ 0`. -/
theorem regAuxRho_add_period {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ} (hc : c t ≠ 0) (hw : w t ≠ 0) :
    regAuxRho T δ ηBar c w α (t + T) = regAuxRho T δ ηBar c w α t + T * ηBar := by
  have hα_per : ∀ u, α (u + T) = α u + T * ηBar := fun u ↦ by rw [α.add_period, hα]
  have hA := forwardStateInt_pos h hδ hη α hα t
  have hB := backwardAdjointInt_pos (δ := δ) h α hα t
  let X : ℝ := (w t / c t) * (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)
  have hX_ne : X ≠ 0 := mul_ne_zero (div_ne_zero hw hc) (div_ne_zero hA.ne' hB.ne')
  have hshift_X :
      (w (t + T) / c (t + T)) *
        (forwardStateInt T δ ηBar c α (t + T) / backwardAdjointInt T δ ηBar w α (t + T)) =
      Real.exp (2 * (ηBar + δ) * T) * X := by
    rw [h.w_periodic t, h.c_periodic t,
      forwardStateInt_add_period h.c_periodic hα_per (c_exp_int δ h α) t,
      backwardAdjointInt_add_period h.w_periodic hα_per (w_exp_int δ h α) t]
    dsimp only [X]; have he1 : Real.exp (-(ηBar + δ) * T) ≠ 0 := Real.exp_ne_zero _
    rw [show (w t / c t) * ((Real.exp ((ηBar + δ) * T) * forwardStateInt T δ ηBar c α t) /
          (Real.exp (-(ηBar + δ) * T) * backwardAdjointInt T δ ηBar w α t)) =
        (Real.exp ((ηBar + δ) * T) / Real.exp (-(ηBar + δ) * T)) *
          ((w t / c t) * (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) by
        field_simp [hc, hB.ne', he1],
      ← Real.exp_sub, show (ηBar + δ) * T - -(ηBar + δ) * T = 2 * (ηBar + δ) * T by ring]
  rw [regAuxRho_def, regAuxRho_def, hshift_X, Real.log_mul (Real.exp_ne_zero _) hX_ne,
    Real.log_exp]
  dsimp only [X]; ring

/-- Continuity of `regAuxRho` at any point `t` where `c` and `w` are continuous and positive. -/
lemma regAuxRho_continuousAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ}
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    ContinuousAt (regAuxRho T δ ηBar c w α) t := by
  have hA := forwardStateInt_pos h hδ hη α hα t
  have hB := backwardAdjointInt_pos (δ := δ) h α hα t
  have hratio_cont : ContinuousAt
      (fun s ↦ (w s / c s) *
        (forwardStateInt T δ ηBar c α s / backwardAdjointInt T δ ηBar w α s)) t :=
    (hw_cont.div hc_cont hc_pos.ne').mul
      ((forwardStateInt_continuous (c_exp_int δ h α)).continuousAt.div
        (backwardAdjointInt_continuous (w_exp_int δ h α)).continuousAt hB.ne')
  have hratio_pos := mul_pos (div_pos hw_pos hc_pos) (div_pos hA hB)
  rw [funext (regAuxRho_def T δ ηBar c w α)]
  exact (continuousAt_const.mul (hratio_cont.log hratio_pos.ne')).sub
    (continuous_const.mul continuous_id).continuousAt

private lemma exp_two_mul_regAuxRho {T δ ηBar : ℝ} {c w α : ℝ → ℝ} {t : ℝ}
    (hc_pos : 0 < c t) (hw_pos : 0 < w t)
    (hA_pos : 0 < forwardStateInt T δ ηBar c α t)
    (hB_pos : 0 < backwardAdjointInt T δ ηBar w α t) :
    Real.exp (2 * regAuxRho T δ ηBar c w α t) =
      Real.exp (-2 * δ * t) * (w t / c t) *
        (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t) := by
  have hR_pos := mul_pos (div_pos hw_pos hc_pos) (div_pos hA_pos hB_pos)
  rw [regAuxRho_def, show 2 * ((1 / 2 : ℝ) * Real.log ((w t / c t) *
      (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) - δ * t) =
    -2 * δ * t + Real.log ((w t / c t) *
      (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) by ring,
    Real.exp_add, Real.exp_log hR_pos, ← mul_assoc]

/-- Equivalence `firstOrderH(t) = 0 ↔ α(t) = regAuxRho(t)` whenever `c(t) > 0` and `w(t) > 0`. -/
theorem firstOrderH_eq_zero_iff_eq_regAuxRho {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ}
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    firstOrderH T δ ηBar c w α t = 0 ↔ α t = regAuxRho T δ ηBar c w α t := by
  have hT := h.period_pos
  have hD : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hA := forwardStateInt_pos h hδ hη α hα t
  have hB := backwardAdjointInt_pos (δ := δ) h α hα t
  have hP := mul_pos (mul_pos hD (inv_pos.mpr (mul_pos hc_pos hB))) (Real.exp_pos (α t - δ * t))
  rw [firstOrderH_def, ← mul_left_inj' hP.ne', zero_mul,
    switching_mul_pos_factor hc_pos.ne' hB.ne' hD.ne', sub_eq_zero,
    ← exp_two_mul_regAuxRho hc_pos hw_pos hA hB, eq_comm, Real.exp_eq_exp]
  exact ⟨fun h2 ↦ by linarith, fun h1 ↦ by rw [h1]⟩

private lemma optControl_le_regAuxRho_and_le_leftLim {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    α_opt t ≤ regAuxRho T δ ηBar c w α_opt t ∧
      regAuxRho T δ ηBar c w α_opt t ≤ leftLim α_opt t := by
  dsimp only; have hα := optControl_apply_period h hδ hη
  have hexp_rho := exp_two_mul_regAuxRho (T := T) (δ := δ) (ηBar := ηBar)
    (α := optControl T δ ηBar c w h hδ hη) hc_pos hw_pos
    (forwardStateInt_pos h hδ hη _ hα t) (backwardAdjointInt_pos (δ := δ) h _ hα t)
  have h1 := optControl_exp_two_mul_le h hδ hη ht
    (hc_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hw_cont.tendsto.mono_left nhdsWithin_le_nhds) hc_pos
  have h2 := optControl_le_exp_two_mul_leftLim h hδ hη ht
    (hc_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hw_cont.tendsto.mono_left nhdsWithin_le_nhds) hc_pos
  dsimp only at h1 h2; rw [← hexp_rho, Real.exp_le_exp] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Equality `leftLim α_opt t = α_opt t` at any active support point `t ∈ Ω(α_opt)` where `c` and
`w` are continuous and strictly positive. -/
theorem optControl_leftLim_eq_of_mem_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    leftLim (optControl T δ ηBar c w h hδ hη) t = optControl T δ ηBar c w h hδ hη t := by
  obtain ⟨hle1, hle2⟩ := optControl_le_regAuxRho_and_le_leftLim h hδ hη ht hc_cont hw_cont
    hc_pos hw_pos
  linarith [(optControl T δ ηBar c w h hδ hη).leftLim_le t]

/-- Continuity of `optControl` at any active support point `t ∈ Ω(α_opt)` where `c` and `w` are
continuous and strictly positive. -/
theorem optControl_continuousAt_of_mem_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    ContinuousAt (optControl T δ ηBar c w h hδ hη) t :=
  ((optControl T δ ηBar c w h hδ hη).continuousAt_iff_leftLim_eq t).mpr
    (optControl_leftLim_eq_of_mem_activeSupport h hδ hη ht hc_cont hw_cont hc_pos hw_pos)

/-- Vanishing `h[α_opt](t) = 0` at any active support point `t ∈ Ω(α_opt)` where `c` and `w` are
continuous and strictly positive. -/
theorem optControl_firstOrderH_eq_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    firstOrderH T δ ηBar c w (optControl T δ ηBar c w h hδ hη) t = 0 := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  have hl_eq :=
    optControl_leftLim_eq_of_mem_activeSupport h hδ hη ht hc_cont hw_cont hc_pos hw_pos
  have hcR : Tendsto c (𝓝[>] t) (𝓝 (c t)) := hc_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hwR : Tendsto w (𝓝[>] t) (𝓝 (w t)) := hw_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hcL : Tendsto c (𝓝[<] t) (𝓝 (c t)) := hc_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hwL : Tendsto w (𝓝[<] t) (𝓝 (w t)) := hw_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hnn := optControl_firstOrderH_right_nonneg h hδ hη ht ⟨c t, hcR⟩ ⟨w t, hwR⟩
  have hnp := optControl_firstOrderH_left_nonpos h hδ hη ht ⟨c t, hcL⟩ ⟨w t, hwL⟩
  rw [rightLim_firstOrderH_eq h α_opt hcR hwR, ← firstOrderH_def] at hnn
  rw [leftLim_firstOrderH_eq h α_opt hcL hwL, hl_eq, ← firstOrderH_def] at hnp
  exact le_antisymm hnp hnn

/-- Identity `α_opt(t) = regAuxRho(t)` at any active support point `t ∈ Ω(α_opt)` where `c` and
`w` are continuous and strictly positive. -/
theorem optControl_eq_regAuxRho {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    optControl T δ ηBar c w h hδ hη t =
      regAuxRho T δ ηBar c w (optControl T δ ηBar c w h hδ hη) t :=
  (firstOrderH_eq_zero_iff_eq_regAuxRho h hδ hη (optControl T δ ηBar c w h hδ hη)
    (optControl_apply_period h hδ hη) hc_pos hw_pos).mp
    (optControl_firstOrderH_eq_zero h hδ hη ht hc_cont hw_cont hc_pos hw_pos)

/-- Continuity of the optimal state `stateOp` at any active support point `t ∈ Ω(α_opt)` where `c`
and `w` are continuous and strictly positive. -/
theorem optControl_stateOp_continuousAt_of_mem_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    ContinuousAt (stateOp T δ ηBar c (optControl T δ ηBar c w h hδ hη)) t :=
  stateOp_continuousAt_of_continuousAt h (optControl T δ ηBar c w h hδ hη)
    (optControl_continuousAt_of_mem_activeSupport h hδ hη ht hc_cont hw_cont hc_pos hw_pos)

/-- Combined active-support regularity theorem: at any `t ∈ Ω(α_opt)` where `c` and `w` are
continuous and strictly positive, `α_opt` is continuous at `t`, `h[α_opt](t) = 0`,
`α_opt(t) = regAuxRho(t)`, and `stateOp[α_opt]` is continuous at `t`. -/
theorem optControl_continuousAt_and_eq_regAuxRho {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_cont : ContinuousAt c t) (hw_cont : ContinuousAt w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    ContinuousAt α_opt t ∧
      firstOrderH T δ ηBar c w α_opt t = 0 ∧
      α_opt t = regAuxRho T δ ηBar c w α_opt t ∧
      ContinuousAt (stateOp T δ ηBar c α_opt) t :=
  ⟨optControl_continuousAt_of_mem_activeSupport h hδ hη ht hc_cont hw_cont hc_pos hw_pos,
   optControl_firstOrderH_eq_zero h hδ hη ht hc_cont hw_cont hc_pos hw_pos,
   optControl_eq_regAuxRho h hδ hη ht hc_cont hw_cont hc_pos hw_pos,
   optControl_stateOp_continuousAt_of_mem_activeSupport h hδ hη ht hc_cont hw_cont hc_pos hw_pos⟩

/-! ### Open-set continuity and perfectness of the active support -/

/-- Continuity of `optControl` at every point of an open set `U` on which `c` and `w` are
continuous and strictly positive. -/
theorem optControl_continuousAt_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) {t : ℝ} (htU : t ∈ U) :
    ContinuousAt (optControl T δ ηBar c w h hδ hη) t := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  by_cases ht_supp : t ∈ α_opt.activeSupport
  · exact optControl_continuousAt_of_mem_activeSupport h hδ hη ht_supp
      (hc_cont.continuousAt (hU.mem_nhds htU)) (hw_cont.continuousAt (hU.mem_nhds htU))
      (hc_pos t htU) (hw_pos t htU)
  · exact (α_opt.hasDerivAt_zero_of_notMem_activeSupport ht_supp).continuousAt

/-- Continuity of `stateOp` for `optControl` at every point of an open set `U` on which `c` and
`w` are continuous and strictly positive. -/
theorem optControl_stateOp_continuousAt_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) {t : ℝ} (htU : t ∈ U) :
    ContinuousAt (stateOp T δ ηBar c (optControl T δ ηBar c w h hδ hη)) t :=
  stateOp_continuousAt_of_continuousAt h (optControl T δ ηBar c w h hδ hη)
    (optControl_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos htU)

/-- Pointwise continuity of both `optControl` and `stateOp` at every point of an open set `U` on
which `c` and `w` are continuous and strictly positive. -/
theorem optControl_continuousAt_and_stateOp_continuousAt_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) :
    ∀ t ∈ U, ContinuousAt (optControl T δ ηBar c w h hδ hη) t ∧
      ContinuousAt (stateOp T δ ηBar c (optControl T δ ηBar c w h hδ hη)) t :=
  fun _ htU ↦ ⟨optControl_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos htU,
    optControl_stateOp_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos htU⟩

/-- `ContinuousOn` of `optControl` and `stateOp` on any open set `U` on which `c` and `w` are
continuous and strictly positive. -/
theorem optControl_continuousOn_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) :
    ContinuousOn (optControl T δ ηBar c w h hδ hη) U ∧
      ContinuousOn (stateOp T δ ηBar c (optControl T δ ηBar c w h hδ hη)) U :=
  ⟨fun _ htU ↦ (optControl_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos
    htU).continuousWithinAt,
   fun _ htU ↦ (optControl_stateOp_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos
    htU).continuousWithinAt⟩

/-- Every point of `U ∩ Ω(α_opt)` is an accumulation point of `U ∩ Ω(α_opt)` whenever `U` is open
and `c, w` are continuous and strictly positive on `U`. -/
theorem optControl_accPt_activeSupport_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) :
    ∀ t ∈ U ∩ (optControl T δ ηBar c w h hδ hη).activeSupport,
      AccPt t (𝓟 (U ∩ (optControl T δ ηBar c w h hδ hη).activeSupport)) :=
  fun _ ⟨htU, ht_supp⟩ ↦
    (optControl T δ ηBar c w h hδ hη).accPt_activeSupport_of_continuousAt hU htU ht_supp
      (optControl_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos htU)

/-- Closure formulation of absence of isolated points: for every `t ∈ U ∩ Ω(α_opt)`,
`t ∈ closure ((U ∩ Ω(α_opt)) \ {t})`. -/
theorem optControl_mem_closure_diff_singleton_of_isOpen {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) :
    ∀ t ∈ U ∩ (optControl T δ ηBar c w h hδ hη).activeSupport,
      t ∈ closure ((U ∩ (optControl T δ ηBar c w h hδ hη).activeSupport) \ {t}) :=
  fun t ht ↦ mem_closure_iff_clusterPt.mpr <| accPt_principal_iff_clusterPt.mp <|
    optControl_accPt_activeSupport_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos t ht

/-- Combined open-set regularity and perfect-support theorem: on any open set `U` where `c` and
`w` are continuous and strictly positive, `α_opt` and `stateOp[α_opt]` are continuous at every
point of `U`, and `U ∩ Ω(α_opt)` contains no isolated points. -/
theorem optControl_continuous_and_no_isolated_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {U : Set ℝ} (hU : IsOpen U)
    (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    (∀ t ∈ U, ContinuousAt α_opt t ∧ ContinuousAt (stateOp T δ ηBar c α_opt) t) ∧
      (∀ t ∈ U ∩ α_opt.activeSupport, AccPt t (𝓟 (U ∩ α_opt.activeSupport))) :=
  ⟨optControl_continuousAt_and_stateOp_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont
    hc_pos hw_pos,
   optControl_accPt_activeSupport_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos⟩

end Papers.arxiv_2502_06267
