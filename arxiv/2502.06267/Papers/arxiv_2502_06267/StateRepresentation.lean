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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2502_06267.Identities
public import Papers.arxiv_2502_06267.RegularityContinuity

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal State Representation on Active Support and Jump Discontinuities

This module formalizes the optimal state representation on the active support and the
characterization of upward and downward jump discontinuities of the optimal control and state for
Gavish and Katriel, *"Optimal regulation in a periodic environment: insights from a simple model"*
(`arXiv:2502.06267v2`, §§3.3, 4.3, and 4.6), under standard Lean axioms.

## Main declarations

- `IsPiecewiseRegularData.tendsto_costRatio_right`,
  `IsPiecewiseRegularData.rightLim_costRatio_eq`, `IsPiecewiseRegularData.tendsto_costRatio_left`,
  `IsPiecewiseRegularData.leftLim_costRatio_eq`,
  `IsPiecewiseRegularData.exists_Ioo_disjoint_jumpDiscontinuitySet`: one-sided limits of the
  cost ratio $\varphi = c / w$ and local isolation of jump points.
- `tendsto_stateOp_right`, `rightLim_stateOp_eq`, `leftLim_stateOp_eq`,
  `tendsto_regAuxRho_right`, `tendsto_regAuxRho_left`: one-sided limits of $\mathcal{S}[\alpha]$
  and $\rho[\alpha]$.
- `optStateMultiplier`, `optStateMultiplier_pos`, `optControl_stateOp_ae_eq_on_activeSupport`,
  `exists_pos_stateOp_ae_eq_on_activeSupport`: positive multiplier $\lambda > 0$ and the
  almost-everywhere representation
  $\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t)/w(t)}$ on
  $\Omega(\alpha_{\mathrm{opt}})$.
- `notMem_activeSupport_of_mem_upwardJumps`, `optControl_jump_eq_of_two_sided_limit`,
  `optControl_stateOp_jump_ratio_eq_of_two_sided_limit`,
  `jump_of_mem_downwardJumps_of_two_sided_limit`: exclusion of upward jumps $D_+$ from the active
  support and exact jump formulas for $\alpha_{\mathrm{opt}}$ and
  $\mathcal{S}[\alpha_{\mathrm{opt}}]$ at two-sided limit points in $D_-$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §4.3:
  `optStateMultiplier`, `optStateMultiplier_pos`, `optControl_stateOp_ae_eq_on_activeSupport`,
  `exists_pos_stateOp_ae_eq_on_activeSupport`.
- `PeriodicControl_preprint.tex`, §3.3 and §4.6: `notMem_activeSupport_of_mem_upwardJumps`,
  `optControl_jump_eq_of_two_sided_limit`, `optControl_stateOp_jump_ratio_eq_of_two_sided_limit`,
  `jump_of_mem_downwardJumps_of_two_sided_limit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### One-sided limits of `costRatio`, `stateOp`, and `regAuxRho` -/

namespace IsPiecewiseRegularData

/-- Right-hand limit of `costRatio c w` at any point `t` under piecewise-regular data. -/
lemma tendsto_costRatio_right {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) :
    Tendsto (costRatio c w) (𝓝[>] t) (𝓝 (rightLim c t / rightLim w t)) := by
  rw [show costRatio c w = fun x ↦ c x / w x from funext (costRatio_def c w)]
  exact (hp.tendsto_c_right t).1.div (hp.tendsto_w_right t).1 (hp.tendsto_w_right t).2.ne'

/-- Explicit formula for `rightLim (costRatio c w) t` under piecewise-regular data. -/
lemma rightLim_costRatio_eq {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) : rightLim (costRatio c w) t = rightLim c t / rightLim w t :=
  rightLim_eq_of_tendsto (hp.tendsto_costRatio_right t)

/-- Positivity of `rightLim (costRatio c w) t` under piecewise-regular data. -/
lemma rightLim_costRatio_pos {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) : 0 < rightLim (costRatio c w) t :=
  hp.rightLim_costRatio_eq t ▸ div_pos (hp.tendsto_c_right t).2 (hp.tendsto_w_right t).2

/-- Left-hand limit of `costRatio c w` at any point `t` under piecewise-regular data. -/
lemma tendsto_costRatio_left {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) :
    Tendsto (costRatio c w) (𝓝[<] t) (𝓝 (leftLim c t / leftLim w t)) := by
  rw [show costRatio c w = fun x ↦ c x / w x from funext (costRatio_def c w)]
  exact (hp.tendsto_c_left t).1.div (hp.tendsto_w_left t).1 (hp.tendsto_w_left t).2.ne'

/-- Explicit formula for `leftLim (costRatio c w) t` under piecewise-regular data. -/
lemma leftLim_costRatio_eq {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) : leftLim (costRatio c w) t = leftLim c t / leftLim w t :=
  leftLim_eq_of_tendsto (hp.tendsto_costRatio_left t)

/-- Positivity of `leftLim (costRatio c w) t` under piecewise-regular data. -/
lemma leftLim_costRatio_pos {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) : 0 < leftLim (costRatio c w) t :=
  hp.leftLim_costRatio_eq t ▸ div_pos (hp.tendsto_c_left t).2 (hp.tendsto_w_left t).2

private lemma mem_upwardJumps_iff_ratio {T : ℝ} {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w)
    (t : ℝ) :
    t ∈ upwardJumps c w ↔ rightLim w t / rightLim c t < leftLim w t / leftLim c t := by
  rw [mem_upwardJumps_iff, hp.leftLim_costRatio_eq t, hp.rightLim_costRatio_eq t]
  have hcR := (hp.tendsto_c_right t).2; have hwR := (hp.tendsto_w_right t).2
  have hcL := (hp.tendsto_c_left t).2; have hwL := (hp.tendsto_w_left t).2
  rw [div_lt_div_iff₀ hwL hwR, div_lt_div_iff₀ hcR hcL]
  constructor <;> intro h <;> nlinarith

/-- Every point `t` admits a punctured neighborhood avoiding `jumpDiscontinuitySet c w`. -/
lemma exists_Ioo_disjoint_jumpDiscontinuitySet {T : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (t : ℝ) :
    ∃ ε > 0, (Ioo (t - ε) t ∪ Ioo t (t + ε)) ⊆ (jumpDiscontinuitySet c w)ᶜ := by
  let F : Set ℝ := (jumpDiscontinuitySet c w ∩ Icc (t - 1) (t + 1)) \ {t}
  have hF_closed : IsClosed F :=
    ((hp.finite_jumpDiscontinuitySet_inter_Icc (t - 1) (t + 1)).subset sdiff_subset).isClosed
  have hU_open : IsOpen (Ioo (t - 1) (t + 1) \ F) := isOpen_Ioo.sdiff hF_closed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t
    ⟨⟨by linarith, by linarith⟩, fun htF ↦ htF.2 rfl⟩
  refine ⟨ε, hε, fun s hs hsD ↦ ?_⟩
  have hs_ball : s ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hs with hL | hR <;>
      [exact ⟨by linarith [hL.1], by linarith [hL.2]⟩;
       exact ⟨by linarith [hR.1], by linarith [hR.2]⟩]
  exact (hball hs_ball).2
    ⟨⟨hsD, (hball hs_ball).1.1.le, (hball hs_ball).1.2.le⟩,
      hs.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')⟩

end IsPiecewiseRegularData

/-- Right-hand limit of `stateOp` at every point `t` for `α ∈ M(T)`. -/
lemma tendsto_stateOp_right {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    Tendsto (stateOp T δ ηBar c α) (𝓝[>] t) (𝓝 (stateOp T δ ηBar c α t)) := by
  have hlin : Tendsto (fun s ↦ δ * s) (𝓝[>] t) (𝓝 (δ * t)) :=
    ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
  have hexp := ((Real.continuous_exp.tendsto _).comp
    ((α.tendsto_right t).neg.sub hlin)).div_const (1 - Real.exp (-(ηBar + δ) * T))
  have hfwd := ((forwardStateInt_continuous (T := T) (ηBar := ηBar)
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b)
      α.mono)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  rw [funext (stateOp_eq_forwardStateInt T δ ηBar c α)]
  exact hexp.mul hfwd

/-- Right-hand limit equality `rightLim (stateOp T δ ηBar c α) t = stateOp T δ ηBar c α t`. -/
lemma rightLim_stateOp_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    rightLim (stateOp T δ ηBar c α) t = stateOp T δ ηBar c α t :=
  rightLim_eq_of_tendsto (tendsto_stateOp_right h α t)

/-- Left-hand limit equality for `stateOp` at every point `t`. -/
lemma leftLim_stateOp_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    leftLim (stateOp T δ ηBar c α) t =
      Real.exp (-(leftLim α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        forwardStateInt T δ ηBar c α t :=
  leftLim_eq_of_tendsto (tendsto_stateOp_left h α t)

/-- Positivity of `rightLim (stateOp T δ ηBar c α) t` for `α ∈ M(T, \bar\eta)`. -/
lemma rightLim_stateOp_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 < rightLim (stateOp T δ ηBar c α) t :=
  (rightLim_stateOp_eq h α t).symm ▸ stateOp_pos_all h hδ hη α hα t

/-- Positivity of `leftLim (stateOp T δ ηBar c α) t` for `α ∈ M(T, \bar\eta)`. -/
lemma leftLim_stateOp_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 < leftLim (stateOp T δ ηBar c α) t := by
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [h.period_pos]))
  rw [leftLim_stateOp_eq h α t]
  exact mul_pos (div_pos (Real.exp_pos _) hden) (forwardStateInt_pos h hδ hη α hα t)

private lemma tendsto_regAuxRho_within {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ)
    {s : Set ℝ} {cLim wLim : ℝ} (hcLim_pos : 0 < cLim) (hwLim_pos : 0 < wLim)
    (hc_tend : Tendsto c (𝓝[s] t) (𝓝 cLim)) (hw_tend : Tendsto w (𝓝[s] t) (𝓝 wLim)) :
    Tendsto (regAuxRho T δ ηBar c w α) (𝓝[s] t)
      (𝓝 ((1 / 2 : ℝ) * Real.log ((wLim / cLim) *
        (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) - δ * t)) := by
  have hA := forwardStateInt_pos h hδ hη α hα t
  have hB := backwardAdjointInt_pos (δ := δ) h α hα t
  have hfwd := ((forwardStateInt_continuous (T := T) (ηBar := ηBar)
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b)
      α.mono)).tendsto t).mono_left (nhdsWithin_le_nhds (s := s))
  have hbwd := ((backwardAdjointInt_continuous (T := T) (ηBar := ηBar)
    (fun a b ↦ intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b)
      α.mono)).tendsto t).mono_left (nhdsWithin_le_nhds (s := s))
  have hratio := (hw_tend.div hc_tend hcLim_pos.ne').mul (hfwd.div hbwd hB.ne')
  have hratio_ne : (wLim / cLim) *
      (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t) ≠ 0 :=
    (mul_pos (div_pos hwLim_pos hcLim_pos) (div_pos hA hB)).ne'
  have hlin : Tendsto (fun u ↦ δ * u) (𝓝[s] t) (𝓝 (δ * t)) :=
    ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
  rw [funext (regAuxRho_def T δ ηBar c w α)]
  exact (tendsto_const_nhds.mul (hratio.log hratio_ne)).sub hlin

/-- Right-hand limit of `regAuxRho` under piecewise-regular data. -/
lemma tendsto_regAuxRho_right {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    Tendsto (regAuxRho T δ ηBar c w α) (𝓝[>] t)
      (𝓝 ((1 / 2 : ℝ) * Real.log ((rightLim w t / rightLim c t) *
        (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) - δ * t)) :=
  tendsto_regAuxRho_within hp.toIsExistenceData hδ hη α hα t
    (hp.tendsto_c_right t).2 (hp.tendsto_w_right t).2
    (hp.tendsto_c_right t).1 (hp.tendsto_w_right t).1

/-- Left-hand limit of `regAuxRho` under piecewise-regular data. -/
lemma tendsto_regAuxRho_left {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    Tendsto (regAuxRho T δ ηBar c w α) (𝓝[<] t)
      (𝓝 ((1 / 2 : ℝ) * Real.log ((leftLim w t / leftLim c t) *
        (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t)) - δ * t)) :=
  tendsto_regAuxRho_within hp.toIsExistenceData hδ hη α hα t
    (hp.tendsto_c_left t).2 (hp.tendsto_w_left t).2
    (hp.tendsto_c_left t).1 (hp.tendsto_w_left t).1

/-! ### Optimal state representation on the active support -/

private lemma activeSupport_inter_Ioc_measurableSet {T : ℝ} (α : PeriodicStieltjes T) :
    MeasurableSet (α.activeSupport ∩ Ioc 0 T) :=
  α.isClosed_activeSupport.measurableSet.inter measurableSet_Ioc

private lemma activeSupport_inter_Ioc_lt_top {T : ℝ} (α : PeriodicStieltjes T) :
    volume (α.activeSupport ∩ Ioc 0 T) < ⊤ :=
  (measure_mono inter_subset_right).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

private lemma measure_activeSupport_eq_zero_of_inter_Ioc {T : ℝ} (hT : 0 < T)
    (α : PeriodicStieltjes T) (h0 : volume (α.activeSupport ∩ Ioc 0 T) = 0) :
    volume α.activeSupport = 0 := by
  have hsub : α.activeSupport ⊆
      ⋃ k : ℤ, (fun t ↦ t + (k : ℝ) * T) ⁻¹' (α.activeSupport ∩ Ioc 0 T) := fun t ht ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hT t 0
    exact mem_iUnion.mpr ⟨k, (α.add_zsmul_period_mem_activeSupport_iff t k).mpr ht,
      by simpa [zsmul_eq_mul] using hk.1⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [measure_preimage_add_right volume ((k : ℝ) * T), h0]

private lemma stateOp_pos_lower_bound_on_Icc {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) :
    ∃ m_S > 0, ∀ t ∈ Icc 0 T, m_S ≤ stateOp T δ ηBar c α t := by
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [h.period_pos]))
  have hfwd_cont : Continuous (forwardStateInt T δ ηBar c α) := forwardStateInt_continuous
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono)
  obtain ⟨t₀, _, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.period_pos.le) hfwd_cont.continuousOn
  have hm_fwd : 0 < forwardStateInt T δ ηBar c α t₀ := forwardStateInt_pos h hδ hη α hα t₀
  refine ⟨Real.exp (-T * ηBar - δ * T) / (1 - Real.exp (-(ηBar + δ) * T)) *
      forwardStateInt T δ ηBar c α t₀,
    mul_pos (div_pos (Real.exp_pos _) hden) hm_fwd, fun t ht ↦ ?_⟩
  have hexp_le : Real.exp (-T * ηBar - δ * T) ≤ Real.exp (-(α t) - δ * t) :=
    Real.exp_le_exp.mpr (by linarith [(α.apply_le_of_le_period ht.2).trans_eq hα,
      mul_le_mul_of_nonneg_left ht.2 hδ.le])
  rw [stateOp_eq_forwardStateInt]
  exact mul_le_mul (div_le_div_of_nonneg_right hexp_le hden.le) (ht₀_min ht) hm_fwd.le
    (div_nonneg (Real.exp_pos _).le hden.le)

private lemma integrableOn_w_div_c_mul_stateOp_sq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    IntegrableOn (fun t ↦ (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2)
      (α_opt.activeSupport ∩ Ioc 0 T) volume := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  have h1 := intervalIntegrable_iff.mp (intervalIntegrable_w_div_c_mul_stateOp_sq hp hδ hη α_opt
    (intervalIntegrable_const (c := (1 : ℝ))))
  rw [uIoc_of_le hp.period_pos.le] at h1
  exact (by simpa only [mul_one] using h1 :
    IntegrableOn (fun t ↦ (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2)
      (Ioc 0 T) volume).mono_set inter_subset_right

private lemma setIntegral_w_div_c_mul_stateOp_sq_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hne : volume ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩
      Ioc 0 T) ≠ 0) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    0 < ∫ t in α_opt.activeSupport ∩ Ioc 0 T,
      (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2 := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
  obtain ⟨_, _, M_c, hM_c, m_w, hm_w, _, _, hbd⟩ := hp.exists_bounds
  obtain ⟨m_S, hm_S, hS_bd⟩ :=
    stateOp_pos_lower_bound_on_Icc h hδ hη α_opt (optControl_apply_period h hδ hη)
  have hvol_pos : 0 < (volume Ω₀).toReal :=
    ENNReal.toReal_pos hne (activeSupport_inter_Ioc_lt_top α_opt).ne
  have hconst_pos : 0 < ∫ _ in Ω₀, (m_w / M_c) * m_S ^ 2 := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    exact mul_pos hvol_pos (mul_pos (div_pos hm_w hM_c) (sq_pos_of_pos hm_S))
  refine hconst_pos.trans_le (setIntegral_mono_ae_restrict
    (integrableOn_const (hs := (activeSupport_inter_Ioc_lt_top α_opt).ne))
    (integrableOn_w_div_c_mul_stateOp_sq hp hδ hη) ?_)
  filter_upwards [ae_restrict_mem (activeSupport_inter_Ioc_measurableSet α_opt),
    ae_restrict_of_ae (hp.countable_jumpDiscontinuitySet.ae_notMem volume)] with t ht htD
  obtain ⟨_, hc2, hw1, _⟩ := hbd t htD
  have hc_pos := (hp.pos_of_notMem htD).1; have hw_pos := (hp.pos_of_notMem htD).2
  have hwc : m_w / M_c ≤ w t / c t :=
    (div_le_div_of_nonneg_right hw1 hM_c.le).trans
      (div_le_div_of_nonneg_left hw_pos.le hc_pos hc2)
  exact mul_le_mul hwc (pow_le_pow_left₀ hm_S.le (hS_bd t (Ioc_subset_Icc_self ht.2)) 2)
    (sq_nonneg _) (div_nonneg hw_pos.le hc_pos.le)

/-- The positive constant multiplier $\lambda > 0$ in the active-support state representation
$\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$, defined as the
$L^2$-average of $\sqrt{w/c}\,\mathcal{S}[\alpha_{\mathrm{opt}}]$ over
$\Omega(\alpha_{\mathrm{opt}}) \cap (0, T]$ when this set has positive Lebesgue measure, and as
$1$ otherwise. -/
def optStateMultiplier (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) : ℝ :=
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
  if volume Ω₀ = 0 then 1
  else Real.sqrt
    ((∫ t in Ω₀, (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2) / (volume Ω₀).toReal)

lemma optStateMultiplier_def (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    optStateMultiplier T δ ηBar c w hp hδ hη =
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
      if volume Ω₀ = 0 then 1
      else Real.sqrt
        ((∫ t in Ω₀, (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2) / (volume Ω₀).toReal) := by
  rfl

lemma optStateMultiplier_eq_one_of_volume_eq_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (h0 : volume ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩
      Ioc 0 T) = 0) :
    optStateMultiplier T δ ηBar c w hp hδ hη = 1 :=
  optStateMultiplier_def T δ ηBar c w hp hδ hη ▸ ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne

lemma optStateMultiplier_eq_sqrt_of_volume_ne_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hne : volume ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩
      Ioc 0 T) ≠ 0) :
    optStateMultiplier T δ ηBar c w hp hδ hη =
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
      Real.sqrt
        ((∫ t in Ω₀, (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2) / (volume Ω₀).toReal) :=
  optStateMultiplier_def T δ ηBar c w hp hδ hη ▸ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

/-- Strict positivity of `optStateMultiplier`. -/
theorem optStateMultiplier_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    0 < optStateMultiplier T δ ηBar c w hp hδ hη := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
  by_cases h0 : volume Ω₀ = 0
  · rw [optStateMultiplier_eq_one_of_volume_eq_zero hp hδ hη h0]; exact zero_lt_one
  · rw [optStateMultiplier_eq_sqrt_of_volume_ne_zero hp hδ hη h0, Real.sqrt_pos]
    exact div_pos (setIntegral_w_div_c_mul_stateOp_sq_pos hp hδ hη h0)
      (ENNReal.toReal_pos h0 (activeSupport_inter_Ioc_lt_top α_opt).ne)

lemma optStateMultiplier_sq_of_volume_ne_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hne : volume ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩
      Ioc 0 T) ≠ 0) :
    (optStateMultiplier T δ ηBar c w hp hδ hη) ^ 2 =
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T
      (∫ t in Ω₀, (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2) / (volume Ω₀).toReal := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  rw [optStateMultiplier_eq_sqrt_of_volume_ne_zero hp hδ hη hne, Real.sq_sqrt]
  exact (div_pos (setIntegral_w_div_c_mul_stateOp_sq_pos hp hδ hη hne)
    (ENNReal.toReal_pos hne (activeSupport_inter_Ioc_lt_top α_opt).ne)).le

private lemma integral_w_div_c_mul_stateOp_sq_mul_zero_mean_eq_zero {T δ ηBar : ℝ}
    {c w : ℝ → ℝ} (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {v₀ : ℝ → ℝ} (hv₀_int : IntervalIntegrable v₀ volume 0 T)
    (hv₀_supp : ∀ t, t ∉ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport →
      v₀ t = 0)
    (hv₀_zero : ∫ t in (0 : ℝ)..T, v₀ t = 0) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2 * v₀ t = 0 := by
  have h := hp.toIsExistenceData
  let α_opt := optControl T δ ηBar c w h hδ hη; let S_opt := stateOp T δ ηBar c α_opt
  let hfn := firstOrderH T δ ηBar c w α_opt
  have hint1 : IntervalIntegrable (fun t ↦ hfn t * ∫ s in (0 : ℝ)..t, v₀ s) volume 0 T :=
    (firstOrderH_intervalIntegrable h α_opt 0 T).mul_continuousOn
      (hv₀_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hint2 : IntervalIntegrable (fun t ↦ hfn t * (S_opt t * (v₀ t / c t))) volume 0 T :=
    intervalIntegrable_firstOrderH_mul_stateOp_div hp hδ hη α_opt hv₀_int
  have hpart1 : ∫ t in (0 : ℝ)..T, hfn t * (∫ s in (0 : ℝ)..t, v₀ s) = 0 := by
    rw [integral_firstOrderH_mul_primitive_eq h α_opt hv₀_int]
    have hcongr : ∫ t in (0 : ℝ)..T, firstOrderPsi T δ ηBar c w α_opt t * v₀ t =
        ∫ t in (0 : ℝ)..T, firstOrderPsiMax T δ ηBar c w α_opt * v₀ t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases ht : t ∈ α_opt.activeSupport
      · rw [optControl_firstOrderPsi_eq_max h hδ hη ht]
      · rw [hv₀_supp t ht, mul_zero, mul_zero]
    rw [hcongr, intervalIntegral.integral_const_mul, hv₀_zero, mul_zero]
  have hpart2 : ∫ t in (0 : ℝ)..T, hfn t * (S_opt t * (v₀ t / c t)) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [hp.countable_jumpDiscontinuitySet.ae_notMem volume] with t htD _
    by_cases ht : t ∈ α_opt.activeSupport
    · obtain ⟨hc_cont, hw_cont⟩ := hp.continuousAt_of_notMem htD
      obtain ⟨hc_pos, hw_pos⟩ := hp.pos_of_notMem htD; dsimp only [hfn]
      rw [optControl_firstOrderH_eq_zero h hδ hη ht hc_cont hw_cont hc_pos hw_pos, zero_mul]
    · rw [hv₀_supp t ht, zero_div, mul_zero, mul_zero]
  dsimp only
  rw [integral_identity_of_primitive hp hδ hη α_opt hv₀_int hv₀_zero,
    show (fun t ↦ hfn t * ((∫ s in (0 : ℝ)..t, v₀ s) + S_opt t * (v₀ t / c t))) =
      fun t ↦ hfn t * (∫ s in (0 : ℝ)..t, v₀ s) + hfn t * (S_opt t * (v₀ t / c t)) from
      funext fun t ↦ mul_add _ _ _,
    intervalIntegral.integral_add hint1 hint2, hpart1, hpart2, add_zero]

private lemma ae_eq_sq_optStateMultiplier_on_Ioc {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hne : volume ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩
      Ioc 0 T) ≠ 0) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    ∀ᵐ t ∂(volume.restrict (α_opt.activeSupport ∩ Ioc 0 T)),
      (w t / c t) * (stateOp T δ ηBar c α_opt t) ^ 2 =
        (optStateMultiplier T δ ηBar c w hp hδ hη) ^ 2 := by
  have h := hp.toIsExistenceData; have hT := h.period_pos
  let α_opt := optControl T δ ηBar c w h hδ hη; let S_opt := stateOp T δ ηBar c α_opt
  let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T; let m := (optStateMultiplier T δ ηBar c w hp hδ hη) ^ 2
  have hm_eq := optStateMultiplier_sq_of_volume_ne_zero hp hδ hη hne
  have hΩ₀_meas := activeSupport_inter_Ioc_measurableSet α_opt
  have hΩ₀_lt := activeSupport_inter_Ioc_lt_top α_opt
  have hvol_ne : (volume Ω₀).toReal ≠ 0 := (ENNReal.toReal_pos hne hΩ₀_lt.ne).ne'
  let g : ℝ → ℝ := fun t ↦ (w t / c t) * (S_opt t) ^ 2
  have hg_int := integrableOn_w_div_c_mul_stateOp_sq hp hδ hη
  have hf_int : Integrable (fun t ↦ g t - m) (volume.restrict Ω₀) :=
    hg_int.sub (integrableOn_const (hs := hΩ₀_lt.ne))
  refine (hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ ↦ ?_).mono
    fun _ ht ↦ sub_eq_zero.mp ht
  let k : ℝ := (volume (Ω₀ ∩ A)).toReal / (volume Ω₀).toReal
  let v₀ : ℝ → ℝ := fun t ↦ (Ω₀ ∩ A).indicator (fun _ ↦ (1 : ℝ)) t - Ω₀.indicator (fun _ ↦ k) t
  have hv₀_supp : ∀ t, t ∉ α_opt.activeSupport → v₀ t = 0 := fun t ht ↦ by
    dsimp only [v₀]
    rw [indicator_of_notMem (show t ∉ Ω₀ ∩ A from fun hm ↦ ht hm.1.1),
      indicator_of_notMem (show t ∉ Ω₀ from fun hm ↦ ht hm.1), sub_self]
  have hΩA_lt : volume (Ω₀ ∩ A) < ⊤ := (measure_mono inter_subset_left).trans_lt hΩ₀_lt
  have hIoc {S : Set ℝ} {f : ℝ → ℝ} (hS : S ⊆ Ioc 0 T) (hSm : MeasurableSet S) :
      ∫ t in (0 : ℝ)..T, S.indicator f t = ∫ t in S, f t := by
    rw [intervalIntegral.integral_of_le hT.le, setIntegral_indicator hSm,
      inter_eq_self_of_subset_right hS]
  have hint1 : Integrable ((Ω₀ ∩ A).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := hΩA_lt.ne)).integrable_indicator (hΩ₀_meas.inter hA)
  have hint2 : Integrable (Ω₀.indicator (fun _ ↦ k)) volume :=
    (integrableOn_const (hs := hΩ₀_lt.ne)).integrable_indicator hΩ₀_meas
  have hv₀_zero : ∫ t in (0 : ℝ)..T, v₀ t = 0 := by
    change ∫ t in (0 : ℝ)..T,
      ((Ω₀ ∩ A).indicator (fun _ ↦ (1 : ℝ)) t - Ω₀.indicator (fun _ ↦ k) t) = 0
    rw [intervalIntegral.integral_sub hint1.intervalIntegrable hint2.intervalIntegrable,
      hIoc (inter_subset_left.trans inter_subset_right) (hΩ₀_meas.inter hA),
      hIoc inter_subset_right hΩ₀_meas, setIntegral_const, setIntegral_const,
      Measure.real_def, Measure.real_def, smul_eq_mul, smul_eq_mul, mul_one]
    change (volume (Ω₀ ∩ A)).toReal - (volume Ω₀).toReal * k = 0
    dsimp only [k]; rw [mul_div_cancel₀ _ hvol_ne, sub_self]
  have h0 := integral_w_div_c_mul_stateOp_sq_mul_zero_mean_eq_zero hp hδ hη
    (hint1.sub hint2).intervalIntegrable hv₀_supp hv₀_zero
  change ∫ t in (0 : ℝ)..T, g t * v₀ t = 0 at h0
  have hmul_eq : (fun t ↦ g t * v₀ t) =
      fun t ↦ (Ω₀ ∩ A).indicator g t - k * Ω₀.indicator g t := by
    ext t; by_cases htΩ : t ∈ Ω₀ <;> by_cases htA : t ∈ A <;> simp [v₀, htΩ, htA] <;> ring
  have hg1 : IntegrableOn ((Ω₀ ∩ A).indicator g) (Ioc 0 T) volume :=
    ((hg_int.mono_set inter_subset_left).integrable_indicator (hΩ₀_meas.inter hA)).integrableOn
  have hg2 : IntegrableOn (fun t ↦ k * Ω₀.indicator g t) (Ioc 0 T) volume :=
    ((hg_int.integrable_indicator hΩ₀_meas).const_mul k).integrableOn
  rw [hmul_eq, intervalIntegral.integral_of_le hT.le, integral_sub hg1 hg2,
    setIntegral_indicator (hΩ₀_meas.inter hA),
    inter_eq_self_of_subset_right (inter_subset_left.trans inter_subset_right),
    MeasureTheory.integral_const_mul, setIntegral_indicator hΩ₀_meas,
    inter_eq_self_of_subset_right inter_subset_right] at h0
  have hint_A : ∫ t in Ω₀ ∩ A, g t = m * (volume (Ω₀ ∩ A)).toReal := by
    have hI : ∫ t in Ω₀, g t = m * (volume Ω₀).toReal := by
      dsimp only [m, g] at hm_eq ⊢; rw [hm_eq, div_mul_cancel₀ _ hvol_ne]
    have hm_mul : k * ∫ t in Ω₀, g t = m * (volume (Ω₀ ∩ A)).toReal := by
      rw [hI]; dsimp only [k]; field_simp [hvol_ne]
    linarith
  rw [Measure.restrict_restrict hA, integral_sub (hg_int.mono_set inter_subset_right)
    (integrableOn_const (hs := by rw [inter_comm]; exact hΩA_lt.ne)),
    setIntegral_const, Measure.real_def, smul_eq_mul, inter_comm A Ω₀, hint_A, mul_comm m,
    sub_self]

/-- Active-support state representation: under `IsPiecewiseRegularData`, for almost every
$t \in \Omega(\alpha_{\mathrm{opt}})$,
$\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$, where
$\lambda = \mathrm{optStateMultiplier} > 0$. -/
theorem optControl_stateOp_ae_eq_on_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    ∀ᵐ t ∂volume, t ∈ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport →
      stateOp T δ ηBar c (optControl T δ ηBar c w hp.toIsExistenceData hδ hη) t =
        optStateMultiplier T δ ηBar c w hp hδ hη * Real.sqrt (c t / w t) := by
  have h := hp.toIsExistenceData; have hT := h.period_pos
  let α_opt := optControl T δ ηBar c w h hδ hη; let S_opt := stateOp T δ ηBar c α_opt
  let Ω₀ := α_opt.activeSupport ∩ Ioc 0 T; let lam := optStateMultiplier T δ ηBar c w hp hδ hη
  by_cases h0 : volume Ω₀ = 0
  · filter_upwards [compl_mem_ae_iff.mpr
      (measure_activeSupport_eq_zero_of_inter_Ioc hT α_opt h0)] with t ht_not ht_mem
    exact absurd ht_mem ht_not
  · have hae_Ioc := (ae_restrict_iff' (activeSupport_inter_Ioc_measurableSet α_opt)).mp
      (ae_eq_sq_optStateMultiplier_on_Ioc hp hδ hη h0)
    let Bad₀ : Set ℝ := {t : ℝ | t ∈ Ω₀ ∧ (w t / c t) * (S_opt t) ^ 2 ≠ lam ^ 2}
    have hBad₀ : volume Bad₀ = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_Ioc)
      dsimp only [Bad₀, mem_ofPred_eq] at ht ⊢; exact fun hmem ↦ ht.2 (hmem ht.1)
    have hBad_all : ∀ᵐ t ∂volume, t ∉ ⋃ k : ℤ, (fun s ↦ s + (k : ℝ) * T) ⁻¹' Bad₀ :=
      compl_mem_ae_iff.mpr (measure_iUnion_null fun k ↦ by
        rw [measure_preimage_add_right volume ((k : ℝ) * T), hBad₀])
    have hS_per := stateOp_periodic_of_periodicStieltjes (δ := δ) hT h.c_periodic h.c_integrable
      α_opt (optControl_apply_period h hδ hη)
    have hlam_pos := optStateMultiplier_pos hp hδ hη
    filter_upwards [hBad_all, hp.countable_jumpDiscontinuitySet.ae_notMem volume] with
      t ht_notBad htD ht_supp
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hT t 0
    have hmem_Ω₀ : t + (k : ℝ) * T ∈ Ω₀ :=
      ⟨(α_opt.add_zsmul_period_mem_activeSupport_iff t k).mpr ht_supp,
       by simpa [zsmul_eq_mul] using hk.1⟩
    have heq_shift : (w (t + (k : ℝ) * T) / c (t + (k : ℝ) * T)) *
        (S_opt (t + (k : ℝ) * T)) ^ 2 = lam ^ 2 := by
      by_contra hne; exact ht_notBad (mem_iUnion.mpr ⟨k, hmem_Ω₀, hne⟩)
    rw [show w (t + (k : ℝ) * T) = w t by simpa [zsmul_eq_mul] using h.w_periodic.zsmul k t,
      show c (t + (k : ℝ) * T) = c t by simpa [zsmul_eq_mul] using h.c_periodic.zsmul k t,
      show S_opt (t + (k : ℝ) * T) = S_opt t by
        simpa [zsmul_eq_mul] using hS_per.zsmul k t] at heq_shift
    obtain ⟨hc_pos, hw_pos⟩ := hp.pos_of_notMem htD
    have hS_pos : 0 < S_opt t :=
      stateOp_pos_all h hδ hη α_opt (optControl_apply_period h hδ hη) t
    have hsq : (S_opt t) ^ 2 = lam ^ 2 * (c t / w t) := by
      have : (S_opt t) ^ 2 = (c t / w t) * ((w t / c t) * (S_opt t) ^ 2) := by
        field_simp [hc_pos.ne', hw_pos.ne']
      rw [this, heq_shift, mul_comm]
    change S_opt t = lam * Real.sqrt (c t / w t)
    rw [← Real.sqrt_sq hS_pos.le, hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le]

/-- Existential active-support state representation: under `IsPiecewiseRegularData`, there exists
$\lambda > 0$ such that $\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$
for almost every $t \in \Omega(\alpha_{\mathrm{opt}})$. -/
theorem exists_pos_stateOp_ae_eq_on_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    ∃ lam > 0, ∀ᵐ t ∂volume, t ∈ α_opt.activeSupport →
      stateOp T δ ηBar c α_opt t = lam * Real.sqrt (c t / w t) :=
  ⟨optStateMultiplier T δ ηBar c w hp hδ hη, optStateMultiplier_pos hp hδ hη,
    optControl_stateOp_ae_eq_on_activeSupport hp hδ hη⟩

/-! ### Discontinuity-locus characterization -/

/-- Upward jumps of $\varphi = c / w$ cannot lie in the active support
$\Omega(\alpha_{\mathrm{opt}})$. -/
theorem notMem_activeSupport_of_mem_upwardJumps {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ upwardJumps c w) :
    t ∉ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  intro ht_supp; have hα := optControl_apply_period h hδ hη
  have hcR := hp.tendsto_c_right t; have hwR := hp.tendsto_w_right t
  have hcL := hp.tendsto_c_left t; have hwL := hp.tendsto_w_left t
  have hup := optControl_exp_two_mul_le h hδ hη ht_supp hcR.1 hwR.1 hcR.2
  have hlo := optControl_le_exp_two_mul_leftLim h hδ hη ht_supp hcL.1 hwL.1 hcL.2
  dsimp only at hup hlo
  have hQ_pos : 0 < forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t :=
    div_pos (forwardStateInt_pos h hδ hη α_opt hα t)
      (backwardAdjointInt_pos (δ := δ) h α_opt hα t)
  have hstrict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    ((hp.mem_upwardJumps_iff_ratio t).mp ht) (Real.exp_pos (-2 * δ * t))) hQ_pos
  linarith [Real.exp_lt_exp.mp (hup.trans_lt (hstrict.trans_le hlo)), α_opt.leftLim_le t]

private lemma optControl_eq_regAuxRho_eventually_within {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    {S : Set ℝ} (hS_sub : S ⊆ Ioi t ∪ Iio t) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    ∀ᶠ s in 𝓝[α_opt.activeSupport ∩ S] t, α_opt s = regAuxRho T δ ηBar c w α_opt s := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  obtain ⟨ε, hε, hIoo⟩ := hp.exists_Ioo_disjoint_jumpDiscontinuitySet t
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε)] with s hs hmem
  have hsD : s ∉ jumpDiscontinuitySet c w :=
    hIoo ((hS_sub hmem.2).elim (fun hR ↦ Or.inr ⟨hR, hs.2⟩) (fun hL ↦ Or.inl ⟨hs.1, hL⟩))
  exact optControl_eq_regAuxRho h hδ hη hmem.1 (hp.continuousAt_of_notMem hsD).1
    (hp.continuousAt_of_notMem hsD).2 (hp.pos_of_notMem hsD).1 (hp.pos_of_notMem hsD).2

private lemma optControl_eq_right_regAuxRho_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (htR : t ∈ closure
      ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩ Ioi t)) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    α_opt t = (1 / 2 : ℝ) * Real.log ((rightLim w t / rightLim c t) *
      (forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t)) - δ * t := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  have : NeBot (𝓝[α_opt.activeSupport ∩ Ioi t] t) := mem_closure_iff_nhdsWithin_neBot.mp htR
  have hle : 𝓝[α_opt.activeSupport ∩ Ioi t] t ≤ 𝓝[>] t := nhdsWithin_mono t inter_subset_right
  exact tendsto_nhds_unique (((α_opt.tendsto_right t).mono_left hle).congr'
      (optControl_eq_regAuxRho_eventually_within hp hδ hη subset_union_left))
    ((tendsto_regAuxRho_right hp hδ hη α_opt (optControl_apply_period h hδ hη) t).mono_left hle)

private lemma optControl_leftLim_eq_left_regAuxRho_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (htL : t ∈ closure
      ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    leftLim α_opt t = (1 / 2 : ℝ) * Real.log ((leftLim w t / leftLim c t) *
      (forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t)) - δ * t := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  have : NeBot (𝓝[α_opt.activeSupport ∩ Iio t] t) := mem_closure_iff_nhdsWithin_neBot.mp htL
  have hle : 𝓝[α_opt.activeSupport ∩ Iio t] t ≤ 𝓝[<] t := nhdsWithin_mono t inter_subset_right
  exact tendsto_nhds_unique (((α_opt.tendsto_leftLim t).mono_left hle).congr'
      (optControl_eq_regAuxRho_eventually_within hp hδ hη subset_union_right))
    ((tendsto_regAuxRho_left hp hδ hη α_opt (optControl_apply_period h hδ hη) t).mono_left hle)

/-- Jump formula for $\alpha_{\mathrm{opt}}$ at any two-sided limit point of
$\Omega(\alpha_{\mathrm{opt}})$ under piecewise-regular data. -/
theorem optControl_jump_eq_of_two_sided_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_lim :
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      t ∈ closure (α_opt.activeSupport ∩ Ioi t) ∩ closure (α_opt.activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    rightLim α_opt t - leftLim α_opt t =
      (1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t) := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  have hα := optControl_apply_period h hδ hη
  have hR := optControl_eq_right_regAuxRho_limit hp hδ hη ht_lim.1
  have hL := optControl_leftLim_eq_left_regAuxRho_limit hp hδ hη ht_lim.2
  dsimp only at hR hL
  have hcR := (hp.tendsto_c_right t).2; have hwR := (hp.tendsto_w_right t).2
  have hcL := (hp.tendsto_c_left t).2; have hwL := (hp.tendsto_w_left t).2
  let Q := forwardStateInt T δ ηBar c α_opt t / backwardAdjointInt T δ ηBar w α_opt t
  have hQ_pos : 0 < Q := div_pos (forwardStateInt_pos h hδ hη α_opt hα t)
    (backwardAdjointInt_pos (δ := δ) h α_opt hα t)
  have hXR_ne : (rightLim w t / rightLim c t) * Q ≠ 0 := (mul_pos (div_pos hwR hcR) hQ_pos).ne'
  have hXL_ne : (leftLim w t / leftLim c t) * Q ≠ 0 := (mul_pos (div_pos hwL hcL) hQ_pos).ne'
  have hquot : ((rightLim w t / rightLim c t) * Q) / ((leftLim w t / leftLim c t) * Q) =
      leftLim (costRatio c w) t / rightLim (costRatio c w) t := by
    rw [hp.leftLim_costRatio_eq t, hp.rightLim_costRatio_eq t]
    field_simp [hcR.ne', hwR.ne', hcL.ne', hwL.ne', hQ_pos.ne']
  dsimp only
  rw [α_opt.rightLim_eq t, hR, hL,
    show ((1 / 2 : ℝ) * Real.log ((rightLim w t / rightLim c t) * Q) - δ * t) -
        ((1 / 2 : ℝ) * Real.log ((leftLim w t / leftLim c t) * Q) - δ * t) =
      (1 / 2 : ℝ) * (Real.log ((rightLim w t / rightLim c t) * Q) -
        Real.log ((leftLim w t / leftLim c t) * Q)) by ring,
    ← Real.log_div hXR_ne hXL_ne, hquot]

private lemma exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
  have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log x)) ^ 2 = (Real.sqrt x) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log x) = Real.log x by ring,
      Real.exp_log hx, Real.sq_sqrt hx.le]
  exact (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg x)).mp hsq

/-- State jump ratio formula for $\mathcal{S}[\alpha_{\mathrm{opt}}]$ at any two-sided limit
point of $\Omega(\alpha_{\mathrm{opt}})$ under piecewise-regular data. -/
theorem optControl_stateOp_jump_ratio_eq_of_two_sided_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_lim :
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      t ∈ closure (α_opt.activeSupport ∩ Ioi t) ∩ closure (α_opt.activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    let S_opt := stateOp T δ ηBar c α_opt
    rightLim S_opt t / leftLim S_opt t =
      Real.sqrt (rightLim (costRatio c w) t / leftLim (costRatio c w) t) := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  let S_opt := stateOp T δ ηBar c α_opt; have hα := optControl_apply_period h hδ hη
  have hden : 1 - Real.exp (-((ηBar + δ) * T)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [h.period_pos])).ne'
  have hden' : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 := by rwa [neg_mul]
  have hA := (forwardStateInt_pos h hδ hη α_opt hα t).ne'
  have hjump := optControl_jump_eq_of_two_sided_limit hp hδ hη ht_lim
  dsimp only at hjump; rw [α_opt.rightLim_eq t] at hjump
  have hlog_neg : -(α_opt t - leftLim α_opt t) =
      (1 / 2 : ℝ) * Real.log (rightLim (costRatio c w) t / leftLim (costRatio c w) t) := by
    rw [hjump, show -((1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t /
          rightLim (costRatio c w) t)) =
        (1 / 2 : ℝ) * (-Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t)) by
      ring, ← Real.log_inv, inv_div]
  dsimp only
  rw [rightLim_stateOp_eq h α_opt t, stateOp_eq_forwardStateInt, leftLim_stateOp_eq h α_opt t]
  calc (Real.exp (-(α_opt t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α_opt t) /
        (Real.exp (-(leftLim α_opt t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α_opt t)
      = Real.exp (-(α_opt t) - δ * t) / Real.exp (-(leftLim α_opt t) - δ * t) := by
          field_simp [hden, hden', hA]
    _ = Real.exp (-(α_opt t - leftLim α_opt t)) := by rw [← Real.exp_sub]; congr 1; ring
    _ = Real.sqrt (rightLim (costRatio c w) t / leftLim (costRatio c w) t) := by
          rw [hlog_neg, exp_half_log_eq_sqrt
            (div_pos (hp.rightLim_costRatio_pos t) (hp.leftLim_costRatio_pos t))]

/-- Downward-jump discontinuity theorem: if $t \in D_-$ is a two-sided limit point of
$\Omega(\alpha_{\mathrm{opt}})$, then $t \in \Omega(\alpha_{\mathrm{opt}})$,
$\alpha_{\mathrm{opt}}$ has a positive upward jump $\alpha_{\mathrm{opt}}(t+) -
\alpha_{\mathrm{opt}}(t-) = \tfrac{1}{2}\ln(\varphi(t-)/\varphi(t+)) > 0$, and
$\mathcal{S}[\alpha_{\mathrm{opt}}]$ has a strictly downward jump
$\mathcal{S}(t+)/\mathcal{S}(t-) = \sqrt{\varphi(t+)/\varphi(t-)} < 1$. -/
theorem jump_of_mem_downwardJumps_of_two_sided_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_down : t ∈ downwardJumps c w)
    (ht_lim :
      let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
      t ∈ closure (α_opt.activeSupport ∩ Ioi t) ∩ closure (α_opt.activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    let S_opt := stateOp T δ ηBar c α_opt
    t ∈ α_opt.activeSupport ∧
      Tendsto α_opt (𝓝[>] t) (𝓝 (rightLim α_opt t)) ∧
      Tendsto α_opt (𝓝[<] t) (𝓝 (leftLim α_opt t)) ∧
      rightLim α_opt t = α_opt t ∧
      rightLim α_opt t - leftLim α_opt t =
        (1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t) ∧
      α_opt t - leftLim α_opt t =
        (1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t) ∧
      0 < rightLim α_opt t - leftLim α_opt t ∧
      Tendsto S_opt (𝓝[>] t) (𝓝 (rightLim S_opt t)) ∧
      Tendsto S_opt (𝓝[<] t) (𝓝 (leftLim S_opt t)) ∧
      rightLim S_opt t = S_opt t ∧
      0 < rightLim S_opt t ∧
      0 < leftLim S_opt t ∧
      rightLim S_opt t / leftLim S_opt t =
        Real.sqrt (rightLim (costRatio c w) t / leftLim (costRatio c w) t) ∧
      rightLim S_opt t / leftLim S_opt t < 1 := by
  have h := hp.toIsExistenceData; let α_opt := optControl T δ ηBar c w h hδ hη
  let S_opt := stateOp T δ ηBar c α_opt; have hα := optControl_apply_period h hδ hη
  have ht_supp : t ∈ α_opt.activeSupport := by
    rw [← α_opt.isClosed_activeSupport.closure_eq]; exact closure_mono inter_subset_left ht_lim.1
  have hα_jump := optControl_jump_eq_of_two_sided_limit hp hδ hη ht_lim; dsimp only at hα_jump
  have hphiR := hp.rightLim_costRatio_pos t; have hphiL := hp.leftLim_costRatio_pos t
  have hphi_lt : rightLim (costRatio c w) t < leftLim (costRatio c w) t :=
    (mem_downwardJumps_iff c w t).mp ht_down
  have hα_jump_pos : 0 < rightLim α_opt t - leftLim α_opt t := by
    rw [hα_jump]; exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hphiR).mpr hphi_lt))
  have hS_ratio := optControl_stateOp_jump_ratio_eq_of_two_sided_limit hp hδ hη ht_lim
  dsimp only at hS_ratio
  have hS_ratio_lt : rightLim S_opt t / leftLim S_opt t < 1 := by
    rw [hS_ratio, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_pos hphiR hphiL).le ((div_lt_one hphiL).mpr hphi_lt)
  have hSR_eq : rightLim S_opt t = S_opt t := rightLim_stateOp_eq h α_opt t
  refine ⟨ht_supp, α_opt.tendsto_rightLim t, α_opt.tendsto_leftLim t, α_opt.rightLim_eq t,
    hα_jump, ?_, hα_jump_pos, hSR_eq.symm ▸ tendsto_stateOp_right h α_opt t,
    (leftLim_stateOp_eq (δ := δ) (ηBar := ηBar) h α_opt t).symm ▸ tendsto_stateOp_left h α_opt t,
    hSR_eq, rightLim_stateOp_pos h hδ hη α_opt hα t, leftLim_stateOp_pos h hδ hη α_opt hα t,
    hS_ratio, hS_ratio_lt⟩
  rwa [← α_opt.rightLim_eq t]

end Papers.arxiv_2502_06267
