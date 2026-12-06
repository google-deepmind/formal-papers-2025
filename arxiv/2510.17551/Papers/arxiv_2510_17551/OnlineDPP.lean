module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.MarkovObstruction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Online Value Functions and Dynamic Programming

Section 12 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `onlineStageCost`, `OnlineArc`, `OnlineControl`, `OnlineArc.tissueState`,
  `OnlineControl.tissueState`, `OnlineControl.cost`: stage cost, bang-bang arcs on `[0, h]`, and
  complete surface-hitting controls from arbitrary depth `z₀ ∈ [0, Z_max]`.
* `onlineValue`, `fIMax`, `kMin`, `kMax`, `mMin`, `pBarOnBox`, `sBarOnBox`, `ellBarOnBox`,
  `psiBarOnBox`, `tNd`, `tHorOnBox`: online value `V_λ(z, P)`, uniform constants (`eq:defs`,
  `eq:ell-bar`), box invariance, and upper/lower value bounds.
* `onlineValue_zero`, `OnlineControl.toArc`, `OnlineControl.tail`, `OnlineArc.concat`,
  `onlineValue_dpp`, `exists_onlineArc_eps_optimal`: boundary value, truncation and
  concatenation, and the small-horizon dynamic programming principle (`thm:dpp`, `eq:dpp`).
* `exists_finite_eps_selector`, `exists_measurable_finite_action_selector`, `onlineFeedbackStep`,
  `onlineFeedbackStepCost`, `feedback_iteration_termination`,
  `onlineArc_feedback_iteration_bound`, `onlineArc_feedback_iteration_zero_bound`: finite
  `ε`-minimizing and Borel selectors, plus feedback termination and suboptimality bounds.

## Source correspondence

* `main.tex`: Section 12 (`sec:online-dpp`, `eq:V-def`, `eq:defs`,
  `eq:ell-bar`, `thm:dpp`, `eq:dpp`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

/-! ## Online Stage Cost and Admissible Bang-Bang Classes -/

/-- Online stage cost `ℓ(z, P, g) = 1 + λ ∑_i φ_i(S_i(z, P_i))` (`sec:online-dpp`). -/
noncomputable def onlineStageCost (m : DecompressionModel G) (lam z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (_g : G) : ℝ := 1 + lam * m.runningPenalty z P
/-- Definitional equality for `onlineStageCost`. -/
theorem onlineStageCost_def (m : DecompressionModel G) (lam z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (g : G) :
    onlineStageCost m lam z P g = 1 + lam * m.runningPenalty z P := by rfl
/-- Evaluation lemma for `onlineStageCost`. -/
@[simp] theorem onlineStageCost_apply (m : DecompressionModel G) (lam z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (g : G) :
    onlineStageCost m lam z P g = 1 + lam * m.runningPenalty z P := by rfl
/-- Every online stage cost satisfies `1 ≤ ℓ(z, P, g)` when `0 ≤ λ`. -/
theorem one_le_onlineStageCost (m : DecompressionModel G) {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (g : G) : 1 ≤ onlineStageCost m lam z P g :=
  onlineStageCost_def m lam z P g ▸
    le_add_of_nonneg_right (mul_nonneg hlam (m.runningPenalty_nonneg z P))
/-- Every online stage cost is nonnegative when `0 ≤ λ`. -/
theorem onlineStageCost_nonneg (m : DecompressionModel G) {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (g : G) : 0 ≤ onlineStageCost m lam z P g :=
  zero_le_one.trans (one_le_onlineStageCost m hlam z P g)
/-- Componentwise pressure monotonicity of `onlineStageCost` for `0 ≤ λ` and `0 ≤ z`. -/
theorem onlineStageCost_mono_pressure (m : DecompressionModel G) {lam z : ℝ} (hlam : 0 ≤ lam)
    (hz : 0 ≤ z) {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) (g g' : G) :
    onlineStageCost m lam z P g ≤ onlineStageCost m lam z Q g' :=
  onlineStageCost_def m lam z P g ▸ onlineStageCost_def m lam z Q g' ▸
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.runningPenalty_mono_pressure hz hPQ) hlam)

/-- Admissible bang-bang arc `(z(·), g(·))` on `[0, h]` starting at `z(0) = z₀` without hitting
the surface strictly before time `h`. -/
structure OnlineArc {G : Type*} (m : DecompressionModel G) [MeasurableSpace G] (z0 h : ℝ) where
  /-- Step horizon `h ≥ 0` (min). -/
  hh_nonneg : 0 ≤ h
  /-- Depth trajectory `z(t)` (m) on `[0, h]`. -/
  z : ℝ → ℝ
  hz_ac : AbsolutelyContinuousOnInterval z 0 h
  hz_range : ∀ t ∈ Set.Icc 0 h, z t ∈ Set.Icc 0 m.zMax
  hz_start : z 0 = z0
  hz_first_hit : ∀ t ∈ Set.Ico 0 h, 0 < z t
  hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 h),
    HasDerivAt z (deriv z t) t ∧ deriv z t ∈ ({0, -m.zDotMax} : Set ℝ)
  hz_exit : ∀ᵐ t ∂volume.restrict (Set.Icc 0 h), 0 < z t → z t < m.zExit → deriv z t = -m.zDotMax
  /-- Measurable breathing gas control `g(t) ∈ G`. -/
  g : ℝ → G
  hg_meas : Measurable g
  hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 h), m.IsFeasibleGas (z t) (g t)

/-- Admissible complete bang-bang control `(z(·), g(·), T)` from arbitrary initial depth `z₀` to
the first surface hit `z(T) = 0` (`eq:V-def`). -/
structure OnlineControl {G : Type*} (m : DecompressionModel G) [MeasurableSpace G] (z0 : ℝ) where
  /-- Surface-hitting horizon `T ≥ 0` (min). -/
  horizon : ℝ
  hhorizon : 0 ≤ horizon
  /-- Depth trajectory `z(t)` (m) on `[0, T]`. -/
  z : ℝ → ℝ
  hz_ac : AbsolutelyContinuousOnInterval z 0 horizon
  hz_range : ∀ t ∈ Set.Icc 0 horizon, z t ∈ Set.Icc 0 m.zMax
  hz_start : z 0 = z0
  hz_end : z horizon = 0
  hz_first_hit : ∀ t ∈ Set.Ico 0 horizon, 0 < z t
  hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon),
    HasDerivAt z (deriv z t) t ∧ deriv z t ∈ ({0, -m.zDotMax} : Set ℝ)
  hz_exit : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon),
    0 < z t → z t < m.zExit → deriv z t = -m.zDotMax
  /-- Measurable breathing gas control `g(t) ∈ G`. -/
  g : ℝ → G
  hg_meas : Measurable g
  hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon), m.IsFeasibleGas (z t) (g t)

section TrajectoryAPI
variable [MeasurableSpace G] {m : DecompressionModel G}

/-- Inspired inert gas partial pressure along an `OnlineArc`. -/
def OnlineArc.drivingInput {z0 h : ℝ} (arc : OnlineArc m z0 h) (t : ℝ) : ℝ :=
  m.inspiredInert (arc.g t) (arc.z t)
/-- Definitional equality for `OnlineArc.drivingInput`. -/
theorem OnlineArc.drivingInput_def {z0 h : ℝ} (arc : OnlineArc m z0 h) (t : ℝ) :
    arc.drivingInput t = m.inspiredInert (arc.g t) (arc.z t) := by rfl
/-- Evaluation lemma for `OnlineArc.drivingInput`. -/
@[simp] theorem OnlineArc.drivingInput_apply {z0 h : ℝ} (arc : OnlineArc m z0 h) (t : ℝ) :
    arc.drivingInput t = m.inspiredInert (arc.g t) (arc.z t) := by rfl
/-- Tissue inert gas pressure vector along an `OnlineArc` initialized at `P`. -/
noncomputable def OnlineArc.tissueState {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  m.continuationFlow arc.drivingInput t P
/-- Definitional equality for `OnlineArc.tissueState`. -/
theorem OnlineArc.tissueState_def {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    arc.tissueState P t = m.continuationFlow arc.drivingInput t P := by rfl
/-- Coordinate evaluation of `OnlineArc.tissueState`. -/
@[simp] theorem OnlineArc.tissueState_apply {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) (i : Fin m.n) :
    arc.tissueState P t i = tissueCoord (m.rateConst i) (P i) arc.drivingInput t := by rfl
/-- Initial tissue state along an `OnlineArc` at `t = 0`. -/
@[simp] theorem OnlineArc.tissueState_zero {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) : arc.tissueState P 0 = P := by
  ext i; rw [arc.tissueState_apply]; simp

/-- Inspired inert gas partial pressure along an `OnlineControl`. -/
def OnlineControl.drivingInput {z0 : ℝ} (c : OnlineControl m z0) (t : ℝ) : ℝ :=
  m.inspiredInert (c.g t) (c.z t)
/-- Definitional equality for `OnlineControl.drivingInput`. -/
theorem OnlineControl.drivingInput_def {z0 : ℝ} (c : OnlineControl m z0) (t : ℝ) :
    c.drivingInput t = m.inspiredInert (c.g t) (c.z t) := by rfl
/-- Evaluation lemma for `OnlineControl.drivingInput`. -/
@[simp] theorem OnlineControl.drivingInput_apply {z0 : ℝ} (c : OnlineControl m z0) (t : ℝ) :
    c.drivingInput t = m.inspiredInert (c.g t) (c.z t) := by rfl
/-- Tissue inert gas pressure vector along an `OnlineControl` initialized at `P`. -/
noncomputable def OnlineControl.tissueState {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  m.continuationFlow c.drivingInput t P
/-- Definitional equality for `OnlineControl.tissueState`. -/
theorem OnlineControl.tissueState_def {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    c.tissueState P t = m.continuationFlow c.drivingInput t P := by rfl
/-- Coordinate evaluation of `OnlineControl.tissueState`. -/
@[simp] theorem OnlineControl.tissueState_apply {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) (i : Fin m.n) :
    c.tissueState P t i = tissueCoord (m.rateConst i) (P i) c.drivingInput t := by rfl
/-- Initial tissue state along an `OnlineControl` at `t = 0`. -/
@[simp] theorem OnlineControl.tissueState_zero {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) : c.tissueState P 0 = P := by
  ext i; rw [c.tissueState_apply]; simp

/-- Total scalarized cost `J_λ(c; P)` of a complete control `c` (`eq:V-def`). -/
noncomputable def OnlineControl.cost {z0 : ℝ} (c : OnlineControl m z0) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  (∫ t in (0 : ℝ)..c.horizon, onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) +
    lam * m.psi (c.tissueState P c.horizon)
/-- Definitional equality for `OnlineControl.cost`. -/
theorem OnlineControl.cost_def {z0 : ℝ} (c : OnlineControl m z0) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : c.cost lam P =
      (∫ t in (0 : ℝ)..c.horizon, onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) +
        lam * m.psi (c.tissueState P c.horizon) := by rfl
/-- Evaluation lemma for `OnlineControl.cost`. -/
@[simp] theorem OnlineControl.cost_apply {z0 : ℝ} (c : OnlineControl m z0) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : c.cost lam P =
      (∫ t in (0 : ℝ)..c.horizon, onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) +
        lam * m.psi (c.tissueState P c.horizon) := by rfl

end TrajectoryAPI

/-! ## Kinematics, Integrability, and Shared Helpers -/

private lemma intervalIntegrable_subIcc {f : ℝ → ℝ} {a b T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable f volume a b :=
  hf.mono_set (Set.uIcc_of_le hab ▸ Set.uIcc_of_le (ha.trans (hab.trans hb)) ▸
    Set.Icc_subset_Icc ha hb)

private lemma bangbang_integral_deriv_eq {z : ℝ → ℝ} {T zDotMax : ℝ} (hT : 0 ≤ T)
    (hz_ac : AbsolutelyContinuousOnInterval z 0 T)
    (hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ ({0, -zDotMax} : Set ℝ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, deriv z s = z t₂ - z t₁ :=
  (hz_ac.mono (Set.uIcc_of_le ht ▸ Set.uIcc_of_le hT ▸
    Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz_rate] with s hs hm
      exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)

private lemma bangbang_antitoneOn {z : ℝ → ℝ} {T zDotMax : ℝ} (hzDotMax : 0 ≤ zDotMax)
    (hT : 0 ≤ T) (hz_ac : AbsolutelyContinuousOnInterval z 0 T)
    (hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ ({0, -zDotMax} : Set ℝ)) :
    AntitoneOn z (Set.Icc 0 T) := fun t₁ ht₁ t₂ ht₂ ht => by
  have hnp : 0 ≤ ∫ s in t₁..t₂, -deriv z s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht ((ae_restrict_iff'
      measurableSet_Icc).mpr (((ae_restrict_iff' measurableSet_Icc).mp hz_rate).mono
      fun s hs hm => ?_))
    rcases (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 hm)).2 with h0 | hneg
    · simp [h0]
    · simp [Set.mem_singleton_iff.mp hneg, hzDotMax]
  rw [intervalIntegral.integral_neg] at hnp
  linarith [bangbang_integral_deriv_eq hT hz_ac hz_rate ht₁ ht₂ ht]

private lemma bangbang_lipschitzOnWith {z : ℝ → ℝ} {T zDotMax : ℝ} (hzDotMax : 0 ≤ zDotMax)
    (hT : 0 ≤ T) (hz_ac : AbsolutelyContinuousOnInterval z 0 T)
    (hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ ({0, -zDotMax} : Set ℝ)) :
    LipschitzOnWith zDotMax.toNNReal z (Set.Icc 0 T) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
  wlog ht : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge ht)
  rw [Real.dist_eq, abs_sub_comm, ← bangbang_integral_deriv_eq hT hz_ac hz_rate ht₁ ht₂ ht,
    ← Real.norm_eq_abs, Real.dist_eq, abs_sub_comm, Real.coe_toNNReal _ hzDotMax]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz_rate] with s hs hm
  rw [Real.norm_eq_abs]
  rcases (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2
    (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ht ▸ hm)))).2 with h0 | hneg
  · rw [h0, abs_zero]; exact hzDotMax
  · rw [hneg, abs_neg, abs_of_nonneg hzDotMax]

private lemma lipschitzOnWith_glue {L : ℝ} (hL : 0 ≤ L) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → ℝ} (ha : LipschitzOnWith L.toNNReal f (Set.Icc a b))
    (hb : LipschitzOnWith L.toNNReal f (Set.Icc b c)) :
    LipschitzOnWith L.toNNReal f (Set.Icc a c) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at ha hb ⊢; intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  rcases le_total y b with hyb | hby
  · exact ha x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
  · rcases le_total x b with hxb | hbx
    · have h1 := ha x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
      have h2 := hb b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
      simp only [Real.dist_eq, Real.coe_toNNReal _ hL, abs_of_nonpos (sub_nonpos.mpr hxb),
        abs_of_nonpos (sub_nonpos.mpr hby), abs_of_nonpos (sub_nonpos.mpr hxy)] at h1 h2 ⊢
      exact (abs_sub_le (f x) (f b) (f y)).trans (by linarith)
    · exact hb x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

private lemma bangbang_drivingInput_intervalIntegrable [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) {z : ℝ → ℝ} {g : ℝ → G} {T : ℝ}
    (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) (hg_meas : Measurable g) :
    IntervalIntegrable (fun t => m.inspiredInert (g t) (z t)) volume 0 T := by
  have hc : ContinuousOn (fun t => m.pSurf + m.gamma * z t - m.w) (Set.Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul hz_cont)).sub continuousOn_const
  have hae : AEStronglyMeasurable (fun t => m.inspiredInert (g t) (z t))
      (volume.restrict (Set.Ioc 0 T)) :=
    ((Measurable.of_discrete : Measurable m.inertFrac).comp hg_meas).aestronglyMeasurable.mul
      ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (C := qMax m) (by simp)) hae ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht
  simpa only [qMax_def, Real.norm_of_nonneg (m.inspiredInert_nonneg (g t) (hz_range t hm).1)] using
    m.inspiredInert_le (hz_range t hm).1 (hz_range t hm).2

private lemma continuationFlow_continuousOn {m : DecompressionModel G} {q : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hq : IntervalIntegrable q volume 0 T) (P : EuclideanSpace ℝ (Fin m.n)) :
    ContinuousOn (fun t => m.continuationFlow q t P) (Set.Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuousOn_iff_continuous_domRestrict.mp
      (Set.uIcc_of_le hT ▸ continuousOn_tissueCoord hq))

private lemma bangbang_runningPenalty_intervalIntegrable {m : DecompressionModel G} {z q : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t) (hq : IntervalIntegrable q volume 0 T)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => m.runningPenalty (z t) (m.continuationFlow q t P)) volume 0 T :=
  (Set.uIcc_of_le hT ▸ m.runningPenalty_continuousOn.comp
    (hz_cont.prodMk (continuationFlow_continuousOn hT hq P))
    fun t ht => ⟨hz_nn t ht, Set.mem_univ _⟩).intervalIntegrable (μ := volume)

private lemma bangbang_stageCost_intervalIntegrable {m : DecompressionModel G} {z : ℝ → ℝ}
    {g : ℝ → G} {T : ℝ} (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hq : IntervalIntegrable (fun t => m.inspiredInert (g t) (z t)) volume 0 T)
    (lam : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => onlineStageCost m lam (z t)
      (m.continuationFlow (fun s => m.inspiredInert (g s) (z s)) t P) (g t)) volume 0 T := by
  simpa only [onlineStageCost_apply] using intervalIntegrable_const.add
    ((bangbang_runningPenalty_intervalIntegrable hT hz_cont hz_nn hq P).const_mul lam)

private lemma stageIntegral_ge_horizon {m : DecompressionModel G} {z : ℝ → ℝ} {g : ℝ → G}
    {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 ≤ lam) (P_path : ℝ → EuclideanSpace ℝ (Fin m.n))
    (hint : IntervalIntegrable (fun t => onlineStageCost m lam (z t) (P_path t) (g t))
      volume 0 T) :
    T ≤ ∫ t in (0 : ℝ)..T, onlineStageCost m lam (z t) (P_path t) (g t) := by
  simpa using intervalIntegral.integral_mono_on hT intervalIntegrable_const hint
    fun t _ => one_le_onlineStageCost m hlam (z t) _ (g t)

private lemma continuationFlow_congr_ae {m : DecompressionModel G} {q₁ q₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hq : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), q₁ s = q₂ s)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.continuationFlow q₁ t P = m.continuationFlow q₂ t P := by
  ext i; rw [m.continuationFlow_apply, m.continuationFlow_apply,
    tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul]
  congr 3; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le ht]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hq] with s hs hsm; rw [hs hsm]

private lemma continuationFlow_nonneg_of_range {m : DecompressionModel G} {z : ℝ → ℝ} {g : ℝ → G}
    {T t : ℝ} (hz_range : ∀ s ∈ Set.Icc 0 T, z s ∈ Set.Icc 0 m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n))
    (ht : t ∈ Set.Icc 0 T) :
    m.continuationFlow (fun s => m.inspiredInert (g s) (z s)) t P ∈
      ODE.nonnegOrthant (Fin m.n) :=
  m.continuationFlow_mem_nonnegOrthant ht.1 ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    m.inspiredInert_nonneg (g s) (hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1) hP

section Kinematics
variable [MeasurableSpace G] {m : DecompressionModel G}

/-- Depth trajectory along an `OnlineArc` is continuous on `[0, h]`. -/
theorem OnlineArc.z_continuousOn {z0 h : ℝ} (arc : OnlineArc m z0 h) :
    ContinuousOn arc.z (Set.Icc 0 h) := Set.uIcc_of_le arc.hh_nonneg ▸ arc.hz_ac.continuousOn
/-- Depth trajectory along an `OnlineArc` is nonincreasing on `[0, h]`. -/
theorem OnlineArc.z_antitoneOn {z0 h : ℝ} (arc : OnlineArc m z0 h) :
    AntitoneOn arc.z (Set.Icc 0 h) :=
  bangbang_antitoneOn m.hzDotMax.le arc.hh_nonneg arc.hz_ac arc.hz_rate
/-- Depth trajectory along an `OnlineArc` is `m.zDotMax`-Lipschitz on `[0, h]`. -/
theorem OnlineArc.z_lipschitzOnWith {z0 h : ℝ} (arc : OnlineArc m z0 h) :
    LipschitzOnWith m.zDotMax.toNNReal arc.z (Set.Icc 0 h) :=
  bangbang_lipschitzOnWith m.hzDotMax.le arc.hh_nonneg arc.hz_ac arc.hz_rate
/-- Depth trajectory along an `OnlineControl` is continuous on `[0, c.horizon]`. -/
theorem OnlineControl.z_continuousOn {z0 : ℝ} (c : OnlineControl m z0) :
    ContinuousOn c.z (Set.Icc 0 c.horizon) := Set.uIcc_of_le c.hhorizon ▸ c.hz_ac.continuousOn
/-- Depth trajectory along an `OnlineControl` is nonincreasing on `[0, c.horizon]`. -/
theorem OnlineControl.z_antitoneOn {z0 : ℝ} (c : OnlineControl m z0) :
    AntitoneOn c.z (Set.Icc 0 c.horizon) :=
  bangbang_antitoneOn m.hzDotMax.le c.hhorizon c.hz_ac c.hz_rate
/-- Depth trajectory along an `OnlineControl` is `m.zDotMax`-Lipschitz on `[0, c.horizon]`. -/
theorem OnlineControl.z_lipschitzOnWith {z0 : ℝ} (c : OnlineControl m z0) :
    LipschitzOnWith m.zDotMax.toNNReal c.z (Set.Icc 0 c.horizon) :=
  bangbang_lipschitzOnWith m.hzDotMax.le c.hhorizon c.hz_ac c.hz_rate

/-- Any `OnlineControl m z0` requires horizon at least `z0 / m.zDotMax`. -/
theorem OnlineControl.horizon_ge_transit {z0 : ℝ} (c : OnlineControl m z0) :
    z0 / m.zDotMax ≤ c.horizon := by
  have hz0 : 0 ≤ z0 := c.hz_start ▸ (c.hz_range 0 ⟨le_rfl, c.hhorizon⟩).1
  refine (div_le_iff₀' m.hzDotMax).mpr ?_
  simpa [Real.dist_eq, c.hz_start, c.hz_end, abs_of_nonneg hz0, abs_of_nonneg c.hhorizon,
    m.hzDotMax.le] using c.z_lipschitzOnWith.dist_le_mul 0 ⟨le_rfl, c.hhorizon⟩
    c.horizon ⟨c.hhorizon, le_rfl⟩
/-- A complete `OnlineControl m z0` has zero horizon if and only if `z0 = 0`. -/
theorem OnlineControl.horizon_eq_zero_iff {z0 : ℝ} (c : OnlineControl m z0) :
    c.horizon = 0 ↔ z0 = 0 := by
  refine ⟨fun h => c.hz_start.symm.trans (h ▸ c.hz_end), fun hz0 => ?_⟩; by_contra hne
  linarith [c.hz_first_hit 0 ⟨le_rfl, lt_of_le_of_ne c.hhorizon (Ne.symm hne)⟩, c.hz_start]

/-- `OnlineArc.tissueState` preserves `ODE.nonnegOrthant` on `[0, h]`. -/
theorem OnlineArc.tissueState_mem_nonnegOrthant {z0 h : ℝ} (arc : OnlineArc m z0 h)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 h) : arc.tissueState P t ∈ ODE.nonnegOrthant (Fin m.n) :=
  arc.tissueState_def P t ▸ continuationFlow_nonneg_of_range arc.hz_range hP ht
/-- `OnlineControl.tissueState` preserves `ODE.nonnegOrthant` on `[0, c.horizon]`. -/
theorem OnlineControl.tissueState_mem_nonnegOrthant {z0 : ℝ} (c : OnlineControl m z0)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 c.horizon) : c.tissueState P t ∈ ODE.nonnegOrthant (Fin m.n) :=
  c.tissueState_def P t ▸ continuationFlow_nonneg_of_range c.hz_range hP ht
/-- Nonnegativity of `OnlineControl.cost` for `0 ≤ λ` and `P ∈ ℝ_+^n`. -/
theorem OnlineControl.cost_nonneg {z0 : ℝ} (c : OnlineControl m z0) {lam : ℝ} (hlam : 0 ≤ lam)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    0 ≤ c.cost lam P :=
  c.cost_apply lam P ▸ add_nonneg (intervalIntegral.integral_nonneg c.hhorizon fun t _ =>
    onlineStageCost_nonneg m hlam (c.z t) (c.tissueState P t) (c.g t)) (mul_nonneg hlam
    (m.hpsi_nonneg _ (c.tissueState_mem_nonnegOrthant hP (Set.right_mem_Icc.mpr c.hhorizon))))

section
variable [Finite G] [MeasurableSingletonClass G]

/-- Interval integrability of `OnlineArc.drivingInput` on `[0, h]`. -/
theorem OnlineArc.drivingInput_intervalIntegrable {z0 h : ℝ} (arc : OnlineArc m z0 h) :
    IntervalIntegrable arc.drivingInput volume 0 h :=
  bangbang_drivingInput_intervalIntegrable m arc.hh_nonneg arc.z_continuousOn arc.hz_range
    arc.hg_meas
/-- Continuity of `OnlineArc.tissueState` on `[0, h]`. -/
theorem OnlineArc.tissueState_continuousOn {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) : ContinuousOn (arc.tissueState P) (Set.Icc 0 h) :=
  continuationFlow_continuousOn arc.hh_nonneg arc.drivingInput_intervalIntegrable P
/-- Interval integrability of `m.runningPenalty` along an `OnlineArc` on `[0, h]`. -/
theorem OnlineArc.runningPenalty_intervalIntegrable {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => m.runningPenalty (arc.z t) (arc.tissueState P t)) volume 0 h :=
  bangbang_runningPenalty_intervalIntegrable arc.hh_nonneg arc.z_continuousOn
    (fun t ht => (arc.hz_range t ht).1) arc.drivingInput_intervalIntegrable P
/-- Interval integrability of the stage cost along an `OnlineArc` on `[0, h]`. -/
theorem OnlineArc.stageCost_intervalIntegrable {z0 h : ℝ} (arc : OnlineArc m z0 h) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t))
      volume 0 h :=
  bangbang_stageCost_intervalIntegrable arc.hh_nonneg arc.z_continuousOn
    (fun t ht => (arc.hz_range t ht).1) arc.drivingInput_intervalIntegrable lam P
/-- Along any `OnlineArc` of length `h`, the integrated stage cost is at least `h` for `0 ≤ λ`. -/
theorem OnlineArc.hh_le_stageIntegral {z0 h : ℝ} (arc : OnlineArc m z0 h) {lam : ℝ}
    (hlam : 0 ≤ lam) (P : EuclideanSpace ℝ (Fin m.n)) :
    h ≤ ∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t) :=
  stageIntegral_ge_horizon arc.hh_nonneg hlam (arc.tissueState P)
    (arc.stageCost_intervalIntegrable lam P)

/-- Interval integrability of `OnlineControl.drivingInput` on `[0, c.horizon]`. -/
theorem OnlineControl.drivingInput_intervalIntegrable {z0 : ℝ} (c : OnlineControl m z0) :
    IntervalIntegrable c.drivingInput volume 0 c.horizon :=
  bangbang_drivingInput_intervalIntegrable m c.hhorizon c.z_continuousOn c.hz_range c.hg_meas
/-- Continuity of `OnlineControl.tissueState` on `[0, c.horizon]`. -/
theorem OnlineControl.tissueState_continuousOn {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) : ContinuousOn (c.tissueState P) (Set.Icc 0 c.horizon) :=
  continuationFlow_continuousOn c.hhorizon c.drivingInput_intervalIntegrable P
/-- Interval integrability of `m.runningPenalty` along an `OnlineControl` on `[0, c.horizon]`. -/
theorem OnlineControl.runningPenalty_intervalIntegrable {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => m.runningPenalty (c.z t) (c.tissueState P t)) volume 0 c.horizon :=
  bangbang_runningPenalty_intervalIntegrable c.hhorizon c.z_continuousOn
    (fun t ht => (c.hz_range t ht).1) c.drivingInput_intervalIntegrable P
/-- Interval integrability of the stage cost along an `OnlineControl` on `[0, c.horizon]`. -/
theorem OnlineControl.stageCost_intervalIntegrable {z0 : ℝ} (c : OnlineControl m z0) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t))
      volume 0 c.horizon :=
  bangbang_stageCost_intervalIntegrable c.hhorizon c.z_continuousOn
    (fun t ht => (c.hz_range t ht).1) c.drivingInput_intervalIntegrable lam P
/-- Lower bound `c.horizon ≤ c.cost lam P` for `0 ≤ λ` and `P ∈ ℝ_+^n`. -/
theorem OnlineControl.horizon_le_cost {z0 : ℝ} (c : OnlineControl m z0) {lam : ℝ} (hlam : 0 ≤ lam)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    c.horizon ≤ c.cost lam P := by
  have h1 := stageIntegral_ge_horizon c.hhorizon hlam (c.tissueState P)
    (c.stageCost_intervalIntegrable lam P)
  have h2 := mul_nonneg hlam
    (m.hpsi_nonneg _ (c.tissueState_mem_nonnegOrthant hP (Set.right_mem_Icc.mpr c.hhorizon)))
  rw [OnlineControl.cost_apply]; linarith
/-- Lower bound `z0 / m.zDotMax ≤ c.cost lam P` for `0 ≤ λ` and `P ∈ ℝ_+^n`. -/
theorem OnlineControl.z0_div_zDotMax_le_cost {z0 : ℝ} (c : OnlineControl m z0) {lam : ℝ}
    (hlam : 0 ≤ lam) {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    z0 / m.zDotMax ≤ c.cost lam P := c.horizon_ge_transit.trans (c.horizon_le_cost hlam hP)

end
end Kinematics

/-! ## Existence of No-Hold Arcs and Complete Controls -/

/-- Feasibility of a no-hold descent-rate arc `u = -ż_max` on `[0, h]` whenever `z0 ≤ m.zMax`
and `0 ≤ h ≤ z0 / m.zDotMax`. -/
theorem exists_noHold_onlineArc [Finite G] [MeasurableSpace G] (m : DecompressionModel G)
    {z0 h : ℝ} (hzM : z0 ≤ m.zMax) (hh0 : 0 ≤ h) (hh_le : h ≤ z0 / m.zDotMax) :
    ∃ arc : OnlineArc m z0 h, ∀ t, arc.z t = z0 - m.zDotMax * t := by
  let zf : ℝ → ℝ := fun t => z0 - m.zDotMax * t
  have hderiv : ∀ t, HasDerivAt zf (-m.zDotMax) t := fun t =>
    ((hasDerivAt_const t z0).sub ((hasDerivAt_id' t).const_mul m.zDotMax)).congr_deriv (by ring)
  have hlip : LipschitzWith m.zDotMax.toNNReal zf := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le]
    simpa only [zf, show z0 - m.zDotMax * x - (z0 - m.zDotMax * y) = -m.zDotMax * (x - y)
      by ring, abs_mul, abs_neg, abs_of_pos m.hzDotMax] using le_rfl
  have hz_range : ∀ t ∈ Set.Icc 0 h, zf t ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (ht.2.trans hh_le) m.hzDotMax.le).trans_eq
      (mul_div_cancel₀ _ m.hzDotMax.ne')),
     (sub_le_self _ (mul_nonneg m.hzDotMax.le ht.1)).trans hzM⟩
  obtain ⟨g, hg_meas, hg_feas⟩ := exists_measurable_gas_selection m (T := h)
    (Continuous.measurable (by fun_prop : Continuous fun t => min m.zMax (max 0 (zf t))))
    (fun t _ => ⟨le_min m.hzMax (le_max_left _ _), min_le_left _ _⟩)
  let arc : OnlineArc m z0 h :=
    { hh_nonneg := hh0, z := zf, hz_ac := hlip.lipschitzOnWith.absolutelyContinuousOnInterval
      hz_range := hz_range, hz_start := by simp [zf]
      hz_first_hit := fun t ht => sub_pos.mpr
        ((mul_lt_mul_of_pos_left (ht.2.trans_le hh_le) m.hzDotMax).trans_eq
          (mul_div_cancel₀ _ m.hzDotMax.ne'))
      hz_rate := Eventually.of_forall fun t =>
        ⟨(hderiv t).deriv.symm ▸ hderiv t, (hderiv t).deriv ▸ Or.inr rfl⟩
      hz_exit := Eventually.of_forall fun t _ _ => (hderiv t).deriv
      g := g, hg_meas := hg_meas
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        have h := hg_feas t ht; have hr := hz_range t ht
        rwa [max_eq_right hr.1, min_eq_right hr.2] at h }
  exact ⟨arc, fun _ => rfl⟩

/-- Feasibility of the complete no-hold ascent policy `u = -ż_max` from arbitrary `z0 ∈ [0, Z_max]`
(`sec:online-dpp`, `main.tex:2346`). -/
theorem exists_noHold_onlineControl [Finite G] [MeasurableSpace G] (m : DecompressionModel G)
    {z0 : ℝ} (hz0 : z0 ∈ Set.Icc 0 m.zMax) :
    ∃ c : OnlineControl m z0, c.horizon = z0 / m.zDotMax ∧ ∀ t, c.z t = z0 - m.zDotMax * t := by
  obtain ⟨arc, harc⟩ := exists_noHold_onlineArc m hz0.2 (div_nonneg hz0.1 m.hzDotMax.le) le_rfl
  let c : OnlineControl m z0 :=
    { horizon := z0 / m.zDotMax, hhorizon := arc.hh_nonneg, z := arc.z, hz_ac := arc.hz_ac
      hz_range := arc.hz_range, hz_start := arc.hz_start
      hz_end := by rw [harc, mul_div_cancel₀ _ m.hzDotMax.ne', sub_self]
      hz_first_hit := arc.hz_first_hit, hz_rate := arc.hz_rate, hz_exit := arc.hz_exit
      g := arc.g, hg_meas := arc.hg_meas, hg_feas := arc.hg_feas }
  exact ⟨c, rfl, harc⟩

/-- Witness control at the surface `z₀ = 0` with zero horizon (requiring no finiteness on `G`). -/
theorem exists_onlineControl_zero [MeasurableSpace G] (m : DecompressionModel G) :
    Nonempty (OnlineControl m 0) := by
  have hres : ∀ {Q : ℝ → Prop}, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 0), Q t := fun {Q} => by
    simp [Set.Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ))]
  let c : OnlineControl m 0 :=
    { horizon := 0, hhorizon := le_rfl, z := fun _ => 0
      hz_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hz_range := fun _ _ => ⟨le_rfl, m.hzMax⟩, hz_start := rfl, hz_end := rfl
      hz_first_hit := fun _ ht => absurd ht.2 (not_lt_of_ge ht.1), hz_rate := hres, hz_exit := hres
      g := fun _ => (m.exists_feasibleGas ⟨le_rfl, m.hzMax⟩).choose
      hg_meas := measurable_const, hg_feas := hres }
  exact ⟨c⟩

/-! ## Online Value Function, Box Constants (`eq:defs`, `eq:ell-bar`), and Bounds -/

section BoxConstants
variable (m : DecompressionModel G)

/-- Online scalarized value function `V_λ(z, P)` (`eq:V-def`). -/
noncomputable def onlineValue [MeasurableSpace G] (lam z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  sInf {v : ℝ | ∃ c : OnlineControl m z, c.cost lam P = v}
/-- Definitional equality for `onlineValue`. -/
theorem onlineValue_def [MeasurableSpace G] (lam z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    onlineValue m lam z P = sInf {v : ℝ | ∃ c : OnlineControl m z, c.cost lam P = v} := by rfl

/-- Maximum inert gas fraction `F_I^max = max_{g ∈ G} F_I(g)` (`eq:defs`). -/
noncomputable def fIMax [Finite G] : ℝ := Set.finite_univ.toFinset.sup'
  (Set.finite_univ.toFinset_nonempty.mpr (@Set.univ_nonempty G m.nonempty_of_model)) m.inertFrac
/-- Definitional equality for `fIMax`. -/
theorem fIMax_def [Finite G] : fIMax m = Set.finite_univ.toFinset.sup'
    (Set.finite_univ.toFinset_nonempty.mpr (@Set.univ_nonempty G m.nonempty_of_model))
    m.inertFrac := by rfl
/-- Upper bound on each gas inert fraction by `fIMax`. -/
theorem inertFrac_le_fIMax [Finite G] (g : G) : m.inertFrac g ≤ fIMax m :=
  Finset.le_sup' m.inertFrac (Set.finite_univ.mem_toFinset.mpr (Set.mem_univ g))
/-- Nonnegativity of `fIMax`. -/
theorem fIMax_nonneg [Finite G] : 0 ≤ fIMax m :=
  let g0 : G := m.nonempty_of_model.some; (m.inertFrac_nonneg g0).trans (inertFrac_le_fIMax m g0)
/-- Upper bound `fIMax m ≤ 1`. -/
theorem fIMax_le_one [Finite G] : fIMax m ≤ 1 := Finset.sup'_le _ _ fun g _ => m.inertFrac_le_one g

/-- Minimum compartment relaxation rate `k_min = min_i k_i` (`eq:defs`). -/
noncomputable def kMin [NeZero m.n] : ℝ := Finset.univ.inf' Finset.univ_nonempty m.rateConst
/-- Definitional equality for `kMin`. -/
theorem kMin_def [NeZero m.n] :
    kMin m = Finset.univ.inf' Finset.univ_nonempty m.rateConst := by rfl
/-- Lower bound on each compartment rate by `kMin`. -/
theorem kMin_le_rateConst [NeZero m.n] (i : Fin m.n) : kMin m ≤ m.rateConst i :=
  Finset.inf'_le m.rateConst (Finset.mem_univ i)
/-- Strict positivity of `kMin`. -/
theorem kMin_pos [NeZero m.n] : 0 < kMin m :=
  (Finset.lt_inf'_iff _).mpr fun i _ => m.rateConst_pos i

/-- Maximum compartment relaxation rate `k_max = max_i k_i` (`eq:defs`). -/
noncomputable def kMax [NeZero m.n] : ℝ := Finset.univ.sup' Finset.univ_nonempty m.rateConst
/-- Definitional equality for `kMax`. -/
theorem kMax_def [NeZero m.n] :
    kMax m = Finset.univ.sup' Finset.univ_nonempty m.rateConst := by rfl
/-- Upper bound on each compartment rate by `kMax`. -/
theorem rateConst_le_kMax [NeZero m.n] (i : Fin m.n) : m.rateConst i ≤ kMax m :=
  Finset.le_sup' m.rateConst (Finset.mem_univ i)
/-- Strict positivity of `kMax`. -/
theorem kMax_pos [NeZero m.n] : 0 < kMax m :=
  (m.rateConst_pos ⟨0, NeZero.pos m.n⟩).trans_le (rateConst_le_kMax m ⟨0, NeZero.pos m.n⟩)
/-- Ordering `kMin m ≤ kMax m`. -/
theorem kMin_le_kMax [NeZero m.n] : kMin m ≤ kMax m :=
  (kMin_le_rateConst m ⟨0, NeZero.pos m.n⟩).trans (rateConst_le_kMax m ⟨0, NeZero.pos m.n⟩)

/-- Minimum compartment ceiling `M_min = min_i (a_i + b_i P_surf)` (`eq:defs`). -/
noncomputable def mMin [NeZero m.n] : ℝ := Finset.univ.inf' Finset.univ_nonempty (m.ceiling · 0)
/-- Definitional equality for `mMin`. -/
theorem mMin_def [NeZero m.n] :
    mMin m = Finset.univ.inf' Finset.univ_nonempty (m.ceiling · 0) := by rfl
/-- Explicit surface formula `M_min = min_i (a_i + b_i P_surf)`. -/
theorem mMin_eq_a_add_b_pSurf [NeZero m.n] :
    mMin m = Finset.univ.inf' Finset.univ_nonempty fun i => m.a i + m.b i * m.pSurf := by
  rw [mMin_def]; congr 1; ext i; change m.a i + m.b i * (m.pSurf + m.gamma * 0) = _; ring
/-- Strict positivity of `mMin`. -/
theorem mMin_pos [NeZero m.n] : 0 < mMin m :=
  (Finset.lt_inf'_iff _).mpr fun i _ => m.ceiling_pos i le_rfl
/-- Lower bound on every ceiling at depth `z ≥ 0` by `mMin`. -/
theorem mMin_le_ceiling [NeZero m.n] (i : Fin m.n) {z : ℝ} (hz : 0 ≤ z) : mMin m ≤ m.ceiling i z :=
  (Finset.inf'_le (m.ceiling · 0) (Finset.mem_univ i)).trans (m.ceiling_mono i hz)

/-- Enlarged compact pressure box bound `P̄ = max(P_bd, F_I^max (P_surf + γ Z_max))`
(`sec:online-dpp`). -/
noncomputable def pBarOnBox [Finite G] (pBd : ℝ) : ℝ :=
  max pBd (fIMax m * (m.pSurf + m.gamma * m.zMax))
/-- Definitional equality for `pBarOnBox`. -/
theorem pBarOnBox_def [Finite G] (pBd : ℝ) :
    pBarOnBox m pBd = max pBd (fIMax m * (m.pSurf + m.gamma * m.zMax)) := by rfl
/-- Nonnegativity of `pBarOnBox`. -/
theorem pBarOnBox_nonneg [Finite G] (pBd : ℝ) : 0 ≤ pBarOnBox m pBd :=
  pBarOnBox_def m pBd ▸ (mul_nonneg (fIMax_nonneg m) (m.ambientPressure_pos m.hzMax).le).trans
    (le_max_right _ _)
/-- Box enlargement inequality `pBd ≤ pBarOnBox m pBd`. -/
theorem le_pBarOnBox [Finite G] (pBd : ℝ) : pBd ≤ pBarOnBox m pBd :=
  pBarOnBox_def m pBd ▸ le_max_left _ _
/-- Inspired inert pressure on `[0, Z_max]` is bounded above by `pBarOnBox`. -/
theorem inspiredInert_le_pBarOnBox [Finite G] (pBd : ℝ) (g : G) {z : ℝ} (hz0 : 0 ≤ z)
    (hzM : z ≤ m.zMax) : m.inspiredInert g z ≤ pBarOnBox m pBd :=
  pBarOnBox_def m pBd ▸ (mul_le_mul (inertFrac_le_fIMax m g) (by
    have := m.ambientPressure_mono hzM; change m.ambientPressure z - m.w ≤ m.ambientPressure m.zMax
    linarith [m.hw_pos]) (m.ambientPressure_sub_w_pos hz0).le (fIMax_nonneg m)).trans
    (le_max_right _ _)

/-- Uniform normalized oversaturation bound `S̄ = max 0 (P̄ / M_min - 1)` (`sec:online-dpp`). -/
noncomputable def sBarOnBox [Finite G] [NeZero m.n] (pBd : ℝ) : ℝ :=
  max 0 (pBarOnBox m pBd / mMin m - 1)
/-- Definitional equality for `sBarOnBox`. -/
theorem sBarOnBox_def [Finite G] [NeZero m.n] (pBd : ℝ) :
    sBarOnBox m pBd = max 0 (pBarOnBox m pBd / mMin m - 1) := by rfl
/-- Nonnegativity of `sBarOnBox`. -/
theorem sBarOnBox_nonneg [Finite G] [NeZero m.n] (pBd : ℝ) : 0 ≤ sBarOnBox m pBd :=
  sBarOnBox_def m pBd ▸ le_max_left _ _
/-- Normalized oversaturation on `[0, P̄]^n` at depth `z ≥ 0` is bounded above by `sBarOnBox`. -/
theorem normOversat_le_sBarOnBox [Finite G] [NeZero m.n] (pBd : ℝ) (i : Fin m.n) {z : ℝ}
    (hz : 0 ≤ z) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) :
    m.normOversat i z (P i) ≤ sBarOnBox m pBd := by
  rw [ODE.mem_boxCube_iff] at hP; rw [sBarOnBox_def]; refine max_le_max_left 0 ?_
  have hM := m.ceiling_pos i hz
  have h1 : (P i - m.ceiling i z) / m.ceiling i z = P i / m.ceiling i z - 1 := by
    rw [sub_div, div_self hM.ne']
  have h2 : P i / m.ceiling i z ≤ pBarOnBox m pBd / mMin m :=
    (div_le_div_of_nonneg_right (hP i).2 hM.le).trans
      (div_le_div_of_nonneg_left (pBarOnBox_nonneg m pBd) (mMin_pos m) (mMin_le_ceiling m i hz))
  linarith

/-- Uniform running stage-cost bound `ℓ̄ = 1 + λ ∑_i φ_i(S̄)` (`eq:ell-bar`). -/
noncomputable def ellBarOnBox [Finite G] [NeZero m.n] (lam pBd : ℝ) : ℝ :=
  1 + lam * ∑ i : Fin m.n, m.phi i (sBarOnBox m pBd)
/-- Definitional equality for `ellBarOnBox`. -/
theorem ellBarOnBox_def [Finite G] [NeZero m.n] (lam pBd : ℝ) :
    ellBarOnBox m lam pBd = 1 + lam * ∑ i : Fin m.n, m.phi i (sBarOnBox m pBd) := by rfl
/-- Lower bound `1 ≤ ellBarOnBox` when `0 ≤ λ`. -/
theorem one_le_ellBarOnBox [Finite G] [NeZero m.n] {lam : ℝ} (hlam : 0 ≤ lam) (pBd : ℝ) :
    1 ≤ ellBarOnBox m lam pBd :=
  ellBarOnBox_def m lam pBd ▸ le_add_of_nonneg_right (mul_nonneg hlam
    (Finset.sum_nonneg fun i _ => m.hphi_nonneg i _ (sBarOnBox_nonneg m pBd)))
/-- Nonnegativity of `ellBarOnBox` when `0 ≤ λ`. -/
theorem ellBarOnBox_nonneg [Finite G] [NeZero m.n] {lam : ℝ} (hlam : 0 ≤ lam) (pBd : ℝ) :
    0 ≤ ellBarOnBox m lam pBd := zero_le_one.trans (one_le_ellBarOnBox m hlam pBd)
/-- Uniform upper bound `ℓ(z, P, g) ≤ ℓ̄` for `z ≥ 0` and `P ∈ [0, P̄]^n`. -/
theorem onlineStageCost_le_ellBarOnBox [Finite G] [NeZero m.n] {lam : ℝ} (hlam : 0 ≤ lam)
    (pBd : ℝ) {z : ℝ} (hz : 0 ≤ z) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) (g : G) :
    onlineStageCost m lam z P g ≤ ellBarOnBox m lam pBd := by
  rw [onlineStageCost_apply, ellBarOnBox_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    m.hphi_mono i (m.normOversat_nonneg i z (P i)) (sBarOnBox_nonneg m pBd)
      (normOversat_le_sBarOnBox m pBd i hz hP)) hlam)

/-- Maximum terminal risk `Ψ̄ = max_{P ∈ [0, P̄]^n} Ψ(P)` (`eq:ell-bar`). -/
noncomputable def psiBarOnBox [Finite G] (pBd : ℝ) : ℝ :=
  sSup (m.psi '' ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
/-- Definitional equality for `psiBarOnBox`. -/
theorem psiBarOnBox_def [Finite G] (pBd : ℝ) :
    psiBarOnBox m pBd = sSup (m.psi '' ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) := by rfl
/-- Attainment of `psiBarOnBox` at the upper corner `(P̄, ..., P̄)`. -/
theorem psiBarOnBox_eq_psi_const [Finite G] (pBd : ℝ) :
    psiBarOnBox m pBd = m.psi (WithLp.toLp 2 (fun _ : Fin m.n => pBarOnBox m pBd)) := by
  let Ptop : EuclideanSpace ℝ (Fin m.n) := WithLp.toLp 2 (fun _ : Fin m.n => pBarOnBox m pBd)
  have hPtop : Ptop ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    ODE.mem_boxCube_iff.mpr fun _ => ⟨pBarOnBox_nonneg m pBd, le_rfl⟩
  have hle : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd), m.psi P ≤ m.psi Ptop := fun P hP =>
    m.hpsi_mono P Ptop (fun i => (ODE.mem_boxCube_iff.mp hP i).1)
      fun i => (ODE.mem_boxCube_iff.mp hP i).2
  rw [psiBarOnBox_def]
  exact le_antisymm (csSup_le ⟨_, Ptop, hPtop, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hle P hP))
    (le_csSup ⟨m.psi Ptop, by rintro _ ⟨P, hP, rfl⟩; exact hle P hP⟩ ⟨Ptop, hPtop, rfl⟩)
/-- Nonnegativity of `psiBarOnBox`. -/
theorem psiBarOnBox_nonneg [Finite G] (pBd : ℝ) : 0 ≤ psiBarOnBox m pBd :=
  (psiBarOnBox_eq_psi_const m pBd).symm ▸ m.hpsi_nonneg _ (fun _ => pBarOnBox_nonneg m pBd)
/-- Uniform upper bound `Ψ(P) ≤ Ψ̄` on `[0, P̄]^n`. -/
theorem le_psiBarOnBox [Finite G] (pBd : ℝ) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) : m.psi P ≤ psiBarOnBox m pBd :=
  (psiBarOnBox_eq_psi_const m pBd).symm ▸ m.hpsi_mono P _
    (fun i => (ODE.mem_boxCube_iff.mp hP i).1) fun i => (ODE.mem_boxCube_iff.mp hP i).2

/-- Direct no-hold transit duration `T_nd(z) = z / ż_max` (`eq:ell-bar`). -/
noncomputable def tNd (z : ℝ) : ℝ := z / m.zDotMax
/-- Definitional equality for `tNd`. -/
theorem tNd_def (z : ℝ) : tNd m z = z / m.zDotMax := by rfl
/-- Nonnegativity of `tNd` for `0 ≤ z`. -/
theorem tNd_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tNd m z :=
  tNd_def m z ▸ div_nonneg hz m.hzDotMax.le
/-- Monotonicity of `tNd` in depth `z`. -/
theorem tNd_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) : tNd m z₁ ≤ tNd m z₂ :=
  tNd_def m z₁ ▸ tNd_def m z₂ ▸ div_le_div_of_nonneg_right hz m.hzDotMax.le

/-- Uniform upper value bound `T_hor = ℓ̄ (Z_max / ż_max) + λ Ψ̄` (`eq:ell-bar`). -/
noncomputable def tHorOnBox [Finite G] [NeZero m.n] (lam pBd : ℝ) : ℝ :=
  ellBarOnBox m lam pBd * (m.zMax / m.zDotMax) + lam * psiBarOnBox m pBd
/-- Definitional equality for `tHorOnBox`. -/
theorem tHorOnBox_def [Finite G] [NeZero m.n] (lam pBd : ℝ) : tHorOnBox m lam pBd =
    ellBarOnBox m lam pBd * (m.zMax / m.zDotMax) + lam * psiBarOnBox m pBd := by rfl
/-- Nonnegativity of `tHorOnBox` for `0 ≤ λ`. -/
theorem tHorOnBox_nonneg [Finite G] [NeZero m.n] {lam : ℝ} (hlam : 0 ≤ lam) (pBd : ℝ) :
    0 ≤ tHorOnBox m lam pBd :=
  tHorOnBox_def m lam pBd ▸ add_nonneg (mul_nonneg (ellBarOnBox_nonneg m hlam pBd)
    (div_nonneg m.hzMax m.hzDotMax.le)) (mul_nonneg hlam (psiBarOnBox_nonneg m pBd))
/-- Box containment `[0, P_bd]^n ⊆ [0, P̄]^n`. -/
theorem boxCube_subset_pBarOnBox [Finite G] (pBd : ℝ) :
    ODE.boxCube (Fin m.n) 0 pBd ⊆ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) := fun _ hP => by
  rw [ODE.mem_boxCube_iff] at hP ⊢; exact fun i => ⟨(hP i).1, (hP i).2.trans (le_pBarOnBox m pBd)⟩
/-- Box upper comparison `ℓ̄ T_nd(z) + λ Ψ̄ ≤ T_hor` for `z ≤ Z_max`. -/
theorem ellBar_tNd_le_tHor [Finite G] [NeZero m.n] {lam z pBd : ℝ} (hlam : 0 ≤ lam)
    (hzM : z ≤ m.zMax) :
    ellBarOnBox m lam pBd * tNd m z + lam * psiBarOnBox m pBd ≤ tHorOnBox m lam pBd :=
  tHorOnBox_def m lam pBd ▸ add_le_add (mul_le_mul_of_nonneg_left
    ((tNd_mono m hzM).trans_eq (tNd_def m m.zMax)) (ellBarOnBox_nonneg m hlam pBd)) le_rfl

end BoxConstants

private lemma continuationFlow_box_mem [Finite G] {m : DecompressionModel G} (pBd : ℝ)
    {z : ℝ → ℝ} {g : ℝ → G} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hz_range : ∀ s ∈ Set.Icc 0 T, z s ∈ Set.Icc 0 m.zMax)
    (hq : IntervalIntegrable (fun s => m.inspiredInert (g s) (z s)) volume 0 T)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) :
    m.continuationFlow (fun s => m.inspiredInert (g s) (z s)) t P ∈
      ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) := by
  rw [ODE.mem_boxCube_iff]; intro i
  have hq_bnd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      m.inspiredInert (g s) (z s) ∈ Set.Icc 0 (pBarOnBox m pBd) :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      ⟨m.inspiredInert_nonneg _ (hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1,
       inspiredInert_le_pBarOnBox m pBd _ (hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1
         (hz_range s ⟨hs.1, hs.2.trans ht.2⟩).2⟩
  exact ⟨tissueCoord_nonneg ht.1 (m.rateConst_pos i).le (ODE.mem_boxCube_iff.mp hP i).1
    (hq_bnd.mono fun _ h => h.1), by
    simpa [tissueCoord_const] using tissueCoord_mono ht.1 (m.rateConst_pos i).le
      (intervalIntegrable_subIcc hq le_rfl ht.1 ht.2) intervalIntegrable_const
      (ODE.mem_boxCube_iff.mp hP i).2 (hq_bnd.mono fun _ h => h.2)⟩

section BoxInvarianceAndBounds
variable [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Forward box invariance along any `OnlineArc` starting in `[0, P̄]^n` (`sec:online-dpp`). -/
theorem onlineArc_tissueState_mem_box {m : DecompressionModel G} {z0 h : ℝ}
    (arc : OnlineArc m z0 h) (pBd : ℝ) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    arc.tissueState P t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
  arc.tissueState_def P t ▸
    continuationFlow_box_mem pBd ht arc.hz_range arc.drivingInput_intervalIntegrable hP
/-- Forward box invariance along any `OnlineArc` starting in `[0, P_bd]^n`. -/
theorem onlineArc_tissueState_mem_box_of_bd {m : DecompressionModel G} {z0 h : ℝ}
    (arc : OnlineArc m z0 h) (pBd : ℝ) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    arc.tissueState P t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
  onlineArc_tissueState_mem_box arc pBd (boxCube_subset_pBarOnBox m pBd hP) ht
/-- Forward box invariance along any `OnlineControl` starting in `[0, P̄]^n` (`sec:online-dpp`). -/
theorem onlineControl_tissueState_mem_box {m : DecompressionModel G} {z0 : ℝ}
    (c : OnlineControl m z0) (pBd : ℝ) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) {t : ℝ} (ht : t ∈ Set.Icc 0 c.horizon) :
    c.tissueState P t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
  c.tissueState_def P t ▸
    continuationFlow_box_mem pBd ht c.hz_range c.drivingInput_intervalIntegrable hP
/-- Forward box invariance along any `OnlineControl` starting in `[0, P_bd]^n`. -/
theorem onlineControl_tissueState_mem_box_of_bd {m : DecompressionModel G} {z0 : ℝ}
    (c : OnlineControl m z0) (pBd : ℝ) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) {t : ℝ} (ht : t ∈ Set.Icc 0 c.horizon) :
    c.tissueState P t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
  onlineControl_tissueState_mem_box c pBd (boxCube_subset_pBarOnBox m pBd hP) ht

end BoxInvarianceAndBounds

/-- Any admissible `OnlineControl m z` upper-bounds `onlineValue m lam z P`. -/
theorem onlineValue_le_cost [MeasurableSpace G] {m : DecompressionModel G} {lam z : ℝ}
    (hlam : 0 ≤ lam) {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n))
    (c : OnlineControl m z) : onlineValue m lam z P ≤ c.cost lam P :=
  onlineValue_def m lam z P ▸ csInf_le ⟨0, fun _ ⟨c', hc'⟩ => hc' ▸ c'.cost_nonneg hlam hP⟩ ⟨c, rfl⟩
/-- Existence of an `ε`-optimal complete `OnlineControl m z` (`eq:V-def`). -/
theorem exists_onlineControl_eps_optimal [Finite G] [MeasurableSpace G] (m : DecompressionModel G)
    {lam z ε : ℝ} (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) (hε : 0 < ε) :
    ∃ c : OnlineControl m z, c.cost lam P ≤ onlineValue m lam z P + ε := by
  obtain ⟨c0, _⟩ := exists_noHold_onlineControl m ⟨hz0, hzM⟩
  have hbdd : BddBelow {v : ℝ | ∃ c : OnlineControl m z, c.cost lam P = v} :=
    ⟨0, fun _ ⟨c, hc⟩ => hc ▸ c.cost_nonneg hlam hP⟩
  rw [onlineValue_def]
  obtain ⟨_, ⟨c, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd ⟨_, c0, rfl⟩).mp (lt_add_of_pos_right _ hε)
  exact ⟨c, hlt.le⟩

section ValueBounds
variable [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Lower bound `T_nd(z) = z / ż_max ≤ V_λ(z, P)` (`sec:online-dpp`). -/
theorem transit_le_onlineValue (m : DecompressionModel G) {lam z : ℝ} (hlam : 0 ≤ lam)
    (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) : tNd m z ≤ onlineValue m lam z P := by
  obtain ⟨c0, _⟩ := exists_noHold_onlineControl m ⟨hz0, hzM⟩; rw [onlineValue_def, tNd_def]
  exact le_csInf ⟨_, c0, rfl⟩ fun _ ⟨c, hc⟩ => hc ▸ c.z0_div_zDotMax_le_cost hlam hP
/-- Nonnegativity of `onlineValue m lam z P` on `[0, Z_max] × ℝ_+^n` for `0 ≤ λ`. -/
theorem onlineValue_nonneg (m : DecompressionModel G) {lam z : ℝ} (hlam : 0 ≤ lam) (hz0 : 0 ≤ z)
    (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    0 ≤ onlineValue m lam z P := (tNd_nonneg m hz0).trans (transit_le_onlineValue m hlam hz0 hzM hP)

/-- Upper bound `V_λ(z, P) ≤ ℓ̄ T_nd(z) + λ Ψ̄` via the no-hold ascent policy (`eq:ell-bar`). -/
theorem onlineValue_le_ellBar_tNd (m : DecompressionModel G) [NeZero m.n] {lam z pBd : ℝ}
    (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) :
    onlineValue m lam z P ≤ ellBarOnBox m lam pBd * tNd m z + lam * psiBarOnBox m pBd := by
  obtain ⟨c0, hc0_hor, _⟩ := exists_noHold_onlineControl m ⟨hz0, hzM⟩
  refine (onlineValue_le_cost hlam (fun i => (ODE.mem_boxCube_iff.mp hP i).1) c0).trans ?_
  rw [OnlineControl.cost_apply]
  have hint_le : ∫ t in (0 : ℝ)..c0.horizon,
      onlineStageCost m lam (c0.z t) (c0.tissueState P t) (c0.g t) ≤
      ellBarOnBox m lam pBd * tNd m z := by
    simpa [hc0_hor, tNd_def, mul_comm] using intervalIntegral.integral_mono_on c0.hhorizon
      (c0.stageCost_intervalIntegrable lam P) intervalIntegrable_const fun t ht =>
      onlineStageCost_le_ellBarOnBox m hlam pBd (c0.hz_range t ht).1
        (onlineControl_tissueState_mem_box c0 pBd hP ht) (c0.g t)
  have hpsi_le := mul_le_mul_of_nonneg_left (le_psiBarOnBox m pBd
    (onlineControl_tissueState_mem_box c0 pBd hP (Set.right_mem_Icc.mpr c0.hhorizon))) hlam
  linarith
/-- Uniform value bound `V_λ(z, P) ≤ T_hor` on `[0, Z_max] × [0, P̄]^n` (`eq:ell-bar`). -/
theorem onlineValue_le_tHor (m : DecompressionModel G) [NeZero m.n] {lam z pBd : ℝ}
    (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) :
    onlineValue m lam z P ≤ tHorOnBox m lam pBd :=
  (onlineValue_le_ellBar_tNd m hlam hz0 hzM hP).trans (ellBar_tNd_le_tHor m hlam hzM)
/-- Uniform value bound `V_λ(z, P) ≤ T_hor` on `[0, Z_max] × [0, P_bd]^n` (`eq:ell-bar`). -/
theorem onlineValue_le_tHor_of_bd (m : DecompressionModel G) [NeZero m.n] {lam z pBd : ℝ}
    (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) : onlineValue m lam z P ≤ tHorOnBox m lam pBd :=
  onlineValue_le_tHor m hlam hz0 hzM (boxCube_subset_pBarOnBox m pBd hP)
/-- Every `δ`-optimal control satisfies `c.horizon ≤ T_hor + δ` (`main.tex:2378`). -/
theorem OnlineControl.horizon_le_tHor_of_le {m : DecompressionModel G} [NeZero m.n]
    {z lam pBd δ : ℝ} (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (c : OnlineControl m z) (hc : c.cost lam P ≤ onlineValue m lam z P + δ) :
    c.horizon ≤ tHorOnBox m lam pBd + δ :=
  (c.horizon_le_cost hlam fun i => (ODE.mem_boxCube_iff.mp hP i).1).trans <|
    hc.trans (add_le_add (onlineValue_le_tHor m hlam hz0 hzM hP) le_rfl)
/-- Every exact optimal control satisfies `c.horizon ≤ T_hor` (`main.tex:2378`). -/
theorem OnlineControl.horizon_le_tHor_of_eq {m : DecompressionModel G} [NeZero m.n] {z lam pBd : ℝ}
    (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) (c : OnlineControl m z)
    (hc : c.cost lam P = onlineValue m lam z P) : c.horizon ≤ tHorOnBox m lam pBd := by
  simpa using c.horizon_le_tHor_of_le hlam hz0 hzM hP (δ := 0) (by linarith)

end ValueBounds

/-- Terminal boundary identity `V_λ(0, P) = λ Ψ(P)` (`sec:online-dpp`, `main.tex:2382`). -/
theorem onlineValue_zero [MeasurableSpace G] (m : DecompressionModel G) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : onlineValue m lam 0 P = lam * m.psi P := by
  obtain ⟨c0⟩ := exists_onlineControl_zero m
  have heq : ∀ c : OnlineControl m 0, c.cost lam P = lam * m.psi P := fun c => by
    rw [OnlineControl.cost_apply, c.horizon_eq_zero_iff.mpr rfl,
      intervalIntegral.integral_same, zero_add, c.tissueState_zero]
  rw [onlineValue_def]
  exact le_antisymm (csInf_le ⟨lam * m.psi P, fun _ ⟨c, hc⟩ => (hc ▸ heq c).ge⟩ ⟨c0, heq c0⟩)
    (le_csInf ⟨_, c0, rfl⟩ fun _ ⟨c, hc⟩ => (hc ▸ heq c).ge)

/-! ## Truncation, Concatenation, and Dynamic Programming Principle (`thm:dpp`) -/

section TruncationAndConcat
variable [MeasurableSpace G] {m : DecompressionModel G}

private lemma ae_add_left_Icc {h T : ℝ} (hh : 0 ≤ h) {Q : ℝ → Prop}
    (hQ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Q t) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T - h)), Q (h + s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hQ ⊢
  exact ((measurePreserving_add_left volume h).quasiMeasurePreserving.ae hQ).mono fun s hs hm =>
    hs ⟨by linarith [hh, hm.1], by linarith [hm.2]⟩
private lemma ae_sub_right_Icc {h T : ℝ} {Q : ℝ → Prop}
    (hQ : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), Q s) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 (h + T)), h < t → Q (t - h) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hQ ⊢
  exact ((measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hQ).mono
    fun t ht hm hg => ht ⟨sub_nonneg.mpr hg.le, by linarith [hm.2]⟩
private lemma ae_left_Icc {h T : ℝ} {Q : ℝ → Prop}
    (hQ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 h), Q t) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 (h + T)), t < h → Q t := by
  rw [ae_restrict_iff' measurableSet_Icc] at hQ ⊢
  exact hQ.mono fun t ht hm hlt => ht ⟨hm.1, hlt.le⟩
private lemma hasDerivAt_comp_add_left {f : ℝ → ℝ} {d h s : ℝ} (hf : HasDerivAt f d (h + s)) :
    HasDerivAt (fun u => f (h + u)) d s := by
  convert (hf.comp s ((hasDerivAt_id' s).const_add h)).congr_deriv (mul_one d); rfl
private lemma hasDerivAt_comp_sub_right {f : ℝ → ℝ} {d h t : ℝ} (hf : HasDerivAt f d (t - h)) :
    HasDerivAt (fun u => f (u - h)) d t := by
  convert (hf.comp t ((hasDerivAt_id' t).sub_const h)).congr_deriv (mul_one d); rfl
private lemma concat_ev_left (z₁ z₂ : ℝ → ℝ) {h t : ℝ} (hlt : t < h) :
    (fun u => if u ≤ h then z₁ u else z₂ (u - h)) =ᶠ[𝓝 t] z₁ :=
  Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hu =>
    ite_eq_left_iff.mpr fun hn => absurd (le_of_lt hu) hn
private lemma concat_ev_right (z₁ z₂ : ℝ → ℝ) {h t : ℝ} (hgt : h < t) :
    (fun u => if u ≤ h then z₁ u else z₂ (u - h)) =ᶠ[𝓝 t] fun u => z₂ (u - h) :=
  Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hu =>
    ite_eq_right_iff.mpr fun hle => absurd hle (not_le_of_gt hu)
private lemma integral_split_shift {f : ℝ → ℝ} {h T : ℝ} (hh : 0 ≤ h) (hc : h ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    ∫ t in (0 : ℝ)..T, f t = (∫ t in (0 : ℝ)..h, f t) + ∫ s in (0 : ℝ)..(T - h), f (h + s) := by
  have hs := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subIcc hf le_rfl hh hc) (intervalIntegrable_subIcc hf hh hc le_rfl)).symm
  have hc2 := intervalIntegral.integral_comp_add_left f h (a := (0 : ℝ)) (b := T - h)
  simp only [add_zero, add_sub_cancel] at hc2; rw [hs, ← hc2]

/-- Prefix truncation `c.toArc h hh hc` of a complete control `c` on `[0, h]`. -/
def OnlineControl.toArc {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) : OnlineArc m z0 h where
  hh_nonneg := hh; z := c.z; hz_start := c.hz_start; g := c.g; hg_meas := c.hg_meas
  hz_ac := c.hz_ac.mono
    (Set.uIcc_of_le hh ▸ Set.uIcc_of_le c.hhorizon ▸ Set.Icc_subset_Icc_right hc)
  hz_range := fun t ht => c.hz_range t ⟨ht.1, ht.2.trans hc⟩
  hz_first_hit := fun t ht => c.hz_first_hit t ⟨ht.1, lt_of_lt_of_le ht.2 hc⟩
  hz_rate := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hc) c.hz_rate
  hz_exit := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hc) c.hz_exit
  hg_feas := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hc) c.hg_feas
/-- Depth trajectory of `c.toArc`. -/
@[simp] theorem OnlineControl.toArc_z {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) : (c.toArc h hh hc).z = c.z := by rfl
/-- Gas control of `c.toArc`. -/
@[simp] theorem OnlineControl.toArc_g {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) : (c.toArc h hh hc).g = c.g := by rfl
/-- Inspired inert pressure of `c.toArc`. -/
@[simp] theorem OnlineControl.toArc_drivingInput {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ)
    (hh : 0 ≤ h) (hc : h ≤ c.horizon) : (c.toArc h hh hc).drivingInput = c.drivingInput := by rfl
/-- Tissue state along `c.toArc`. -/
@[simp] theorem OnlineControl.toArc_tissueState {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ)
    (hh : 0 ≤ h) (hc : h ≤ c.horizon) (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    (c.toArc h hh hc).tissueState P t = c.tissueState P t := by rfl

/-- Suffix tail `c.tail h hh hc` of a complete control `c`, shifted to `[0, c.horizon - h]`
and starting at `c.z h`. -/
def OnlineControl.tail {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) : OnlineControl m (c.z h) where
  horizon := c.horizon - h; hhorizon := sub_nonneg.mpr hc; z := fun s => c.z (h + s)
  hz_ac := by
    have hlip : LipschitzOnWith m.zDotMax.toNNReal (fun s => c.z (h + s))
        (Set.uIcc 0 (c.horizon - h)) := by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hc), lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
      simpa [Real.dist_eq, add_sub_add_left_eq_sub] using c.z_lipschitzOnWith.dist_le_mul
        (h + s₁) ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        (h + s₂) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    exact hlip.absolutelyContinuousOnInterval
  hz_range := fun s hs => c.hz_range (h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  hz_start := by simp
  hz_end := by simpa [add_sub_cancel] using c.hz_end
  hz_first_hit := fun s hs => c.hz_first_hit (h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  hz_rate := (ae_add_left_Icc hh c.hz_rate).mono fun s ⟨hd, hm⟩ =>
    let hd' := hasDerivAt_comp_add_left hd; ⟨hd'.deriv.symm ▸ hd', hd'.deriv ▸ hm⟩
  hz_exit := by
    filter_upwards [ae_add_left_Icc hh c.hz_rate, ae_add_left_Icc hh c.hz_exit] with s h1 h2 p l
    rw [(hasDerivAt_comp_add_left h1.1).deriv]; exact h2 p l
  g := fun s => c.g (h + s); hg_meas := c.hg_meas.comp (measurable_const.add measurable_id)
  hg_feas := ae_add_left_Icc hh c.hg_feas
/-- Horizon of `c.tail`. -/
@[simp] theorem OnlineControl.tail_horizon {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) : (c.tail h hh hc).horizon = c.horizon - h := by rfl
/-- Depth trajectory of `c.tail`. -/
@[simp] theorem OnlineControl.tail_z {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) (s : ℝ) : (c.tail h hh hc).z s = c.z (h + s) := by rfl
/-- Gas control of `c.tail`. -/
@[simp] theorem OnlineControl.tail_g {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) (s : ℝ) : (c.tail h hh hc).g s = c.g (h + s) := by rfl
/-- Inspired inert pressure of `c.tail`. -/
theorem OnlineControl.tail_drivingInput {z0 : ℝ} (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) (s : ℝ) : (c.tail h hh hc).drivingInput s = c.drivingInput (h + s) := by
  simp [OnlineControl.drivingInput_apply]

/-- Semigroup shift for `OnlineControl.tail.tissueState`. -/
theorem OnlineControl.tail_tissueState [Finite G] [MeasurableSingletonClass G] {z0 : ℝ}
    (c : OnlineControl m z0) (h : ℝ) (hh : 0 ≤ h) (hc : h ≤ c.horizon)
    (P : EuclideanSpace ℝ (Fin m.n)) {s : ℝ} (hs : s ∈ Set.Icc 0 (c.horizon - h)) :
    (c.tail h hh hc).tissueState (c.tissueState P h) s = c.tissueState P (h + s) := by
  have hi := c.drivingInput_intervalIntegrable
  rw [OnlineControl.tissueState_def, OnlineControl.tissueState_def, OnlineControl.tissueState_def,
    m.continuationFlow_add (intervalIntegrable_subIcc hi le_rfl hh hc)
      (intervalIntegrable_subIcc hi hh (le_add_of_nonneg_right hs.1) (by linarith [hs.2])) P,
    show (c.tail h hh hc).drivingInput = fun u => c.drivingInput (h + u) from
      funext (c.tail_drivingInput h hh hc)]

/-- Cost decomposition `c.cost = ∫₀ʰ ℓ + (c.tail).cost` across truncation at `h ∈ [0, T]`. -/
theorem OnlineControl.cost_split [Finite G] [MeasurableSingletonClass G] {z0 : ℝ}
    (c : OnlineControl m z0) (lam : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) (h : ℝ)
    (hh : 0 ≤ h) (hc : h ≤ c.horizon) : c.cost lam P =
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) +
        (c.tail h hh hc).cost lam (c.tissueState P h) := by
  have hsplit := integral_split_shift hh hc (c.stageCost_intervalIntegrable lam P)
  have hti : ∫ s in (0 : ℝ)..(c.horizon - h),
      onlineStageCost m lam (c.z (h + s)) (c.tissueState P (h + s)) (c.g (h + s)) =
      ∫ s in (0 : ℝ)..(c.tail h hh hc).horizon, onlineStageCost m lam ((c.tail h hh hc).z s)
        ((c.tail h hh hc).tissueState (c.tissueState P h) s) ((c.tail h hh hc).g s) := by
    rw [OnlineControl.tail_horizon]; exact intervalIntegral.integral_congr fun s hs => by
      rw [c.tail_tissueState h hh hc P (Set.uIcc_of_le (sub_nonneg.mpr hc) ▸ hs),
        c.tail_z, c.tail_g]
  have hte : c.tissueState P c.horizon =
      (c.tail h hh hc).tissueState (c.tissueState P h) (c.tail h hh hc).horizon := by
    simpa [add_sub_cancel] using
      (c.tail_tissueState h hh hc P (Set.right_mem_Icc.mpr (sub_nonneg.mpr hc))).symm
  rw [OnlineControl.cost_apply, OnlineControl.cost_apply, hsplit, hti, hte]; ring

/-- Concatenation `arc.concat tail` of a finite-horizon arc `arc : OnlineArc m z0 h` and a
complete suffix control `tail : OnlineControl m (arc.z h)`. -/
noncomputable def OnlineArc.concat {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) : OnlineControl m z0 :=
  let zCat : ℝ → ℝ := fun t => if t ≤ h then arc.z t else tail.z (t - h)
  let gCat : ℝ → G := fun t => if t ≤ h then arc.g t else tail.g (t - h)
  let hT : 0 ≤ h + tail.horizon := add_nonneg arc.hh_nonneg tail.hhorizon
  have hneh : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (h + tail.horizon)), t ≠ h :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  { horizon := h + tail.horizon, hhorizon := hT, z := zCat, g := gCat
    hz_ac := by
      have hleft : LipschitzOnWith m.zDotMax.toNNReal zCat (Set.Icc 0 h) :=
        lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ => by
          simpa [zCat, ht₁.2, ht₂.2] using arc.z_lipschitzOnWith.dist_le_mul t₁ ht₁ t₂ ht₂
      have hreq : Set.EqOn zCat (fun t => tail.z (t - h)) (Set.Icc h (h + tail.horizon)) :=
        fun t ht => by rcases eq_or_lt_of_le ht.1 with rfl | hgt <;> simp [zCat, tail.hz_start, *]
      have hright : LipschitzOnWith m.zDotMax.toNNReal zCat (Set.Icc h (h + tail.horizon)) :=
        lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ => by
          rw [hreq ht₁, hreq ht₂]
          simpa [Real.dist_eq, show t₁ - h - (t₂ - h) = t₁ - t₂ by ring] using
            tail.z_lipschitzOnWith.dist_le_mul (t₁ - h) ⟨sub_nonneg.mpr ht₁.1, by linarith [ht₁.2]⟩
              (t₂ - h) ⟨sub_nonneg.mpr ht₂.1, by linarith [ht₂.2]⟩
      exact (Set.uIcc_of_le hT ▸ lipschitzOnWith_glue m.hzDotMax.le arc.hh_nonneg
        (le_add_of_nonneg_right tail.hhorizon) hleft hright).absolutelyContinuousOnInterval
    hz_range := fun t ht => by
      dsimp only [zCat]; split_ifs with hth
      exacts [arc.hz_range t ⟨ht.1, hth⟩,
        tail.hz_range (t - h) ⟨by linarith [not_le.mp hth], by linarith [ht.2]⟩]
    hz_start := (ite_eq_left_iff.mpr fun hn => absurd arc.hh_nonneg hn).trans arc.hz_start
    hz_end := by
      dsimp only [zCat]; by_cases h0 : tail.horizon = 0
      · simp [h0, tail.hz_start.symm.trans (h0 ▸ tail.hz_end)]
      · simp [show ¬ h + tail.horizon ≤ h by linarith [lt_of_le_of_ne tail.hhorizon (Ne.symm h0)],
          tail.hz_end]
    hz_first_hit := fun t ht => by
      dsimp only [zCat] at ht ⊢; rcases lt_trichotomy t h with hlt | rfl | hgt
      · simp only [hlt.le, ↓reduceIte]; exact arc.hz_first_hit t ⟨ht.1, hlt⟩
      · simp only [le_rfl, ↓reduceIte, ← tail.hz_start]
        exact tail.hz_first_hit 0 ⟨le_rfl, by linarith [ht.2]⟩
      · simp only [hgt.not_ge, ↓reduceIte]
        exact tail.hz_first_hit (t - h) ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
    hz_rate := by
      filter_upwards [ae_left_Icc arc.hz_rate, ae_sub_right_Icc tail.hz_rate, hneh] with t ha ht hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · obtain ⟨hd, hm⟩ := ha hlt; have he := concat_ev_left arc.z tail.z hlt
        have hd' := hd.congr_of_eventuallyEq he; exact ⟨hd'.deriv.symm ▸ hd', he.deriv_eq ▸ hm⟩
      · obtain ⟨hd, hm⟩ := ht hgt; have hd' := (hasDerivAt_comp_sub_right hd).congr_of_eventuallyEq
          (concat_ev_right arc.z tail.z hgt); exact ⟨hd'.deriv.symm ▸ hd', hd'.deriv ▸ hm⟩
    hz_exit := by
      filter_upwards [ae_left_Icc arc.hz_exit, ae_sub_right_Icc tail.hz_rate,
        ae_sub_right_Icc tail.hz_exit, hneh] with t hae htr hte hn hp hl
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hz : zCat t = arc.z t := ite_eq_left_iff.mpr fun h0 => absurd hlt.le h0
        rw [(concat_ev_left arc.z tail.z hlt).deriv_eq]; exact hae hlt (hz ▸ hp) (hz ▸ hl)
      · have hd' := (hasDerivAt_comp_sub_right (htr hgt).1).congr_of_eventuallyEq
          (concat_ev_right arc.z tail.z hgt)
        have hz : zCat t = tail.z (t - h) := ite_eq_right_iff.mpr fun h0 => absurd h0 hgt.not_ge
        rw [hd'.deriv]; exact hte hgt (hz ▸ hp) (hz ▸ hl)
    hg_meas := Measurable.ite measurableSet_Iic arc.hg_meas
      (tail.hg_meas.comp (measurable_id.sub measurable_const))
    hg_feas := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp arc.hg_feas,
        (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae
          ((ae_restrict_iff' measurableSet_Icc).mp tail.hg_feas)] with t ha ht hm
      dsimp only [zCat, gCat]; split_ifs with hth
      exacts [ha ⟨hm.1, hth⟩, ht ⟨by linarith [not_le.mp hth], by linarith [hm.2]⟩] }
/-- Horizon of `arc.concat tail`. -/
@[simp] theorem OnlineArc.concat_horizon {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) : (arc.concat tail).horizon = h + tail.horizon := by rfl
/-- Depth trajectory of `arc.concat tail`. -/
@[simp] theorem OnlineArc.concat_z {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) (t : ℝ) :
    (arc.concat tail).z t = if t ≤ h then arc.z t else tail.z (t - h) := by rfl
/-- Gas control of `arc.concat tail`. -/
@[simp] theorem OnlineArc.concat_g {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) (t : ℝ) :
    (arc.concat tail).g t = if t ≤ h then arc.g t else tail.g (t - h) := by rfl
/-- Inspired inert pressure of `arc.concat tail`. -/
theorem OnlineArc.concat_drivingInput {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) (t : ℝ) : (arc.concat tail).drivingInput t =
      if t ≤ h then arc.drivingInput t else tail.drivingInput (t - h) := by
  by_cases ht : t ≤ h <;> simp [OnlineControl.drivingInput_apply, OnlineArc.drivingInput_apply, ht]
/-- Tissue state along `arc.concat tail` on the prefix `[0, h]`. -/
theorem OnlineArc.concat_tissueState_left {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (tail : OnlineControl m (arc.z h)) (P : EuclideanSpace ℝ (Fin m.n)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 h) : (arc.concat tail).tissueState P t = arc.tissueState P t := by
  rw [OnlineControl.tissueState_def, OnlineArc.tissueState_def]
  refine continuationFlow_congr_ae ht.1 ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_) P
  simp [OnlineControl.drivingInput_apply, OnlineArc.drivingInput_apply, hs.2.trans ht.2]
/-- Tissue state along `arc.concat tail` on the suffix `[h, h + tail.horizon]`. -/
theorem OnlineArc.concat_tissueState_right [Finite G] [MeasurableSingletonClass G]
    {z0 h : ℝ} (arc : OnlineArc m z0 h) (tail : OnlineControl m (arc.z h))
    (P : EuclideanSpace ℝ (Fin m.n)) {s : ℝ} (hs : s ∈ Set.Icc 0 tail.horizon) :
    (arc.concat tail).tissueState P (h + s) = tail.tissueState (arc.tissueState P h) s := by
  let c := arc.concat tail; have hi := c.drivingInput_intervalIntegrable
  rw [OnlineControl.tissueState_def, m.continuationFlow_add (intervalIntegrable_subIcc hi le_rfl
      arc.hh_nonneg (by rw [arc.concat_horizon tail]; exact le_add_of_nonneg_right tail.hhorizon))
      (intervalIntegrable_subIcc hi arc.hh_nonneg (le_add_of_nonneg_right hs.1)
        (by rw [arc.concat_horizon tail]; linarith [hs.2])) P,
    show m.continuationFlow c.drivingInput h P = arc.tissueState P h from
      arc.concat_tissueState_left tail P (Set.right_mem_Icc.mpr arc.hh_nonneg),
    OnlineControl.tissueState_def]
  refine continuationFlow_congr_ae hs.1 ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_) _
  simp [c, OnlineControl.drivingInput_apply, show ¬ h + u ≤ h by linarith [hu.1]]
/-- Cost decomposition for `arc.concat tail`: prefix integral plus suffix cost. -/
theorem OnlineArc.concat_cost [Finite G] [MeasurableSingletonClass G] {z0 h : ℝ}
    (arc : OnlineArc m z0 h) (tail : OnlineControl m (arc.z h)) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : (arc.concat tail).cost lam P =
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t)) +
        tail.cost lam (arc.tissueState P h) := by
  let c := arc.concat tail
  have hsplit := integral_split_shift arc.hh_nonneg
    (by rw [arc.concat_horizon tail]; linarith [tail.hhorizon])
    (c.stageCost_intervalIntegrable lam P)
  have hpref : ∫ t in (0 : ℝ)..h, onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t) =
      ∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t) :=
    intervalIntegral.integral_congr fun t ht => by
      have hm := Set.uIcc_of_le arc.hh_nonneg ▸ ht
      rw [arc.concat_tissueState_left tail P hm]; simp [c, hm.2]
  have hsuff : ∫ s in (0 : ℝ)..(c.horizon - h),
      onlineStageCost m lam (c.z (h + s)) (c.tissueState P (h + s)) (c.g (h + s)) =
      ∫ s in (0 : ℝ)..tail.horizon,
        onlineStageCost m lam (tail.z s) (tail.tissueState (arc.tissueState P h) s) (tail.g s) := by
    rw [arc.concat_horizon tail, add_sub_cancel_left]; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le tail.hhorizon]; filter_upwards with s hs
    rw [arc.concat_tissueState_right tail P (Set.Ioc_subset_Icc_self hs)]
    simp [c, show ¬ h + s ≤ h by linarith [hs.1]]
  have hend : c.tissueState P c.horizon = tail.tissueState (arc.tissueState P h) tail.horizon := by
    simpa [c] using arc.concat_tissueState_right tail P (Set.right_mem_Icc.mpr tail.hhorizon)
  rw [OnlineControl.cost_apply, OnlineControl.cost_apply, hsplit, hpref, hsuff, hend]; ring
end TruncationAndConcat
private lemma bddBelow_onlineValue_dpp [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (m : DecompressionModel G) {lam z h : ℝ} (hlam : 0 ≤ lam) (hh0 : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    BddBelow {v : ℝ | ∃ arc : OnlineArc m z h,
      v = (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t)) +
        onlineValue m lam (arc.z h) (arc.tissueState P h)} :=
  ⟨0, by rintro _ ⟨arc, rfl⟩; have hz' := arc.hz_range h ⟨hh0, le_rfl⟩
         exact add_nonneg (hh0.trans (arc.hh_le_stageIntegral hlam P)) (onlineValue_nonneg m hlam
           hz'.1 hz'.2 (arc.tissueState_mem_nonnegOrthant hP ⟨hh0, le_rfl⟩))⟩
/-- **Dynamic programming principle (`thm:dpp`, `eq:dpp`)**: for `(z, P) ∈ [0, Z_max] × ℝ_+^n`,
`λ ≥ 0`, and `h ∈ [0, z / ż_max]`,
`V_λ(z, P) = inf_{(u, g)} { ∫₀ʰ ℓ(z(t), P(t), g(t)) dt + V_λ(z(h), P(h)) }`. -/
theorem onlineValue_dpp [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (m : DecompressionModel G) {lam z h : ℝ} (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) (hh0 : 0 ≤ h)
    (hh_le : h ≤ z / m.zDotMax) :
    onlineValue m lam z P = sInf {v : ℝ | ∃ arc : OnlineArc m z h,
      v = (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t)) +
        onlineValue m lam (arc.z h) (arc.tissueState P h)} := by
  let S : Set ℝ := {v : ℝ | ∃ arc : OnlineArc m z h,
    v = (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t)) +
      onlineValue m lam (arc.z h) (arc.tissueState P h)}
  obtain ⟨arc0, _⟩ := exists_noHold_onlineArc m hzM hh0 hh_le
  obtain ⟨c0, _⟩ := exists_noHold_onlineControl m ⟨hz0, hzM⟩
  refine le_antisymm (le_csInf ⟨_, arc0, rfl⟩ ?_) ?_
  · rintro _ ⟨arc, rfl⟩; have hz' := arc.hz_range h ⟨hh0, le_rfl⟩
    have hP' := arc.tissueState_mem_nonnegOrthant hP ⟨hh0, le_rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨tail, htail⟩ := exists_onlineControl_eps_optimal m hlam hz'.1 hz'.2 hP' hε
    have hcat := onlineValue_le_cost hlam hP (arc.concat tail)
    rw [arc.concat_cost tail lam P] at hcat; linarith
  · rw [onlineValue_def]; refine le_csInf ⟨_, c0, rfl⟩ ?_; rintro _ ⟨c, rfl⟩
    have hc_hor := hh_le.trans c.horizon_ge_transit
    have hinf_le : sInf S ≤ (∫ t in (0 : ℝ)..h,
        onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) +
        onlineValue m lam (c.z h) (c.tissueState P h) :=
      (csInf_le (bddBelow_onlineValue_dpp m hlam hh0 hP) ⟨c.toArc h hh0 hc_hor, rfl⟩).trans_eq
        (by simp only [OnlineControl.toArc_z, OnlineControl.toArc_g,
          OnlineControl.toArc_tissueState])
    have htail_le := onlineValue_le_cost hlam
      (c.tissueState_mem_nonnegOrthant hP ⟨hh0, hc_hor⟩) (c.tail h hh0 hc_hor)
    rw [c.cost_split lam P h hh0 hc_hor]; linarith
/-- Existence of an `ε`-optimal finite-horizon arc `arc : OnlineArc m z h` for `onlineValue_dpp`. -/
theorem exists_onlineArc_eps_optimal [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (m : DecompressionModel G) {lam z h ε : ℝ} (hlam : 0 ≤ lam) (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) (hh0 : 0 ≤ h)
    (hh_le : h ≤ z / m.zDotMax) (hε : 0 < ε) :
    ∃ arc : OnlineArc m z h,
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState P t) (arc.g t)) +
        onlineValue m lam (arc.z h) (arc.tissueState P h) ≤ onlineValue m lam z P + ε := by
  obtain ⟨arc0, _⟩ := exists_noHold_onlineArc m hzM hh0 hh_le
  rw [onlineValue_dpp m hlam hz0 hzM hP hh0 hh_le]
  obtain ⟨_, ⟨arc, rfl⟩, hlt⟩ := (csInf_lt_iff (bddBelow_onlineValue_dpp m hlam hh0 hP)
    ⟨_, arc0, rfl⟩).mp (lt_add_of_pos_right _ hε)
  exact ⟨arc, hlt.le⟩
/-! ## Finite & Borel Selectors and Uniform-Step Feedback Termination -/
/-- Exact / `ε`-minimizing action selector on any finite action menu by tie-breaking (`thm:dpp`). -/
theorem exists_finite_eps_selector {X A : Type*} [Finite A] (admissible : X → A → Prop)
    (hadm : ∀ x : X, ∃ a : A, admissible x a) (obj : X → A → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ π : X → A, ∀ x : X, admissible x (π x) ∧
      (∀ a : A, admissible x a → obj x (π x) ≤ obj x a) ∧
      obj x (π x) ≤ sInf {v : ℝ | ∃ a : A, admissible x a ∧ obj x a = v} + ε := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hchoice : ∀ x : X, ∃ a : A, admissible x a ∧
      ∀ a' : A, admissible x a' → obj x a ≤ obj x a' := fun x => by
    obtain ⟨a0, ha0⟩ := hadm x
    obtain ⟨a, ham, hmin⟩ := (Finset.univ.filter (admissible x)).exists_min_image (obj x)
      ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩⟩
    exact ⟨a, (Finset.mem_filter.mp ham).2, fun a' ha' =>
      hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)⟩
  choose π hπ_adm hπ_min using hchoice
  have hle : ∀ x, obj x (π x) ≤ sInf {v : ℝ | ∃ a : A, admissible x a ∧ obj x a = v} := fun x =>
    le_csInf ⟨obj x (π x), π x, hπ_adm x, rfl⟩ fun _ ⟨a, ha, h⟩ => h ▸ hπ_min x a ha
  exact ⟨π, fun x => ⟨hπ_adm x, hπ_min x, (hle x).trans (le_add_of_nonneg_right hε)⟩⟩

/-- Measurable (Borel) selector for finite-valued action menus whenever admissibility sets,
one-step costs, transitions, and continuation value are measurable (`thm:dpp`, `main.tex:2390`). -/
theorem exists_measurable_finite_action_selector {X A S : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [Finite A] [MeasurableSpace S]
    (admissible : X → A → Prop) (hadm_meas : ∀ a : A, MeasurableSet {x : X | admissible x a})
    (hadm_ne : ∀ x : X, ∃ a : A, admissible x a)
    (stepCost : X → A → ℝ) (hcost_meas : ∀ a : A, Measurable (fun x => stepCost x a))
    (trans : X → A → S) (htrans_meas : ∀ a : A, Measurable (fun x => trans x a))
    (val : S → ℝ) (hval_meas : Measurable val) :
    ∃ π : X → A, Measurable π ∧ ∀ x : X, admissible x (π x) ∧
      ∀ a : A, admissible x a →
        stepCost x (π x) + val (trans x (π x)) ≤ stepCost x a + val (trans x a) := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x0⟩⟩
  · refine ⟨fun x => (hadm_ne x).choose, fun s _ => ?_, fun x => isEmptyElim x⟩
    rw [Set.eq_empty_of_isEmpty ((fun x => (hadm_ne x).choose) ⁻¹' s)]; exact MeasurableSet.empty
  have : Fintype A := Fintype.ofFinite A
  let obj : X → A → ℝ := fun x a => stepCost x a + val (trans x a)
  have hobj_m : ∀ a, Measurable (fun x => obj x a) := fun a =>
    (hcost_meas a).add (hval_meas.comp (htrans_meas a))
  let P : X → A → Prop := fun x a => admissible x a ∧ ∀ a', admissible x a' → obj x a ≤ obj x a'
  have hPm : ∀ a, MeasurableSet {x : X | P x a} := fun a => by
    convert (hadm_meas a).inter (MeasurableSet.iInter fun a' =>
      (hadm_meas a').compl.union (measurableSet_le (hobj_m a) (hobj_m a'))) using 1
    ext x; simp [P, imp_iff_not_or]
  have hfin : ∀ s : Finset A, ∃ f : X → A, Measurable f ∧ ∀ x, (∃ a ∈ s, P x a) → P x (f x) :=
    fun s => Finset.induction_on s ⟨fun _ => (hadm_ne x0).choose, measurable_const, by simp⟩
      fun {a s} _ ⟨f, hfm, hf⟩ => ⟨fun x => if P x a then a else f x,
        Measurable.ite (hPm a) measurable_const hfm, fun x ⟨b, hb, hPb⟩ => by
          by_cases hPa : P x a
          · simp [hPa]
          · rcases Finset.mem_insert.mp hb with rfl | hbs
            exacts [absurd hPb hPa, by simpa [hPa] using hf x ⟨b, hbs, hPb⟩]⟩
  obtain ⟨π, hπm, hπp⟩ := hfin Finset.univ
  refine ⟨π, hπm, fun x => hπp x ?_⟩
  obtain ⟨a0, ha0⟩ := hadm_ne x
  obtain ⟨aStar, hm, hmin⟩ := (Finset.univ.filter (admissible x)).exists_min_image (obj x)
    ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩⟩
  exact ⟨aStar, Finset.mem_univ aStar, (Finset.mem_filter.mp hm).2,
    fun a' ha' => hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)⟩

section FeedbackStep
variable {m : DecompressionModel G} [MeasurableSpace G]

/-- One-step feedback state transition for an invariant set `S` and terminal predicate `isTerm`. -/
noncomputable def onlineFeedbackStep {h : ℝ} (S : Set (ℝ × EuclideanSpace ℝ (Fin m.n)))
    (isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop)
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    (x : ℝ × EuclideanSpace ℝ (Fin m.n)) : ℝ × EuclideanSpace ℝ (Fin m.n) := by
  classical
  exact if hx : x ∈ S ∧ ¬ isTerm x then
    ((stepArc x hx.1 hx.2).z h, (stepArc x hx.1 hx.2).tissueState x.2 h) else x
/-- One-step feedback stage cost for an invariant set `S` and terminal predicate `isTerm`. -/
noncomputable def onlineFeedbackStepCost (lam h : ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))) (isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop)
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    (x : ℝ × EuclideanSpace ℝ (Fin m.n)) : ℝ := by
  classical
  exact if hx : x ∈ S ∧ ¬ isTerm x then
    ∫ t in (0 : ℝ)..h, onlineStageCost m lam ((stepArc x hx.1 hx.2).z t)
      ((stepArc x hx.1 hx.2).tissueState x.2 t) ((stepArc x hx.1 hx.2).g t) else 0
/-- Evaluation of `onlineFeedbackStep` on a nonterminal state in `S`. -/
theorem onlineFeedbackStep_of_not_term {h : ℝ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    {isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop}
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    {x : ℝ × EuclideanSpace ℝ (Fin m.n)} (hxS : x ∈ S) (hx : ¬ isTerm x) :
    onlineFeedbackStep S isTerm stepArc x =
      ((stepArc x hxS hx).z h, (stepArc x hxS hx).tissueState x.2 h) := by
  classical exact dite_eq_left_of_eq_true (eq_true ⟨hxS, hx⟩)
/-- Evaluation of `onlineFeedbackStep` on a terminal state. -/
theorem onlineFeedbackStep_of_term {h : ℝ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    {isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop}
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    {x : ℝ × EuclideanSpace ℝ (Fin m.n)} (hx : isTerm x) :
    onlineFeedbackStep S isTerm stepArc x = x := by
  classical exact dite_eq_right_of_eq_false (eq_false fun h' => h'.2 hx)
/-- Evaluation of `onlineFeedbackStepCost` on a nonterminal state in `S`. -/
theorem onlineFeedbackStepCost_of_not_term {lam h : ℝ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    {isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop}
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    {x : ℝ × EuclideanSpace ℝ (Fin m.n)} (hxS : x ∈ S) (hx : ¬ isTerm x) :
    onlineFeedbackStepCost lam h S isTerm stepArc x =
      ∫ t in (0 : ℝ)..h, onlineStageCost m lam ((stepArc x hxS hx).z t)
        ((stepArc x hxS hx).tissueState x.2 t) ((stepArc x hxS hx).g t) := by
  classical exact dite_eq_left_of_eq_true (eq_true ⟨hxS, hx⟩)
/-- Evaluation of `onlineFeedbackStepCost` on a terminal state. -/
theorem onlineFeedbackStepCost_of_term {lam h : ℝ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))}
    {isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop}
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    {x : ℝ × EuclideanSpace ℝ (Fin m.n)} (hx : isTerm x) :
    onlineFeedbackStepCost lam h S isTerm stepArc x = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false fun h' => h'.2 hx)

end FeedbackStep

/-- General discrete feedback iteration termination and total cost bound (`main.tex:2397–2412`). -/
theorem feedback_iteration_termination {X : Type*} (isTerm : X → Prop)
    (stepNext : X → X) (stepCost V : X → ℝ) (x0 : X) {h eps_s Vmax : ℝ} (heps_lt : eps_s < h)
    (hV_nn : ∀ k : ℕ, 0 ≤ V (stepNext^[k] x0))
    (hstep_cost : ∀ k : ℕ, ¬ isTerm (stepNext^[k] x0) → h ≤ stepCost (stepNext^[k] x0))
    (hstep_bellman : ∀ k : ℕ, ¬ isTerm (stepNext^[k] x0) →
      stepCost (stepNext^[k] x0) + V (stepNext^[k + 1] x0) ≤ V (stepNext^[k] x0) + eps_s)
    (hV_max : V x0 ≤ Vmax) :
    ∃ N : ℕ, isTerm (stepNext^[N] x0) ∧ (∀ k < N, ¬ isTerm (stepNext^[k] x0)) ∧
      N ≤ Nat.ceil (V x0 / (h - eps_s)) ∧
      Nat.ceil (V x0 / (h - eps_s)) ≤ Nat.ceil (Vmax / (h - eps_s)) ∧
      (∑ k ∈ Finset.range N, stepCost (stepNext^[k] x0)) + V (stepNext^[N] x0) ≤
        V x0 + (N : ℝ) * eps_s := by
  classical
  have hgap : 0 < h - eps_s := sub_pos.mpr heps_lt
  let M : ℕ := Nat.ceil (V x0 / (h - eps_s))
  have hex_term : ∃ n : ℕ, n ≤ M ∧ isTerm (stepNext^[n] x0) := by
    by_contra hnone; push Not at hnone
    have hbound : ∀ k, k ≤ M + 1 → V (stepNext^[k] x0) ≤ V x0 - (k : ℝ) * (h - eps_s) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk; have hkM : k ≤ M := by omega
          have hd : V (stepNext^[k + 1] x0) ≤ V (stepNext^[k] x0) - (h - eps_s) := by
            linarith [hstep_cost k (hnone k hkM), hstep_bellman k (hnone k hkM)]
          have hp := ih (Nat.le_succ_of_le hkM); push_cast; linarith
    have hM1 := hbound (M + 1) le_rfl; have hnn := hV_nn (M + 1); push_cast at hM1
    linarith [(div_le_iff₀ hgap).mp (Nat.le_ceil (V x0 / (h - eps_s)))]
  let N : ℕ := Nat.find hex_term; have hN_spec := Nat.find_spec hex_term
  have hN_min : ∀ k < N, ¬ isTerm (stepNext^[k] x0) :=
    fun k hk hterm => Nat.find_min hex_term hk ⟨hk.le.trans hN_spec.1, hterm⟩
  have htel := Finset.sum_range_sub (fun k => V (stepNext^[k] x0)) N
  simp only [Function.iterate_zero_apply] at htel
  have hsum : ∑ k ∈ Finset.range N, stepCost (stepNext^[k] x0) + (V (stepNext^[N] x0) - V x0) ≤
      (N : ℝ) * eps_s := by
    rw [← htel, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun k hk => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    linarith [hstep_bellman k (hN_min k (Finset.mem_range.mp hk))]
  exact ⟨N, hN_spec.2, hN_min, hN_spec.1,
    Nat.ceil_mono (div_le_div_of_nonneg_right hV_max hgap.le), by linarith⟩

section Feedback
variable [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
  (m : DecompressionModel G) [NeZero m.n]

/-- Feedback iteration termination and cost bound instantiated on an invariant state set `S`,
`OnlineArc` steps, and `onlineValue` (`main.tex:2397–2412`). -/
theorem onlineArc_feedback_iteration_bound
    (S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))) (isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop)
    {lam pBd h eps_s z0 : ℝ} (hlam : 0 ≤ lam) (heps_lt : eps_s < h) (hz0 : 0 ≤ z0)
    (hzM : z0 ≤ m.zMax) {P0 : EuclideanSpace ℝ (Fin m.n)} (hP0 : P0 ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hS0 : (z0, P0) ∈ S)
    (hS_sub : ∀ x ∈ S, x.1 ∈ Set.Icc 0 m.zMax ∧ x.2 ∈ ODE.nonnegOrthant (Fin m.n))
    (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h)
    (hstep_mem : ∀ x (hxS : x ∈ S) (hx : ¬ isTerm x),
      ((stepArc x hxS hx).z h, (stepArc x hxS hx).tissueState x.2 h) ∈ S)
    (hstep_bellman : ∀ x (hxS : x ∈ S) (hx : ¬ isTerm x),
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam ((stepArc x hxS hx).z t)
        ((stepArc x hxS hx).tissueState x.2 t) ((stepArc x hxS hx).g t)) +
        onlineValue m lam ((stepArc x hxS hx).z h) ((stepArc x hxS hx).tissueState x.2 h) ≤
        onlineValue m lam x.1 x.2 + eps_s) :
    let stepNext := onlineFeedbackStep S isTerm stepArc
    let stepCost := onlineFeedbackStepCost lam h S isTerm stepArc
    ∃ N : ℕ, isTerm (stepNext^[N] (z0, P0)) ∧ (∀ k < N, ¬ isTerm (stepNext^[k] (z0, P0))) ∧
      N ≤ Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ∧
      Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ≤
        Nat.ceil (tHorOnBox m lam pBd / (h - eps_s)) ∧
      (∑ k ∈ Finset.range N, stepCost (stepNext^[k] (z0, P0))) +
        onlineValue m lam (stepNext^[N] (z0, P0)).1 (stepNext^[N] (z0, P0)).2 ≤
        onlineValue m lam z0 P0 + (N : ℝ) * eps_s := by
  intro stepNext stepCost
  have hinv : ∀ k : ℕ, stepNext^[k] (z0, P0) ∈ S := fun k => by
    induction k with
    | zero => exact hS0
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        by_cases hx : isTerm (stepNext^[k] (z0, P0))
        · rwa [show stepNext _ = _ from onlineFeedbackStep_of_term stepArc hx]
        · rw [show stepNext _ = _ from onlineFeedbackStep_of_not_term stepArc ih hx]
          exact hstep_mem _ ih hx
  refine feedback_iteration_termination isTerm stepNext stepCost
    (fun x => onlineValue m lam x.1 x.2) (z0, P0) heps_lt
    (fun k => onlineValue_nonneg m hlam (hS_sub _ (hinv k)).1.1
      (hS_sub _ (hinv k)).1.2 (hS_sub _ (hinv k)).2)
    (fun k hk => by
      dsimp only [stepCost]
      rw [onlineFeedbackStepCost_of_not_term stepArc (hinv k) hk]
      exact (stepArc _ (hinv k) hk).hh_le_stageIntegral hlam _)
    (fun k hk => by
      dsimp only [stepCost, stepNext]
      rw [Function.iterate_succ_apply', onlineFeedbackStepCost_of_not_term stepArc (hinv k) hk,
        onlineFeedbackStep_of_not_term stepArc (hinv k) hk]
      exact hstep_bellman _ (hinv k) hk) (onlineValue_le_tHor_of_bd m hlam hz0 hzM hP0)
/-- Surface-hitting feedback corollary: when terminal states satisfy `x.1 = 0`, the terminal
value evaluates to `λ Ψ(P_N)` via `onlineValue_zero` (`main.tex:2408–2412`). -/
theorem onlineArc_feedback_iteration_zero_bound
    (S : Set (ℝ × EuclideanSpace ℝ (Fin m.n))) {lam pBd h eps_s z0 : ℝ} (hlam : 0 ≤ lam)
    (heps_lt : eps_s < h) (hz0 : 0 ≤ z0) (hzM : z0 ≤ m.zMax)
    {P0 : EuclideanSpace ℝ (Fin m.n)} (hP0 : P0 ∈ ODE.boxCube (Fin m.n) 0 pBd) (hS0 : (z0, P0) ∈ S)
    (hS_sub : ∀ x ∈ S, x.1 ∈ Set.Icc 0 m.zMax ∧ x.2 ∈ ODE.nonnegOrthant (Fin m.n))
    (stepArc : ∀ x ∈ S, x.1 ≠ 0 → OnlineArc m x.1 h)
    (hstep_mem : ∀ x (hxS : x ∈ S) (hx : x.1 ≠ 0),
      ((stepArc x hxS hx).z h, (stepArc x hxS hx).tissueState x.2 h) ∈ S)
    (hstep_bellman : ∀ x (hxS : x ∈ S) (hx : x.1 ≠ 0),
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam ((stepArc x hxS hx).z t)
        ((stepArc x hxS hx).tissueState x.2 t) ((stepArc x hxS hx).g t)) +
        onlineValue m lam ((stepArc x hxS hx).z h) ((stepArc x hxS hx).tissueState x.2 h) ≤
        onlineValue m lam x.1 x.2 + eps_s) :
    let isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop := fun x => x.1 = 0
    let stepNext := onlineFeedbackStep S isTerm stepArc
    let stepCost := onlineFeedbackStepCost lam h S isTerm stepArc
    ∃ N : ℕ, (stepNext^[N] (z0, P0)).1 = 0 ∧ (∀ k < N, (stepNext^[k] (z0, P0)).1 ≠ 0) ∧
      N ≤ Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ∧
      Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ≤
        Nat.ceil (tHorOnBox m lam pBd / (h - eps_s)) ∧
      (∑ k ∈ Finset.range N, stepCost (stepNext^[k] (z0, P0))) +
        lam * m.psi (stepNext^[N] (z0, P0)).2 ≤ onlineValue m lam z0 P0 + (N : ℝ) * eps_s := by
  intro isTerm stepNext stepCost
  obtain ⟨N, hN_term, hN_min, hN_le, hceil_le, hJ⟩ := onlineArc_feedback_iteration_bound m S isTerm
    hlam heps_lt hz0 hzM hP0 hS0 hS_sub stepArc hstep_mem hstep_bellman
  exact ⟨N, hN_term, hN_min, hN_le, hceil_le, by rwa [hN_term, onlineValue_zero] at hJ⟩
/-- Existence of an `ε_s`-optimal feedback iteration on `[0, Z_max] × ℝ_+^n` terminating in
the surface zone `z < h ż_max` (`main.tex:2397–2412`). -/
theorem exists_eps_optimal_feedback_iteration
    {lam pBd h eps_s z0 : ℝ} (hlam : 0 ≤ lam) (hh_pos : 0 < h) (heps_pos : 0 < eps_s)
    (heps_lt : eps_s < h) (hz0 : 0 ≤ z0) (hzM : z0 ≤ m.zMax)
    {P0 : EuclideanSpace ℝ (Fin m.n)} (hP0 : P0 ∈ ODE.boxCube (Fin m.n) 0 pBd) :
    let S : Set (ℝ × EuclideanSpace ℝ (Fin m.n)) := Set.Icc 0 m.zMax ×ˢ ODE.nonnegOrthant (Fin m.n)
    let isTerm : ℝ × EuclideanSpace ℝ (Fin m.n) → Prop := fun x => x.1 < h * m.zDotMax
    ∃ (stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h),
      let stepNext := onlineFeedbackStep S isTerm stepArc
      let stepCost := onlineFeedbackStepCost lam h S isTerm stepArc
      ∃ N : ℕ, (stepNext^[N] (z0, P0)).1 < h * m.zDotMax ∧
        (∀ k < N, h * m.zDotMax ≤ (stepNext^[k] (z0, P0)).1) ∧
        N ≤ Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ∧
        Nat.ceil (onlineValue m lam z0 P0 / (h - eps_s)) ≤
          Nat.ceil (tHorOnBox m lam pBd / (h - eps_s)) ∧
        (∑ k ∈ Finset.range N, stepCost (stepNext^[k] (z0, P0))) +
          onlineValue m lam (stepNext^[N] (z0, P0)).1 (stepNext^[N] (z0, P0)).2 ≤
          onlineValue m lam z0 P0 + (N : ℝ) * eps_s := by
  intro S isTerm
  have hchoice : ∀ x ∈ S, ¬ isTerm x → ∃ arc : OnlineArc m x.1 h,
      (∫ t in (0 : ℝ)..h, onlineStageCost m lam (arc.z t) (arc.tissueState x.2 t) (arc.g t)) +
        onlineValue m lam (arc.z h) (arc.tissueState x.2 h) ≤
        onlineValue m lam x.1 x.2 + eps_s := fun x hxS hx =>
    exists_onlineArc_eps_optimal m hlam hxS.1.1 hxS.1.2 hxS.2 hh_pos.le
      ((le_div_iff₀ m.hzDotMax).mpr (not_lt.mp hx)) heps_pos
  let stepArc : ∀ x ∈ S, ¬ isTerm x → OnlineArc m x.1 h := fun x hxS hx => (hchoice x hxS hx).choose
  obtain ⟨N, hN_term, hN_min, hN_le, hceil_le, hJ⟩ := onlineArc_feedback_iteration_bound m S isTerm
    hlam heps_lt hz0 hzM hP0 ⟨⟨hz0, hzM⟩, fun i => (ODE.mem_boxCube_iff.mp hP0 i).1⟩
    (fun _ hx => hx) stepArc
    (fun x hxS hx => ⟨(stepArc x hxS hx).hz_range h ⟨hh_pos.le, le_rfl⟩,
      (stepArc x hxS hx).tissueState_mem_nonnegOrthant hxS.2 ⟨hh_pos.le, le_rfl⟩⟩)
    (fun x hxS hx => (hchoice x hxS hx).choose_spec)
  exact ⟨stepArc, N, hN_term, fun k hk => not_lt.mp (hN_min k hk), hN_le, hceil_le, hJ⟩
end Feedback
end
end Papers.arxiv_2510_17551
end
