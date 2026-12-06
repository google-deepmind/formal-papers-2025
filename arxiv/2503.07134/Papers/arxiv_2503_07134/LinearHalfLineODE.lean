module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.Spaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.LinearIntegralEquations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Interval.Finite

/-!
# Half-Line Linear Integral Equations and Piecewise-`C¹` Linear ODEs

This module completes Appendix II.1 of Nico Tauchnitz's *Optimal control problems with free right
end point* (`arXiv:2503.07134`) in Lean with standard axioms, developing:

* Half-line locally piecewise-continuous operator application and `Ici 0` measurability and
  integrability helpers.
* Extended half-line evaluation `LimitContinuousFun.evalTop` and improper extended integrals
  `halfLineExtendedIntegral` on `[0, ∞]`.
* Existence and uniqueness in `C_lim([0, ∞), E)` for half-line linear integral equations with
  initial/terminal data at any `τ ∈ [0, ∞]`.
* Existence and uniqueness in `PC₁([t₀, t₁], E)` and `PC₁([0, ∞), E)` for finite-interval and
  half-line linear ordinary differential equations.

## Main declarations

* `IsLocallyPiecewiseContinuousHalfLine.clm_apply`.
* `LimitContinuousFun.evalTop`, `halfLineExtendedIntegral`,
  `existsUnique_limitContinuousFun_linearIntegral`,
  `existsUnique_limitContinuousFun_linearIntegral_coe`,
  `existsUnique_limitContinuousFun_linearIntegral_top`.
* `existsUnique_isPiecewiseC1On_linearODE`, `existsUnique_isPiecewiseC1On_linearODE_of_le`,
  `existsUnique_isPiecewiseC1HalfLine_linearODE`,
  `existsUnique_isPiecewiseC1HalfLine_linearODE_coe`,
  `existsUnique_isPiecewiseC1HalfLine_linearODE_top`.

## Source correspondence

* `II-Differentialgleichung.tex` (`LemmaDGL4`, lines 135–153):
  `LimitContinuousFun.evalTop`, `halfLineExtendedIntegral`,
  `existsUnique_limitContinuousFun_linearIntegral`,
  `existsUnique_limitContinuousFun_linearIntegral_coe`,
  `existsUnique_limitContinuousFun_linearIntegral_top`.
* `II-Differentialgleichung.tex` (`LemmaDGL5`, lines 155–163):
  `existsUnique_isPiecewiseC1On_linearODE`, `existsUnique_isPiecewiseC1On_linearODE_of_le`.
* `II-Differentialgleichung.tex` (`LemmaDGL6`, lines 165–173):
  `existsUnique_isPiecewiseC1HalfLine_linearODE`,
  `existsUnique_isPiecewiseC1HalfLine_linearODE_coe`,
  `existsUnique_isPiecewiseC1HalfLine_linearODE_top`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_07134

/-! ### Half-Line Measurability and Integrability Helpers -/

section HalfLineHelpers

/-- Pointwise application of a locally piecewise-continuous half-line operator family to a locally
piecewise-continuous half-line curve is locally piecewise continuous on `[0, ∞)`. -/
theorem IsLocallyPiecewiseContinuousHalfLine.clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {x : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (hx : IsLocallyPiecewiseContinuousHalfLine x) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ A t (x t)) := by
  classical
  refine ⟨fun t ht ↦ (hA.1 t ht).clm_apply (hx.1 t ht), fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨l₁, hl₁⟩ := hA.2.1 t ht
    obtain ⟨l₂, hl₂⟩ := hx.2.1 t ht
    exact ⟨l₁ l₂, ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto
      (l₁, l₂)).comp (hl₁.prodMk_nhds hl₂)⟩
  · obtain ⟨S₁, hS₁⟩ := hA.2.2 T hT
    obtain ⟨S₂, hS₂⟩ := hx.2.2 T hT
    refine ⟨S₁ ∪ S₂, fun t ht ↦ ?_⟩
    simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht
    exact (hS₁ t ⟨ht.1, ht.2.1⟩).clm_apply (hS₂ t ⟨ht.1, ht.2.2⟩)

private lemma exists_gt_isPiecewiseContinuousOn₂ {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂}
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ T > T₀, IsPiecewiseContinuousOn f₁ 0 T ∧ IsPiecewiseContinuousOn f₂ 0 T := by
  classical
  obtain ⟨S₁, hS₁⟩ := h₁.2.2 (T₀ + 1) (by linarith)
  obtain ⟨S₂, hS₂⟩ := h₂.2.2 (T₀ + 1) (by linarith)
  let ψ : ℕ → ℝ := fun n ↦ T₀ + ((n : ℝ) + 2)⁻¹
  have hψ_anti : StrictAnti ψ := fun i j hij ↦ add_lt_add_right
    (inv_strictAnti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2) (by gcongr)) T₀
  obtain ⟨T, ⟨m, rfl⟩, hTS⟩ :=
    (Set.infinite_range_of_injective hψ_anti.injective).exists_notMem_finset (S₁ ∪ S₂)
  have hT_gt : T₀ < ψ m := lt_add_of_pos_right T₀ (by positivity)
  have hT_pos : 0 < ψ m := hT_gt.trans_le' hT₀
  have hT_lt : ψ m < T₀ + 1 :=
    add_lt_add_right (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (m : ℝ) + 2)) T₀
  have hT₁ : ContinuousWithinAt f₁ (Iic (ψ m)) (ψ m) :=
    (hS₁ (ψ m) ⟨⟨hT_pos.le, hT_lt.le⟩,
      fun hm ↦ hTS (Finset.mem_union_left _ hm)⟩).mono_of_mem_nhdsWithin
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT_pos), self_mem_nhdsWithin]
            with u hu _; exact hu.le)
  have hT₂ : ContinuousWithinAt f₂ (Iic (ψ m)) (ψ m) :=
    (hS₂ (ψ m) ⟨⟨hT_pos.le, hT_lt.le⟩,
      fun hm ↦ hTS (Finset.mem_union_right _ hm)⟩).mono_of_mem_nhdsWithin
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT_pos), self_mem_nhdsWithin]
            with u hu _; exact hu.le)
  exact ⟨ψ m, hT_gt, h₁.isPiecewiseContinuousOn_of_continuousWithinAt_Iic hT_pos.le hT₁,
    h₂.isPiecewiseContinuousOn_of_continuousWithinAt_Iic hT_pos.le hT₂⟩

private lemma aestronglyMeasurable_Ici_of_halfLine {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsLocallyPiecewiseContinuousHalfLine f) :
    AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) := by
  choose T hT_gt hT_pc using fun n : ℕ ↦ hf.exists_isPiecewiseContinuousOn_gt (Nat.cast_nonneg n)
  have hcov : Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (T n) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, hn⟩ ↦ hn.1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, hn.le.trans (hT_gt n).le⟩
  rw [hcov, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ (hT_pc n).aestronglyMeasurable

private lemma tendsto_subtype_val_Ici_atTop :
    Tendsto (fun t : Ici (0 : ℝ) ↦ (t : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun r ↦ ⟨⟨max r 0, le_max_right _ _⟩,
    fun _ h ↦ (le_max_left _ _).trans h⟩

private lemma integrableOn_clm_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {a z : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Ici 0)))
    {C : ℝ} (hz_bdd : ∀ t ≥ 0, ‖z t‖ ≤ C) :
    IntegrableOn (fun s ↦ A s (z s) + a s) (Ici 0) := by
  have hA_meas := aestronglyMeasurable_Ici_of_halfLine hA
  have ha_meas := aestronglyMeasurable_Ici_of_halfLine ha
  have hAz_meas : AEStronglyMeasurable (fun s ↦ A s (z s)) (volume.restrict (Ici 0)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (hA_meas.prodMk hz_meas)
  have hAz : IntegrableOn (fun s ↦ A s (z s)) (Ici 0) :=
    Integrable.mono' (hA_int.mul_const C) hAz_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hz_bdd s hs) (norm_nonneg _)))
  have ha' : IntegrableOn a (Ici 0) :=
    Integrable.mono' ha_int ha_meas (Eventually.of_forall fun _ ↦ le_rfl)
  exact hAz.add ha'

end HalfLineHelpers

/-! ### Half-Line Extended Evaluation, Extended Integral, and `LemmaDGL4` -/

section HalfLineExtended

/-- Extended evaluation of `x ∈ C_lim([0, ∞), E)` on `WithTop ℝ`, taking `x.limAtInf` at `⊤`,
`x ⟨t, ht⟩` for `t ≥ 0`, and `0` for `t < 0`. -/
@[expose]
noncomputable def LimitContinuousFun.evalTop {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) : WithTop ℝ → E
  | ⊤ => x.limAtInf
  | (t : ℝ) => if ht : 0 ≤ t then x ⟨t, ht⟩ else 0

/-- Definitional unfolding of `LimitContinuousFun.evalTop`. -/
lemma LimitContinuousFun.evalTop_def {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) :
    x.evalTop = fun t ↦ match t with
      | ⊤ => x.limAtInf
      | (r : ℝ) => if hr : 0 ≤ r then x ⟨r, hr⟩ else 0 :=
  rfl

@[simp]
lemma LimitContinuousFun.evalTop_top {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) : x.evalTop ⊤ = x.limAtInf :=
  rfl

lemma LimitContinuousFun.evalTop_coe {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) (t : ℝ) :
    x.evalTop (t : ℝ) = if ht : 0 ≤ t then x ⟨t, ht⟩ else 0 :=
  rfl

@[simp]
lemma LimitContinuousFun.evalTop_coe_of_nonneg {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) {t : ℝ} (ht : 0 ≤ t) :
    x.evalTop (t : ℝ) = x ⟨t, ht⟩ := by
  rw [LimitContinuousFun.evalTop_coe x t]
  exact dite_eq_left ht

lemma LimitContinuousFun.evalTop_coe_of_lt {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) {t : ℝ} (ht : t < 0) :
    x.evalTop (t : ℝ) = 0 := by
  rw [LimitContinuousFun.evalTop_coe x t]
  exact dite_eq_right (not_le.mpr ht)

@[simp]
lemma LimitContinuousFun.evalTop_zero {E : Type*} [NormedAddCommGroup E] (t : WithTop ℝ) :
    (0 : LimitContinuousFun E).evalTop t = 0 := by
  cases t with
  | top => simp
  | coe r => by_cases hr : 0 ≤ r <;> simp [LimitContinuousFun.evalTop_coe, hr]

@[simp]
lemma LimitContinuousFun.evalTop_add {E : Type*} [NormedAddCommGroup E]
    (x y : LimitContinuousFun E) (t : WithTop ℝ) :
    (x + y).evalTop t = x.evalTop t + y.evalTop t := by
  cases t with
  | top => simp
  | coe r => by_cases hr : 0 ≤ r <;> simp [LimitContinuousFun.evalTop_coe, hr]

@[simp]
lemma LimitContinuousFun.evalTop_neg {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) (t : WithTop ℝ) :
    (-x).evalTop t = -x.evalTop t := by
  cases t with
  | top =>
    simp only [LimitContinuousFun.evalTop_top]
    exact LimitContinuousFun.limAtInf_eq_of_tendsto x.tendsto_limAtInf.neg
  | coe r => by_cases hr : 0 ≤ r <;> simp [LimitContinuousFun.evalTop_coe, hr]

@[simp]
lemma LimitContinuousFun.evalTop_sub {E : Type*} [NormedAddCommGroup E]
    (x y : LimitContinuousFun E) (t : WithTop ℝ) :
    (x - y).evalTop t = x.evalTop t - y.evalTop t := by
  cases t with
  | top => simp
  | coe r => by_cases hr : 0 ≤ r <;> simp [LimitContinuousFun.evalTop_coe, hr]

@[simp]
lemma LimitContinuousFun.evalTop_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : LimitContinuousFun E) (t : WithTop ℝ) :
    (c • x).evalTop t = c • x.evalTop t := by
  cases t with
  | top => simp [LimitContinuousFun.evalTop_top x]
  | coe r => by_cases hr : 0 ≤ r <;> simp [LimitContinuousFun.evalTop_coe, hr]

theorem LimitContinuousFun.evalTop_norm_le {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) (t : WithTop ℝ) : ‖x.evalTop t‖ ≤ ‖x‖ := by
  cases t with
  | top =>
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp x.tendsto_limAtInf) ?_
    exact Eventually.of_forall fun u ↦ x.norm_apply_le u
  | coe r =>
    by_cases hr : 0 ≤ r
    · rw [LimitContinuousFun.evalTop_coe_of_nonneg x hr]; exact x.norm_apply_le ⟨r, hr⟩
    · rw [LimitContinuousFun.evalTop_coe_of_lt x (not_le.mp hr), norm_zero]; exact norm_nonneg x

theorem LimitContinuousFun.tendsto_evalTop_atTop {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) :
    Tendsto (fun t : ℝ ↦ x.evalTop t) atTop (𝓝 (x.evalTop ⊤)) := by
  rw [LimitContinuousFun.evalTop_top, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨⟨T, _⟩, hT⟩ := Metric.tendsto_atTop.mp x.tendsto_limAtInf ε hε
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  rw [LimitContinuousFun.evalTop_coe_of_nonneg x ht0]
  exact hT ⟨t, ht0⟩ ((le_max_left T 0).trans ht)

theorem LimitContinuousFun.continuousOn_evalTop {E : Type*} [NormedAddCommGroup E]
    (x : LimitContinuousFun E) :
    ContinuousOn (fun t : ℝ ↦ x.evalTop t) (Ici 0) := by
  have hcomp : Continuous (fun t : ℝ ↦ x ⟨max t 0, le_max_right t 0⟩) :=
    x.toBCF.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  refine hcomp.continuousOn.congr fun t ht ↦ ?_
  have hmax : (⟨max t 0, le_max_right t 0⟩ : Ici (0 : ℝ)) = ⟨t, ht⟩ :=
    Subtype.ext (max_eq_left ht)
  dsimp only
  rw [LimitContinuousFun.evalTop_coe_of_nonneg x ht, ← hmax]

/-- Extended Bochner integral `∫ τ..t, f(s) ds` for `τ, t ∈ [0, ∞]` (`WithTop ℝ`). -/
@[expose]
noncomputable def halfLineExtendedIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (τ t : WithTop ℝ) : E :=
  match τ, t with
  | (a : ℝ), (b : ℝ) => ∫ s in a..b, f s
  | (a : ℝ), ⊤ => ∫ s in Ioi a, f s
  | ⊤, (b : ℝ) => -∫ s in Ioi b, f s
  | ⊤, ⊤ => 0

/-- Definitional unfolding of `halfLineExtendedIntegral`. -/
lemma halfLineExtendedIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (τ t : WithTop ℝ) :
    halfLineExtendedIntegral f τ t =
      match τ, t with
      | (a : ℝ), (b : ℝ) => ∫ s in a..b, f s
      | (a : ℝ), ⊤ => ∫ s in Ioi a, f s
      | ⊤, (b : ℝ) => -∫ s in Ioi b, f s
      | ⊤, ⊤ => 0 :=
  rfl

@[simp]
lemma halfLineExtendedIntegral_coe_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    halfLineExtendedIntegral f (a : WithTop ℝ) (b : WithTop ℝ) = ∫ s in a..b, f s :=
  rfl

@[simp]
lemma halfLineExtendedIntegral_coe_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) :
    halfLineExtendedIntegral f (a : WithTop ℝ) ⊤ = ∫ s in Ioi a, f s :=
  rfl

@[simp]
lemma halfLineExtendedIntegral_top_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (b : ℝ) :
    halfLineExtendedIntegral f ⊤ (b : WithTop ℝ) = -∫ s in Ioi b, f s :=
  rfl

@[simp]
lemma halfLineExtendedIntegral_top_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    halfLineExtendedIntegral f ⊤ ⊤ = 0 :=
  rfl

theorem halfLineExtendedIntegral_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (τ t : WithTop ℝ) :
    halfLineExtendedIntegral f t τ = -halfLineExtendedIntegral f τ t := by
  cases τ with
  | top => cases t <;> simp
  | coe a => cases t with
    | top => simp
    | coe b => exact intervalIntegral.integral_symm a b

@[simp]
theorem halfLineExtendedIntegral_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (τ : WithTop ℝ) :
    halfLineExtendedIntegral f τ τ = 0 := by
  cases τ <;> simp

theorem halfLineExtendedIntegral_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ici 0)) {τ t : WithTop ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    halfLineExtendedIntegral f τ t =
      (match τ with | (a : ℝ) => ∫ s in Ioi a, f s | ⊤ => 0) -
      (match t with | (b : ℝ) => ∫ s in Ioi b, f s | ⊤ => 0) := by
  cases τ with
  | top => cases t <;> simp
  | coe a =>
    cases t with
    | top => simp
    | coe b =>
      simpa using (intervalIntegral.integral_Ioi_sub_Ioi'
        (hf.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp hτ)))
        (hf.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp ht)))).symm

theorem halfLineExtendedIntegral_add_adjacent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ici 0)) {τ₁ τ₂ τ₃ : WithTop ℝ}
    (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) (h₃ : 0 ≤ τ₃) :
    halfLineExtendedIntegral f τ₁ τ₂ + halfLineExtendedIntegral f τ₂ τ₃ =
      halfLineExtendedIntegral f τ₁ τ₃ := by
  rw [halfLineExtendedIntegral_eq_sub hf h₁ h₂, halfLineExtendedIntegral_eq_sub hf h₂ h₃,
    halfLineExtendedIntegral_eq_sub hf h₁ h₃]
  abel

theorem halfLineExtendedIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Ici 0)) (hg : IntegrableOn g (Ici 0))
    {τ t : WithTop ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    halfLineExtendedIntegral (fun s ↦ f s + g s) τ t =
      halfLineExtendedIntegral f τ t + halfLineExtendedIntegral g τ t := by
  cases τ with
  | top =>
    cases t with
    | top => simp
    | coe b =>
      simp only [halfLineExtendedIntegral_top_coe]
      rw [MeasureTheory.integral_add (hf.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp ht)))
        (hg.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp ht)))]
      abel
  | coe a =>
    cases t with
    | top =>
      simp only [halfLineExtendedIntegral_coe_top]
      exact MeasureTheory.integral_add (hf.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp hτ)))
        (hg.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp hτ)))
    | coe b =>
      simp only [halfLineExtendedIntegral_coe_coe]
      have h0 : min a b ≥ 0 := le_min (WithTop.coe_le_coe.mp hτ) (WithTop.coe_le_coe.mp ht)
      have hsub : uIcc a b ⊆ Ici 0 := fun _ hx ↦ (mem_uIcc.mp hx).elim
        (fun h ↦ h0.trans (le_trans (min_le_left _ _) h.1))
        (fun h ↦ h0.trans (le_trans (min_le_right _ _) h.1))
      exact intervalIntegral.integral_add
        (intervalIntegrable_iff.mpr (hf.mono_set (uIoc_subset_uIcc.trans hsub)))
        (intervalIntegrable_iff.mpr (hg.mono_set (uIoc_subset_uIcc.trans hsub)))

theorem halfLineExtendedIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Ici 0)) (hg : IntegrableOn g (Ici 0))
    {τ t : WithTop ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    halfLineExtendedIntegral (fun s ↦ f s - g s) τ t =
      halfLineExtendedIntegral f τ t - halfLineExtendedIntegral g τ t := by
  have h1 := halfLineExtendedIntegral_add hf (hg.neg : IntegrableOn (fun s ↦ -g s) (Ici 0)) hτ ht
  have hneg : halfLineExtendedIntegral (fun s ↦ -g s) τ t = -halfLineExtendedIntegral g τ t := by
    cases τ <;> cases t <;> simp [halfLineExtendedIntegral, integral_neg,
      intervalIntegral.integral_neg]
  simpa [sub_eq_add_neg, hneg] using h1

theorem halfLineExtendedIntegral_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hfg : f =ᵐ[volume.restrict (Ici 0)] g) {τ t : WithTop ℝ}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    halfLineExtendedIntegral f τ t = halfLineExtendedIntegral g τ t := by
  have hvol : ∀ᵐ s ∂volume, s ∈ Ici (0 : ℝ) → f s = g s :=
    (ae_restrict_iff' measurableSet_Ici).mp hfg
  cases τ with
  | top =>
    cases t with
    | top => rfl
    | coe b =>
      simp only [halfLineExtendedIntegral_top_coe]
      congr 1
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hvol] with s hs_ae hs_mem
      exact hs_ae (Ioi_subset_Ici (WithTop.coe_le_coe.mp ht) hs_mem)
  | coe a =>
    cases t with
    | top =>
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hvol] with s hs_ae hs_mem
      exact hs_ae (Ioi_subset_Ici (WithTop.coe_le_coe.mp hτ) hs_mem)
    | coe b =>
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hvol] with s hs_ae hs_mem
      have h0 : min a b ≥ 0 := le_min (WithTop.coe_le_coe.mp hτ) (WithTop.coe_le_coe.mp ht)
      exact hs_ae ((mem_uIcc.mp (uIoc_subset_uIcc hs_mem)).elim
        (fun h ↦ h0.trans (le_trans (min_le_left _ _) h.1))
        (fun h ↦ h0.trans (le_trans (min_le_right _ _) h.1)))

theorem tendsto_halfLineExtendedIntegral_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntegrableOn f (Ici 0)) {τ : WithTop ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ halfLineExtendedIntegral f τ t) atTop
      (𝓝 (halfLineExtendedIntegral f τ ⊤)) := by
  cases τ with
  | top =>
    simpa [halfLineExtendedIntegral_top_top] using
      (tendsto_integral_Ioi_zero (f := f) (μ := volume) tendsto_id).neg
  | coe a =>
    exact intervalIntegral_tendsto_integral_Ioi a
      (hf.mono_set (Ioi_subset_Ici (WithTop.coe_le_coe.mp hτ))) tendsto_id

theorem continuousOn_halfLineExtendedIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntegrableOn f (Ici 0)) {τ : WithTop ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun t : ℝ ↦ halfLineExtendedIntegral f τ t) (Ici 0) := by
  have hsub : ∀ t ≥ (0 : ℝ), halfLineExtendedIntegral f τ t =
      halfLineExtendedIntegral f τ 0 + ∫ s in (0 : ℝ)..t, f s := fun t ht ↦ by
    have h := (halfLineExtendedIntegral_add_adjacent hf hτ le_rfl (WithTop.coe_le_coe.mpr ht)).symm
    rwa [show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl,
      halfLineExtendedIntegral_coe_coe] at h
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (Ici 0) := by
    intro t ht
    have h0t1 : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have hint : IntervalIntegrable f volume 0 (t + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h0t1).mpr
        (hf.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
    have hcont_Icc : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Icc 0 (t + 1)) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc (a := (0 : ℝ)) (b := t + 1))
      rwa [uIcc_of_le h0t1] at hprim
    rcases ht.eq_or_lt with rfl | hpos
    · refine (hcont_Icc 0 ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with u h1 h0
      exact ⟨h0, h1.le.trans (by linarith)⟩
    · refine (hcont_Icc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hpos (lt_add_one t))] with u hu
      exact ⟨hu.1.le, hu.2.le⟩
  exact (continuousOn_const.add hcont).congr fun t ht ↦ hsub t ht

theorem norm_halfLineExtendedIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} (hg : IntegrableOn g (Ici 0))
    (hfg : ∀ s ≥ 0, ‖f s‖ ≤ g s) {τ t : WithTop ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    ‖halfLineExtendedIntegral f τ t‖ ≤
      if τ ≤ t then halfLineExtendedIntegral g τ t else halfLineExtendedIntegral g t τ := by
  have hordered : ∀ u v : WithTop ℝ, 0 ≤ u → u ≤ v →
      ‖halfLineExtendedIntegral f u v‖ ≤ halfLineExtendedIntegral g u v := by
    intro u v hu huv
    cases u with
    | top => obtain rfl : v = ⊤ := top_le_iff.mp huv; simp
    | coe a =>
      have ha := WithTop.coe_le_coe.mp hu
      cases v with
      | top =>
        refine norm_integral_le_of_norm_le (hg.mono_set (Ioi_subset_Ici ha)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hfg s (ha.trans hs.le)
      | coe b =>
        have hba := WithTop.coe_le_coe.mp huv
        refine intervalIntegral.norm_integral_le_of_norm_le hba
          (Eventually.of_forall fun s hs ↦ hfg s (ha.trans hs.1.le)) ?_
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba]
        exact hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ici ha))
  rcases le_total τ t with hle | hle
  · rw [ite_eq_left hle]; exact hordered τ t hτ hle
  · rcases hle.eq_or_lt with rfl | hlt
    · simp
    · rw [ite_eq_right hlt.not_ge, ← norm_neg, ← halfLineExtendedIntegral_symm f τ t]
      exact hordered t τ ht hle

end HalfLineExtended

section LemmaDGL4Section

private lemma halfLineExtendedIntegral_abs_le_Ioi {c : ℝ → ℝ} (hc_int : IntegrableOn c (Ici 0))
    (hc_nn : ∀ s ≥ 0, 0 ≤ c s) {τ t : WithTop ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    |halfLineExtendedIntegral c τ t| ≤ ∫ s in Ioi 0, c s := by
  have htail : ∀ u : WithTop ℝ, 0 ≤ u →
      0 ≤ (match u with | (a : ℝ) => ∫ s in Ioi a, c s | ⊤ => 0) ∧
      (match u with | (a : ℝ) => ∫ s in Ioi a, c s | ⊤ => 0) ≤ ∫ s in Ioi 0, c s := by
    intro u hu
    cases u with
    | top => exact ⟨le_rfl, setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hc_nn s hs.le⟩
    | coe a =>
      have ha := WithTop.coe_le_coe.mp hu
      refine ⟨setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hc_nn s (ha.trans hs.le), ?_⟩
      exact setIntegral_mono_set (hc_int.mono_set Ioi_subset_Ici_self)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hc_nn s hs.le)
        (Eventually.of_forall fun s hs ↦ ha.trans_lt hs)
  rw [halfLineExtendedIntegral_eq_sub hc_int hτ ht]
  cases τ <;> cases t <;>
    · have h1 := htail _ hτ
      have h2 := htail _ ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma intervalIntegral_mul_pow_of_hasDerivWithinAt {a b : ℝ} (hab : a ≤ b)
    {F f' : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivWithinAt F (f' s) (Ioi s) s)
    (hint : IntervalIntegrable f' volume a b) (m : ℕ) :
    ∫ s in a..b, f' s * F s ^ m = (F b ^ (m + 1) - F a ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hderiv : ∀ s ∈ Ioo a b,
      HasDerivWithinAt (fun r ↦ F r ^ (m + 1) / ((m : ℝ) + 1)) (f' s * F s ^ m) (Ioi s) s := by
    intro s hs
    have hpow := ((hf' s hs).fun_pow (m + 1)).div_const ((m : ℝ) + 1)
    convert hpow using 1
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm]
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn (hF.fun_pow m))).bddAbove
  have hF_meas : AEStronglyMeasurable (fun s ↦ F s ^ m) (volume.restrict (Ioc a b)) :=
    ((hF.fun_pow m).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hf'_int : IntegrableOn f' (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  have hint_prod : IntervalIntegrable (fun s ↦ f' s * F s ^ m) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.mono' (hf'_int.norm.mul_const K) (hf'_int.aestronglyMeasurable.mul hF_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK ⟨s, Ioc_subset_Icc_self hs, rfl⟩) (abs_nonneg _)
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((hF.fun_pow (m + 1)).div_const _) hderiv hint_prod

private lemma halfLine_c_pow_integral {c : ℝ → ℝ} (hc_pc : IsLocallyPiecewiseContinuousHalfLine c)
    (hc_int : IntegrableOn c (Ici 0)) (hc_nonneg : ∀ s ≥ 0, 0 ≤ c s)
    {τ : WithTop ℝ} (hτ : 0 ≤ τ) (m : ℕ) {t : WithTop ℝ} (ht : 0 ≤ t) :
    (if τ ≤ t then halfLineExtendedIntegral (fun s ↦ c s * |halfLineExtendedIntegral c τ s| ^ m) τ t
      else halfLineExtendedIntegral (fun s ↦ c s * |halfLineExtendedIntegral c τ s| ^ m) t τ) =
        |halfLineExtendedIntegral c τ t| ^ (m + 1) / ((m : ℝ) + 1) := by
  let C : WithTop ℝ → ℝ := fun u ↦ |halfLineExtendedIntegral c τ u|
  have hc_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable c volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hc_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ici ha)))
  have hC_sub_eq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      (τ ≤ (a : WithTop ℝ) → ∫ s in a..b, c s * C s ^ m =
        (C b ^ (m + 1) - C a ^ (m + 1)) / ((m : ℝ) + 1)) ∧
      ((b : WithTop ℝ) ≤ τ → ∫ s in a..b, c s * C s ^ m =
        (C a ^ (m + 1) - C b ^ (m + 1)) / ((m : ℝ) + 1)) := by
    let F : ℝ → ℝ := fun r ↦ halfLineExtendedIntegral c τ 0 + ∫ u in (0 : ℝ)..r, c u
    have hF_eq (r : ℝ) (hr : 0 ≤ r) : F r = halfLineExtendedIntegral c τ r := by
      have h := halfLineExtendedIntegral_add_adjacent hc_int hτ le_rfl (WithTop.coe_le_coe.mpr hr)
      rwa [show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl,
        halfLineExtendedIntegral_coe_coe] at h
    have hF_cont : ContinuousOn F (Icc a b) :=
      ((continuousOn_halfLineExtendedIntegral hc_int hτ).mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha))).congr fun r hr ↦ hF_eq r (ha.trans hr.1)
    have hderiv : ∀ s ∈ Ioo a b, HasDerivWithinAt F (c s) (Ioi s) s := fun s hs ↦ by
      have hmeas_s : StronglyMeasurableAtFilter c (𝓝[>] s) :=
        ⟨Ioi s, self_mem_nhdsWithin,
          (aestronglyMeasurable_Ici_of_halfLine hc_pc).mono_measure
            (Measure.restrict_mono (Ioi_subset_Ici (ha.trans hs.1.le)) le_rfl)⟩
      simpa [F] using (intervalIntegral.integral_hasDerivWithinAt_right
        (hc_le 0 s le_rfl (ha.trans hs.1.le)) hmeas_s
        ((hc_pc.1 s (ha.trans hs.1.le)).mono Ioi_subset_Ici_self)).const_add
        (halfLineExtendedIntegral c τ 0)
    have hint_f := hc_le a b ha hab
    have hI := intervalIntegral_mul_pow_of_hasDerivWithinAt hab hF_cont hderiv hint_f m
    have hF_sign : ∀ r ∈ Icc a b,
        (τ ≤ (a : WithTop ℝ) → 0 ≤ F r) ∧ ((b : WithTop ℝ) ≤ τ → F r ≤ 0) := fun r hr ↦ by
      rw [hF_eq r (ha.trans hr.1)]
      refine ⟨fun hτa ↦ ?_, fun hbτ ↦ ?_⟩
      · cases τ with
        | top => exfalso; exact (WithTop.coe_lt_top a).not_ge hτa
        | coe τ₀ =>
          exact intervalIntegral.integral_nonneg
            ((WithTop.coe_le_coe.mp hτa).trans hr.1)
            fun u hu ↦ hc_nonneg u ((WithTop.coe_le_coe.mp hτ).trans hu.1)
      · rw [← neg_nonneg]
        cases τ with
        | top =>
          simp only [halfLineExtendedIntegral_top_coe, neg_neg]
          exact setIntegral_nonneg measurableSet_Ioi
            fun u hu ↦ hc_nonneg u (ha.trans (hr.1.trans hu.le))
        | coe τ₀ =>
          rw [halfLineExtendedIntegral_coe_coe, ← intervalIntegral.integral_symm]
          exact intervalIntegral.integral_nonneg (hr.2.trans (WithTop.coe_le_coe.mp hbτ))
            fun u hu ↦ hc_nonneg u (ha.trans (hr.1.trans hu.1))
    refine ⟨fun hτa ↦ ?_, fun hbτ ↦ ?_⟩
    · have hcongr : ∫ s in a..b, c s * C s ^ m = ∫ s in a..b, c s * F s ^ m :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hab] at hs
          rw [show C s = F s by
            dsimp only [C]; rw [← hF_eq s (ha.trans hs.1), abs_of_nonneg ((hF_sign s hs).1 hτa)]]
      rw [hcongr, hI]
      have ha_eq : C a = F a := by
        dsimp only [C]; rw [← hF_eq a ha, abs_of_nonneg ((hF_sign a (left_mem_Icc.mpr hab)).1 hτa)]
      have hb_eq : C b = F b := by
        dsimp only [C]
        rw [← hF_eq b (ha.trans hab), abs_of_nonneg ((hF_sign b (right_mem_Icc.mpr hab)).1 hτa)]
      rw [ha_eq, hb_eq]
    · have hF_neg : ContinuousOn (fun r ↦ -F r) (Icc a b) := fun r hr ↦ (hF_cont r hr).neg
      have hI_neg := intervalIntegral_mul_pow_of_hasDerivWithinAt hab hF_neg
        (fun s hs ↦ (hderiv s hs).neg) hint_f.neg m
      have hcongr : ∫ s in a..b, c s * C s ^ m = -(∫ s in a..b, (-c s) * (-F s) ^ m) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hab] at hs
        have hCs : C s = -F s := by
          dsimp only [C]; rw [← hF_eq s (ha.trans hs.1), abs_of_nonpos ((hF_sign s hs).2 hbτ)]
        rw [hCs]; ring
      rw [hcongr, hI_neg]
      have ha_eq : C a = -F a := by
        dsimp only [C]; rw [← hF_eq a ha, abs_of_nonpos ((hF_sign a (left_mem_Icc.mpr hab)).2 hbτ)]
      have hb_eq : C b = -F b := by
        dsimp only [C]
        rw [← hF_eq b (ha.trans hab), abs_of_nonpos ((hF_sign b (right_mem_Icc.mpr hab)).2 hbτ)]
      rw [ha_eq, hb_eq]; ring
  have hint_prod : IntegrableOn (fun s ↦ c s * C s ^ m) (Ici 0) := by
    have hc_m := aestronglyMeasurable_Ici_of_halfLine hc_pc
    have hC_m : AEStronglyMeasurable (fun s : ℝ ↦ C s ^ m) (volume.restrict (Ici 0)) :=
      (((continuous_abs.comp_continuousOn
        (continuousOn_halfLineExtendedIntegral hc_int hτ)).fun_pow m).aestronglyMeasurable
        measurableSet_Ici)
    refine Integrable.mono' (hc_int.mul_const ((∫ u in Ioi 0, c u) ^ m)) (hc_m.mul hC_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hCs_bound := halfLineExtendedIntegral_abs_le_Ioi hc_int hc_nonneg hτ
      (WithTop.coe_le_coe.mpr hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg s hs),
      abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hCs_bound m) (hc_nonneg s hs)
  rcases le_total τ t with hle | hle
  · rw [ite_eq_left hle]
    cases τ with
    | top => obtain rfl : t = ⊤ := top_le_iff.mp hle; simp
    | coe τ₀ =>
      have hτ₀ := WithTop.coe_le_coe.mp hτ
      have hCτ₀ : C τ₀ = 0 := by simp [C]
      have hCτ₀_pow : C τ₀ ^ (m + 1) = 0 := by simp [hCτ₀, zero_pow (Nat.succ_ne_zero m)]
      cases t with
      | coe b =>
        simpa [C, hCτ₀] using (hC_sub_eq τ₀ b hτ₀ (WithTop.coe_le_coe.mp hle)).1 le_rfl
      | top =>
        have hL := intervalIntegral_tendsto_integral_Ioi τ₀
          (hint_prod.mono_set (Ioi_subset_Ici hτ₀)) tendsto_id
        have hC_tend : Tendsto (fun b : ℝ ↦ C b) atTop (𝓝 (C ⊤)) :=
          (tendsto_halfLineExtendedIntegral_atTop hc_int hτ).abs
        have hR : Tendsto (fun b : ℝ ↦ (C b ^ (m + 1) - C τ₀ ^ (m + 1)) / ((m : ℝ) + 1)) atTop
            (𝓝 (C ⊤ ^ (m + 1) / ((m : ℝ) + 1))) := by
          simpa [C, hCτ₀_pow] using
            ((hC_tend.pow (m + 1)).sub_const (C τ₀ ^ (m + 1))).div_const ((m : ℝ) + 1)
        have hL' : Tendsto (fun b : ℝ ↦ (C b ^ (m + 1) - C τ₀ ^ (m + 1)) / ((m : ℝ) + 1)) atTop
            (𝓝 (∫ s in Ioi τ₀, c s * C s ^ m)) :=
          hL.congr' (eventually_ge_atTop τ₀ |>.mono fun b hb ↦ (hC_sub_eq τ₀ b hτ₀ hb).1 le_rfl)
        exact tendsto_nhds_unique hL' hR
  · rcases hle.eq_or_lt with rfl | hlt
    · simp
    · rw [ite_eq_right hlt.not_ge]
      cases t with
      | top => exact absurd le_top hlt.not_ge
      | coe b =>
        have hb := WithTop.coe_le_coe.mp ht
        cases τ with
        | coe τ₀ =>
          have hCτ₀ : C τ₀ = 0 := by simp [C]
          simpa [C, hCτ₀] using (hC_sub_eq b τ₀ hb (WithTop.coe_le_coe.mp hle)).2 le_rfl
        | top =>
          have hL := intervalIntegral_tendsto_integral_Ioi b
            (hint_prod.mono_set (Ioi_subset_Ici hb)) tendsto_id
          have hC_tend : Tendsto (fun r : ℝ ↦ C r) atTop (𝓝 0) := by
            simpa [C] using (tendsto_halfLineExtendedIntegral_atTop hc_int le_top).abs
          have hR : Tendsto (fun r : ℝ ↦ (C b ^ (m + 1) - C r ^ (m + 1)) / ((m : ℝ) + 1)) atTop
              (𝓝 (C b ^ (m + 1) / ((m : ℝ) + 1))) := by
            simpa [zero_pow (Nat.succ_ne_zero m)] using
              (tendsto_const_nhds.sub (hC_tend.pow (m + 1))).div_const ((m : ℝ) + 1)
          have hL' : Tendsto (fun r : ℝ ↦ (C b ^ (m + 1) - C r ^ (m + 1)) / ((m : ℝ) + 1)) atTop
              (𝓝 (∫ s in Ioi b, c s * C s ^ m)) :=
            hL.congr' (eventually_ge_atTop b |>.mono fun r hr ↦ (hC_sub_eq b r hb hr).2 le_top)
          exact tendsto_nhds_unique hL' hR

/-- **Half-line linear integral equation on `C_lim([0, ∞), E)`**: if `A` and `a` are locally
piecewise continuous on `[0, ∞)` with `‖A ·‖, ‖a ·‖` integrable on `[0, ∞)`, then for every
`ζ ∈ C_lim([0, ∞), E)` and every `τ ∈ [0, ∞]`, there exists a unique `x ∈ C_lim([0, ∞), E)`
solving `ζ(t) = x(t) - ∫ τ..t, (A(s) x(s) + a(s)) ds` for all `t ∈ [0, ∞]`. -/
theorem existsUnique_limitContinuousFun_linearIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : LimitContinuousFun E) {τ : WithTop ℝ} (hτ : 0 ≤ τ) :
    ∃ x : LimitContinuousFun E,
      (∀ t : WithTop ℝ, 0 ≤ t →
        ζ.evalTop t = x.evalTop t -
          halfLineExtendedIntegral (fun s ↦ A s (x.evalTop s) + a s) τ t) ∧
      (∀ y : LimitContinuousFun E,
        (∀ t : WithTop ℝ, 0 ≤ t →
          ζ.evalTop t = y.evalTop t -
            halfLineExtendedIntegral (fun s ↦ A s (y.evalTop s) + a s) τ t) →
        y = x) := by
  let c : ℝ → ℝ := fun s ↦ ‖A s‖
  have hc_pc : IsLocallyPiecewiseContinuousHalfLine c := hA.comp_continuous continuous_norm
  let C : WithTop ℝ → ℝ := fun t ↦ |halfLineExtendedIntegral c τ t|
  have hint_fn (f : LimitContinuousFun E) :
      IntegrableOn (fun s ↦ A s (f.evalTop s) + a s) (Ici 0) :=
    integrableOn_clm_add hA ha hA_int ha_int
      (f.continuousOn_evalTop.aestronglyMeasurable (μ := volume) measurableSet_Ici)
      fun s _ ↦ f.evalTop_norm_le s
  let T : LimitContinuousFun E → LimitContinuousFun E := fun f ↦
    let g : ℝ → E := fun s ↦ A s (f.evalTop s) + a s
    let hg := hint_fn f
    let lim : E := ζ.evalTop ⊤ + halfLineExtendedIntegral g τ ⊤
    have hcont : Continuous (fun t : Ici (0 : ℝ) ↦
        ζ.evalTop t.1 + halfLineExtendedIntegral g τ t.1) :=
      (ζ.continuousOn_evalTop.add (continuousOn_halfLineExtendedIntegral hg hτ)).domRestrict
    have htend : Tendsto (fun t : Ici (0 : ℝ) ↦
        ζ.evalTop t.1 + halfLineExtendedIntegral g τ t.1) atTop (𝓝 lim) :=
      (ζ.tendsto_evalTop_atTop.comp tendsto_subtype_val_Ici_atTop).add
        ((tendsto_halfLineExtendedIntegral_atTop hg hτ).comp tendsto_subtype_val_Ici_atTop)
    let B : ℝ := ‖ζ‖ + ∫ s in Ioi (0 : ℝ), (‖A s‖ * ‖f‖ + ‖a s‖)
    have hbdd : ∀ t : Ici (0 : ℝ), ‖ζ.evalTop t.1 + halfLineExtendedIntegral g τ t.1‖ ≤ B :=
      fun t ↦ by
        have hmaj_int : IntegrableOn (fun s ↦ ‖A s‖ * ‖f‖ + ‖a s‖) (Ici 0) :=
          (hA_int.mul_const ‖f‖).add ha_int
        have hmaj := norm_halfLineExtendedIntegral_le (f := g)
          (g := fun s ↦ ‖A s‖ * ‖f‖ + ‖a s‖) hmaj_int (fun s _ ↦ (norm_add_le _ _).trans
          (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (f.evalTop_norm_le s) (norm_nonneg _))) le_rfl))
          hτ (WithTop.coe_le_coe.mpr t.2)
        have hle_Ioi : (if τ ≤ (t.1 : WithTop ℝ) then
            halfLineExtendedIntegral (fun s ↦ ‖A s‖ * ‖f‖ + ‖a s‖) τ t.1
            else halfLineExtendedIntegral (fun s ↦ ‖A s‖ * ‖f‖ + ‖a s‖) t.1 τ) ≤
            ∫ s in Ioi (0 : ℝ), (‖A s‖ * ‖f‖ + ‖a s‖) := by
          split_ifs with hle
          · exact (le_abs_self _).trans (halfLineExtendedIntegral_abs_le_Ioi hmaj_int
              (fun _ _ ↦ by positivity) hτ (WithTop.coe_le_coe.mpr t.2))
          · exact (le_abs_self _).trans (halfLineExtendedIntegral_abs_le_Ioi hmaj_int
              (fun _ _ ↦ by positivity) (WithTop.coe_le_coe.mpr t.2) hτ)
        exact (norm_add_le _ _).trans (add_le_add (ζ.evalTop_norm_le t.1) (hmaj.trans hle_Ioi))
    ⟨_root_.BoundedContinuousFunction.ofNormedAddCommGroup _ hcont B hbdd, ⟨lim, htend⟩⟩
  have hT_eval (f : LimitContinuousFun E) (t : WithTop ℝ) (ht : 0 ≤ t) :
      (T f).evalTop t = ζ.evalTop t +
        halfLineExtendedIntegral (fun s ↦ A s (f.evalTop s) + a s) τ t := by
    cases t with
    | top =>
      rw [LimitContinuousFun.evalTop_top]
      exact LimitContinuousFun.limAtInf_eq_of_tendsto ((T f).tendsto_limAtInf) |>.symm.trans
        (LimitContinuousFun.limAtInf_eq_of_tendsto
          ((ζ.tendsto_evalTop_atTop.comp tendsto_subtype_val_Ici_atTop).add
            ((tendsto_halfLineExtendedIntegral_atTop (hint_fn f) hτ).comp
              tendsto_subtype_val_Ici_atTop)))
    | coe r =>
      have hr := WithTop.coe_le_coe.mp ht
      rw [LimitContinuousFun.evalTop_coe_of_nonneg _ hr,
        LimitContinuousFun.evalTop_coe_of_nonneg _ hr]
      change ζ.evalTop r + halfLineExtendedIntegral _ τ r = _
      rw [LimitContinuousFun.evalTop_coe_of_nonneg _ hr]
  have hC_le_c₀ (t : WithTop ℝ) (ht : 0 ≤ t) : C t ≤ ∫ s in Ioi 0, c s :=
    halfLineExtendedIntegral_abs_le_Ioi hA_int (fun _ _ ↦ norm_nonneg _) hτ ht
  have hLip : ∀ m ≥ 1, ∀ f₁ ∈ (Set.univ : Set (LimitContinuousFun E)),
      ∀ f₂ ∈ (Set.univ : Set (LimitContinuousFun E)),
      dist (T^[m] f₁) (T^[m] f₂) ≤
        ((∫ s in Ioi 0, ‖A s‖) ^ m / (m.factorial : ℝ)) * dist f₁ f₂ := by
    intro m hm f₁ _ f₂ _
    have hstep : ∀ n : ℕ, ∀ t : WithTop ℝ, 0 ≤ t →
        ‖(T^[n] f₁).evalTop t - (T^[n] f₂).evalTop t‖ ≤
          (C t ^ n / (n.factorial : ℝ)) * dist f₁ f₂ := by
      intro n
      induction n with
      | zero =>
        intro t _
        simpa [← _root_.dist_eq_norm] using (f₁ - f₂).evalTop_norm_le t
      | succ k ih =>
        intro t ht
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hT_eval _ t ht, hT_eval _ t ht, add_sub_add_left_eq_sub,
          ← halfLineExtendedIntegral_sub (hint_fn _) (hint_fn _) hτ ht]
        have hdiff : (fun s ↦ (A s ((T^[k] f₁).evalTop s) + a s) -
            (A s ((T^[k] f₂).evalTop s) + a s)) =
            fun s ↦ A s ((T^[k] f₁).evalTop s - (T^[k] f₂).evalTop s) := by
          ext s; simp [map_sub]
        rw [hdiff]
        have hC_meas : AEStronglyMeasurable (fun s : ℝ ↦ C s ^ k) (volume.restrict (Ici 0)) :=
          (((continuous_abs.comp_continuousOn
            (continuousOn_halfLineExtendedIntegral hA_int hτ)).fun_pow k).aestronglyMeasurable
            measurableSet_Ici)
        have hcC_meas : AEStronglyMeasurable (fun s ↦ c s * C s ^ k)
            (volume.restrict (Ici 0)) :=
          (aestronglyMeasurable_Ici_of_halfLine hc_pc).mul hC_meas
        have hmaj_int : IntegrableOn (fun s ↦ (c s * C s ^ k) * (dist f₁ f₂ / (k.factorial : ℝ)))
            (Ici 0) := by
          refine Integrable.mono'
            (hA_int.mul_const ((∫ u in Ioi 0, c u) ^ k * (dist f₁ f₂ / (k.factorial : ℝ))))
            (hcC_meas.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (pow_nonneg (abs_nonneg _) k), abs_of_nonneg (by positivity)]
          calc c s * C s ^ k * (dist f₁ f₂ / (k.factorial : ℝ))
              ≤ c s * (∫ u in Ioi 0, c u) ^ k * (dist f₁ f₂ / (k.factorial : ℝ)) := by
                gcongr; exact hC_le_c₀ s (WithTop.coe_le_coe.mpr hs)
            _ = c s * ((∫ u in Ioi 0, c u) ^ k * (dist f₁ f₂ / (k.factorial : ℝ))) := by ring
        have hmaj := norm_halfLineExtendedIntegral_le hmaj_int (fun s hs ↦ by
          calc ‖A s ((T^[k] f₁).evalTop s - (T^[k] f₂).evalTop s)‖
              ≤ c s * ‖(T^[k] f₁).evalTop s - (T^[k] f₂).evalTop s‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ c s * ((C s ^ k / (k.factorial : ℝ)) * dist f₁ f₂) :=
                mul_le_mul_of_nonneg_left (ih s (WithTop.coe_le_coe.mpr hs)) (norm_nonneg _)
            _ = (c s * C s ^ k) * (dist f₁ f₂ / (k.factorial : ℝ)) := by ring) hτ ht
        refine hmaj.trans_eq ?_
        have hpull (u v : WithTop ℝ) :
            halfLineExtendedIntegral (fun s ↦ (c s * C s ^ k) * (dist f₁ f₂ / (k.factorial : ℝ)))
              u v =
            halfLineExtendedIntegral (fun s ↦ c s * C s ^ k) u v *
              (dist f₁ f₂ / (k.factorial : ℝ)) := by
          cases u <;> cases v <;> simp [halfLineExtendedIntegral, integral_mul_const,
            intervalIntegral.integral_mul_const]
        have hid := halfLine_c_pow_integral hc_pc hA_int (fun _ _ ↦ norm_nonneg _) hτ k ht
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        by_cases hle : τ ≤ t
        · rw [ite_eq_left hle] at hid ⊢
          rw [hpull, hid, Nat.factorial_succ]
          dsimp only [C]; push_cast; field_simp [hkf, hk1]
        · rw [ite_eq_right hle] at hid ⊢
          rw [hpull, hid, Nat.factorial_succ]
          dsimp only [C]; push_cast; field_simp [hkf, hk1]
    rw [_root_.dist_eq_norm, LimitContinuousFun.norm_le_iff (by positivity)]
    intro ⟨t, ht⟩
    have hpt := hstep m (t : WithTop ℝ) (WithTop.coe_le_coe.mpr ht)
    simp only [LimitContinuousFun.evalTop_coe_of_nonneg _ ht] at hpt
    change ‖(T^[m] f₁) ⟨t, ht⟩ - (T^[m] f₂) ⟨t, ht⟩‖ ≤ _
    refine hpt.trans ?_
    have hC_le := hC_le_c₀ t (WithTop.coe_le_coe.mpr ht)
    have hC_nn : 0 ≤ C t := abs_nonneg _
    gcongr
  obtain ⟨x, _, hx_fix, hx_uniq, _⟩ := weissinger_fixed_point (X := LimitContinuousFun E)
    ⟨0, trivial⟩ isClosed_univ (fun m _ ↦ by positivity)
    (Real.summable_pow_div_factorial (∫ s in Ioi 0, ‖A s‖)) (A := T) (fun _ _ ↦ trivial) hLip
  refine ⟨x, fun t ht ↦ ?_, fun y hy ↦ hx_uniq y trivial ?_⟩
  · have h := hT_eval x t ht
    rw [hx_fix] at h; rw [h]; abel
  · ext ⟨r, hr⟩
    have hyr := hy r (WithTop.coe_le_coe.mpr hr)
    have hT := hT_eval y r (WithTop.coe_le_coe.mpr hr)
    simp only [LimitContinuousFun.evalTop_coe_of_nonneg _ hr] at hyr hT
    rw [hT, hyr]; abel

/-- Finite-`τ` specialization of `existsUnique_limitContinuousFun_linearIntegral`. -/
theorem existsUnique_limitContinuousFun_linearIntegral_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : LimitContinuousFun E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ x : LimitContinuousFun E,
      (∀ t : ℝ, ∀ ht : 0 ≤ t,
        ζ ⟨t, ht⟩ = x ⟨t, ht⟩ - ∫ s in τ..t, (A s (x.evalTop s) + a s)) ∧
      (ζ.limAtInf = x.limAtInf - ∫ s in Ioi τ, (A s (x.evalTop s) + a s)) ∧
      (∀ y : LimitContinuousFun E,
        (∀ t : ℝ, ∀ ht : 0 ≤ t,
          ζ ⟨t, ht⟩ = y ⟨t, ht⟩ - ∫ s in τ..t, (A s (y.evalTop s) + a s)) →
        y = x) := by
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_limitContinuousFun_linearIntegral hA ha hA_int ha_int ζ
    (WithTop.coe_le_coe.mpr hτ)
  refine ⟨x, fun t ht ↦ by simpa [ht] using hx t (WithTop.coe_le_coe.mpr ht),
    by simpa using hx ⊤ le_top, fun y hy ↦ hx_uniq y fun t ht ↦ ?_⟩
  cases t with
  | coe r =>
    have hr := WithTop.coe_le_coe.mp ht
    simpa [hr] using hy r hr
  | top =>
    have hg_int := integrableOn_clm_add hA ha hA_int ha_int
      (y.continuousOn_evalTop.aestronglyMeasurable (μ := volume) measurableSet_Ici)
      fun s _ ↦ y.evalTop_norm_le s
    have htend_rhs := y.tendsto_evalTop_atTop.sub
      (tendsto_halfLineExtendedIntegral_atTop hg_int (WithTop.coe_le_coe.mpr hτ))
    have hev : ∀ᶠ r : ℝ in atTop, ζ.evalTop r = y.evalTop r -
        halfLineExtendedIntegral (fun s ↦ A s (y.evalTop s) + a s) τ r :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by simpa [hr] using hy r hr
    exact tendsto_nhds_unique (ζ.tendsto_evalTop_atTop.congr' hev) htend_rhs

/-- Infinite-horizon (`τ = ⊤`) specialization of `existsUnique_limitContinuousFun_linearIntegral`.
-/
theorem existsUnique_limitContinuousFun_linearIntegral_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : LimitContinuousFun E) :
    ∃ x : LimitContinuousFun E,
      (∀ t : ℝ, ∀ ht : 0 ≤ t,
        ζ ⟨t, ht⟩ = x ⟨t, ht⟩ + ∫ s in Ioi t, (A s (x.evalTop s) + a s)) ∧
      (ζ.limAtInf = x.limAtInf) ∧
      (∀ y : LimitContinuousFun E,
        (∀ t : ℝ, ∀ ht : 0 ≤ t,
          ζ ⟨t, ht⟩ = y ⟨t, ht⟩ + ∫ s in Ioi t, (A s (y.evalTop s) + a s)) →
        y = x) := by
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_limitContinuousFun_linearIntegral hA ha hA_int ha_int ζ
    le_top
  refine ⟨x, fun t ht ↦ by simpa [ht, sub_neg_eq_add] using hx t (WithTop.coe_le_coe.mpr ht),
    by simpa using hx ⊤ le_top, fun y hy ↦ hx_uniq y fun t ht ↦ ?_⟩
  cases t with
  | coe r =>
    have hr := WithTop.coe_le_coe.mp ht
    simpa [hr, sub_neg_eq_add] using hy r hr
  | top =>
    have hg_int := integrableOn_clm_add hA ha hA_int ha_int
      (y.continuousOn_evalTop.aestronglyMeasurable (μ := volume) measurableSet_Ici)
      fun s _ ↦ y.evalTop_norm_le s
    have htend_rhs : Tendsto (fun r : ℝ ↦ y.evalTop r -
        halfLineExtendedIntegral (fun s ↦ A s (y.evalTop s) + a s) ⊤ r) atTop
        (𝓝 (y.evalTop ⊤ - 0)) := by
      simpa using y.tendsto_evalTop_atTop.sub (tendsto_halfLineExtendedIntegral_atTop hg_int le_top)
    have hev : ∀ᶠ r : ℝ in atTop, ζ.evalTop r = y.evalTop r -
        halfLineExtendedIntegral (fun s ↦ A s (y.evalTop s) + a s) ⊤ r :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
        simpa [hr, sub_neg_eq_add] using hy r hr
    simpa using tendsto_nhds_unique (ζ.tendsto_evalTop_atTop.congr' hev) htend_rhs

end LemmaDGL4Section

/-! ### Linear Piecewise-`C¹` Differential Equations (`LemmaDGL5` and `LemmaDGL6`) -/

section LinearODEs

private lemma intervalIntegral_deriv_eq_sub_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {y : ℝ → E} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, deriv y s = y v - y u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨p, _, hC1⟩ := hy.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv y s = y d - y c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv (Icc_subset_Icc hu.1 hv.2)
  · have hC1_cd := hC1 c d hsub hdisj
    have hdiff : ∀ s ∈ uIoo c d, DifferentiableAt ℝ y s := fun s hs ↦ by
      rw [uIoo_of_le hcd] at hs
      exact (hC1_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
    have hint : IntervalIntegrable (deriv y) volume c d :=
      hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd)))
    exact intervalIntegral.integral_deriv_eq_sub_uIoo
      (uIcc_of_le hcd ▸ hC1_cd.continuousOn) hdiff hint
  · have hint1 : IntervalIntegrable (deriv y) volume c m :=
      hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
        (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩))
    have hint2 : IntervalIntegrable (deriv y) volume m d :=
      hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
    abel

private lemma intervalIntegral_eq_sub_of_isPiecewiseC1On_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {y g : ℝ → E} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b)
    {F : Finset ℝ} (hF : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (g t) t)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, g s = y v - y u := by
  rw [← intervalIntegral_deriv_eq_sub_of_isPiecewiseC1On hy hab hu hv]
  refine intervalIntegral.integral_congr_ae ?_
  have hzero : volume ((F : Set ℝ) ∪ {a, b}) = 0 :=
    (F.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume
  have hae : ∀ᵐ s ∂volume, s ∉ ((F : Set ℝ) ∪ {a, b}) :=
    compl_mem_ae_iff.mpr (by simpa using hzero)
  filter_upwards [hae] with s hs_not hs_mem
  have hs_Icc : s ∈ Icc a b :=
    (uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
      (uIoc_subset_uIcc hs_mem)
  exact ((hF s ⟨⟨hs_Icc.1.lt_of_ne' (fun h ↦ hs_not (Or.inr (Or.inl h))),
    hs_Icc.2.lt_of_ne (fun h ↦ hs_not (Or.inr (Or.inr h)))⟩,
    fun h ↦ hs_not (Or.inl h)⟩).deriv).symm

/-- **Finite-interval linear ODE (`t₀ < t₁`)**: for `A, a ∈ PC([t₀, t₁])`, `ζ ∈ E`, and
`τ ∈ [t₀, t₁]`, there exists a unique `x ∈ PC₁([t₀, t₁], E)` satisfying `x(τ) = ζ` and
`pwDeriv x t₁ t = A(t) x(t) + a(t)` for all `t ∈ [t₀, t₁]` (and `HasDerivAt x (A(t) x(t) + a(t)) t`
outside finitely many points). Uniqueness holds among all `y ∈ PC₁([t₀, t₁], E)` with `y(τ) = ζ`
solving the ODE off any finite subset of `(t₀, t₁)`. -/
theorem existsUnique_isPiecewiseC1On_linearODE {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t₁ τ : ℝ}
    (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn A t₀ t₁)
    (ha : IsPiecewiseContinuousOn a t₀ t₁) (ζ : E) (hτ : τ ∈ Icc t₀ t₁) :
    ∃ x : ℝ → E,
      TauCeti.IsPiecewiseC1On x t₀ t₁ ∧
      x τ = ζ ∧
      (∀ t ∈ Icc t₀ t₁, pwDeriv x t₁ t = A t (x t) + a t) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo t₀ t₁ ∧
        ∀ t ∈ Ioo t₀ t₁ \ (F : Set ℝ), HasDerivAt x (A t (x t) + a t) t) ∧
      (∀ y : ℝ → E, TauCeti.IsPiecewiseC1On y t₀ t₁ → y τ = ζ →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo t₀ t₁ \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Icc t₀ t₁)) := by
  obtain ⟨x, hx_cont, hx_eq, hx_uniq⟩ :=
    existsUnique_continuousOn_linearIntegral ht.le hA ha continuousOn_const hτ
  let g : ℝ → E := fun s ↦ A s (x s) + a s
  have hg_pc : IsPiecewiseContinuousOn g t₀ t₁ :=
    (hA.clm_apply (isPiecewiseContinuousOn_of_continuousOn hx_cont)).add ha
  have hg_int : IntervalIntegrable g volume t₀ t₁ := hg_pc.intervalIntegrable ht.le
  let c₀ : E := ζ + ∫ s in τ..t₀, g s
  have hx_repr : ∀ t ∈ Icc t₀ t₁, x t = c₀ + ∫ s in t₀..t, g s := fun t ht_mem ↦ by
    have h1 := hg_int.mono_set (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hτ) left_mem_uIcc)
    have h2 := hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.le ▸ ht_mem))
    have hsum : x t = ζ + ∫ s in τ..t, g s := by
      have hxe : ζ = x t - ∫ s in τ..t, g s := hx_eq t ht_mem
      rw [hxe]; abel
    rw [hsum, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    dsimp only [c₀]; abel
  have hx_pc1 : TauCeti.IsPiecewiseC1On x t₀ t₁ :=
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg_pc ht.le)).congr
      (uIcc_of_le ht.le ▸ fun t ht' ↦ hx_repr t ht')
  have hx_τ : x τ = ζ := by simpa [intervalIntegral.integral_same] using (hx_eq τ hτ).symm
  have hx_pwDeriv : ∀ t ∈ Icc t₀ t₁, pwDeriv x t₁ t = A t (x t) + a t := fun t ht_mem ↦ by
    rw [pwDeriv_congr ht (fun u hu ↦ hx_repr u hu) ht_mem]
    have hshift : pwDeriv (fun u ↦ c₀ + ∫ s in t₀..u, g s) t₁ t =
        pwDeriv (fun u ↦ ∫ s in t₀..u, g s) t₁ t := by
      rcases ht_mem.2.eq_or_lt with rfl | htb
      · rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl, derivWithin_const_add c₀]
      · rw [pwDeriv_of_lt htb, pwDeriv_of_lt htb, derivWithin_const_add c₀]
    rw [hshift, pwDeriv_intervalIntegral_eq_of_mem_Icc hg_pc ht ht_mem]
  obtain ⟨F, hF_sub, hF⟩ := exists_finset_pwDeriv_eq_deriv hx_pc1 ht.le
  refine ⟨x, hx_pc1, hx_τ, hx_pwDeriv, ⟨F, hF_sub, fun t ht_mem ↦ ?_⟩,
      fun y hy_pc1 hyτ ⟨Fy, hFy⟩ ↦ ?_⟩
  · obtain ⟨hd, heq⟩ := hF t ht_mem
    rw [← hx_pwDeriv t (Ioo_subset_Icc_self ht_mem.1), heq]
    exact hd.hasDerivAt
  · refine hx_uniq y (uIcc_of_le ht.le ▸ hy_pc1.continuousOn) fun t ht_mem ↦ ?_
    have hint := intervalIntegral_eq_sub_of_isPiecewiseC1On_of_hasDerivAt hy_pc1 ht.le hFy hτ ht_mem
    rw [hyτ] at hint; rw [hint]; abel

/-- **Finite-interval linear ODE (`t₀ ≤ t₁`)**: existence and uniqueness in `PC₁([t₀, t₁], E)`
for `t₀ ≤ t₁` with off-`Finset` `HasDerivAt`. -/
theorem existsUnique_isPiecewiseC1On_linearODE_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t₁ τ : ℝ}
    (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn A t₀ t₁)
    (ha : IsPiecewiseContinuousOn a t₀ t₁) (ζ : E) (hτ : τ ∈ Icc t₀ t₁) :
    ∃ x : ℝ → E,
      TauCeti.IsPiecewiseC1On x t₀ t₁ ∧
      x τ = ζ ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo t₀ t₁ ∧
        ∀ t ∈ Ioo t₀ t₁ \ (F : Set ℝ), HasDerivAt x (A t (x t) + a t) t) ∧
      (∀ y : ℝ → E, TauCeti.IsPiecewiseC1On y t₀ t₁ → y τ = ζ →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo t₀ t₁ \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Icc t₀ t₁)) := by
  rcases ht.eq_or_lt with hteq | hlt
  · rw [hteq] at hτ ⊢
    refine ⟨fun _ ↦ ζ, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl,
      ⟨∅, by simp, fun t ht_mem ↦ by simp at ht_mem⟩, fun y _ hyτ _ t ht_mem ↦ ?_⟩
    rw [le_antisymm hτ.2 hτ.1] at hyτ
    rw [le_antisymm ht_mem.2 ht_mem.1]
    exact hyτ
  · obtain ⟨x, hx1, hx2, _, hx4, hx5⟩ := existsUnique_isPiecewiseC1On_linearODE hlt hA ha ζ hτ
    exact ⟨x, hx1, hx2, hx4, hx5⟩

/-- **Half-line linear ODE**: if `A` and `a` are locally piecewise continuous on
`[0, ∞)` with `‖A ·‖, ‖a ·‖` integrable on `[0, ∞)`, then for every `ζ : E` and `τ ∈ [0, ∞]`,
there exists a unique `x ∈ PC₁([0, ∞), E)` solving `x'(t) = A(t) x(t) + a(t)` for all `t ≥ 0`
(in right-derivative sense `derivWithin x (Ici t) t`) with a finite limit at `+∞` matching `ζ` at
`τ`. Uniqueness holds among all `y ∈ PC₁([0, ∞), E)` matching `ζ` at `τ` and satisfying the ODE off
a finite set on every `(0, T)`. -/
theorem existsUnique_isPiecewiseC1HalfLine_linearODE {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : E) {τ : WithTop ℝ} (hτ : 0 ≤ τ) :
    ∃ x : ℝ → E,
      IsPiecewiseC1HalfLine x ∧
      (∃ xInf : E, Tendsto x atTop (𝓝 xInf) ∧ (τ = ⊤ → xInf = ζ)) ∧
      (∀ τ₀ : ℝ, τ = (τ₀ : WithTop ℝ) → x τ₀ = ζ) ∧
      (∀ t ≥ 0, derivWithin x (Ici t) t = A t (x t) + a t) ∧
      (∀ y : ℝ → E, IsPiecewiseC1HalfLine y →
        (τ = ⊤ → Tendsto y atTop (𝓝 ζ)) →
        (∀ τ₀ : ℝ, τ = (τ₀ : WithTop ℝ) → y τ₀ = ζ) →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Ici 0)) := by
  let ζ_lim : LimitContinuousFun E :=
    ⟨_root_.BoundedContinuousFunction.const (Ici (0 : ℝ)) ζ, ⟨ζ, tendsto_const_nhds⟩⟩
  have hζ_eval : ∀ t : WithTop ℝ, 0 ≤ t → ζ_lim.evalTop t = ζ := fun t ht ↦ by
    cases t with
    | top =>
      rw [LimitContinuousFun.evalTop_top]
      exact LimitContinuousFun.limAtInf_eq_of_tendsto tendsto_const_nhds
    | coe r =>
      rw [LimitContinuousFun.evalTop_coe_of_nonneg _ (WithTop.coe_le_coe.mp ht)]
      rfl
  obtain ⟨x_lim, hx_eq, hx_uniq⟩ :=
    existsUnique_limitContinuousFun_linearIntegral hA ha hA_int ha_int ζ_lim hτ
  let x : ℝ → E := fun t ↦ x_lim.evalTop t
  let g : ℝ → E := fun s ↦ A s (x s) + a s
  have hg_int : IntegrableOn g (Ici 0) := integrableOn_clm_add hA ha hA_int ha_int
    (x_lim.continuousOn_evalTop.aestronglyMeasurable (μ := volume) measurableSet_Ici)
    fun t _ ↦ x_lim.evalTop_norm_le t
  let c₀ : E := ζ + halfLineExtendedIntegral g τ (0 : ℝ)
  have hx_repr : ∀ t ≥ 0, x t = c₀ + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    have h1 := hx_eq t (WithTop.coe_le_coe.mpr ht)
    rw [hζ_eval t (WithTop.coe_le_coe.mpr ht)] at h1
    have h2 : x t = ζ + halfLineExtendedIntegral g τ t := by dsimp only [x]; rw [h1]; abel
    have hadj := (halfLineExtendedIntegral_add_adjacent hg_int hτ le_rfl
      (WithTop.coe_le_coe.mpr ht)).symm
    rw [show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl,
      halfLineExtendedIntegral_coe_coe] at hadj
    rw [h2, hadj]; dsimp only [c₀]; abel
  have hx_pc1 : IsPiecewiseC1HalfLine x := by
    refine ⟨⟨‖x_lim‖, fun t _ ↦ x_lim.evalTop_norm_le t⟩, fun T hT ↦ ?_⟩
    obtain ⟨T', hTT', hAT', haT'⟩ := exists_gt_isPiecewiseContinuousOn₂ hA ha hT
    have hg_pc : IsPiecewiseContinuousOn g 0 T' :=
      (hAT'.clm_apply (isPiecewiseContinuousOn_of_continuousOn
        (x_lim.continuousOn_evalTop.mono Icc_subset_Ici_self))).add haT'
    have hC1_T' : TauCeti.IsPiecewiseC1On x 0 T' :=
      ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
        (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg_pc (hT.trans hTT'.le))).congr
        (fun t ht ↦ hx_repr t (by rw [uIcc_of_le (hT.trans hTT'.le)] at ht; exact ht.1))
    refine hC1_T'.mono (uIcc_subset_uIcc ?_ ?_)
    · rw [uIcc_of_le (hT.trans hTT'.le)]; exact left_mem_Icc.mpr (hT.trans hTT'.le)
    · rw [uIcc_of_le (hT.trans hTT'.le)]; exact ⟨hT, hTT'.le⟩
  have hx_tend : ∃ xInf : E, Tendsto x atTop (𝓝 xInf) ∧ (τ = ⊤ → xInf = ζ) := by
    refine ⟨x_lim.evalTop ⊤, x_lim.tendsto_evalTop_atTop, fun htop ↦ ?_⟩
    subst htop
    have htop_eq := hx_eq ⊤ le_top
    rw [hζ_eval ⊤ le_top, halfLineExtendedIntegral_top_top, sub_zero] at htop_eq
    exact htop_eq.symm
  have hx_init : ∀ τ₀ : ℝ, τ = (τ₀ : WithTop ℝ) → x τ₀ = ζ := fun τ₀ hτ₀ ↦ by
    subst hτ₀
    have h := hx_eq τ₀ hτ
    rw [hζ_eval τ₀ hτ, halfLineExtendedIntegral_self, sub_zero] at h
    exact h.symm
  have hx_ode : ∀ t ≥ 0, derivWithin x (Ici t) t = A t (x t) + a t := fun t ht ↦ by
    obtain ⟨T', htT', hAT', haT'⟩ := exists_gt_isPiecewiseContinuousOn₂ hA ha ht
    have hg_pc : IsPiecewiseContinuousOn g 0 T' :=
      (hAT'.clm_apply (isPiecewiseContinuousOn_of_continuousOn
        (x_lim.continuousOn_evalTop.mono Icc_subset_Ici_self))).add haT'
    have hderiv_int := pwDeriv_intervalIntegral_eq_of_mem_Ico hg_pc (ht.trans htT'.le) ⟨ht, htT'⟩
    rw [pwDeriv_of_lt htT'] at hderiv_int
    rw [derivWithin_congr (fun u hu ↦ hx_repr u (ht.trans hu)) (hx_repr t ht),
      derivWithin_const_add c₀]
    exact hderiv_int
  refine ⟨x, hx_pc1, hx_tend, hx_init, hx_ode, fun y hy_pc1 hy_top hy_coe hy_ode t ht ↦ ?_⟩
  obtain ⟨Cy, hCy⟩ := hy_pc1.1
  have hy_cont : ContinuousOn y (Ici 0) := hy_pc1.continuousOn
  let gy : ℝ → E := fun s ↦ A s (y s) + a s
  have hgy_int : IntegrableOn gy (Ici 0) :=
    integrableOn_clm_add hA ha hA_int ha_int (hy_cont.aestronglyMeasurable measurableSet_Ici) hCy
  have hgy_sub : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ∫ s in u..v, gy s = y v - y u := fun u v hu hv ↦ by
    let T := max u v + 1
    have hT : 0 < T := by positivity
    obtain ⟨F, hF⟩ := hy_ode T hT
    exact intervalIntegral_eq_sub_of_isPiecewiseC1On_of_hasDerivAt (hy_pc1.2 T hT.le) hT.le hF
      ⟨hu, (le_max_left u v).trans (lt_add_one _).le⟩
      ⟨hv, (le_max_right u v).trans (lt_add_one _).le⟩
  have hy_lim_exists : ∃ y_lim : LimitContinuousFun E,
      (∀ t : ℝ, ∀ ht : 0 ≤ t, y_lim ⟨t, ht⟩ = y t) ∧
      (∀ t : WithTop ℝ, 0 ≤ t →
        ζ_lim.evalTop t = y_lim.evalTop t -
          halfLineExtendedIntegral (fun s ↦ A s (y_lim.evalTop s) + a s) τ t) := by
    cases τ with
    | top =>
      have hy_tend_Ici : Tendsto (fun t : Ici (0 : ℝ) ↦ y t.1) atTop (𝓝 ζ) :=
        (hy_top rfl).comp tendsto_subtype_val_Ici_atTop
      let y_lim : LimitContinuousFun E :=
        ⟨_root_.BoundedContinuousFunction.ofNormedAddCommGroup _ hy_cont.domRestrict Cy
          (fun t ↦ hCy t.1 t.2), ⟨ζ, hy_tend_Ici⟩⟩
      refine ⟨y_lim, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
      have heq_y : (fun s ↦ A s (y_lim.evalTop s) + a s) =ᵐ[volume.restrict (Ici 0)] gy :=
        (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ by
          dsimp only; rw [LimitContinuousFun.evalTop_coe_of_nonneg _ hs]; rfl)
      rw [halfLineExtendedIntegral_congr_ae heq_y le_top ht]
      cases t with
      | top =>
        rw [hζ_eval ⊤ le_top, LimitContinuousFun.evalTop_top,
          LimitContinuousFun.limAtInf_eq_of_tendsto hy_tend_Ici,
          halfLineExtendedIntegral_top_top, sub_zero]
      | coe r =>
        have hr := WithTop.coe_le_coe.mp ht
        rw [hζ_eval r ht, LimitContinuousFun.evalTop_coe_of_nonneg _ hr,
          halfLineExtendedIntegral_top_coe, sub_neg_eq_add]
        have heq_lim : ∫ s in Ioi r, gy s = ζ - y r :=
          tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi r
            (hgy_int.mono_set (Ioi_subset_Ici hr)) tendsto_id).congr'
              (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ by
                simpa using hgy_sub r T hr hT))
            ((hy_top rfl).sub tendsto_const_nhds)
        change ζ = y r + ∫ s in Ioi r, gy s
        rw [heq_lim]; abel
    | coe τ₀ =>
      have hτ₀ := WithTop.coe_le_coe.mp hτ
      have hyτ₀ : y τ₀ = ζ := hy_coe τ₀ rfl
      let l_y : E := ζ + ∫ s in Ioi τ₀, gy s
      have hy_tend_Ici : Tendsto (fun t : Ici (0 : ℝ) ↦ y t.1) atTop (𝓝 l_y) :=
        ((tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi τ₀
          (hgy_int.mono_set (Ioi_subset_Ici hτ₀)) tendsto_id)).congr'
            (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ by
              have hsub := hgy_sub τ₀ T hτ₀ hT
              rw [hyτ₀] at hsub
              simpa [sub_eq_add_neg, add_assoc] using congrArg (ζ + ·) hsub)).comp
          tendsto_subtype_val_Ici_atTop
      let y_lim : LimitContinuousFun E :=
        ⟨_root_.BoundedContinuousFunction.ofNormedAddCommGroup _ hy_cont.domRestrict Cy
          (fun t ↦ hCy t.1 t.2), ⟨l_y, hy_tend_Ici⟩⟩
      refine ⟨y_lim, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
      have heq_y : (fun s ↦ A s (y_lim.evalTop s) + a s) =ᵐ[volume.restrict (Ici 0)] gy :=
        (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ by
          dsimp only; rw [LimitContinuousFun.evalTop_coe_of_nonneg _ hs]; rfl)
      rw [halfLineExtendedIntegral_congr_ae heq_y hτ ht]
      cases t with
      | top =>
        rw [hζ_eval ⊤ le_top, LimitContinuousFun.evalTop_top,
          LimitContinuousFun.limAtInf_eq_of_tendsto hy_tend_Ici, halfLineExtendedIntegral_coe_top]
        dsimp only [l_y]; abel
      | coe r =>
        have hr := WithTop.coe_le_coe.mp ht
        rw [hζ_eval r ht, LimitContinuousFun.evalTop_coe_of_nonneg _ hr,
          halfLineExtendedIntegral_coe_coe, hgy_sub τ₀ r hτ₀ hr, hyτ₀]
        change ζ = y r - (y r - ζ); abel
  obtain ⟨y_lim, hy_val, hy_eq⟩ := hy_lim_exists
  have hval := congrArg (fun z : LimitContinuousFun E ↦ z ⟨t, ht⟩) (hx_uniq y_lim hy_eq)
  simpa [x, LimitContinuousFun.evalTop_coe_of_nonneg _ ht, hy_val t ht] using hval

/-- Finite-`τ` specialization of `existsUnique_isPiecewiseC1HalfLine_linearODE`. -/
theorem existsUnique_isPiecewiseC1HalfLine_linearODE_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ x : ℝ → E,
      IsPiecewiseC1HalfLine x ∧
      (∃ xInf : E, Tendsto x atTop (𝓝 xInf)) ∧
      x τ = ζ ∧
      (∀ t ≥ 0, derivWithin x (Ici t) t = A t (x t) + a t) ∧
      (∀ y : ℝ → E, IsPiecewiseC1HalfLine y → y τ = ζ →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Ici 0)) := by
  obtain ⟨x, hx1, ⟨xInf, hx2, _⟩, hx3, hx4, hx5⟩ :=
    existsUnique_isPiecewiseC1HalfLine_linearODE hA ha hA_int ha_int ζ
      (WithTop.coe_le_coe.mpr hτ)
  refine ⟨x, hx1, ⟨xInf, hx2⟩, hx3 τ rfl, hx4, fun y hy1 hy2 hy3 ↦
    hx5 y hy1 (by simp) (fun τ₀ hτ₀ ↦ (WithTop.coe_injective hτ₀) ▸ hy2) hy3⟩

/-- Infinite-horizon (`τ = ⊤`) specialization of `existsUnique_isPiecewiseC1HalfLine_linearODE`.
-/
theorem existsUnique_isPiecewiseC1HalfLine_linearODE_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hA : IsLocallyPiecewiseContinuousHalfLine A)
    (ha : IsLocallyPiecewiseContinuousHalfLine a)
    (hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0))
    (ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0))
    (ζ : E) :
    ∃ x : ℝ → E,
      IsPiecewiseC1HalfLine x ∧
      Tendsto x atTop (𝓝 ζ) ∧
      (∀ t ≥ 0, derivWithin x (Ici t) t = A t (x t) + a t) ∧
      (∀ y : ℝ → E, IsPiecewiseC1HalfLine y → Tendsto y atTop (𝓝 ζ) →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Ici 0)) := by
  obtain ⟨x, hx1, ⟨xInf, hx2, hx_inf⟩, _, hx4, hx5⟩ :=
    existsUnique_isPiecewiseC1HalfLine_linearODE hA ha hA_int ha_int ζ le_top
  exact ⟨x, hx1, hx_inf rfl ▸ hx2, hx4, fun y hy1 hy2 hy3 ↦
    hx5 y hy1 (fun _ ↦ hy2) (fun _ h ↦ absurd h (WithTop.top_ne_coe)) hy3⟩

end LinearODEs

end Papers.arxiv_2503_07134
