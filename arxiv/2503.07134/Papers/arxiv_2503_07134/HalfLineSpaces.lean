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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Topology.Order.Interval

/-!
# Half-Line Piecewise Function Spaces and Half-Open `C¹` Integrators

This module formalizes the half-line piecewise-continuous and piecewise-`C¹` function spaces
(`PC([0, ∞), E)`, `PC₁([0, ∞), E)`), together with the half-open `C¹`-piecewise integrator space
`PC₁([a, b), E)` for Volterra–Stieltjes control problems, from Nico Tauchnitz's *Optimal control
problems with free right end point* (`arXiv:2503.07134`).

## Main declarations

### Locally and bounded piecewise-continuous half-line functions

- `IsLocallyPiecewiseContinuousHalfLine`, `isLocallyPiecewiseContinuousHalfLine_def`,
  `isLocallyPiecewiseContinuousHalfLine_iff`,
  `isLocallyPiecewiseContinuousHalfLine_of_continuousOn`,
  `IsLocallyPiecewiseContinuousHalfLine.congr`, `IsLocallyPiecewiseContinuousHalfLine.add`,
  `IsLocallyPiecewiseContinuousHalfLine.neg`, `IsLocallyPiecewiseContinuousHalfLine.sub`,
  `IsLocallyPiecewiseContinuousHalfLine.const_smul`,
  `IsLocallyPiecewiseContinuousHalfLine.comp_continuous`,
  `IsLocallyPiecewiseContinuousHalfLine.piecewise_Ico`,
  `IsLocallyPiecewiseContinuousHalfLine.exists_isPiecewiseContinuousOn_gt`,
  `isLocallyPiecewiseContinuousHalfLine_iff_exists_gt`,
  `IsLocallyPiecewiseContinuousHalfLine.isPiecewiseContinuousOn_of_continuousWithinAt_Iic`,
  `IsLocallyPiecewiseContinuousHalfLine.intervalIntegrable`.
- `IsPiecewiseContinuousHalfLine`, `isPiecewiseContinuousHalfLine_def`,
  `isPiecewiseContinuousHalfLine_iff`, `IsPiecewiseContinuousHalfLine.locally`,
  `isPiecewiseContinuousHalfLine_of_continuousOn`, `IsPiecewiseContinuousHalfLine.congr`,
  `IsPiecewiseContinuousHalfLine.add`, `IsPiecewiseContinuousHalfLine.neg`,
  `IsPiecewiseContinuousHalfLine.sub`, `IsPiecewiseContinuousHalfLine.const_smul`,
  `IsPiecewiseContinuousHalfLine.piecewise_Ico`,
  `IsPiecewiseContinuousHalfLine.exists_isPiecewiseContinuousOn_gt`,
  `IsPiecewiseContinuousHalfLine.isPiecewiseContinuousOn_of_continuousWithinAt_Iic`,
  `IsPiecewiseContinuousHalfLine.intervalIntegrable`.

### Piecewise-`C¹` half-line functions

- `IsPiecewiseC1HalfLine`, `isPiecewiseC1HalfLine_def`, `isPiecewiseC1HalfLine_iff`,
  `IsPiecewiseC1HalfLine.add`, `IsPiecewiseC1HalfLine.sub`,
  `IsPiecewiseC1HalfLine.const_smul`, `IsPiecewiseC1HalfLine.mono`,
  `IsPiecewiseC1HalfLine.continuousOn`,
  `IsPiecewiseC1HalfLine.pwDeriv_isLocallyPiecewiseContinuousHalfLine`.

### Half-open `PC₁([a, b), E)` integrators

- `IsPiecewiseC1HalfOpen`, `isPiecewiseC1HalfOpen_def`, `isPiecewiseC1HalfOpen_iff`,
  `IsPiecewiseC1HalfOpen.continuousOn_Ico`, `IsPiecewiseC1HalfOpen.exists_tendsto_left`,
  `IsPiecewiseC1HalfOpen.boundedVariationOn`, `IsPiecewiseC1HalfOpen.continuousOn_Icc`,
  `IsPiecewiseC1HalfOpen.pwDeriv_isPiecewiseContinuousOn`.

## Source correspondence

- `0-Einleitung.tex`: `IsLocallyPiecewiseContinuousHalfLine`, `IsPiecewiseContinuousHalfLine`,
  `IsPiecewiseC1HalfLine`.
- `5-1-Vorbereitungen.tex`: `IsPiecewiseC1HalfOpen`, `IsPiecewiseC1HalfOpen.boundedVariationOn`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_07134

private lemma tendsto_nhdsLT_of_continuousWithinAt_Icc_hl {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hb : ContinuousWithinAt f (Icc a b) b) :
    Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  refine hb.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact ⟨hua.le, hub.le⟩

private lemma continuousWithinAt_Ici_of_mem_Ioo_hl {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} {S : Finset ℝ}
    (hcont : ∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t)
    (hjump : ∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))
    {t : ℝ} (ht : t ∈ Ioo a b) : ContinuousWithinAt f (Ici t) t := by
  classical
  by_cases hts : t ∈ S
  · exact (hjump t hts).1
  · refine (hcont t ⟨Ioo_subset_Icc_self ht, hts⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u hub hut
    exact ⟨ht.1.le.trans hut, hub.le⟩

private lemma exists_tendsto_left_of_mem_Ioo_hl {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} {S : Finset ℝ}
    (hcont : ∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t)
    (hjump : ∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))
    {t : ℝ} (ht : t ∈ Ioo a b) : ∃ l : E, Tendsto f (𝓝[<] t) (𝓝 l) := by
  classical
  by_cases hts : t ∈ S
  · exact (hjump t hts).2
  · exact ⟨f t, tendsto_nhdsLT_of_continuousWithinAt_Icc_hl ht.1
      ((hcont t ⟨Ioo_subset_Icc_self ht, hts⟩).mono (Icc_subset_Icc_right ht.2.le))⟩

/-! ### Half-line spaces `PC([0, ∞), E)` and `PC₁([0, ∞), E)` -/

section HalfLineSpaces

section LocallyPiecewiseContinuousHalfLine

variable {E : Type*} [TopologicalSpace E] {f f₁ f₂ g : ℝ → E} {a b c d s : ℝ}

/-- A function `f : ℝ → E` is **locally piecewise continuous on `[0, ∞)`** if it is
right-continuous at every `t ≥ 0`, admits a finite left limit at every `t > 0`, and on every
bounded prefix `[0, T]` (`T > 0`) is continuous within `[0, ∞)` outside finitely many jump
points. -/
@[expose]
def IsLocallyPiecewiseContinuousHalfLine (f : ℝ → E) : Prop :=
  (∀ t ≥ 0, ContinuousWithinAt f (Ici t) t) ∧
  (∀ t > 0, ∃ l : E, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
  ∀ T > 0, ∃ S : Finset ℝ, ∀ t ∈ Icc 0 T \ (S : Set ℝ), ContinuousWithinAt f (Ici 0) t

/-- Definitional unfolding of `IsLocallyPiecewiseContinuousHalfLine`. -/
lemma isLocallyPiecewiseContinuousHalfLine_def (f : ℝ → E) :
    IsLocallyPiecewiseContinuousHalfLine f =
      ((∀ t ≥ 0, ContinuousWithinAt f (Ici t) t) ∧
       (∀ t > 0, ∃ l : E, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
       ∀ T > 0, ∃ S : Finset ℝ, ∀ t ∈ Icc 0 T \ (S : Set ℝ), ContinuousWithinAt f (Ici 0) t) :=
  rfl

/-- Equivalence characterization of `IsLocallyPiecewiseContinuousHalfLine`. -/
@[simp, grind =]
lemma isLocallyPiecewiseContinuousHalfLine_iff (f : ℝ → E) :
    IsLocallyPiecewiseContinuousHalfLine f ↔
      (∀ t ≥ 0, ContinuousWithinAt f (Ici t) t) ∧
      (∀ t > 0, ∃ l : E, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
      ∀ T > 0, ∃ S : Finset ℝ, ∀ t ∈ Icc 0 T \ (S : Set ℝ), ContinuousWithinAt f (Ici 0) t :=
  Iff.rfl

/-- Every function continuous on `[0, ∞)` is locally piecewise continuous on `[0, ∞)`. -/
theorem isLocallyPiecewiseContinuousHalfLine_of_continuousOn (hf : ContinuousOn f (Ici 0)) :
    IsLocallyPiecewiseContinuousHalfLine f :=
  ⟨fun t ht ↦ (hf t ht).mono (Ici_subset_Ici.mpr ht),
   fun t ht ↦ ⟨f t, tendsto_nhdsLT_of_continuousWithinAt_Icc_hl ht
     ((hf t ht.le).mono Icc_subset_Ici_self)⟩,
   fun _ _ ↦ ⟨∅, fun t ht ↦ hf t ht.1.1⟩⟩

/-- Local piecewise continuity on `[0, ∞)` depends only on the values of `f` on `[0, ∞)`. -/
theorem IsLocallyPiecewiseContinuousHalfLine.congr (hf : IsLocallyPiecewiseContinuousHalfLine f)
    (heq : EqOn g f (Ici 0)) : IsLocallyPiecewiseContinuousHalfLine g := by
  refine ⟨fun t ht ↦ (hf.1 t ht).congr (fun _ hu ↦ heq (ht.trans hu)) (heq ht),
    fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hf.2.1 t ht
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with u hu _
    exact (heq hu.le).symm
  · obtain ⟨S, hS⟩ := hf.2.2 T hT
    exact ⟨S, fun t ht ↦ (hS t ht).congr heq (heq ht.1.1)⟩

private lemma isLocallyPiecewiseContinuousHalfLine_map₂ {E₁ E₂ E₃ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace E₃] {φ : E₁ → E₂ → E₃}
    (hφ : Continuous (fun p : E₁ × E₂ ↦ φ p.1 p.2)) {f₁ : ℝ → E₁} {f₂ : ℝ → E₂}
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ φ (f₁ t) (f₂ t)) := by
  classical
  refine ⟨fun t ht ↦ hφ.continuousAt.comp_continuousWithinAt ((h₁.1 t ht).prodMk (h₂.1 t ht)),
    fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨l₁, hl₁⟩ := h₁.2.1 t ht
    obtain ⟨l₂, hl₂⟩ := h₂.2.1 t ht
    exact ⟨φ l₁ l₂, (hφ.tendsto (l₁, l₂)).comp (hl₁.prodMk_nhds hl₂)⟩
  · obtain ⟨S₁, hS₁⟩ := h₁.2.2 T hT
    obtain ⟨S₂, hS₂⟩ := h₂.2.2 T hT
    refine ⟨S₁ ∪ S₂, fun t ht ↦ ?_⟩
    simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht
    exact hφ.continuousAt.comp_continuousWithinAt
      ((hS₁ t ⟨ht.1, ht.2.1⟩).prodMk (hS₂ t ⟨ht.1, ht.2.2⟩))

/-- The sum of two locally piecewise-continuous functions on `[0, ∞)` is locally piecewise
continuous. -/
theorem IsLocallyPiecewiseContinuousHalfLine.add [Add E] [ContinuousAdd E]
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ f₁ t + f₂ t) :=
  isLocallyPiecewiseContinuousHalfLine_map₂ continuous_add h₁ h₂

/-- The negation of a locally piecewise-continuous function on `[0, ∞)` is locally piecewise
continuous. -/
theorem IsLocallyPiecewiseContinuousHalfLine.neg [Neg E] [ContinuousNeg E]
    (hf : IsLocallyPiecewiseContinuousHalfLine f) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ -f t) :=
  ⟨fun t ht ↦ (hf.1 t ht).neg,
   fun t ht ↦ ⟨-(hf.2.1 t ht).choose, (hf.2.1 t ht).choose_spec.neg⟩,
   fun T hT ↦ ⟨(hf.2.2 T hT).choose, fun t ht ↦ ((hf.2.2 T hT).choose_spec t ht).neg⟩⟩

/-- The difference of two locally piecewise-continuous functions on `[0, ∞)` is locally piecewise
continuous. -/
theorem IsLocallyPiecewiseContinuousHalfLine.sub [Sub E] [ContinuousSub E]
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ f₁ t - f₂ t) :=
  isLocallyPiecewiseContinuousHalfLine_map₂ continuous_sub h₁ h₂

/-- A constant scalar multiple of a locally piecewise-continuous function on `[0, ∞)` is locally
piecewise continuous. -/
theorem IsLocallyPiecewiseContinuousHalfLine.const_smul {R : Type*} [SMul R E]
    [ContinuousConstSMul R E] (r : R) (hf : IsLocallyPiecewiseContinuousHalfLine f) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ r • f t) :=
  ⟨fun t ht ↦ (hf.1 t ht).const_smul r,
   fun t ht ↦ ⟨r • (hf.2.1 t ht).choose, (hf.2.1 t ht).choose_spec.const_smul r⟩,
   fun T hT ↦ ⟨(hf.2.2 T hT).choose, fun t ht ↦ ((hf.2.2 T hT).choose_spec t ht).const_smul r⟩⟩

/-- Postcomposing a locally piecewise-continuous function on `[0, ∞)` with a continuous map
preserves local piecewise continuity. -/
theorem IsLocallyPiecewiseContinuousHalfLine.comp_continuous {F : Type*} [TopologicalSpace F]
    {φ : E → F} (hf : IsLocallyPiecewiseContinuousHalfLine f) (hφ : Continuous φ) :
    IsLocallyPiecewiseContinuousHalfLine (φ ∘ f) :=
  ⟨fun t ht ↦ hφ.continuousAt.comp_continuousWithinAt (hf.1 t ht),
   fun t ht ↦ ⟨φ (hf.2.1 t ht).choose, (hφ.tendsto _).comp (hf.2.1 t ht).choose_spec⟩,
   fun T hT ↦ ⟨(hf.2.2 T hT).choose, fun t ht ↦
     hφ.continuousAt.comp_continuousWithinAt ((hf.2.2 T hT).choose_spec t ht)⟩⟩

/-- Splicing two locally piecewise-continuous functions on `[0, ∞)` across a half-open interval
`[c, d)` (as in needle variations) preserves local piecewise continuity. -/
theorem IsLocallyPiecewiseContinuousHalfLine.piecewise_Ico
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ if t ∈ Ico c d then f₁ t else f₂ t) := by
  classical
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · by_cases htc : t < c
    · refine (h₂.1 t ht).congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htc)] with u hu
        exact ite_eq_right fun h ↦ h.1.not_gt hu) (ite_eq_right fun h ↦ h.1.not_gt htc)
    · have hct : c ≤ t := not_lt.mp htc
      by_cases htd : t < d
      · refine (h₁.1 t ht).congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin] with u h1 h2
          exact ite_eq_left ⟨hct.trans h2, h1⟩) (ite_eq_left ⟨hct, htd⟩)
      · have hdt : d ≤ t := not_lt.mp htd
        refine (h₂.1 t ht).congr_of_eventuallyEq (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact ite_eq_right fun h ↦ (hdt.trans hu).not_gt h.2)
          (ite_eq_right fun h ↦ hdt.not_gt h.2)
  · by_cases htc : t ≤ c
    · obtain ⟨l, hl⟩ := h₂.2.1 t ht
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_right fun h ↦ (h.1.trans_lt (hu.trans_le htc)).ne rfl).symm
    · have hct : c < t := not_le.mp htc
      by_cases htd : t ≤ d
      · obtain ⟨l, hl⟩ := h₁.2.1 t ht
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hct), self_mem_nhdsWithin] with u h1 h2
        exact (ite_eq_left ⟨h1.le, h2.trans_le htd⟩).symm
      · have hdt : d < t := not_le.mp htd
        obtain ⟨l, hl⟩ := h₂.2.1 t ht
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hdt)] with u hu
        exact (ite_eq_right fun h ↦ hu.not_gt h.2).symm
  · obtain ⟨S₁, hS₁⟩ := h₁.2.2 T hT
    obtain ⟨S₂, hS₂⟩ := h₂.2.2 T hT
    refine ⟨{c, d} ∪ S₁ ∪ S₂, fun t ht ↦ ?_⟩
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_union,
      mem_insert_iff, mem_singleton_iff, not_or] at ht
    rcases lt_or_gt_of_ne ht.2.1.1.1 with htc | hct
    · refine (hS₂ t ⟨ht.1, ht.2.2⟩).congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htc)] with u hu
        exact ite_eq_right fun h ↦ h.1.not_gt hu) (ite_eq_right fun h ↦ h.1.not_gt htc)
    · rcases lt_or_gt_of_ne ht.2.1.1.2 with htd | hdt
      · refine (hS₁ t ⟨ht.1, ht.2.1.2⟩).congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hct htd)] with u hu
          exact ite_eq_left ⟨hu.1.le, hu.2⟩) (ite_eq_left ⟨hct.le, htd⟩)
      · refine (hS₂ t ⟨ht.1, ht.2.2⟩).congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hdt)] with u hu
          exact ite_eq_right fun h ↦ hu.not_gt h.2) (ite_eq_right fun h ↦ hdt.not_gt h.2)

/-- Every locally piecewise-continuous function on `[0, ∞)` is piecewise continuous on `[0, T]` for
arbitrarily large `T > T₀`. -/
theorem IsLocallyPiecewiseContinuousHalfLine.exists_isPiecewiseContinuousOn_gt
    (hf : IsLocallyPiecewiseContinuousHalfLine f) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ T > T₀, IsPiecewiseContinuousOn f 0 T := by
  classical
  obtain ⟨S, hS⟩ := hf.2.2 (T₀ + 1) (by linarith)
  let ψ : ℕ → ℝ := fun n ↦ T₀ + ((n : ℝ) + 2)⁻¹
  have hψ_anti : StrictAnti ψ := fun i j hij ↦ add_lt_add_right
    (inv_strictAnti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2) (by gcongr)) T₀
  obtain ⟨T, ⟨m, rfl⟩, hTS⟩ :=
    (Set.infinite_range_of_injective hψ_anti.injective).exists_notMem_finset S
  have hT_gt : T₀ < ψ m := lt_add_of_pos_right T₀ (by positivity)
  have hT_lt : ψ m < T₀ + 1 :=
    add_lt_add_right (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (m : ℝ) + 2)) T₀
  refine ⟨ψ m, hT_gt, S.filter (· ∈ Ioo 0 (ψ m)), fun x hx ↦ (Finset.mem_filter.mp hx).2,
    fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rcases ht.1.1.eq_or_lt with rfl | ht0
    · exact (hf.1 0 le_rfl).mono Icc_subset_Ici_self
    · have htS : t ∉ S := fun hm ↦ by
        rcases ht.1.2.eq_or_lt with rfl | htm
        · exact hTS hm
        · exact ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, ht0, htm⟩))
      exact (hS t ⟨⟨ht.1.1, ht.1.2.trans hT_lt.le⟩, htS⟩).mono Icc_subset_Ici_self
  · have hsIoo := (Finset.mem_filter.mp hs).2
    exact ⟨hf.1 s hsIoo.1.le, hf.2.1 s hsIoo.1⟩

/-- Equivalence between `IsLocallyPiecewiseContinuousHalfLine f` and cofinal closed-interval
piecewise continuity `∀ T₀ ≥ 0, ∃ T > T₀, IsPiecewiseContinuousOn f 0 T`. -/
theorem isLocallyPiecewiseContinuousHalfLine_iff_exists_gt :
    IsLocallyPiecewiseContinuousHalfLine f ↔
      ∀ T₀ ≥ 0, ∃ T > T₀, IsPiecewiseContinuousOn f 0 T := by
  refine ⟨fun hf _ hT₀ ↦ hf.exists_isPiecewiseContinuousOn_gt hT₀, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨T, hTt, S, hS, hcont, hjump⟩ := h t ht
    rcases ht.eq_or_lt with rfl | hpos
    · refine (hcont 0 ⟨left_mem_Icc.mpr hTt.le, fun hm ↦ (hS hm).1.ne rfl⟩).mono_of_mem_nhdsWithin
        ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hTt), self_mem_nhdsWithin] with u h1 h0
      exact ⟨h0, h1.le⟩
    · exact continuousWithinAt_Ici_of_mem_Ioo_hl hcont hjump ⟨hpos, hTt⟩
  · intro t ht
    obtain ⟨T, hTt, S, _, hcont, hjump⟩ := h t ht.le
    exact exists_tendsto_left_of_mem_Ioo_hl hcont hjump ⟨ht, hTt⟩
  · intro T hT
    obtain ⟨T', hTT', S, _, hcont, _⟩ := h T hT.le
    refine ⟨S, fun t ht ↦ ?_⟩
    rcases ht.1.1.eq_or_lt with rfl | ht0
    · refine (hcont 0 ⟨left_mem_Icc.mpr (hT.trans hTT').le, ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hT.trans hTT')), self_mem_nhdsWithin]
        with u h1 h0
      exact ⟨h0, h1.le⟩
    · refine (hcont t ⟨⟨ht.1.1, ht.1.2.trans hTT'.le⟩, ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht0 (ht.1.2.trans_lt hTT'))] with u hu
      exact ⟨hu.1.le, hu.2.le⟩

/-- Restricting a locally piecewise-continuous function on `[0, ∞)` to `[0, T]` (`T ≥ 0`) yields
`IsPiecewiseContinuousOn f 0 T` whenever `f` is left-continuous at `T`. -/
theorem IsLocallyPiecewiseContinuousHalfLine.isPiecewiseContinuousOn_of_continuousWithinAt_Iic
    (hf : IsLocallyPiecewiseContinuousHalfLine f) {T : ℝ} (hT : 0 ≤ T)
    (hleft : ContinuousWithinAt f (Iic T) T) : IsPiecewiseContinuousOn f 0 T := by
  obtain ⟨T', hTT', hpc⟩ := hf.exists_isPiecewiseContinuousOn_gt hT
  exact hpc.mono_of_continuousWithinAt_Iic (Icc_subset_Icc_right hTT'.le) hleft

end LocallyPiecewiseContinuousHalfLine

/-- Every locally piecewise-continuous function on `[0, ∞)` into a normed group is Bochner
interval-integrable on `a..b` for `0 ≤ a, b`. -/
theorem IsLocallyPiecewiseContinuousHalfLine.intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : IsLocallyPiecewiseContinuousHalfLine f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f volume a b := by
  have hmax : 0 ≤ max a b := le_max_of_le_left ha
  obtain ⟨T, hT, hpc⟩ := hf.exists_isPiecewiseContinuousOn_gt hmax
  refine (hpc.intervalIntegrable (hmax.trans hT.le)).mono_set (uIcc_subset_uIcc ?_ ?_)
  · rw [uIcc_of_le (hmax.trans hT.le)]; exact ⟨ha, (le_max_left a b).trans hT.le⟩
  · rw [uIcc_of_le (hmax.trans hT.le)]; exact ⟨hb, (le_max_right a b).trans hT.le⟩

section BoundedHalfLineSpaces

variable {E : Type*} [NormedAddCommGroup E] {f f₁ f₂ g : ℝ → E} {c d : ℝ}

/-- A function `f : ℝ → E` belongs to `PC([0, ∞), E)` (`IsPiecewiseContinuousHalfLine f`) if
it is norm-bounded on `[0, ∞)` and locally piecewise continuous on `[0, ∞)`. -/
@[expose]
def IsPiecewiseContinuousHalfLine (f : ℝ → E) : Prop :=
  (∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ IsLocallyPiecewiseContinuousHalfLine f

/-- Definitional unfolding of `IsPiecewiseContinuousHalfLine`. -/
lemma isPiecewiseContinuousHalfLine_def (f : ℝ → E) :
    IsPiecewiseContinuousHalfLine f =
      ((∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ IsLocallyPiecewiseContinuousHalfLine f) := rfl

/-- Equivalence characterization of `IsPiecewiseContinuousHalfLine`. -/
@[simp, grind =]
lemma isPiecewiseContinuousHalfLine_iff (f : ℝ → E) :
    IsPiecewiseContinuousHalfLine f ↔
      (∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ IsLocallyPiecewiseContinuousHalfLine f := Iff.rfl

/-- Every function in `PC([0, ∞), E)` is locally piecewise continuous on `[0, ∞)`. -/
theorem IsPiecewiseContinuousHalfLine.locally (hf : IsPiecewiseContinuousHalfLine f) :
    IsLocallyPiecewiseContinuousHalfLine f := hf.2

/-- A bounded continuous function on `[0, ∞)` belongs to `PC([0, ∞), E)`. -/
theorem isPiecewiseContinuousHalfLine_of_continuousOn (hcont : ContinuousOn f (Ici 0))
    (hbdd : ∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) : IsPiecewiseContinuousHalfLine f :=
  ⟨hbdd, isLocallyPiecewiseContinuousHalfLine_of_continuousOn hcont⟩

/-- Membership in `PC([0, ∞), E)` depends only on values on `[0, ∞)`. -/
theorem IsPiecewiseContinuousHalfLine.congr (hf : IsPiecewiseContinuousHalfLine f)
    (heq : EqOn g f (Ici 0)) : IsPiecewiseContinuousHalfLine g :=
  ⟨⟨hf.1.choose, fun t ht ↦ by rw [heq ht]; exact hf.1.choose_spec t ht⟩, hf.2.congr heq⟩

/-- The sum of two functions in `PC([0, ∞), E)` belongs to `PC([0, ∞), E)`. -/
theorem IsPiecewiseContinuousHalfLine.add (h₁ : IsPiecewiseContinuousHalfLine f₁)
    (h₂ : IsPiecewiseContinuousHalfLine f₂) :
    IsPiecewiseContinuousHalfLine (fun t ↦ f₁ t + f₂ t) :=
  ⟨⟨h₁.1.choose + h₂.1.choose, fun t ht ↦
    (norm_add_le _ _).trans (add_le_add (h₁.1.choose_spec t ht) (h₂.1.choose_spec t ht))⟩,
   h₁.2.add h₂.2⟩

/-- The negation of a function in `PC([0, ∞), E)` belongs to `PC([0, ∞), E)`. -/
theorem IsPiecewiseContinuousHalfLine.neg (hf : IsPiecewiseContinuousHalfLine f) :
    IsPiecewiseContinuousHalfLine (fun t ↦ -f t) :=
  ⟨⟨hf.1.choose, fun t ht ↦ by simpa only [norm_neg] using hf.1.choose_spec t ht⟩, hf.2.neg⟩

/-- The difference of two functions in `PC([0, ∞), E)` belongs to `PC([0, ∞), E)`. -/
theorem IsPiecewiseContinuousHalfLine.sub (h₁ : IsPiecewiseContinuousHalfLine f₁)
    (h₂ : IsPiecewiseContinuousHalfLine f₂) :
    IsPiecewiseContinuousHalfLine (fun t ↦ f₁ t - f₂ t) :=
  ⟨⟨h₁.1.choose + h₂.1.choose, fun t ht ↦
    (norm_sub_le _ _).trans (add_le_add (h₁.1.choose_spec t ht) (h₂.1.choose_spec t ht))⟩,
   h₁.2.sub h₂.2⟩

/-- A constant scalar multiple of a function in `PC([0, ∞), E)` belongs to `PC([0, ∞), E)`. -/
theorem IsPiecewiseContinuousHalfLine.const_smul {R : Type*} [SeminormedRing R] [Module R E]
    [IsBoundedSMul R E] [ContinuousConstSMul R E] (r : R)
    (hf : IsPiecewiseContinuousHalfLine f) : IsPiecewiseContinuousHalfLine (fun t ↦ r • f t) :=
  ⟨⟨‖r‖ * max hf.1.choose 0, fun t ht ↦ (norm_smul_le r (f t)).trans (mul_le_mul_of_nonneg_left
    ((hf.1.choose_spec t ht).trans (le_max_left _ _)) (norm_nonneg r))⟩,
   hf.2.const_smul r⟩

/-- Splicing two functions in `PC([0, ∞), E)` across `[c, d)` (as in needle variations)
produces a function in `PC([0, ∞), E)`. -/
theorem IsPiecewiseContinuousHalfLine.piecewise_Ico (h₁ : IsPiecewiseContinuousHalfLine f₁)
    (h₂ : IsPiecewiseContinuousHalfLine f₂) :
    IsPiecewiseContinuousHalfLine (fun t ↦ if t ∈ Ico c d then f₁ t else f₂ t) :=
  ⟨⟨max h₁.1.choose h₂.1.choose, fun t ht ↦ by
    dsimp only; split_ifs
    · exact (h₁.1.choose_spec t ht).trans (le_max_left _ _)
    · exact (h₂.1.choose_spec t ht).trans (le_max_right _ _)⟩,
   h₁.2.piecewise_Ico h₂.2⟩

/-- Every function in `PC([0, ∞), E)` is piecewise continuous on `[0, T]` for arbitrarily large
`T > T₀`. -/
theorem IsPiecewiseContinuousHalfLine.exists_isPiecewiseContinuousOn_gt
    (hf : IsPiecewiseContinuousHalfLine f) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ T > T₀, IsPiecewiseContinuousOn f 0 T :=
  hf.2.exists_isPiecewiseContinuousOn_gt hT₀

/-- Restricting a function in `PC([0, ∞), E)` to `[0, T]` (`T ≥ 0`) yields
`IsPiecewiseContinuousOn f 0 T` whenever `f` is left-continuous at `T`. -/
theorem IsPiecewiseContinuousHalfLine.isPiecewiseContinuousOn_of_continuousWithinAt_Iic
    (hf : IsPiecewiseContinuousHalfLine f) {T : ℝ} (hT : 0 ≤ T)
    (hleft : ContinuousWithinAt f (Iic T) T) : IsPiecewiseContinuousOn f 0 T :=
  hf.2.isPiecewiseContinuousOn_of_continuousWithinAt_Iic hT hleft

/-- Every function in `PC([0, ∞), E)` is Bochner interval-integrable on `a..b` (`0 ≤ a, b`). -/
theorem IsPiecewiseContinuousHalfLine.intervalIntegrable (hf : IsPiecewiseContinuousHalfLine f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f volume a b :=
  hf.2.intervalIntegrable ha hb

section HalfLineC1

variable [NormedSpace ℝ E]

/-- A function `f : ℝ → E` belongs to `PC₁([0, ∞), E)` (`IsPiecewiseC1HalfLine f`) if it is
norm-bounded on `[0, ∞)` and `TauCeti.IsPiecewiseC1On f 0 T` for every `T ≥ 0`. -/
@[expose]
def IsPiecewiseC1HalfLine (f : ℝ → E) : Prop :=
  (∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ ∀ T ≥ 0, TauCeti.IsPiecewiseC1On f 0 T

/-- Definitional unfolding of `IsPiecewiseC1HalfLine`. -/
lemma isPiecewiseC1HalfLine_def (f : ℝ → E) :
    IsPiecewiseC1HalfLine f =
      ((∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ ∀ T ≥ 0, TauCeti.IsPiecewiseC1On f 0 T) := rfl

/-- Equivalence characterization of `IsPiecewiseC1HalfLine`. -/
@[simp, grind =]
lemma isPiecewiseC1HalfLine_iff (f : ℝ → E) :
    IsPiecewiseC1HalfLine f ↔
      (∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) ∧ ∀ T ≥ 0, TauCeti.IsPiecewiseC1On f 0 T := Iff.rfl

/-- The sum of two curves in `PC₁([0, ∞), E)` belongs to `PC₁([0, ∞), E)`. -/
theorem IsPiecewiseC1HalfLine.add (h₁ : IsPiecewiseC1HalfLine f₁)
    (h₂ : IsPiecewiseC1HalfLine f₂) : IsPiecewiseC1HalfLine (fun t ↦ f₁ t + f₂ t) :=
  ⟨⟨h₁.1.choose + h₂.1.choose, fun t ht ↦
    (norm_add_le _ _).trans (add_le_add (h₁.1.choose_spec t ht) (h₂.1.choose_spec t ht))⟩,
   fun T hT ↦ (h₁.2 T hT).add (h₂.2 T hT)⟩

/-- The difference of two curves in `PC₁([0, ∞), E)` belongs to `PC₁([0, ∞), E)`. -/
theorem IsPiecewiseC1HalfLine.sub (h₁ : IsPiecewiseC1HalfLine f₁)
    (h₂ : IsPiecewiseC1HalfLine f₂) : IsPiecewiseC1HalfLine (fun t ↦ f₁ t - f₂ t) :=
  ⟨⟨h₁.1.choose + h₂.1.choose, fun t ht ↦
    (norm_sub_le _ _).trans (add_le_add (h₁.1.choose_spec t ht) (h₂.1.choose_spec t ht))⟩,
   fun T hT ↦ (h₁.2 T hT).sub (h₂.2 T hT)⟩

/-- A constant scalar multiple of a curve in `PC₁([0, ∞), E)` belongs to `PC₁([0, ∞), E)`. -/
theorem IsPiecewiseC1HalfLine.const_smul {R : Type*} [SeminormedRing R] [Module R E]
    [SMulCommClass ℝ R E] [IsBoundedSMul R E] [ContinuousConstSMul R E] (r : R)
    (hf : IsPiecewiseC1HalfLine f) : IsPiecewiseC1HalfLine (fun t ↦ r • f t) :=
  ⟨⟨‖r‖ * max hf.1.choose 0, fun t ht ↦ (norm_smul_le r (f t)).trans (mul_le_mul_of_nonneg_left
    ((hf.1.choose_spec t ht).trans (le_max_left _ _)) (norm_nonneg r))⟩,
   fun T hT ↦ (hf.2 T hT).const_smul r⟩

/-- Restricting a curve in `PC₁([0, ∞), E)` to `[a, b]` (`0 ≤ a, b`) yields
`TauCeti.IsPiecewiseC1On f a b`. -/
theorem IsPiecewiseC1HalfLine.mono (hf : IsPiecewiseC1HalfLine f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : TauCeti.IsPiecewiseC1On f a b := by
  have hmax : 0 ≤ max a b := le_max_of_le_left ha
  refine (hf.2 (max a b) hmax).mono (uIcc_subset_uIcc ?_ ?_)
  · rw [uIcc_of_le hmax]; exact ⟨ha, le_max_left a b⟩
  · rw [uIcc_of_le hmax]; exact ⟨hb, le_max_right a b⟩

/-- Every curve in `PC₁([0, ∞), E)` is continuous on `[0, ∞)`. -/
theorem IsPiecewiseC1HalfLine.continuousOn (hf : IsPiecewiseC1HalfLine f) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hC := uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1) ▸ (hf.2 (t + 1) (by linarith)).continuousOn
  rcases ht0.eq_or_lt with rfl | hpos
  · refine (hC 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with u h1 h0
    exact ⟨h0, (mem_Iio.mp h1).le.trans_eq (zero_add 1).symm⟩
  · refine (hC t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hpos (lt_add_one t))] with u hu
    exact ⟨hu.1.le, hu.2.le⟩

/-- The right derivative `t ↦ derivWithin f (Ici t) t` of a curve `f ∈ PC₁([0, ∞), E)` is
locally piecewise continuous on `[0, ∞)`. -/
theorem IsPiecewiseC1HalfLine.pwDeriv_isLocallyPiecewiseContinuousHalfLine
    (hf : IsPiecewiseC1HalfLine f) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ derivWithin f (Ici t) t) := by
  refine isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ ?_
  let B := T₀ + 2
  have hB : 0 ≤ B := by linarith
  have hpcB := isPiecewiseContinuousOn_pwDeriv (hf.2 B hB) hB
  have ⟨S, _, hcont, _⟩ := hpcB
  let ψ : ℕ → ℝ := fun n ↦ T₀ + ((n : ℝ) + 2)⁻¹
  have hψ_anti : StrictAnti ψ := fun i j hij ↦ add_lt_add_right
    (inv_strictAnti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2) (by gcongr)) T₀
  obtain ⟨T, ⟨m, rfl⟩, hTS⟩ :=
    (Set.infinite_range_of_injective hψ_anti.injective).exists_notMem_finset S
  have hT_pos : 0 < ψ m := by linarith [(by positivity : (0 : ℝ) < ((m : ℝ) + 2)⁻¹)]
  have hT_gt : T₀ < ψ m := lt_add_of_pos_right T₀ (by positivity)
  have hT_lt : ψ m < B := by
    have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    dsimp only [ψ, B]; linarith
  have hpw_left : ContinuousWithinAt (pwDeriv f B) (Iic (ψ m)) (ψ m) := by
    refine (hcont (ψ m) ⟨⟨hT_pos.le, hT_lt.le⟩, hTS⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT_pos), self_mem_nhdsWithin] with u h1 h2
    exact ⟨h1.le, h2.trans hT_lt.le⟩
  refine ⟨ψ m, hT_gt, (IsPiecewiseContinuousOn.mono_of_continuousWithinAt_Iic hpcB
    (Icc_subset_Icc_right hT_lt.le) hpw_left).congr
    fun t ht ↦ (pwDeriv_of_lt (ht.2.trans_lt hT_lt)).symm⟩

end HalfLineC1

end BoundedHalfLineSpaces

end HalfLineSpaces

/-! ### Half-open piecewise-`C¹` integrators `PC₁([a, b), E)` -/

section PiecewiseC1HalfOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ}

/-- A function `g : ℝ → E` belongs to `PC₁([a, b), E)` (`IsPiecewiseC1HalfOpen g a b`) if there
exists `g₀ : ℝ → E` in `TauCeti.IsPiecewiseC1On g₀ a b` agreeing with `g` on `[a, b)`. -/
@[expose]
def IsPiecewiseC1HalfOpen (g : ℝ → E) (a b : ℝ) : Prop :=
  ∃ g₀ : ℝ → E, TauCeti.IsPiecewiseC1On g₀ a b ∧ EqOn g g₀ (Ico a b)

/-- Definitional unfolding of `IsPiecewiseC1HalfOpen`. -/
lemma isPiecewiseC1HalfOpen_def (g : ℝ → E) (a b : ℝ) :
    IsPiecewiseC1HalfOpen g a b =
      (∃ g₀ : ℝ → E, TauCeti.IsPiecewiseC1On g₀ a b ∧ EqOn g g₀ (Ico a b)) := rfl

/-- Equivalence characterization of `IsPiecewiseC1HalfOpen`. -/
@[simp, grind =]
lemma isPiecewiseC1HalfOpen_iff (g : ℝ → E) (a b : ℝ) :
    IsPiecewiseC1HalfOpen g a b ↔
      ∃ g₀ : ℝ → E, TauCeti.IsPiecewiseC1On g₀ a b ∧ EqOn g g₀ (Ico a b) := Iff.rfl

/-- A function in `PC₁([a, b), E)` is continuous on the half-open interval `[a, b)`. -/
theorem IsPiecewiseC1HalfOpen.continuousOn_Ico (hg : IsPiecewiseC1HalfOpen g a b) :
    ContinuousOn g (Ico a b) := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨g₀, hg₀, heq⟩ := hg
    exact ((uIcc_of_le hab ▸ hg₀.continuousOn).mono Ico_subset_Icc_self).congr heq
  · rw [Ico_eq_empty hba.not_gt]; exact continuousOn_empty _

/-- A function in `PC₁([a, b), E)` (`a < b`) admits a finite left limit at `b`. -/
theorem IsPiecewiseC1HalfOpen.exists_tendsto_left (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ∃ l : E, Tendsto g (𝓝[<] b) (𝓝 l) := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  refine ⟨g₀ b, (tendsto_nhdsLT_of_continuousWithinAt_Icc_hl hab
    ((uIcc_of_le hab.le ▸ hg₀.continuousOn) b (right_mem_Icc.mpr hab.le))).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact (heq ⟨hua.le, hub⟩).symm

/-- Every function in `PC₁([a, b), E)` (`a ≤ b`) has bounded variation on `[a, b]`. -/
theorem IsPiecewiseC1HalfOpen.boundedVariationOn (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a ≤ b) : BoundedVariationOn g (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab'
  · rw [Icc_self]; exact BoundedVariationOn.of_subsingleton Set.subsingleton_singleton
  obtain ⟨g₀, hg₀, heq⟩ := hg
  obtain ⟨K, hK⟩ := hg₀.exists_lipschitzOnWith
  rw [uIcc_of_le hab] at hK
  have hbv₀ : BoundedVariationOn g₀ (Icc a b) :=
    hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b)
  have hIco : Icc a b ∩ Iio b = Ico a b := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]; grind
  have hIco' : Icc a b ∩ Iio b = Iio b ∩ Ici a := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ici]; grind
  have hIic : Icc a b ∩ Iic b = Icc a b := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]; grind
  have hnhds : 𝓝[Icc a b ∩ Iio b] b = 𝓝[<] b := by
    rw [hIco']; exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hab'))
  have hne : (𝓝[Icc a b ∩ Iio b] b).NeBot := by
    rw [hnhds]; exact nhdsLT_neBot_of_exists_lt ⟨a, hab'⟩
  have htend : Tendsto g (𝓝[Icc a b ∩ Iio b] b) (𝓝 (g₀ b)) := by
    rw [hnhds]
    refine (tendsto_nhdsLT_of_continuousWithinAt_Icc_hl hab'
      ((uIcc_of_le hab ▸ hg₀.continuousOn) b (right_mem_Icc.mpr hab))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab'), self_mem_nhdsWithin] with u hua hub
    exact (heq ⟨hua.le, hub⟩).symm
  rw [BoundedVariationOn, ← hIic,
    eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hne (right_mem_Icc.mpr hab) htend]
  have hsub_var : eVariationOn g (Icc a b ∩ Iio b) ≤ eVariationOn g₀ (Icc a b) := by
    rw [hIco]
    refine (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_).trans (eVariationOn.mono g₀ Ico_subset_Icc_self)
    calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
        = ∑ i ∈ Finset.range n, edist (g₀ (u (i + 1))) (g₀ (u i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [heq (hus _), heq (hus _)]
      _ ≤ eVariationOn g₀ (Ico a b) := eVariationOn.sum_le hu hus
  exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hbv₀ hsub_var, edist_ne_top _ _⟩

/-- If `g ∈ PC₁([a, b), E)` (`a < b`) is left-continuous at `b`, then `g` is continuous on
`[a, b]`. -/
theorem IsPiecewiseC1HalfOpen.continuousOn_Icc (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (hb : ContinuousWithinAt g (Iic b) b) : ContinuousOn g (Icc a b) := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  have hlim_g : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
    hb.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hlim_g₀ : Tendsto g (𝓝[<] b) (𝓝 (g₀ b)) := by
    refine (tendsto_nhdsLT_of_continuousWithinAt_Icc_hl hab
      ((uIcc_of_le hab.le ▸ hg₀.continuousOn) b (right_mem_Icc.mpr hab.le))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
    exact (heq ⟨hua.le, hub⟩).symm
  have hne : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  have hgb : g b = g₀ b := tendsto_nhds_unique hlim_g hlim_g₀
  exact (uIcc_of_le hab.le ▸ hg₀.continuousOn).congr fun t ht ↦
    ht.2.eq_or_lt.elim (fun h ↦ h ▸ hgb) (fun h ↦ heq ⟨ht.1, h⟩)

/-- A function `g ∈ PC₁([a, b), E)` (`a < b`) has `pwDeriv g b` agreeing on `[a, b)` with
`pwDeriv g₀ b`, hence extending to a piecewise-continuous function on `[a, b]`. -/
theorem IsPiecewiseC1HalfOpen.pwDeriv_isPiecewiseContinuousOn (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) :
    ∃ l : E, IsPiecewiseContinuousOn (fun t ↦ if t < b then pwDeriv g b t else l) a b := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  refine ⟨pwDeriv g₀ b b, (isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).congr fun t ht ↦ ?_⟩
  rcases ht.2.eq_or_lt with rfl | htb
  · simp
  · rw [ite_eq_left htb, pwDeriv_of_lt htb, pwDeriv_of_lt htb,
      ← derivWithin_inter (Iio_mem_nhds htb) (f := g),
      ← derivWithin_inter (Iio_mem_nhds htb) (f := g₀)]
    refine derivWithin_congr (fun u hu ↦ ?_) (heq ⟨ht.1, htb⟩)
    simp only [mem_inter_iff, mem_Ici, mem_Iio] at hu; exact heq ⟨ht.1.trans hu.1, hu.2⟩

end PiecewiseC1HalfOpen

end Papers.arxiv_2503_07134
