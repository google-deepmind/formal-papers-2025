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
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Topology.Order.Interval
import TauCeti.Topology.Order.ProjIcc

/-!
# Piecewise-Continuous and Piecewise-`C¹` Function Spaces

This module formalizes the piecewise-continuous and piecewise-`C¹` function spaces on closed
intervals together with non-completeness counterexamples from Nico Tauchnitz's *Optimal control
problems with free right end point* (`arXiv:2503.07134`).

## Main declarations

### Piecewise-continuous functions on a closed interval

- `IsPiecewiseContinuousOn`, `isPiecewiseContinuousOn_def`, `isPiecewiseContinuousOn_iff`,
  `isPiecewiseContinuousOn_of_continuousOn`, `IsPiecewiseContinuousOn.congr`,
  `IsPiecewiseContinuousOn.add`, `IsPiecewiseContinuousOn.sub`, `IsPiecewiseContinuousOn.neg`,
  `IsPiecewiseContinuousOn.smul`, `IsPiecewiseContinuousOn.const_smul`,
  `IsPiecewiseContinuousOn.comp_continuous`,
  `IsPiecewiseContinuousOn.comp_continuousOn_of_isClosed`,
  `IsPiecewiseContinuousOn.piecewise_lt`, `IsPiecewiseContinuousOn.piecewise_lt_split`,
  `IsPiecewiseContinuousOn.mono_left`, `IsPiecewiseContinuousOn.mono_of_continuousWithinAt`,
  `IsPiecewiseContinuousOn.mono_of_continuousWithinAt_Iic`,
  `IsPiecewiseContinuousOn.exists_sorted_breakpoints`,
  `IsPiecewiseContinuousOn.exists_continuousExtension_pieces`,
  `IsPiecewiseContinuousOn.bddAbove_norm`, `IsPiecewiseContinuousOn.intervalIntegrable`,
  `IsPiecewiseContinuousOn.aestronglyMeasurable`.

### Piecewise derivatives and bridge to `TauCeti.IsPiecewiseC1On`

- `pwDeriv`, `pwDeriv_def`, `pwDeriv_apply`, `pwDeriv_of_lt`, `pwDeriv_of_ge`,
  `pwDeriv_congr`, `pwDeriv_eq_deriv_of_differentiableAt`,
  `isPiecewiseContinuousOn_pwDeriv`, `exists_finset_pwDeriv_eq_deriv`,
  `tauCeti_isPiecewiseC1On_iff_pwDeriv`,
  `intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On`,
  `pwDeriv_intervalIntegral_eq_of_mem_Ico`, `pwDeriv_intervalIntegral_eq_of_mem_Icc`.

### Non-completeness counterexamples

- `pcCounterLim`, `pcCounterSeq`, `pcCounterSeq_isPiecewiseContinuousOn`,
  `pcCounterSeq_tendstoUniformlyOn`, `pcCounterLim_not_isPiecewiseContinuousOn`,
  `pc1CounterSeq`, `pc1CounterLim`, `pc1CounterSeq_isPiecewiseC1On`,
  `pc1CounterSeq_tendstoUniformlyOn`, `pc1CounterLim_not_isPiecewiseC1On`.

## Source correspondence

- `0-Einleitung.tex`: `IsPiecewiseContinuousOn`, `pwDeriv`,
  `tauCeti_isPiecewiseC1On_iff_pwDeriv`.
- `I-Hilfsmittel.tex`: `pcCounterLim`, `pcCounterSeq`, `pcCounterSeq_tendstoUniformlyOn`,
  `pcCounterLim_not_isPiecewiseContinuousOn`, `pc1CounterSeq`, `pc1CounterLim`,
  `pc1CounterSeq_tendstoUniformlyOn`, `pc1CounterLim_not_isPiecewiseC1On`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_07134

private lemma next_notMem (S : Finset ℝ) {t b : ℝ} (htb : t < b) :
    ∃ d, t < d ∧ d ≤ b ∧ Disjoint (S : Set ℝ) (Ioo t d) := by
  classical
  let q := S.filter (fun x ↦ t < x ∧ x < b)
  by_cases hq : q.Nonempty
  · have hm := Finset.mem_filter.mp (q.min'_mem hq)
    refine ⟨q.min' hq, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
    exact (q.min'_le x (Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.trans hm.2.2⟩)).not_gt hx.2
  · refine ⟨b, htb, le_rfl, Set.disjoint_left.mpr fun x hxS hx ↦
      hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩

private lemma prev_notMem (S : Finset ℝ) {a s : ℝ} (has : a < s) :
    ∃ c, a ≤ c ∧ c < s ∧ Disjoint (S : Set ℝ) (Ioo c s) := by
  classical
  let q := S.filter (fun x ↦ a < x ∧ x < s)
  by_cases hq : q.Nonempty
  · have hm := Finset.mem_filter.mp (q.max'_mem hq)
    refine ⟨q.max' hq, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
    exact (q.le_max' x (Finset.mem_filter.mpr ⟨hxS, hm.2.1.trans hx.1, hx.2⟩)).not_gt hx.1
  · refine ⟨a, le_rfl, has, Set.disjoint_left.mpr fun x hxS hx ↦
      hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩

private lemma tendsto_nhdsLT_of_continuousWithinAt_Icc {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hb : ContinuousWithinAt f (Icc a b) b) :
    Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  refine hb.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact ⟨hua.le, hub.le⟩

/-! ### Piecewise-continuous functions on `[a, b]` -/

section PiecewiseContinuous

variable {E : Type*} [TopologicalSpace E] {f f₁ f₂ g : ℝ → E} {a b c d s : ℝ}

/-- A function `f : ℝ → E` is **piecewise continuous** on `[a, b]` (`PC([a, b], E)`) if there
exists a finite set `S ⊆ (a, b)` of jump points such that `f` is continuous within `[a, b]` at
every point of `[a, b] \ S`, and at every `s ∈ S` it is right-continuous (`ContinuousWithinAt`
within `[s, ∞)`) and admits a finite left limit along `𝓝[<] s`. -/
@[expose]
def IsPiecewiseContinuousOn (f : ℝ → E) (a b : ℝ) : Prop :=
  ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo a b ∧
    (∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t) ∧
    (∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))

/-- Definitional unfolding of `IsPiecewiseContinuousOn`. -/
lemma isPiecewiseContinuousOn_def (f : ℝ → E) (a b : ℝ) :
    IsPiecewiseContinuousOn f a b =
      (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo a b ∧
        (∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t) ∧
        (∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))) := by
  dsimp only [IsPiecewiseContinuousOn]

/-- Unfolding equivalence for `IsPiecewiseContinuousOn`. -/
@[simp, grind =]
lemma isPiecewiseContinuousOn_iff (f : ℝ → E) (a b : ℝ) :
    IsPiecewiseContinuousOn f a b ↔
      ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo a b ∧
        (∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t) ∧
        (∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l)) := by
  dsimp only [IsPiecewiseContinuousOn]; exact Iff.rfl

/-- Every continuous function on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_of_continuousOn (hf : ContinuousOn f (Icc a b)) :
    IsPiecewiseContinuousOn f a b :=
  ⟨∅, by simp, fun t ht ↦ hf t ht.1, by simp⟩

/-- Piecewise continuity on `[a, b]` depends only on the values of `f` on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.congr (hf : IsPiecewiseContinuousOn f a b)
    (heq : EqOn g f (Icc a b)) : IsPiecewiseContinuousOn g a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  refine ⟨S, hS, fun t ht ↦ (hcont t ht).congr heq (heq ht.1), fun s hs ↦ ?_⟩
  have hsab : s ∈ Ioo a b := hS hs
  obtain ⟨hR, l, hL⟩ := hjump s hs
  refine ⟨hR.congr_of_eventuallyEq ?_ (heq (Ioo_subset_Icc_self hsab)), l, hL.congr' ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsab.2), self_mem_nhdsWithin] with t htb hts
    exact heq ⟨hsab.1.le.trans hts, htb.le⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsab.1), self_mem_nhdsWithin] with t hta hts
    exact (heq ⟨hta.le, hts.le.trans hsab.2.le⟩).symm

private lemma continuousWithinAt_Ici_of_mem_Ioo {S : Finset ℝ}
    (hcont : ∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t)
    (hjump : ∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))
    {t : ℝ} (ht : t ∈ Ioo a b) : ContinuousWithinAt f (Ici t) t := by
  classical
  by_cases hts : t ∈ S
  · exact (hjump t hts).1
  · refine (hcont t ⟨Ioo_subset_Icc_self ht, hts⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u hub hut
    exact ⟨ht.1.le.trans hut, hub.le⟩

private lemma exists_tendsto_left_of_mem_Ioo {S : Finset ℝ}
    (hcont : ∀ t ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt f (Icc a b) t)
    (hjump : ∀ s ∈ S, ContinuousWithinAt f (Ici s) s ∧ ∃ l : E, Tendsto f (𝓝[<] s) (𝓝 l))
    {t : ℝ} (ht : t ∈ Ioo a b) : ∃ l : E, Tendsto f (𝓝[<] t) (𝓝 l) := by
  classical
  by_cases hts : t ∈ S
  · exact (hjump t hts).2
  · exact ⟨f t, tendsto_nhdsLT_of_continuousWithinAt_Icc ht.1
      ((hcont t ⟨Ioo_subset_Icc_self ht, hts⟩).mono (Icc_subset_Icc_right ht.2.le))⟩

private lemma isPiecewiseContinuousOn_map₂ {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [TopologicalSpace E₃] {φ : E₁ → E₂ → E₃}
    (hφ : Continuous (fun p : E₁ × E₂ ↦ φ p.1 p.2)) {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {a b : ℝ}
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ φ (f₁ t) (f₂ t)) a b := by
  classical
  obtain ⟨S₁, hS₁, hcont₁, hjump₁⟩ := h₁
  obtain ⟨S₂, hS₂, hcont₂, hjump₂⟩ := h₂
  refine ⟨S₁ ∪ S₂, by simpa using union_subset hS₁ hS₂, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [Finset.coe_union, Set.mem_sdiff] at ht
    exact hφ.continuousAt.comp_continuousWithinAt
      ((hcont₁ t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩).prodMk
        (hcont₂ t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩))
  · have hsab : s ∈ Ioo a b := (union_subset hS₁ hS₂) (by simpa using hs)
    have hR₁ := continuousWithinAt_Ici_of_mem_Ioo hcont₁ hjump₁ hsab
    have hR₂ := continuousWithinAt_Ici_of_mem_Ioo hcont₂ hjump₂ hsab
    obtain ⟨l₁, hL₁⟩ := exists_tendsto_left_of_mem_Ioo hcont₁ hjump₁ hsab
    obtain ⟨l₂, hL₂⟩ := exists_tendsto_left_of_mem_Ioo hcont₂ hjump₂ hsab
    exact ⟨hφ.continuousAt.comp_continuousWithinAt (hR₁.prodMk hR₂),
      φ l₁ l₂, (hφ.tendsto (l₁, l₂)).comp (hL₁.prodMk_nhds hL₂)⟩

/-- The sum of two piecewise-continuous functions on `[a, b]` is piecewise continuous. -/
theorem IsPiecewiseContinuousOn.add [Add E] [ContinuousAdd E]
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ f₁ t + f₂ t) a b :=
  isPiecewiseContinuousOn_map₂ continuous_add h₁ h₂

/-- The negation of a piecewise-continuous function on `[a, b]` is piecewise continuous. -/
theorem IsPiecewiseContinuousOn.neg [Neg E] [ContinuousNeg E]
    (hf : IsPiecewiseContinuousOn f a b) : IsPiecewiseContinuousOn (fun t ↦ -f t) a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  exact ⟨S, hS, fun t ht ↦ (hcont t ht).neg,
    fun s hs ↦ ⟨(hjump s hs).1.neg, -(hjump s hs).2.choose, (hjump s hs).2.choose_spec.neg⟩⟩

/-- The difference of two piecewise-continuous functions on `[a, b]` is piecewise continuous. -/
theorem IsPiecewiseContinuousOn.sub [Sub E] [ContinuousSub E]
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ f₁ t - f₂ t) a b :=
  isPiecewiseContinuousOn_map₂ continuous_sub h₁ h₂

/-- The pointwise scalar product of two piecewise-continuous functions on `[a, b]` is piecewise
continuous. -/
theorem IsPiecewiseContinuousOn.smul {R : Type*} [TopologicalSpace R] [SMul R E]
    [ContinuousSMul R E] {c : ℝ → R} (hc : IsPiecewiseContinuousOn c a b)
    (hf : IsPiecewiseContinuousOn f a b) : IsPiecewiseContinuousOn (fun t ↦ c t • f t) a b :=
  isPiecewiseContinuousOn_map₂ continuous_smul hc hf

/-- A constant scalar multiple of a piecewise-continuous function on `[a, b]` is piecewise
continuous. -/
theorem IsPiecewiseContinuousOn.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (r : R) (hf : IsPiecewiseContinuousOn f a b) :
    IsPiecewiseContinuousOn (fun t ↦ r • f t) a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  refine ⟨S, hS, fun t ht ↦ (hcont t ht).const_smul r, fun s hs ↦ ?_⟩
  obtain ⟨hR, l, hL⟩ := hjump s hs
  exact ⟨hR.const_smul r, r • l, hL.const_smul r⟩

/-- Postcomposing a piecewise-continuous function on `[a, b]` with a continuous map preserves
piecewise continuity. -/
theorem IsPiecewiseContinuousOn.comp_continuous {F : Type*} [TopologicalSpace F] {φ : E → F}
    (hf : IsPiecewiseContinuousOn f a b) (hφ : Continuous φ) :
    IsPiecewiseContinuousOn (φ ∘ f) a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  refine ⟨S, hS, fun t ht ↦ hφ.continuousAt.comp_continuousWithinAt (hcont t ht), fun s hs ↦ ?_⟩
  obtain ⟨hR, l, hL⟩ := hjump s hs
  exact ⟨hφ.continuousAt.comp_continuousWithinAt hR, φ l, (hφ.tendsto l).comp hL⟩

/-- Postcomposing a piecewise-continuous function mapping `[a, b]` into a closed set `U` with a
map continuous on `U` preserves piecewise continuity. -/
theorem IsPiecewiseContinuousOn.comp_continuousOn_of_isClosed {F : Type*} [TopologicalSpace F]
    {φ : E → F} {U : Set E} (hf : IsPiecewiseContinuousOn f a b) (hφ : ContinuousOn φ U)
    (hU : IsClosed U) (hmap : MapsTo f (Icc a b) U) :
    IsPiecewiseContinuousOn (φ ∘ f) a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  refine ⟨S, hS, fun t ht ↦ (hφ (f t) (hmap ht.1)).comp (hcont t ht) hmap, fun s hs ↦ ?_⟩
  have hsab : s ∈ Ioo a b := hS hs
  obtain ⟨hR, l, hL⟩ := hjump s hs
  have hmemL : ∀ᶠ t in 𝓝[<] s, f t ∈ U := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsab.1), self_mem_nhdsWithin] with t hta hts
    exact hmap ⟨hta.le, hts.le.trans hsab.2.le⟩
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hsab.1⟩
  have hlU : l ∈ U := hU.mem_of_tendsto hL hmemL
  have hR_comp : ContinuousWithinAt (φ ∘ f) (Ici s ∩ Iio b) s :=
    (hφ (f s) (hmap (Ioo_subset_Icc_self hsab))).comp (hR.mono inter_subset_left)
      fun _ ht ↦ hmap ⟨hsab.1.le.trans ht.1, ht.2.le⟩
  refine ⟨hR_comp.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hsab.2))),
    φ l, (hφ l hlU).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hL hmemL)⟩

/-- Splicing two piecewise-continuous functions on `[a, b]` across an interior point `s ∈ (a, b)`
via `if t < s then f₁ t else f₂ t` produces a piecewise-continuous function on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.piecewise_lt (h₁ : IsPiecewiseContinuousOn f₁ a b)
    (h₂ : IsPiecewiseContinuousOn f₂ a b) (hs : s ∈ Ioo a b) :
    IsPiecewiseContinuousOn (fun t ↦ if t < s then f₁ t else f₂ t) a b := by
  classical
  obtain ⟨S₁, hS₁, hcont₁, hjump₁⟩ := h₁
  obtain ⟨S₂, hS₂, hcont₂, hjump₂⟩ := h₂
  let S : Finset ℝ := insert s ((S₁.filter (· < s)) ∪ (S₂.filter (s < ·)))
  refine ⟨S, fun x hx ↦ ?_, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [S, Finset.coe_insert, Finset.coe_union, Finset.coe_filter, mem_insert_iff,
      mem_union, mem_ofPred_eq] at hx
    rcases hx with rfl | ⟨hx₁, _⟩ | ⟨hx₂, _⟩ <;> [exact hs; exact hS₁ hx₁; exact hS₂ hx₂]
  · have hts : t ≠ s := fun h ↦ ht.2 (by simp [S, h])
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · refine (hcont₁ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hlt⟩))))⟩).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu; exact ite_eq_left hu)
        (ite_eq_left hlt)
    · refine (hcont₂ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hgt⟩))))⟩).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u hu
            exact ite_eq_right (not_lt.mpr hu.le))
        (ite_eq_right hgt.not_gt)
  · simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with rfl | ⟨hr₁, hrlt⟩ | ⟨hr₂, hrgt⟩
    · obtain ⟨l, hl⟩ := exists_tendsto_left_of_mem_Ioo hcont₁ hjump₁ hs
      exact ⟨(continuousWithinAt_Ici_of_mem_Ioo hcont₂ hjump₂ hs).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with u hu; exact ite_eq_right (not_lt.mpr hu))
          (ite_eq_right (lt_irrefl r)),
        l, hl.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)⟩
    · exact ⟨(hjump₁ r hr₁).1.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrlt)] with u hu
              exact ite_eq_left hu) (ite_eq_left hrlt),
        (hjump₁ r hr₁).2.choose, (hjump₁ r hr₁).2.choose_spec.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left (hu.trans hrlt)).symm)⟩
    · exact ⟨(hjump₂ r hr₂).1.congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with u hu
              exact ite_eq_right (not_lt.mpr (hrgt.le.trans hu))) (ite_eq_right hrgt.not_gt),
        (hjump₂ r hr₂).2.choose, (hjump₂ r hr₂).2.choose_spec.congr' (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hrgt)] with u hu
          exact (ite_eq_right (not_lt.mpr hu.le)).symm)⟩

/-- Splicing `f₁` on `[a, s]` and `f₂` on `[s, b]` across `s ∈ (a, b)` via
`if t < s then f₁ t else f₂ t` produces a piecewise-continuous function on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.piecewise_lt_split {s : ℝ} (h₁ : IsPiecewiseContinuousOn f₁ a s)
    (h₂ : IsPiecewiseContinuousOn f₂ s b) (hs : s ∈ Ioo a b) :
    IsPiecewiseContinuousOn (fun t ↦ if t < s then f₁ t else f₂ t) a b := by
  classical
  obtain ⟨S₁, hS₁, hcont₁, hjump₁⟩ := h₁
  obtain ⟨S₂, hS₂, hcont₂, hjump₂⟩ := h₂
  let S : Finset ℝ := insert s (S₁ ∪ S₂)
  refine ⟨S, fun x hx ↦ ?_, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [S, Finset.coe_insert, Finset.coe_union, mem_insert_iff, mem_union,
      Finset.mem_coe] at hx
    rcases hx with rfl | hx₁ | hx₂
    · exact hs
    · exact Ioo_subset_Ioo_right hs.2.le (hS₁ hx₁)
    · exact Ioo_subset_Ioo_left hs.1.le (hS₂ hx₂)
  · have hts : t ≠ s := fun h ↦ ht.2 (by simp [S, h])
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · refine ((hcont₁ t ⟨⟨ht.1.1, hlt.le⟩, fun h ↦ ht.2 (by simp [S, h])⟩).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu h
            exact ⟨h.1, hu.le⟩)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu; exact ite_eq_left hu)
        (ite_eq_left hlt)
    · refine ((hcont₂ t ⟨⟨hgt.le, ht.1.2⟩, fun h ↦ ht.2 (by simp [S, h])⟩).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with u hu h
            exact ⟨hu.le, h.2⟩)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u hu
            exact ite_eq_right (not_lt.mpr hu.le))
        (ite_eq_right hgt.not_gt)
  · simp only [S, Finset.mem_insert, Finset.mem_union] at hr
    rcases hr with rfl | hr₁ | hr₂
    · have hR₂ : ContinuousWithinAt f₂ (Ici r) r :=
        (hcont₂ r ⟨left_mem_Icc.mpr hs.2.le, fun h ↦ (hS₂ h).1.ne rfl⟩).mono_of_mem_nhdsWithin
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs.2), self_mem_nhdsWithin]
              with u hub hus; exact ⟨hus, hub.le⟩)
      have hL₁ := tendsto_nhdsLT_of_continuousWithinAt_Icc hs.1
        (hcont₁ r ⟨right_mem_Icc.mpr hs.1.le, fun h ↦ (hS₁ h).2.ne rfl⟩)
      exact ⟨hR₂.congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with u hu; exact ite_eq_right (not_lt.mpr hu))
          (ite_eq_right (lt_irrefl r)),
        f₁ r, hL₁.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)⟩
    · have hrlt : r < s := (hS₁ hr₁).2
      exact ⟨(hjump₁ r hr₁).1.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrlt)] with u hu
              exact ite_eq_left hu) (ite_eq_left hrlt),
        (hjump₁ r hr₁).2.choose, (hjump₁ r hr₁).2.choose_spec.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left (hu.trans hrlt)).symm)⟩
    · have hrgt : s < r := (hS₂ hr₂).1
      exact ⟨(hjump₂ r hr₂).1.congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with u hu
              exact ite_eq_right (not_lt.mpr (hrgt.le.trans hu))) (ite_eq_right hrgt.not_gt),
        (hjump₂ r hr₂).2.choose, (hjump₂ r hr₂).2.choose_spec.congr' (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hrgt)] with u hu
          exact (ite_eq_right (not_lt.mpr hu.le)).symm)⟩

/-- Restricting a piecewise-continuous function on `[a, b]` to a subinterval `[c, d] ⊆ [a, b]`
preserves piecewise continuity whenever `f` is continuous within `[c, d]` at `d`. -/
theorem IsPiecewiseContinuousOn.mono_of_continuousWithinAt (hf : IsPiecewiseContinuousOn f a b)
    (hsub : Icc c d ⊆ Icc a b) (hd : ContinuousWithinAt f (Icc c d) d) :
    IsPiecewiseContinuousOn f c d := by
  classical
  obtain ⟨S, _, hcont, hjump⟩ := hf
  refine ⟨S.filter (· ∈ Ioo c d), fun x hx ↦ (Finset.mem_filter.mp hx).2, fun t ht ↦ ?_,
    fun s hs ↦ hjump s (Finset.mem_filter.mp hs).1⟩
  rcases ht.1.2.eq_or_lt with rfl | htd
  · exact hd
  · by_cases htS : t ∈ S
    · have htc : t = c := by
        by_contra hne
        exact ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨htS, ht.1.1.lt_of_ne' hne, htd⟩))
      exact htc ▸ (hjump t htS).1.mono Icc_subset_Ici_self
    · exact (hcont t ⟨hsub ht.1, htS⟩).mono hsub

/-- Restricting a piecewise-continuous function on `[a, b]` to `[c, d] ⊆ [a, b]` preserves
piecewise continuity whenever `f` is left-continuous at `d` (`ContinuousWithinAt f (Iic d) d`). -/
theorem IsPiecewiseContinuousOn.mono_of_continuousWithinAt_Iic (hf : IsPiecewiseContinuousOn f a b)
    (hsub : Icc c d ⊆ Icc a b) (hd : ContinuousWithinAt f (Iic d) d) :
    IsPiecewiseContinuousOn f c d :=
  hf.mono_of_continuousWithinAt hsub (hd.mono Icc_subset_Iic_self)

/-- Restricting a piecewise-continuous function on `[a, b]` to `[c, b]` with `a ≤ c` always
preserves piecewise continuity (since `b` cannot be a jump point). -/
theorem IsPiecewiseContinuousOn.mono_left (hf : IsPiecewiseContinuousOn f a b) (hac : a ≤ c) :
    IsPiecewiseContinuousOn f c b := by
  rcases le_or_gt c b with hcb | hbc
  · have ⟨S, hS, hcont, _⟩ := hf
    exact hf.mono_of_continuousWithinAt (Icc_subset_Icc_left hac)
      ((hcont b ⟨right_mem_Icc.mpr (hac.trans hcb), fun h ↦ (hS h).2.ne rfl⟩).mono
        (Icc_subset_Icc_left hac))
  · exact ⟨∅, by simp [Ioo_eq_empty (not_lt_of_gt hbc)],
      fun _ ht ↦ (hbc.not_ge (ht.1.1.trans ht.1.2)).elim, by simp⟩

/-- Decomposing a piecewise-continuous function on `[a, b]` (`a < b`) along strictly increasing
breakpoints `a = s₀ < s₁ < ... < s_{N+1} = b`. -/
theorem IsPiecewiseContinuousOn.exists_sorted_breakpoints (hf : IsPiecewiseContinuousOn f a b)
    (hab : a < b) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ),
      StrictMono s ∧ s 0 = a ∧ s (Fin.last (N + 1)) = b ∧
      (∀ i : Fin (N + 1), ContinuousOn f (Ico (s i.castSucc) (s i.succ))) ∧
      (∀ i : Fin (N + 1), ∃ l : E, Tendsto f (𝓝[<] (s i.succ)) (𝓝 l)) := by
  classical
  obtain ⟨S, hS, hcont, hjump⟩ := hf
  let T : Finset ℝ := insert a (insert b S)
  have hTa : a ∈ T := Finset.mem_insert_self _ _
  have hTb : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT_sub : (T : Set ℝ) ⊆ Icc a b := fun x hx ↦ by
    simp only [T, Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | rfl | hxS
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
    · exact Ioo_subset_Icc_self (hS hxS)
  have hcard : 2 ≤ T.card := by
    have hsub : {a, b} ⊆ T := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [hab.ne] using Finset.card_le_card hsub
  let N : ℕ := T.card - 2
  have hTN : T.card = N + 2 := by omega
  let s : Fin (N + 2) → ℝ := T.orderEmbOfFin hTN
  have hs_mono : StrictMono s := fun _ _ hij ↦ (T.orderEmbOfFin hTN).strictMono hij
  have hs_mem (k : Fin (N + 2)) : s k ∈ T := Finset.orderEmbOfFin_mem T hTN k
  have hs_range : range s = (T : Set ℝ) := T.range_orderEmbOfFin hTN
  have hs0 : s 0 = a := le_antisymm
    (by obtain ⟨k, hk⟩ := (hs_range ▸ hTa : a ∈ range s)
        exact hk ▸ hs_mono.monotone (Fin.zero_le k))
    (hT_sub (hs_mem 0)).1
  have hslast : s (Fin.last (N + 1)) = b := le_antisymm (hT_sub (hs_mem _)).2
    (by obtain ⟨k, hk⟩ := (hs_range ▸ hTb : b ∈ range s)
        exact hk ▸ hs_mono.monotone (Fin.le_last k))
  have hno_S (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Ioo (s i.castSucc) (s i.succ)) : t ∉ S := by
    intro htS
    obtain ⟨k, hk⟩ :=
      (hs_range ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htS) : t ∈ range s)
    rw [← hk] at ht
    have h1 := hs_mono.lt_iff_lt.mp ht.1
    have h2 := hs_mono.lt_iff_lt.mp ht.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  refine ⟨N, s, hs_mono, hs0, hslast, fun i t ht ↦ ?_, fun i ↦ ?_⟩
  · have htab : t ∈ Icc a b :=
      ⟨(hT_sub (hs_mem i.castSucc)).1.trans ht.1, ht.2.le.trans (hT_sub (hs_mem i.succ)).2⟩
    have hsub_i : Ico (s i.castSucc) (s i.succ) ⊆ Icc a b := fun x hx ↦
      ⟨(hT_sub (hs_mem i.castSucc)).1.trans hx.1, hx.2.le.trans (hT_sub (hs_mem i.succ)).2⟩
    rcases ht.1.eq_or_lt with rfl | hlt
    · by_cases hmem : s i.castSucc ∈ S
      · exact (hjump _ hmem).1.mono fun _ hx ↦ hx.1
      · exact (hcont _ ⟨htab, hmem⟩).mono hsub_i
    · exact (hcont t ⟨htab, hno_S i ⟨hlt, ht.2⟩⟩).mono hsub_i
  · have hsucc_pos : a < s i.succ := hs0 ▸ hs_mono (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i))
    by_cases hmem : s i.succ ∈ S
    · exact (hjump _ hmem).2
    · exact ⟨f (s i.succ), tendsto_nhdsLT_of_continuousWithinAt_Icc hsucc_pos
        ((hcont _ ⟨hT_sub (hs_mem i.succ), hmem⟩).mono
          (Icc_subset_Icc_right (hT_sub (hs_mem i.succ)).2))⟩

/-- Decomposing a piecewise-continuous function on `[a, b]` (`a < b`) along sorted breakpoints
`a = s₀ < s₁ < ... < s_{N+1} = b` into continuous extensions `g i` on each `[sᵢ, sᵢ₊₁]` matching
`f` on `[sᵢ, sᵢ₊₁)` and matching `f` at `b` on the final piece. -/
theorem IsPiecewiseContinuousOn.exists_continuousExtension_pieces
    (hf : IsPiecewiseContinuousOn f a b) (hab : a < b) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (g : Fin (N + 1) → ℝ → E),
      StrictMono s ∧ s 0 = a ∧ s (Fin.last (N + 1)) = b ∧
      (∀ i : Fin (N + 1), ContinuousOn (g i) (Icc (s i.castSucc) (s i.succ))) ∧
      (∀ i : Fin (N + 1), EqOn (g i) f (Ico (s i.castSucc) (s i.succ))) ∧
      g (Fin.last N) b = f b := by
  classical
  have ⟨S, hS, hcont, _⟩ := hf
  obtain ⟨N, s, hs_mono, hs0, hslast, hIco, hlim⟩ := hf.exists_sorted_breakpoints hab
  choose l hl using hlim
  let g : Fin (N + 1) → ℝ → E := fun i t ↦
    if t < s i.succ then f t else if i = Fin.last N then f b else l i
  have hslast' : s (Fin.last N).succ = b := by simpa [Fin.succ_last] using hslast
  refine ⟨N, s, g, hs_mono, hs0, hslast, fun i t ht ↦ ?_, fun i t ht ↦ ite_eq_left ht.2, ?_⟩
  · rcases ht.2.eq_or_lt with rfl | hlt
    · refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
      rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      by_cases hi : i = Fin.last N
      · subst hi
        have hb := tendsto_nhdsLT_of_continuousWithinAt_Icc hab
          (hcont b ⟨right_mem_Icc.mpr hab.le, fun h ↦ (hS h).2.ne rfl⟩)
        rw [show g (Fin.last N) (s (Fin.last N).succ) = f b by simp [g], hslast']
        refine hb.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (ite_eq_left (hslast'.symm ▸ hu : u < s (Fin.last N).succ)).symm)
      · rw [show g i (s i.succ) = l i by simp [g, hi]]
        exact (hl i).congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)
    · refine ((hIco i t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu h
          exact ⟨h.1, hu⟩)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu
            dsimp only [g]; exact ite_eq_left hu)
        (by dsimp only [g]; rw [ite_eq_left hlt])
  · dsimp only [g]; rw [hslast', ite_eq_right (lt_irrefl b), ite_eq_left rfl]

private lemma exists_mem_Ico_of_mem_Ico_sorted {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ i : Fin (N + 1), t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ ht.1⟩⟩
  set j := S.max' hS
  have hj : s j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt ht.2
  refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
  by_contra! hle
  have hlt : j < (j.castPred hjlast).succ := by
    simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
  exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt

end PiecewiseContinuous

/-- A piecewise-continuous function on `[a, b]` has bounded norm on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.bddAbove_norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    BddAbove ((fun t ↦ ‖f t‖) '' Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨N, s, g, _, hs0, hslast, hg_cont, hg_eq, _⟩ :=
      hf.exists_continuousExtension_pieces hab
    choose M hM using fun i ↦
      (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn (hg_cont i))).bddAbove
    refine ⟨max ‖f b‖ (Finset.univ.sup' Finset.univ_nonempty M), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · exact le_max_left _ _
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨ht.1, htb⟩
      refine le_trans ?_ (le_trans (Finset.le_sup' M (Finset.mem_univ i)) (le_max_right _ _))
      dsimp only; rw [← hg_eq i hi]; exact hM i ⟨t, Ico_subset_Icc_self hi, rfl⟩
  · exact ⟨‖f a‖, by rintro _ ⟨t, ht, rfl⟩; obtain rfl := le_antisymm ht.2 ht.1; rfl⟩
  · simp [Icc_eq_empty hba.not_ge]

/-- A piecewise-continuous function on `[a, b]` (`a ≤ b`) into a normed group is Bochner
interval-integrable on `a..b`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact IntervalIntegrable.refl
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, _⟩ :=
    hf.exists_continuousExtension_pieces hab
  let τ : ℕ → ℝ := fun k ↦ if h : k ≤ N + 1 then s ⟨k, by omega⟩ else b
  have hτ0 : τ 0 = a := by simp [τ, hs0]
  have hτlast : τ (N + 1) = b := by simp only [τ, le_refl, ↓reduceDIte]; exact hslast
  have hpiece : ∀ k < N + 1, IntervalIntegrable f volume (τ k) (τ (k + 1)) := by
    intro k hk
    let i : Fin (N + 1) := ⟨k, hk⟩
    have hτk : τ k = s i.castSucc := by simp [τ, i, hk.le]
    have hτk1 : τ (k + 1) = s i.succ := by
      simp only [τ, show k + 1 ≤ N + 1 from hk, ↓reduceDIte]; rfl
    rw [hτk, hτk1]
    refine ((hg_cont i).intervalIntegrable_of_Icc (hs_mono Fin.castSucc_lt_succ).le).congr_uIoo
      fun t ht ↦ ?_
    rw [uIoo_of_le (hs_mono Fin.castSucc_lt_succ).le] at ht
    exact hg_eq i (Ioo_subset_Ico_self ht)
  simpa only [hτ0, hτlast] using IntervalIntegrable.trans_iterate hpiece

/-- A piecewise-continuous function on `[a, b]` into a normed group is strongly measurable a.e. on
`[a, b]`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  rcases le_or_gt a b with hab | hba
  · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hf.intervalIntegrable hab)).aestronglyMeasurable
  · rw [Icc_eq_empty hba.not_ge, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure f

/-! ### Piecewise derivatives and bridge to `TauCeti.IsPiecewiseC1On` -/

section PiecewiseDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {a b c d t : ℝ}

/-- The piecewise one-sided derivative of `f` on `[a, b]` (with right endpoint `b`): the right
derivative `derivWithin f (Ici t) t` for `t < b`, and the left derivative
`derivWithin f (Iic b) b` for `t ≥ b`. -/
noncomputable def pwDeriv (f : ℝ → E) (b t : ℝ) : E :=
  if t < b then derivWithin f (Ici t) t else derivWithin f (Iic b) b

/-- Definitional unfolding of `pwDeriv`. -/
lemma pwDeriv_def (f : ℝ → E) (b : ℝ) :
    pwDeriv f b = fun t ↦ if t < b then derivWithin f (Ici t) t else derivWithin f (Iic b) b := by
  unfold pwDeriv; rfl

/-- Pointwise evaluation of `pwDeriv`. -/
@[simp, grind =]
lemma pwDeriv_apply (f : ℝ → E) (b t : ℝ) :
    pwDeriv f b t = if t < b then derivWithin f (Ici t) t else derivWithin f (Iic b) b := by
  dsimp only [pwDeriv]

/-- For `t < b`, `pwDeriv f b t` is the right derivative `derivWithin f (Ici t) t`. -/
lemma pwDeriv_of_lt (ht : t < b) : pwDeriv f b t = derivWithin f (Ici t) t := by
  dsimp only [pwDeriv]; exact ite_eq_left ht

/-- For `b ≤ t`, `pwDeriv f b t` is the left derivative `derivWithin f (Iic b) b`. -/
lemma pwDeriv_of_ge (ht : b ≤ t) : pwDeriv f b t = derivWithin f (Iic b) b := by
  dsimp only [pwDeriv]; exact ite_eq_right (not_lt.mpr ht)

/-- If `f` and `g` agree on `[a, b]` with `a < b`, then `pwDeriv f b` and `pwDeriv g b` agree on
`[a, b]`. -/
theorem pwDeriv_congr (hab : a < b) (heq : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) :
    pwDeriv f b t = pwDeriv g b t := by
  rcases ht.2.eq_or_lt with htb | htb
  · subst htb
    rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl,
      ← derivWithin_inter (Ioi_mem_nhds hab) (f := f),
      ← derivWithin_inter (Ioi_mem_nhds hab) (f := g)]
    refine derivWithin_congr (fun u hu ↦ ?_) (heq (right_mem_Icc.mpr hab.le))
    simp only [mem_inter_iff, mem_Iic, mem_Ioi] at hu; exact heq ⟨hu.2.le, hu.1⟩
  · rw [pwDeriv_of_lt htb, pwDeriv_of_lt htb,
      ← derivWithin_inter (Iio_mem_nhds htb) (f := f),
      ← derivWithin_inter (Iio_mem_nhds htb) (f := g)]
    refine derivWithin_congr (fun u hu ↦ ?_) (heq ht)
    simp only [mem_inter_iff, mem_Ici, mem_Iio] at hu; exact heq ⟨ht.1.trans hu.1, hu.2.le⟩

/-- At any point where `f` is two-sided differentiable, `pwDeriv f b t = deriv f t`. -/
theorem pwDeriv_eq_deriv_of_differentiableAt (ht : DifferentiableAt ℝ f t) (htb : t ≤ b) :
    pwDeriv f b t = deriv f t := by
  rcases htb.eq_or_lt with rfl | hlt
  · rw [pwDeriv_of_ge le_rfl]
    exact ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)
  · rw [pwDeriv_of_lt hlt]
    exact ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

private lemma exists_right_contDiffOn_of_isPiecewiseC1On
    (h : TauCeti.IsPiecewiseC1On f a b) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ d, t < d ∧ d ≤ b ∧ Icc t d ⊆ Icc a b ∧ ContDiffOn ℝ 1 f (Icc t d) := by
  obtain ⟨p, _, hC1⟩ := h.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  obtain ⟨d, htd, hdb, hdisj⟩ := next_notMem p ht.2
  exact ⟨d, htd, hdb, Icc_subset_Icc ht.1 hdb, hC1 t d (Icc_subset_Icc ht.1 hdb) hdisj⟩

private lemma exists_left_contDiffOn_of_isPiecewiseC1On
    (h : TauCeti.IsPiecewiseC1On f a b) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Ioc a b) :
    ∃ c, a ≤ c ∧ c < s ∧ Icc c s ⊆ Icc a b ∧ ContDiffOn ℝ 1 f (Icc c s) := by
  obtain ⟨p, _, hC1⟩ := h.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  obtain ⟨c, hac, hcs, hdisj⟩ := prev_notMem p hs.1
  exact ⟨c, hac, hcs, Icc_subset_Icc hac hs.2, hC1 c s (Icc_subset_Icc hac hs.2) hdisj⟩

private lemma eqOn_pwDeriv_derivWithin_Ico_of_contDiffOn {d : ℝ} (htd : t < d) (hdb : d ≤ b)
    (hC1 : ContDiffOn ℝ 1 f (Icc t d)) :
    EqOn (pwDeriv f b) (derivWithin f (Icc t d)) (Ico t d) := by
  have hdiff : DifferentiableOn ℝ f (Icc t d) := hC1.differentiableOn one_ne_zero
  intro u hu
  rw [pwDeriv_of_lt (hu.2.trans_le hdb)]
  rcases hu.1.eq_or_lt with htu | htu
  · rw [← htu]
    have heq : Ici t ∩ Iio d = Icc t d ∩ Iio d := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_Icc]; grind
    rw [← derivWithin_inter (Iio_mem_nhds htd), heq, derivWithin_inter (Iio_mem_nhds htd)]
  · have hdAt := (hdiff u (Ico_subset_Icc_self hu)).differentiableAt (Icc_mem_nhds htu hu.2)
    rw [hdAt.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici u),
      derivWithin_of_mem_nhds (Icc_mem_nhds htu hu.2)]

private lemma eqOn_pwDeriv_derivWithin_Ioc_of_contDiffOn {c : ℝ} (hcb : c < b)
    (hC1 : ContDiffOn ℝ 1 f (Icc c b)) :
    EqOn (pwDeriv f b) (derivWithin f (Icc c b)) (Ioc c b) := by
  have hdiff : DifferentiableOn ℝ f (Icc c b) := hC1.differentiableOn one_ne_zero
  intro u hu
  rcases hu.2.eq_or_lt with hub | hub
  · rw [hub, pwDeriv_of_ge le_rfl]
    have heq : Iic b ∩ Ioi c = Icc c b ∩ Ioi c := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Icc]; grind
    rw [← derivWithin_inter (Ioi_mem_nhds hcb), heq, derivWithin_inter (Ioi_mem_nhds hcb)]
  · rw [pwDeriv_of_lt hub]
    have hdAt := (hdiff u (Ioc_subset_Icc_self hu)).differentiableAt (Icc_mem_nhds hu.1 hub)
    rw [hdAt.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici u),
      derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hub)]

/-- If `f` is piecewise `C¹` on `[a, b]` (`a ≤ b`), then `pwDeriv f b` is piecewise continuous on
`[a, b]`. -/
theorem isPiecewiseContinuousOn_pwDeriv (h : TauCeti.IsPiecewiseC1On f a b) (hab : a ≤ b) :
    IsPiecewiseContinuousOn (pwDeriv f b) a b := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact isPiecewiseContinuousOn_of_continuousOn
      ((subsingleton_Icc_of_ge le_rfl).continuousOn (f := pwDeriv f a))
  obtain ⟨p, hp, hC1⟩ := h.exists_breakpoints
  rw [min_eq_left hab, max_eq_right hab] at hp
  rw [uIcc_of_le hab] at hC1
  refine ⟨p, hp, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rcases ht.1.2.eq_or_lt with htb | htb
    · obtain ⟨c, _, hcb, _, hcC1⟩ := exists_left_contDiffOn_of_isPiecewiseC1On h hab ⟨hab', le_rfl⟩
      have heq := eqOn_pwDeriv_derivWithin_Ioc_of_contDiffOn hcb hcC1
      have hcont := hcC1.continuousOn_derivWithin (uniqueDiffOn_Icc hcb) le_rfl
      rw [htb]
      refine ((hcont b (right_mem_Icc.mpr hcb.le)).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcb), self_mem_nhdsWithin] with u h1 h2
            exact ⟨h1.le, h2.2⟩)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcb), self_mem_nhdsWithin] with u h1 h2
            exact heq ⟨h1, h2.2⟩) (heq ⟨hcb, le_rfl⟩)
    · rcases ht.1.1.eq_or_lt with hat | hat
      · subst hat
        obtain ⟨d, htd, hdb, _, hdC1⟩ :=
          exists_right_contDiffOn_of_isPiecewiseC1On h hab ⟨le_rfl, htb⟩
        have heq := eqOn_pwDeriv_derivWithin_Ico_of_contDiffOn htd hdb hdC1
        have hcont := hdC1.continuousOn_derivWithin (uniqueDiffOn_Icc htd) le_rfl
        refine ((hcont _ (left_mem_Icc.mpr htd.le)).mono_of_mem_nhdsWithin
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin]
              with u h1 h2; exact ⟨h2.1, h1.le⟩)).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin]
              with u h1 h2; exact heq ⟨h2.1, h1⟩) (heq ⟨le_rfl, htd⟩)
      · obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
          TauCeti.exists_Icc_subset_uIcc_disjoint p.finite_toSet.isClosed
            (by rw [min_eq_left hab, max_eq_right hab]; exact ⟨hat, htb⟩) ht.2
        rw [uIcc_of_le hab] at hsub
        have hcd_C1 := hC1 c d hsub hdisj
        have hcd_lt : c < d := htcd.1.trans htcd.2
        have heq := eqOn_pwDeriv_derivWithin_Ico_of_contDiffOn hcd_lt
          (hsub (right_mem_Icc.mpr hcd_lt.le)).2 hcd_C1
        have hcont := hcd_C1.continuousOn_derivWithin (uniqueDiffOn_Icc hcd_lt) le_rfl
        refine ((hcont t (Ioo_subset_Icc_self htcd)).continuousAt
          (Icc_mem_nhds htcd.1 htcd.2)).continuousWithinAt.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds htcd.1 htcd.2)] with u hu
              exact heq ⟨hu.1.le, hu.2⟩) (heq ⟨htcd.1.le, htcd.2⟩)
  · have hsab := hp hs
    obtain ⟨d, hsd, hdb, _, hdC1⟩ :=
      exists_right_contDiffOn_of_isPiecewiseC1On h hab ⟨hsab.1.le, hsab.2⟩
    have heqR := eqOn_pwDeriv_derivWithin_Ico_of_contDiffOn hsd hdb hdC1
    have hcontR := hdC1.continuousOn_derivWithin (uniqueDiffOn_Icc hsd) le_rfl
    have hR : ContinuousWithinAt (pwDeriv f b) (Ici s) s :=
      ((hcontR s (left_mem_Icc.mpr hsd.le)).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsd), self_mem_nhdsWithin]
            with u h1 h2; exact ⟨h2, h1.le⟩)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsd), self_mem_nhdsWithin]
            with u h1 h2; exact heqR ⟨h2, h1⟩) (heqR ⟨le_rfl, hsd⟩)
    obtain ⟨c, _, hcs, _, hcC1⟩ :=
      exists_left_contDiffOn_of_isPiecewiseC1On h hab ⟨hsab.1, hsab.2.le⟩
    have hcontL := hcC1.continuousOn_derivWithin (uniqueDiffOn_Icc hcs) le_rfl
    refine ⟨hR, derivWithin f (Icc c s) s,
      (tendsto_nhdsLT_of_continuousWithinAt_Icc hcs (hcontL s (right_mem_Icc.mpr hcs.le))).congr'
        ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcs), self_mem_nhdsWithin] with u hcu hus
    have hdiffL := ((hcC1.differentiableOn one_ne_zero) u ⟨hcu.le, hus.le⟩).differentiableAt
      (Icc_mem_nhds hcu hus)
    change derivWithin f (Icc c s) u = pwDeriv f b u
    rw [pwDeriv_of_lt (hus.trans hsab.2), hdiffL.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici u), derivWithin_of_mem_nhds (Icc_mem_nhds hcu hus)]

/-- Outside a finite set `S ⊆ (a, b)`, a `TauCeti.IsPiecewiseC1On` curve on `[a, b]` (`a ≤ b`) is
differentiable and `pwDeriv f b t = deriv f t`. -/
theorem exists_finset_pwDeriv_eq_deriv (h : TauCeti.IsPiecewiseC1On f a b) (hab : a ≤ b) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo a b ∧
      ∀ t ∈ Ioo a b \ (S : Set ℝ), DifferentiableAt ℝ f t ∧ pwDeriv f b t = deriv f t := by
  classical
  obtain ⟨p, hp⟩ := h.exists_finset_differentiableAt
  refine ⟨p.filter (· ∈ Ioo a b), fun x hx ↦ (Finset.mem_filter.mp hx).2, fun t ht ↦ ?_⟩
  have ht_diff := hp t ⟨by rw [min_eq_left hab, max_eq_right hab]; exact ht.1,
    fun hm ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, ht.1⟩))⟩
  exact ⟨ht_diff, pwDeriv_eq_deriv_of_differentiableAt ht_diff ht.1.2.le⟩

/-- **Bridge characterization of `TauCeti.IsPiecewiseC1On` via `pwDeriv` and
`IsPiecewiseContinuousOn`.** On `[a, b]` (`a ≤ b`) in a Banach space, `f` is piecewise `C¹` if and
only if it is continuous on `[a, b]`, right-differentiable on `[a, b)`, left-differentiable at `b`
(when `a < b`), and `pwDeriv f b` is piecewise continuous on `[a, b]`. -/
theorem tauCeti_isPiecewiseC1On_iff_pwDeriv [CompleteSpace E] (hab : a ≤ b) :
    TauCeti.IsPiecewiseC1On f a b ↔
      ContinuousOn f (Icc a b) ∧
      (∀ t ∈ Ico a b, DifferentiableWithinAt ℝ f (Ici t) t) ∧
      (a < b → DifferentiableWithinAt ℝ f (Iic b) b) ∧
      IsPiecewiseContinuousOn (pwDeriv f b) a b := by
  constructor
  · intro h
    refine ⟨uIcc_of_le hab ▸ h.continuousOn, fun t ht ↦ ?_, fun hab' ↦ ?_,
      isPiecewiseContinuousOn_pwDeriv h hab⟩
    · obtain ⟨d, htd, _, _, hdC1⟩ := exists_right_contDiffOn_of_isPiecewiseC1On h hab ht
      refine ((hdC1.differentiableOn one_ne_zero) t
        (left_mem_Icc.mpr htd.le)).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin] with u hud hut
      exact ⟨hut, hud.le⟩
    · obtain ⟨c, _, hcb, _, hcC1⟩ := exists_left_contDiffOn_of_isPiecewiseC1On h hab ⟨hab', le_rfl⟩
      refine ((hcC1.differentiableOn one_ne_zero) b
        (right_mem_Icc.mpr hcb.le)).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcb), self_mem_nhdsWithin] with u hcu hub
      exact ⟨hcu.le, hub⟩
  · rintro ⟨hcont, hright, _, hpw⟩
    obtain ⟨S, hS, hpw_cont, hpw_jump⟩ := hpw
    refine TauCeti.IsPiecewiseC1On.of_breakpoints (uIcc_of_le hab ▸ hcont) S
      (by rw [min_eq_left hab, max_eq_right hab]; exact hS) fun c d hcd hdisj ↦ ?_
    rw [uIcc_of_le hab] at hcd
    rcases le_or_gt d c with hdc | hcd_lt
    · intro x hx
      have hpt : Icc c d = {x} := le_antisymm
        (fun y hy ↦ le_antisymm (hy.2.trans (hdc.trans hx.1)) (hx.2.trans (hdc.trans hy.1)))
        (singleton_subset_iff.mpr hx)
      rw [hpt]; exact contDiffWithinAt_singleton
    · have hcd_right : ∀ t ∈ Ioo c d, HasDerivWithinAt f (pwDeriv f b t) (Ioi t) t := fun t ht ↦ by
        have htb : t < b := ht.2.trans_le (hcd (right_mem_Icc.mpr hcd_lt.le)).2
        rw [pwDeriv_of_lt htb]
        exact (hright t ⟨(hcd (Ioo_subset_Icc_self ht)).1, htb⟩).hasDerivWithinAt.mono
          Ioi_subset_Ici_self
      have hpw_Ioo : ContinuousOn (pwDeriv f b) (Ioo c d) := fun t ht ↦
        (hpw_cont t ⟨hcd (Ioo_subset_Icc_self ht), Set.disjoint_right.mp hdisj ht⟩).mono
          (Ioo_subset_Icc_self.trans hcd)
      have hderiv_Ioo : ∀ t ∈ Ioo c d, HasDerivAt f (pwDeriv f b t) t := by
        intro t ht
        let u₀ := (c + d) / 2
        have hu₀ : u₀ ∈ Ioo c d := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
        have hint : ∀ x ∈ Ioo c d, IntervalIntegrable (pwDeriv f b) volume u₀ x := fun x hx ↦
          (hpw_Ioo.mono fun y hy ↦ by
            rw [uIcc] at hy
            exact ⟨(lt_min hu₀.1 hx.1).trans_le hy.1,
              hy.2.trans_lt (max_lt hu₀.2 hx.2)⟩).intervalIntegrable
        have hftc : ∀ x ∈ Ioo c d, f x = f u₀ + ∫ s in u₀..x, pwDeriv f b s := fun x hx ↦ by
          have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (hcont.mono ((uIcc_subset_Icc (Ioo_subset_Icc_self hu₀)
              (Ioo_subset_Icc_self hx)).trans hcd))
            (fun y hy ↦ hcd_right y ⟨(lt_min hu₀.1 hx.1).trans hy.1,
              hy.2.trans (max_lt hu₀.2 hx.2)⟩) (hint x hx)
          rw [heq]; abel
        exact ((intervalIntegral.integral_hasDerivAt_right (hint t ht)
          ⟨Ioo c d, Ioo_mem_nhds ht.1 ht.2, hpw_Ioo.aestronglyMeasurable measurableSet_Ioo⟩
          ((hpw_Ioo t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add
            (f u₀)).congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx; exact hftc x hx)
      have hd_lim : ∃ l_d : E, Tendsto (pwDeriv f b) (𝓝[<] d) (𝓝 l_d) := by
        have hda : a < d := (hcd (left_mem_Icc.mpr hcd_lt.le)).1.trans_lt hcd_lt
        have hd_mem : d ∈ Icc a b := hcd (right_mem_Icc.mpr hcd_lt.le)
        by_cases hdS : d ∈ S
        · exact (hpw_jump d hdS).2
        · exact ⟨pwDeriv f b d, tendsto_nhdsLT_of_continuousWithinAt_Icc hda
            ((hpw_cont d ⟨hd_mem, hdS⟩).mono (Icc_subset_Icc_right hd_mem.2))⟩
      obtain ⟨l_d, hl_d⟩ := hd_lim
      let J : ℕ → ℝ → E := fun j ↦ match j with
        | 0 => f | 1 => fun x ↦ if x < d then pwDeriv f b x else l_d | _ => fun _ ↦ 0
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _) ?_ ?_
      · intro j hj
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · exact hcont.mono hcd
        · intro x hx
          rcases hx.2.eq_or_lt with hxd | hxd
          · rw [hxd]
            refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
            rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
            refine ⟨tendsto_pure_nhds _ _, ?_⟩
            rw [show J 1 d = l_d by simp [J]]
            exact hl_d.congr' (by
              filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm)
          · have hpw_x : ContinuousWithinAt (pwDeriv f b) (Icc c d) x := by
              rcases hx.1.eq_or_lt with hcx | hcx
              · rw [← hcx]
                by_cases hca : c = a
                · rw [hca]
                  exact (hpw_cont a ⟨left_mem_Icc.mpr hab, fun h ↦ (hS h).1.ne rfl⟩).mono
                    (hca ▸ hcd)
                · exact (continuousWithinAt_Ici_of_mem_Ioo hpw_cont hpw_jump
                    ⟨(hcd (left_mem_Icc.mpr hcd_lt.le)).1.lt_of_ne' hca,
                      hcd_lt.trans_le (hcd (right_mem_Icc.mpr hcd_lt.le)).2⟩).mono
                    Icc_subset_Ici_self
              · exact (hpw_Ioo x ⟨hcx, hxd⟩).mono_of_mem_nhdsWithin
                  (nhdsWithin_le_nhds (Ioo_mem_nhds hcx hxd))
            refine hpw_x.congr_of_eventuallyEq ?_ (by simp [J, ite_eq_left hxd])
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxd)] with u hu
            dsimp only [J]; exact ite_eq_left hu
      · intro j hj x hx
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        rw [show J 1 x = pwDeriv f b x by simp [J, ite_eq_left hx.2]]
        exact hderiv_Ioo x hx

/-- The indefinite Bochner integral `t ↦ ∫ s in a..t, g s` of a piecewise-continuous function `g`
on `[a, b]` (`a ≤ b`) in a Banach space is piecewise `C¹` on `[a, b]`. -/
theorem intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On [CompleteSpace E]
    {g : ℝ → E} (hg : IsPiecewiseContinuousOn g a b) (hab : a ≤ b) :
    TauCeti.IsPiecewiseC1On (fun t ↦ ∫ s in a..t, g s) a b := by
  have hint := IsPiecewiseContinuousOn.intervalIntegrable hg hab
  obtain ⟨S, hS, hg_cont, hg_jump⟩ := hg
  refine TauCeti.IsPiecewiseC1On.of_breakpoints ?_ S
    (by rw [min_eq_left hab, max_eq_right hab]; exact hS) fun c d hcd hdisj ↦ ?_
  · exact uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  · rw [uIcc_of_le hab] at hcd
    rcases le_or_gt d c with hdc | hcd_lt
    · intro x hx
      have hpt : Icc c d = {x} := le_antisymm
        (fun y hy ↦ le_antisymm (hy.2.trans (hdc.trans hx.1)) (hx.2.trans (hdc.trans hy.1)))
        (singleton_subset_iff.mpr hx)
      rw [hpt]; exact contDiffWithinAt_singleton
    · have hd_mem : d ∈ Icc a b := hcd (right_mem_Icc.mpr hcd_lt.le)
      have hda : a < d := (hcd (left_mem_Icc.mpr hcd_lt.le)).1.trans_lt hcd_lt
      have hd_lim : ∃ l_d : E, Tendsto g (𝓝[<] d) (𝓝 l_d) := by
        by_cases hdS : d ∈ S
        · exact (hg_jump d hdS).2
        · exact ⟨g d, tendsto_nhdsLT_of_continuousWithinAt_Icc hda
            ((hg_cont d ⟨hd_mem, hdS⟩).mono (Icc_subset_Icc_right hd_mem.2))⟩
      obtain ⟨l_d, hl_d⟩ := hd_lim
      let g₀ : ℝ → E := fun x ↦ if x < d then g x else l_d
      have hg₀_cont : ContinuousOn g₀ (Icc c d) := by
        intro x hx
        rcases hx.2.eq_or_lt with hxd | hxd
        · rw [hxd]
          refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
          rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
          refine ⟨tendsto_pure_nhds _ _, ?_⟩
          rw [show g₀ d = l_d by simp [g₀]]
          refine hl_d.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu; exact (ite_eq_left hu).symm
        · have hg_x : ContinuousWithinAt g (Icc c d) x := by
            rcases hx.1.eq_or_lt with hcx | hcx
            · rw [← hcx]
              by_cases hcS : c ∈ S
              · exact (hg_jump c hcS).1.mono Icc_subset_Ici_self
              · exact (hg_cont c ⟨hcd (left_mem_Icc.mpr hcd_lt.le), hcS⟩).mono hcd
            · exact (hg_cont x ⟨hcd hx, Set.disjoint_right.mp hdisj ⟨hcx, hxd⟩⟩).mono hcd
          refine hg_x.congr_of_eventuallyEq ?_ (by simp [g₀, ite_eq_left hxd])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxd)] with u hu
          dsimp only [g₀]; exact ite_eq_left hu
      obtain ⟨g₁, hg₁_cont, hg₁_eq⟩ := hg₀_cont.exists_continuous_eqOn_Icc
      let F₁ : ℝ → E := fun t ↦ (∫ s in a..c, g s) + ∫ s in c..t, g₁ s
      have hF₁_C1 : ContDiff ℝ 1 F₁ := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun t ↦ ((hg₁_cont.integral_hasStrictDerivAt c t).hasDerivAt.const_add
          _).differentiableAt, ?_⟩
        rwa [show deriv F₁ = g₁ from funext fun t ↦
          ((hg₁_cont.integral_hasStrictDerivAt c t).hasDerivAt.const_add _).deriv]
      refine hF₁_C1.contDiffOn.congr fun t ht ↦ ?_
      have hc_mem : c ∈ uIcc a b := mem_uIcc.mpr (.inl (hcd (left_mem_Icc.mpr hcd_lt.le)))
      have ht_mem : t ∈ uIcc a b := mem_uIcc.mpr (.inl (hcd ht))
      have heq_int : ∫ s in c..t, g₁ s = ∫ s in c..t, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
        rw [uIoc_of_le ht.1] at hs
        have hsc : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [hg₁_eq hsc]; exact ite_eq_left (hsc.2.lt_of_ne hsd)
      dsimp only [F₁]
      rw [heq_int, intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem))
        (hint.mono_set (uIcc_subset_uIcc hc_mem ht_mem))]

/-- On `[a, b)` (`a ≤ b`), `pwDeriv (fun t ↦ ∫ s in a..t, g s) b t = g t` for any
piecewise-continuous function `g` on `[a, b]` in a Banach space. -/
theorem pwDeriv_intervalIntegral_eq_of_mem_Ico [CompleteSpace E] {g : ℝ → E}
    (hg : IsPiecewiseContinuousOn g a b) (hab : a ≤ b) (ht : t ∈ Ico a b) :
    pwDeriv (fun u ↦ ∫ s in a..u, g s) b t = g t := by
  have hint := IsPiecewiseContinuousOn.intervalIntegrable hg hab
  obtain ⟨S, _, hg_cont, hg_jump⟩ := hg
  have hR : ContinuousWithinAt g (Ici t) t := by
    by_cases htS : t ∈ S
    · exact (hg_jump t htS).1
    · refine (hg_cont t ⟨Ico_subset_Icc_self ht, htS⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u hub hut
      exact ⟨ht.1.trans hut, hub.le⟩
  have hint_tb : IntervalIntegrable g volume t b :=
    hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl (Ico_subset_Icc_self ht))) right_mem_uIcc)
  have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) :=
    ⟨Ioc t b, Ioc_mem_nhdsGT ht.2,
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mp hint_tb).aestronglyMeasurable⟩
  rw [pwDeriv_of_lt ht.2]
  exact intervalIntegral.derivWithin_integral_right
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl (Ico_subset_Icc_self ht)))))
    hmeas (hR.mono Ioi_subset_Ici_self)

/-- On `[a, b]` (`a < b`), `pwDeriv (fun t ↦ ∫ s in a..t, g s) b t = g t` for any
piecewise-continuous function `g` on `[a, b]` in a Banach space. -/
theorem pwDeriv_intervalIntegral_eq_of_mem_Icc [CompleteSpace E] {g : ℝ → E}
    (hg : IsPiecewiseContinuousOn g a b) (hab : a < b) (ht : t ∈ Icc a b) :
    pwDeriv (fun u ↦ ∫ s in a..u, g s) b t = g t := by
  rcases ht.2.eq_or_lt with htb | htb
  · rw [htb]
    have hint := IsPiecewiseContinuousOn.intervalIntegrable hg hab.le
    obtain ⟨S, hS, hg_cont, _⟩ := hg
    have hL : ContinuousWithinAt g (Iic b) b := by
      refine (hg_cont b ⟨right_mem_Icc.mpr hab.le, fun h ↦ (hS h).2.ne rfl⟩).mono_of_mem_nhdsWithin
        ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
      exact ⟨hua.le, hub⟩
    have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] b) :=
      ⟨Ioc a b, Ioc_mem_nhdsLE hab,
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint).aestronglyMeasurable⟩
    rw [pwDeriv_of_ge le_rfl]
    exact intervalIntegral.derivWithin_integral_right hint hmeas hL
  · exact pwDeriv_intervalIntegral_eq_of_mem_Ico hg hab.le ⟨ht.1, htb⟩

end PiecewiseDerivative

/-! ### Non-completeness counterexamples for `PC([0, 2], ℝ)` and `PC₁([0, 2], ℝ)` -/

section Counterexamples

/-- Limit function `pcCounterLim` taking value `1 / (m + 1)` on `[1 / (m + 1), 1 / m)` (`m ≥ 1`)
and `1` on `[1, 2]`, which is a uniform limit of piecewise-continuous functions yet has infinitely
many jumps on `[0, 2]`. -/
noncomputable def pcCounterLim (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else ((Nat.ceil t⁻¹ : ℕ) : ℝ)⁻¹

/-- Sequence `pcCounterSeq n` of piecewise-continuous functions on `[0, 2]` equal to `0` on
`[0, 1 / (n + 1))` and `pcCounterLim` on `[1 / (n + 1), 2]`. -/
noncomputable def pcCounterSeq (n : ℕ) (t : ℝ) : ℝ :=
  if t < ((n : ℝ) + 1)⁻¹ then 0 else pcCounterLim t

private lemma pcCounterLim_eq_inv_of_mem_Ico {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ico ((m : ℝ) + 1)⁻¹ (m : ℝ)⁻¹) :
    pcCounterLim t = ((m : ℝ) + 1)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hm1_pos) ht.1
  have ht_lt1 : t < 1 := lt_of_lt_of_le ht.2 (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hinv_gt : (m : ℝ) < t⁻¹ := (lt_inv_comm₀ hm_pos ht_pos).mpr ht.2
  have hinv_le : t⁻¹ ≤ (m : ℝ) + 1 := (inv_le_comm₀ ht_pos hm1_pos).mpr ht.1
  have hceil : Nat.ceil t⁻¹ = m + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr
      ⟨by exact_mod_cast hinv_gt, by exact_mod_cast hinv_le⟩
  simp [pcCounterLim, ite_eq_right ht_pos.not_ge, ite_eq_right ht_lt1.not_ge, hceil]

private lemma pcCounterLim_monotone : Monotone pcCounterLim := by
  intro x y hxy
  by_cases hy0 : y ≤ 0
  · simp [pcCounterLim, hxy.trans hy0, hy0]
  have hy_pos : 0 < y := not_le.mp hy0
  by_cases hx0 : x ≤ 0
  · simp only [pcCounterLim, ite_eq_left hx0, ite_eq_right hy0]; split_ifs <;> positivity
  have hx_pos : 0 < x := not_le.mp hx0
  by_cases hy1 : 1 ≤ y
  · simp only [pcCounterLim, ite_eq_right hx0, ite_eq_right hy0, ite_eq_left hy1]
    by_cases hx1 : 1 ≤ x
    · simp [hx1]
    simp only [ite_eq_right hx1]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_ceil_iff.mpr (inv_pos.mpr hx_pos))
  have hy_lt1 : y < 1 := not_le.mp hy1
  have hx_lt1 : x < 1 := hxy.trans_lt hy_lt1
  simp only [pcCounterLim, ite_eq_right hx0, ite_eq_right hy0, ite_eq_right hx_lt1.not_ge,
    ite_eq_right hy_lt1.not_ge]
  exact inv_anti₀ (by exact_mod_cast Nat.one_le_ceil_iff.mpr (inv_pos.mpr hy_pos))
    (by exact_mod_cast Nat.ceil_mono (inv_anti₀ hx_pos hxy))

/-- Each `pcCounterSeq n` is piecewise continuous on `[0, 2]`. -/
theorem pcCounterSeq_isPiecewiseContinuousOn (n : ℕ) :
    IsPiecewiseContinuousOn (pcCounterSeq n) 0 2 := by
  induction n with
  | zero =>
    refine ((isPiecewiseContinuousOn_of_continuousOn
        (continuousOn_const (c := (0 : ℝ)))).piecewise_lt
      (isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (1 : ℝ))))
      (by norm_num : (1 : ℝ) ∈ Ioo 0 2)).congr fun t _ ↦ ?_
    by_cases ht : t < 1
    · simp [pcCounterSeq, ite_eq_left ht]
    · have ht1 : 1 ≤ t := not_lt.mp ht
      simp [pcCounterSeq, pcCounterLim, ite_eq_right ht,
        ite_eq_right (zero_lt_one.trans_le ht1).not_ge, ite_eq_left ht1]
  | succ n ih =>
    let a₁ : ℝ := ((n : ℝ) + 2)⁻¹
    let a₂ : ℝ := ((n : ℝ) + 1)⁻¹
    have ha₁ : a₁ ∈ Ioo 0 2 := ⟨by positivity,
      (inv_le_one_of_one_le₀ (by linarith)).trans_lt (by norm_num)⟩
    have ha₂ : a₂ ∈ Ioo 0 2 := ⟨by positivity,
      (inv_le_one_of_one_le₀ (by linarith)).trans_lt (by norm_num)⟩
    refine ((isPiecewiseContinuousOn_of_continuousOn
        (continuousOn_const (c := (0 : ℝ)))).piecewise_lt
      ((isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := a₁))).piecewise_lt
        ih ha₂) ha₁).congr fun t _ ↦ ?_
    have ha_eq : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ = a₁ := by dsimp [a₁]; push_cast; ring
    dsimp only
    by_cases h1 : t < a₁
    · rw [ite_eq_left h1, pcCounterSeq, ha_eq, ite_eq_left h1]
    · have h1' : a₁ ≤ t := not_lt.mp h1
      by_cases h2 : t < a₂
      · rw [ite_eq_right h1, ite_eq_left h2, pcCounterSeq, ha_eq, ite_eq_right h1]
        have hmem : t ∈ Ico (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ((n + 1 : ℕ) : ℝ)⁻¹ :=
          ⟨ha_eq.symm ▸ h1', by simpa [a₂] using h2⟩
        have heq := pcCounterLim_eq_inv_of_mem_Ico (Nat.succ_pos n) hmem
        rw [heq]; dsimp [a₁]; push_cast; ring
      · rw [ite_eq_right h1, ite_eq_right h2, pcCounterSeq, pcCounterSeq, ha_eq,
          ite_eq_right h1, ite_eq_right (show ¬t < ((n : ℝ) + 1)⁻¹ from h2)]

/-- On `[0, 2]`, `pcCounterSeq n` converges uniformly to `pcCounterLim`. -/
theorem pcCounterSeq_tendstoUniformlyOn :
    TendstoUniformlyOn pcCounterSeq pcCounterLim atTop (Icc 0 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn t _ ↦ ?_⟩
  rw [dist_comm]
  by_cases hlt : t < ((n : ℝ) + 1)⁻¹
  · simp only [pcCounterSeq, ite_eq_left hlt]
    by_cases ht0 : t ≤ 0
    · simpa [pcCounterLim, ht0]
    have ht_pos : 0 < t := not_le.mp ht0
    have ht_lt1 : t < 1 := hlt.trans_le (inv_le_one_of_one_le₀ (by linarith))
    simp only [pcCounterLim, ite_eq_right ht0, ite_eq_right ht_lt1.not_ge]
    have hinv_gt : ((n + 1 : ℕ) : ℝ) < t⁻¹ := by
      push_cast; exact (lt_inv_comm₀ (by positivity) ht_pos).mpr hlt
    have hbound : ((Nat.ceil t⁻¹ : ℕ) : ℝ)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast (by
        have := Nat.lt_ceil.mpr hinv_gt; omega : n + 2 ≤ Nat.ceil t⁻¹))
    rw [dist_zero_left, Real.norm_of_nonneg (by positivity)]
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
    exact (hbound.trans hinv_le).trans_lt hN
  · simpa [pcCounterSeq, ite_eq_right hlt] using hε

/-- The uniform limit `pcCounterLim` is not piecewise continuous on `[0, 2]`. -/
theorem pcCounterLim_not_isPiecewiseContinuousOn :
    ¬ IsPiecewiseContinuousOn pcCounterLim 0 2 := by
  intro ⟨S, _, hcont, _⟩
  let φ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹
  have hφ_anti : StrictAnti φ := fun i j hij ↦
    inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : i + 2 < j + 2))
  obtain ⟨t, ⟨m, rfl⟩, htS⟩ :=
    (Set.infinite_range_of_injective hφ_anti.injective).exists_notMem_finset S
  have ht_pos : 0 < φ m := inv_pos.mpr (by positivity)
  have ht_lt2 : φ m < 2 := (inv_le_one_of_one_le₀ (by linarith)).trans_lt (by norm_num)
  have hlim_eq : Tendsto pcCounterLim (𝓝[<] φ m) (𝓝 (pcCounterLim (φ m))) :=
    ((hcont (φ m) ⟨Ioo_subset_Icc_self ⟨ht_pos, ht_lt2⟩, htS⟩).continuousAt
      (Icc_mem_nhds ht_pos ht_lt2)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_const : Tendsto pcCounterLim (𝓝[<] φ m) (𝓝 (φ (m + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hφ_anti (Nat.lt_succ_self m))),
      self_mem_nhdsWithin] with u hu1 hu2
    have hmem : u ∈ Ico (((m + 2 : ℕ) : ℝ) + 1)⁻¹ ((m + 2 : ℕ) : ℝ)⁻¹ := by
      simp only [φ, mem_Ioi, mem_Iio] at hu1 hu2
      exact ⟨by convert hu1.le using 2; push_cast; ring, by convert hu2 using 2; push_cast; ring⟩
    have heq := pcCounterLim_eq_inv_of_mem_Ico (m := m + 2) (by omega) hmem
    rw [heq]; dsimp [φ]; push_cast; ring
  have heq_lim := tendsto_nhds_unique hlim_eq hlim_const
  have hval : pcCounterLim (φ m) = φ m := by
    have hmem : φ m ∈ Ico (((m + 1 : ℕ) : ℝ) + 1)⁻¹ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp [φ]; push_cast
      exact ⟨le_of_eq (by ring), inv_strictAnti₀ (by positivity) (by linarith)⟩
    have heq := pcCounterLim_eq_inv_of_mem_Ico (m := m + 1) (by omega) hmem
    rw [heq]; dsimp [φ]; push_cast; ring
  rw [hval] at heq_lim
  exact (hφ_anti (Nat.lt_succ_self m)).ne heq_lim.symm

/-- Indefinite integrals `pc1CounterSeq n` of `pcCounterSeq n` on `[0, 2]`. -/
noncomputable def pc1CounterSeq (n : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, pcCounterSeq n s

/-- Indefinite integral `pc1CounterLim` of `pcCounterLim` on `[0, 2]`. -/
noncomputable def pc1CounterLim (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, pcCounterLim s

/-- Each `pc1CounterSeq n` belongs to `TauCeti.IsPiecewiseC1On _ 0 2`. -/
theorem pc1CounterSeq_isPiecewiseC1On (n : ℕ) : TauCeti.IsPiecewiseC1On (pc1CounterSeq n) 0 2 :=
  intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On
    (pcCounterSeq_isPiecewiseContinuousOn n) (by norm_num)

/-- On `[0, 2]`, `pc1CounterSeq n` converges uniformly to `pc1CounterLim`. -/
theorem pc1CounterSeq_tendstoUniformlyOn :
    TendstoUniformlyOn pc1CounterSeq pc1CounterLim atTop (Icc 0 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  have hN := (Metric.tendstoUniformlyOn_iff.mp pcCounterSeq_tendstoUniformlyOn) (ε / 3) hε'
  refine hN.mono fun n hn t ht ↦ ?_
  have hint_n : IntervalIntegrable (pcCounterSeq n) volume 0 t :=
    ((pcCounterSeq_isPiecewiseContinuousOn n).intervalIntegrable (by norm_num)).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ht)))
  have hsub : pc1CounterSeq n t - pc1CounterLim t =
      ∫ s in (0 : ℝ)..t, (pcCounterSeq n s - pcCounterLim s) :=
    (intervalIntegral.integral_sub hint_n (pcCounterLim_monotone.intervalIntegrable)).symm
  rw [dist_comm, Real.dist_eq, hsub]
  have hnorm_le :
      ‖∫ s in (0 : ℝ)..t, (pcCounterSeq n s - pcCounterLim s)‖ ≤ (ε / 3) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hn s ⟨hs.1.le, hs.2.trans ht.2⟩).le
  rw [Real.norm_eq_abs] at hnorm_le
  have hle_two : ε / 3 * |t - 0| ≤ ε / 3 * 2 := by
    gcongr; rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
  linarith

/-- The uniform limit `pc1CounterLim` does not belong to `TauCeti.IsPiecewiseC1On _ 0 2`. -/
theorem pc1CounterLim_not_isPiecewiseC1On : ¬ TauCeti.IsPiecewiseC1On pc1CounterLim 0 2 := by
  intro hC1
  have hpw := isPiecewiseContinuousOn_pwDeriv hC1 (by norm_num)
  have heq : EqOn (pwDeriv pc1CounterLim 2) pcCounterLim (Icc 0 2) := by
    intro t ht
    have hint_all : IntervalIntegrable pcCounterLim volume 0 2 :=
      pcCounterLim_monotone.intervalIntegrable
    have hint_0t := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ht)))
    rcases ht.2.eq_or_lt with rfl | htb
    · have hL : ContinuousWithinAt pcCounterLim (Iic 2) 2 := by
        refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_lt_two)] with u hu
              simp [pcCounterLim, ite_eq_right (zero_lt_one.trans hu).not_ge, ite_eq_left hu.le])
          (by simp [pcCounterLim])
      rw [pwDeriv_of_ge le_rfl]
      exact intervalIntegral.derivWithin_integral_right hint_0t
        ⟨Ioc 0 2, Ioc_mem_nhdsLE zero_lt_two,
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
            hint_all).aestronglyMeasurable⟩ hL
    · have hint_t2 := hint_all.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ht)) right_mem_uIcc)
      have hmeas : StronglyMeasurableAtFilter pcCounterLim (𝓝[>] t) :=
        ⟨Ioc t 2, Ioc_mem_nhdsGT htb,
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le htb.le).mp
            hint_t2).aestronglyMeasurable⟩
      have hR : ContinuousWithinAt pcCounterLim (Ioi t) t := by
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · rw [ContinuousWithinAt, show pcCounterLim 0 = 0 by simp [pcCounterLim]]
          refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact hr.trans_le (by simpa [pcCounterLim] using pcCounterLim_monotone hu.le)
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr zero_lt_one)),
              self_mem_nhdsWithin] with u hu1 hu0
            have hu_lt1 : u < 1 := lt_of_lt_of_le hu1 (min_le_right _ _)
            have hle : pcCounterLim u ≤ u := by
              simp only [pcCounterLim, ite_eq_right hu0.not_ge, ite_eq_right hu_lt1.not_ge]
              exact (inv_anti₀ (inv_pos.mpr hu0) (Nat.le_ceil _)).trans_eq (inv_inv u)
            exact hle.trans_lt (lt_of_lt_of_le hu1 (min_le_left _ _))
        · by_cases ht1 : 1 ≤ t
          · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
              (by filter_upwards [self_mem_nhdsWithin] with u hu
                  simp [pcCounterLim, ite_eq_right (ht_pos.trans hu).not_ge,
                    ite_eq_left (ht1.trans hu.le)])
              (by simp [pcCounterLim, ite_eq_right ht_pos.not_ge, ite_eq_left ht1])
          have ht_lt1 : t < 1 := not_le.mp ht1
          let c := Nat.ceil t⁻¹
          have hc2 : 2 ≤ c := Nat.lt_ceil.mpr (by simpa using (one_lt_inv₀ ht_pos).mpr ht_lt1)
          have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
          let m := c - 1
          have hm1 : 1 ≤ m := by omega
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hcm : (m : ℝ) + 1 = c := by exact_mod_cast (by omega : m + 1 = c)
          have ht_ge_c : (c : ℝ)⁻¹ ≤ t := (inv_le_comm₀ hc_pos ht_pos).mpr (Nat.le_ceil t⁻¹)
          have ht_lt_m : t < (m : ℝ)⁻¹ := by
            refine (lt_inv_comm₀ hm_pos ht_pos).mp ?_
            by_contra! hle; have := Nat.ceil_le.mpr hle; omega
          refine (continuousWithinAt_const (b := (c : ℝ)⁻¹)).congr_of_eventuallyEq
            (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt_m), self_mem_nhdsWithin]
                  with u hum hut
                have heq := pcCounterLim_eq_inv_of_mem_Ico hm1
                  ⟨by rw [hcm]; exact ht_ge_c.trans hut.le, hum⟩
                rw [heq, hcm])
            (by have heq := pcCounterLim_eq_inv_of_mem_Ico hm1 ⟨by rw [hcm]; exact ht_ge_c, ht_lt_m⟩
                rw [heq, hcm])
      rw [pwDeriv_of_lt htb]
      exact intervalIntegral.derivWithin_integral_right hint_0t hmeas hR
  exact pcCounterLim_not_isPiecewiseContinuousOn (hpw.congr heq.symm)

end Counterexamples

end Papers.arxiv_2503_07134
