module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# `k`-Fold Interval Partitions and Composite Vector Fields

This module formalizes piecewise composite intervals, `k`-fold partitions `PartitionK`, and
composite vector fields `partitionCompose` and `partitionComposeDeriv` from Section 2.1 of Nico
Tauchnitz's *Optimal control problems with free right end point* (`arXiv:2503.07134`).

## Main declarations

- `IsPiecewiseCompositeInterval`, `isPiecewiseCompositeInterval_def`,
  `isPiecewiseCompositeInterval_iff`: finite unions of non-degenerate intervals `[c, d]` or
  `[c, d)`.
- `PartitionK`, `PartitionK.existsUnique_mem`, `PartitionK.indicator_isPiecewiseContinuousOn`:
  `k`-fold partitions into pairwise disjoint piecewise composite intervals and piecewise continuity
  of component indicators.
- `partitionCompose`, `partitionComposeDeriv`, `partitionCompose_apply_of_mem`,
  `partitionComposeDeriv_apply_of_mem`, `hasFDerivAt_partitionCompose`,
  `partitionCompose_isPiecewiseContinuousOn`: composite dynamics, spatial Fréchet derivatives, and
  piecewise continuity along paths.

## Source correspondence

- `2-1-Vorbereitungen.tex`: `IsPiecewiseCompositeInterval`, `PartitionK`, `partitionCompose`,
  `partitionComposeDeriv`, `hasFDerivAt_partitionCompose`,
  `partitionCompose_isPiecewiseContinuousOn`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2503_07134

private lemma next_notMem_part (S : Finset ℝ) {t b : ℝ} (htb : t < b) :
    ∃ d, t < d ∧ d ≤ b ∧ Disjoint (S : Set ℝ) (Ioo t d) := by
  classical
  let q := S.filter (fun x ↦ t < x ∧ x < b)
  by_cases hq : q.Nonempty
  · have hm := Finset.mem_filter.mp (q.min'_mem hq)
    refine ⟨q.min' hq, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
    exact (q.min'_le x (Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.trans hm.2.2⟩)).not_gt hx.2
  · refine ⟨b, htb, le_rfl, Set.disjoint_left.mpr fun x hxS hx ↦
      hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩

private lemma prev_notMem_part (S : Finset ℝ) {a s : ℝ} (has : a < s) :
    ∃ c, a ≤ c ∧ c < s ∧ Disjoint (S : Set ℝ) (Ioo c s) := by
  classical
  let q := S.filter (fun x ↦ a < x ∧ x < s)
  by_cases hq : q.Nonempty
  · have hm := Finset.mem_filter.mp (q.max'_mem hq)
    refine ⟨q.max' hq, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
    exact (q.le_max' x (Finset.mem_filter.mpr ⟨hxS, hm.2.1.trans hx.1, hx.2⟩)).not_gt hx.1
  · refine ⟨a, le_rfl, has, Set.disjoint_left.mpr fun x hxS hx ↦
      hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩

/-! ### `k`-fold interval partitions and composite vector fields -/

section PartitionKSection

/-- A subset `A ⊆ ℝ` is a **piecewise composite interval** if it is a finite union of
non-degenerate left-closed intervals `[c, d]` or `[c, d)` with `c < d`. -/
@[expose]
def IsPiecewiseCompositeInterval (A : Set ℝ) : Prop :=
  ∃ F : Finset (ℝ × ℝ × Bool), (∀ p ∈ F, p.1 < p.2.1) ∧
    A = ⋃ p ∈ F, if p.2.2 then Icc p.1 p.2.1 else Ico p.1 p.2.1

/-- Definitional unfolding of `IsPiecewiseCompositeInterval`. -/
lemma isPiecewiseCompositeInterval_def (A : Set ℝ) :
    IsPiecewiseCompositeInterval A =
      (∃ F : Finset (ℝ × ℝ × Bool), (∀ p ∈ F, p.1 < p.2.1) ∧
        A = ⋃ p ∈ F, if p.2.2 then Icc p.1 p.2.1 else Ico p.1 p.2.1) := rfl

/-- Equivalence characterization of `IsPiecewiseCompositeInterval`. -/
@[simp, grind =]
lemma isPiecewiseCompositeInterval_iff (A : Set ℝ) :
    IsPiecewiseCompositeInterval A ↔
      ∃ F : Finset (ℝ × ℝ × Bool), (∀ p ∈ F, p.1 < p.2.1) ∧
        A = ⋃ p ∈ F, if p.2.2 then Icc p.1 p.2.1 else Ico p.1 p.2.1 := Iff.rfl

/-- A `k`-fold partition `PartitionK k I` of an interval `I ⊆ ℝ` into pairwise disjoint
piecewise composite intervals `part s` covering `I`. -/
@[ext]
structure PartitionK (k : ℕ) (I : Set ℝ) where
  /-- The `s`-th component set `𝒜_s` of the partition. -/
  part : Fin k → Set ℝ
  /-- Each component `𝒜_s` is a finite union of intervals `[c, d]` or `[c, d)` with `c < d`. -/
  piecewise : ∀ s : Fin k, IsPiecewiseCompositeInterval (part s)
  /-- The union of the components covers `I`. -/
  iUnion_eq : ⋃ s : Fin k, part s = I
  /-- The components are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)

/-- Every point `t ∈ I` belongs to a unique component `A.part s`. -/
theorem PartitionK.existsUnique_mem {k : ℕ} {I : Set ℝ} (A : PartitionK k I) {t : ℝ}
    (ht : t ∈ I) : ∃! s : Fin k, t ∈ A.part s := by
  rw [← A.iUnion_eq, mem_iUnion] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  by_contra hne
  exact (A.pairwise_disjoint hne).notMem_of_mem_left hs' hs

/-- The indicator function `(A.part s).indicator (fun _ ↦ (1 : ℝ))` of any component `A.part s`
of a `k`-fold partition `A : PartitionK k (Icc a b)` (`a < b`) is piecewise continuous on
`[a, b]`. -/
theorem PartitionK.indicator_isPiecewiseContinuousOn {k : ℕ} {a b : ℝ} (hab : a < b)
    (A : PartitionK k (Icc a b)) (s : Fin k) :
    IsPiecewiseContinuousOn ((A.part s).indicator fun _ ↦ (1 : ℝ)) a b := by
  classical
  let piece (p : ℝ × ℝ × Bool) : Set ℝ := if p.2.2 then Icc p.1 p.2.1 else Ico p.1 p.2.1
  choose F hF_lt hF_eq using A.piecewise
  have hpiece_sub {j : Fin k} {p : ℝ × ℝ × Bool} (hp : p ∈ F j) : piece p ⊆ Icc a b :=
    fun _ hx ↦ (A.iUnion_eq ▸ subset_iUnion A.part j) (hF_eq j ▸ Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩)
  have hpiece_bds {j : Fin k} {p : ℝ × ℝ × Bool} (hp : p ∈ F j) : a ≤ p.1 ∧ p.2.1 ≤ b := by
    have hlt := hF_lt j p hp
    have hp1 : p.1 ∈ piece p := by dsimp [piece]; split_ifs <;> simp [hlt.le, hlt]
    refine ⟨(hpiece_sub hp hp1).1, ?_⟩
    by_contra! hbp
    let x := (max p.1 b + p.2.1) / 2
    have hx_p : x ∈ piece p := by
      have h1 : p.1 ≤ x := by dsimp [x]; linarith [le_max_left p.1 b, max_lt hlt hbp]
      have h2 : x < p.2.1 := by dsimp [x]; linarith [max_lt hlt hbp]
      dsimp [piece]; split_ifs <;> [exact ⟨h1, h2.le⟩; exact ⟨h1, h2⟩]
    linarith [(hpiece_sub hp hx_p).2,
      (by dsimp [x]; linarith [le_max_right p.1 b, max_lt hlt hbp] : b < x)]
  let S_all : Finset ℝ :=
    Finset.univ.biUnion fun j : Fin k ↦ (F j).image Prod.fst ∪ (F j).image (fun p ↦ p.2.1)
  have hp_memS {j : Fin k} {p : ℝ × ℝ × Bool} (hp : p ∈ F j) :
      p.1 ∈ S_all ∧ p.2.1 ∈ S_all :=
    ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hp)⟩,
     Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hp)⟩⟩
  have hcover_Ico : ∀ {r d : ℝ}, r < d → r ∈ Ico a b → d ≤ b →
      Disjoint (S_all : Set ℝ) (Ioo r d) → ∃ j : Fin k, Ico r d ⊆ A.part j := by
    intro r d hrd hrab hdb hdisj
    let y := (r + d) / 2
    have hy : y ∈ Ioo r d := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hy_ab : y ∈ Icc a b := ⟨hrab.1.trans hy.1.le, hy.2.le.trans hdb⟩
    rw [← A.iUnion_eq, mem_iUnion] at hy_ab
    obtain ⟨j, hj⟩ := hy_ab
    rw [hF_eq j, Set.mem_iUnion₂] at hj
    obtain ⟨p, hp, hyp⟩ := hj
    have hyp_bds : p.1 ≤ y ∧ y ≤ p.2.1 := by
      split_ifs at hyp
      · exact ⟨hyp.1, hyp.2⟩
      · exact ⟨hyp.1, hyp.2.le⟩
    have hp1_le : p.1 ≤ r := by
      by_contra! hrp
      exact (Set.disjoint_left.mp hdisj (hp_memS hp).1) ⟨hrp, hyp_bds.1.trans_lt hy.2⟩
    have hd_le : d ≤ p.2.1 := by
      by_contra! hpd
      exact (Set.disjoint_left.mp hdisj (hp_memS hp).2) ⟨hy.1.trans_le hyp_bds.2, hpd⟩
    refine ⟨j, fun x hx ↦ hF_eq j ▸ Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩⟩
    split_ifs
    · exact ⟨hp1_le.trans hx.1, hx.2.le.trans hd_le⟩
    · exact ⟨hp1_le.trans hx.1, hx.2.trans_le hd_le⟩
  have hconst (j : Fin k) {U : Set ℝ} (hU : U ⊆ A.part j) :
      ∀ u ∈ U, (A.part s).indicator (fun _ ↦ (1 : ℝ)) u = if j = s then 1 else 0 := fun u hu ↦ by
    by_cases hjs : j = s
    · subst hjs; simp [Set.indicator_of_mem (hU hu)]
    · rw [ite_eq_right hjs]
      exact Set.indicator_of_notMem ((A.pairwise_disjoint hjs).notMem_of_mem_left (hU hu)) _
  refine ⟨S_all.filter (· ∈ Ioo a b), fun _ hx ↦ (Finset.mem_filter.mp hx).2, fun t ht ↦ ?_,
    fun r hr ↦ ?_⟩
  · rcases ht.1.2.eq_or_lt with htb | htb
    · have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
      rw [← A.iUnion_eq, mem_iUnion] at hb_mem
      obtain ⟨j, hj⟩ := hb_mem
      rw [hF_eq j, Set.mem_iUnion₂] at hj
      obtain ⟨p, hp, hbp⟩ := hj
      have hpb : p.2.1 = b := le_antisymm (hpiece_bds hp).2 (by
        split_ifs at hbp <;> linarith [hbp.2])
      have htrue : p.2.2 = true := by
        by_contra hf; rw [ite_eq_right hf] at hbp; linarith [hbp.2]
      have hIcc_sub : Icc p.1 b ⊆ A.part j := fun x hx ↦
        hF_eq j ▸ Set.mem_iUnion₂.mpr ⟨p, hp, by rw [ite_eq_left htrue, hpb]; exact hx⟩
      have hp1_lt : p.1 < b := hpb ▸ hF_lt j p hp
      rw [htb]
      refine (continuousWithinAt_const (b := if j = s then (1 : ℝ) else 0)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hp1_lt), self_mem_nhdsWithin]
            with u h1 h2; exact hconst j hIcc_sub u ⟨h1.le, h2.2⟩)
        (hconst j hIcc_sub b (right_mem_Icc.mpr hp1_lt.le))
    · obtain ⟨d, htd, hdb, hdisjR⟩ := next_notMem_part S_all htb
      obtain ⟨j, hIcoR⟩ := hcover_Ico htd ⟨ht.1.1, htb⟩ hdb hdisjR
      rcases ht.1.1.eq_or_lt with hat | hat
      · subst hat
        refine (continuousWithinAt_const (b := if j = s then (1 : ℝ) else 0)).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin]
              with u h1 h2; exact hconst j hIcoR u ⟨h2.1, h1⟩)
          (hconst j hIcoR a ⟨le_rfl, htd⟩)
      · have ht_not : t ∉ S_all := fun hm ↦ ht.2 (Finset.mem_filter.mpr ⟨hm, hat, htb⟩)
        obtain ⟨c, hac, hct, hdisjL⟩ := prev_notMem_part S_all hat
        have hdisj : Disjoint (S_all : Set ℝ) (Ioo c d) := Set.disjoint_left.mpr fun x hxS hx ↦ by
          rcases lt_trichotomy x t with h | rfl | h
          · exact Set.disjoint_left.mp hdisjL hxS ⟨hx.1, h⟩
          · exact ht_not hxS
          · exact Set.disjoint_left.mp hdisjR hxS ⟨h, hx.2⟩
        obtain ⟨j', hIco⟩ := hcover_Ico (hct.trans htd) ⟨hac, hct.trans htb⟩ hdb hdisj
        refine ((continuousAt_const (y := if j' = s then (1 : ℝ) else 0)).congr
          (by filter_upwards [Ioo_mem_nhds hct htd] with u hu
              exact (hconst j' hIco u (Ioo_subset_Ico_self hu)).symm)).continuousWithinAt
  · have hrab := (Finset.mem_filter.mp hr).2
    obtain ⟨d, hrd, hdb, hdisjR⟩ := next_notMem_part S_all hrab.2
    obtain ⟨jR, hIcoR⟩ := hcover_Ico hrd ⟨hrab.1.le, hrab.2⟩ hdb hdisjR
    have hR : ContinuousWithinAt ((A.part s).indicator fun _ ↦ (1 : ℝ)) (Ici r) r :=
      (continuousWithinAt_const (b := if jR = s then (1 : ℝ) else 0)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrd), self_mem_nhdsWithin] with u h1 h2
            exact hconst jR hIcoR u ⟨h2, h1⟩)
        (hconst jR hIcoR r ⟨le_rfl, hrd⟩)
    obtain ⟨c, hac, hcr, hdisjL⟩ := prev_notMem_part S_all hrab.1
    obtain ⟨jL, hIcoL⟩ := hcover_Ico hcr ⟨hac, hcr.trans hrab.2⟩ hrab.2.le hdisjL
    refine ⟨hR, if jL = s then (1 : ℝ) else 0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcr), self_mem_nhdsWithin] with u h1 h2
    exact (hconst jL hIcoL u ⟨h1.le, h2⟩).symm

/-- Composite vector field `𝒜 ∘ h(t, x, u) = ∑ s, χ_{𝒜_s}(t) · h_s(t, x, u_s)` associated with a
`k`-fold partition `A : PartitionK k I`. -/
@[expose]
noncomputable def partitionCompose {k : ℕ} {I : Set ℝ} {X Y : Type*} {U : Fin k → Type*}
    [AddCommMonoid Y] (A : PartitionK k I) (h : ∀ s : Fin k, ℝ → X → U s → Y) (t : ℝ) (x : X)
    (u : ∀ s : Fin k, U s) : Y :=
  ∑ s : Fin k, (A.part s).indicator (fun τ ↦ h s τ x (u s)) t

/-- Spatial Fréchet derivative `𝒜 ∘ h_x(t, x, u) = ∑ s, χ_{𝒜_s}(t) · D_x h_s(t, x, u_s)`
associated with a `k`-fold partition `A : PartitionK k I`. -/
@[expose]
noncomputable def partitionComposeDeriv {k : ℕ} {I : Set ℝ} {X Y : Type*} {U : Fin k → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : PartitionK k I) (h : ∀ s : Fin k, ℝ → X → U s → Y) (t : ℝ) (x : X)
    (u : ∀ s : Fin k, U s) : X →L[ℝ] Y :=
  ∑ s : Fin k, (A.part s).indicator (fun τ ↦ fderiv ℝ (fun y ↦ h s τ y (u s)) x) t

/-- Simplification of `partitionCompose` on component `A.part s`. -/
theorem partitionCompose_apply_of_mem {k : ℕ} {I : Set ℝ} {X Y : Type*} {U : Fin k → Type*}
    [AddCommMonoid Y] (A : PartitionK k I) (h : ∀ s : Fin k, ℝ → X → U s → Y) {t : ℝ} {x : X}
    {u : ∀ s : Fin k, U s} {s : Fin k} (hs : t ∈ A.part s) :
    partitionCompose A h t x u = h s t x (u s) := by
  rw [partitionCompose, Finset.sum_eq_single s]
  · exact Set.indicator_of_mem hs _
  · intro s' _ hne
    exact Set.indicator_of_notMem ((A.pairwise_disjoint hne).notMem_of_mem_right hs) _
  · simp

/-- Simplification of `partitionComposeDeriv` on component `A.part s`. -/
theorem partitionComposeDeriv_apply_of_mem {k : ℕ} {I : Set ℝ} {X Y : Type*} {U : Fin k → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : PartitionK k I) (h : ∀ s : Fin k, ℝ → X → U s → Y) {t : ℝ} {x : X}
    {u : ∀ s : Fin k, U s} {s : Fin k} (hs : t ∈ A.part s) :
    partitionComposeDeriv A h t x u = fderiv ℝ (fun y ↦ h s t y (u s)) x := by
  rw [partitionComposeDeriv, Finset.sum_eq_single s]
  · exact Set.indicator_of_mem hs _
  · intro s' _ hne
    exact Set.indicator_of_notMem ((A.pairwise_disjoint hne).notMem_of_mem_right hs) _
  · simp

/-- At any `t ∈ I`, if each component `y ↦ h s t y (u s)` is differentiable at `x`, then
`y ↦ partitionCompose A h t y u` has Fréchet derivative `partitionComposeDeriv A h t x u`. -/
theorem hasFDerivAt_partitionCompose {k : ℕ} {I : Set ℝ} {X Y : Type*} {U : Fin k → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : PartitionK k I) (h : ∀ s : Fin k, ℝ → X → U s → Y) {t : ℝ} {x : X}
    {u : ∀ s : Fin k, U s} (ht : t ∈ I)
    (hdiff : ∀ s : Fin k, DifferentiableAt ℝ (fun y ↦ h s t y (u s)) x) :
    HasFDerivAt (fun y ↦ partitionCompose A h t y u) (partitionComposeDeriv A h t x u) x := by
  obtain ⟨s, hs, _⟩ := A.existsUnique_mem ht
  rw [partitionComposeDeriv_apply_of_mem A h hs]
  exact (hdiff s).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ partitionCompose_apply_of_mem A h hs)

/-- Along paths `x : ℝ → X` and `u : ∀ s, ℝ → U s`, if each `t ↦ h s t (x t) (u s t)` is
piecewise continuous on `[a, b]` and `A : PartitionK k (Icc a b)` (`a < b`), then
`t ↦ partitionCompose A h t (x t) (fun s ↦ u s t)` is piecewise continuous on `[a, b]`. -/
theorem partitionCompose_isPiecewiseContinuousOn {k : ℕ} {a b : ℝ} (hab : a < b)
    {X Y : Type*} {U : Fin k → Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : PartitionK k (Icc a b)) (h : ∀ s : Fin k, ℝ → X → U s → Y)
    (x : ℝ → X) (u : ∀ s : Fin k, ℝ → U s)
    (hpc : ∀ s : Fin k, IsPiecewiseContinuousOn (fun t ↦ h s t (x t) (u s t)) a b) :
    IsPiecewiseContinuousOn (fun t ↦ partitionCompose A h t (x t) (fun s ↦ u s t)) a b := by
  have hsum : IsPiecewiseContinuousOn (fun t ↦ ∑ s : Fin k,
      ((A.part s).indicator fun _ ↦ (1 : ℝ)) t • h s t (x t) (u s t)) a b := by
    induction Finset.univ (α := Fin k) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]; exact isPiecewiseContinuousOn_of_continuousOn continuousOn_const
    | @insert s S hs ih =>
      simp only [Finset.sum_insert hs]
      exact ((A.indicator_isPiecewiseContinuousOn hab s).smul (hpc s)).add ih
  refine hsum.congr fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  classical
  by_cases hmem : t ∈ A.part s <;> simp [Set.indicator, hmem]

end PartitionKSection

end Papers.arxiv_2503_07134
