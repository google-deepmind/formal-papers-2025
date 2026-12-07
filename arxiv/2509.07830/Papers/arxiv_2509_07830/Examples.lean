module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07830.WCFSpaces
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UrysohnsLemma

/-!
# Section 3 Examples: Disjoint Unions, Stone--Čech Remainder, $L(D)$, and $\alpha D$

This module formalizes Examples 3.7, 3.8, and 3.9 of A. R. Aliabad and
A. Taherifar, *An extension of $F$-spaces and its applications* (`arXiv:2509.07830`):

- **Example 3.7**: disjoint-union invariance of $WCF$-spaces, cozero-complemented spaces, and
  $F$-spaces (`isWCFSpace_sigma_iff`, `isCozeroComplemented_sigma_iff`, `isFSpace_sigma_iff`, and
  their binary sum counterparts), pseudometrizable cozero-complementedness
  (`isCozeroComplemented_of_pseudoMetrizable`, `isCozeroComplemented_Icc_zero_one`), the
  Stone--Čech remainder `StoneCechRemainderNat` ($\beta\mathbb{N} \setminus \mathbb{N}$) as a
  compact Hausdorff $F$-space that is not cozero-complemented
  (`compactSpace_stoneCechRemainderNat`, `t35Space_stoneCechRemainderNat`,
  `isFSpace_stoneCechRemainderNat`, `not_isCozeroComplemented_stoneCechRemainderNat`), and the
  unconditional $T_{3.5}$ witness `exists_t35_isWCFSpace_not_isCozeroComplemented_not_isFSpace`
  via $(\beta\mathbb{N} \setminus \mathbb{N}) \oplus [0, 1]$.
- **Example 3.8 (Gillman–Jerison 14.N)**: the one-point Lindelöfication
  `TopologicalSpace.OnePointLindelof D` is a $P$-space and hence a $WCF$-space
  (`isWCFSpace_onePointLindelof`), while for any uncountable type $D$ (and in particular
  $D = \mathbb{R}$) it is not a $WED$-space (`not_isWEDSpace_onePointLindelof_of_uncountable`,
  `not_isWEDSpace_onePointLindelof_real`).
- **Example 3.9**: zero-set characterization in the one-point compactification `OnePoint D` of a
  discrete space (`mem_zeroSets_onePoint_countable_compl`,
  `mem_zeroSets_onePoint_iff_countable_compl`), showing that `OnePoint D` is not a $WCF$-space
  when $D$ is uncountable (`not_isWCFSpace_onePoint_of_uncountable`).

## Main declarations

- `isWCFSpace_sigma_iff`, `isCozeroComplemented_sigma_iff`, `isFSpace_sigma_iff`
- `isWCFSpace_sum_iff`, `isCozeroComplemented_sum_iff`, `isFSpace_sum_iff`
- `isCozeroComplemented_of_pseudoMetrizable`, `isCozeroComplemented_Icc_zero_one`
- `StoneCechRemainderNat`, `compactSpace_stoneCechRemainderNat`, `t35Space_stoneCechRemainderNat`,
  `isFSpace_stoneCechRemainderNat`, `not_isCozeroComplemented_stoneCechRemainderNat`,
  `isWCFSpace_sum_not_isCozeroComplemented_not_isFSpace`,
  `exists_t35_isWCFSpace_not_isCozeroComplemented_not_isFSpace`
- `isWCFSpace_onePointLindelof`, `not_isWEDSpace_onePointLindelof_of_uncountable`,
  `not_isWEDSpace_onePointLindelof_real`
- `mem_zeroSets_onePoint_countable_compl`, `mem_zeroSets_onePoint_iff_countable_compl`,
  `not_isWCFSpace_onePoint_of_uncountable`

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Examples 3.7, 3.8, and 3.9.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction Cardinal Function

/-! ### 1. Example 3.7: Disjoint Unions of $WCF$-, Cozero-Complemented, and $F$-Spaces -/

section Example37

private noncomputable def sigmaExtendZero {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (i : ι) (f : C(X i, ℝ)) : C(Σ j, X j, ℝ) where
  toFun p := by classical exact if h : p.1 = i then f (h ▸ p.2) else 0
  continuous_toFun := by
    classical
    refine continuous_sigma fun j ↦ ?_
    by_cases h : j = i
    · subst h
      simpa using f.continuous
    · have hfun : (fun x : X j ↦ if h' : j = i then f (h' ▸ x) else 0) = fun _ ↦ 0 := by
        ext x; exact dite_eq_right (fun h' ↦ False.elim (h h'))
      rw [hfun]
      exact continuous_const

private lemma sigmaExtendZero_apply_self {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (i : ι) (f : C(X i, ℝ)) (x : X i) :
    sigmaExtendZero i f ⟨i, x⟩ = f x := by
  classical
  simp [sigmaExtendZero]

private lemma sigmaExtendZero_apply_ne {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {i j : ι} (hij : j ≠ i) (f : C(X i, ℝ)) (x : X j) :
    sigmaExtendZero i f ⟨j, x⟩ = 0 := by
  classical
  simp [sigmaExtendZero, hij]

private def sigmaGlue {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i, C(X i, ℝ)) : C(Σ i, X i, ℝ) where
  toFun p := f p.1 p.2
  continuous_toFun := continuous_sigma fun i ↦ (f i).continuous

private lemma interior_zeroSet_sigmaGlue {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, C(X i, ℝ)) :
    interior (sigmaGlue f).zeroSet = ⋃ i, Sigma.mk i '' interior (f i).zeroSet := by
  ext p
  rcases p with ⟨i, x⟩
  simp only [Set.mem_iUnion, Set.mem_image, Sigma.mk.inj_iff]
  constructor
  · intro hp
    rw [mem_interior] at hp
    rcases hp with ⟨U, hUsub, hUo, hpU⟩
    refine ⟨i, x, ?_, rfl, heq_of_eq rfl⟩
    rw [mem_interior]
    refine ⟨Sigma.mk i ⁻¹' U, fun y hy ↦ ?_, hUo.preimage continuous_sigmaMk, hpU⟩
    have hmem : (⟨i, y⟩ : Σ j, X j) ∈ (sigmaGlue f).zeroSet := hUsub hy
    rw [ContinuousMap.mem_zeroSet_iff] at hmem ⊢
    exact hmem
  · rintro ⟨j, y, hy, rfl, hxy⟩
    cases eq_of_heq hxy
    rw [mem_interior] at hy ⊢
    rcases hy with ⟨V, hVsub, hVo, hyV⟩
    refine ⟨Sigma.mk j '' V, ?_, isOpenMap_sigmaMk V hVo, ⟨y, hyV, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    have hmem : z ∈ (f j).zeroSet := hVsub hz
    rw [ContinuousMap.mem_zeroSet_iff] at hmem ⊢
    exact hmem

/-- **Example 3.7 (part 1)**: A disjoint union $\bigsqcup_{i \in I} X_i$ is a $WCF$-space if and
only if every summand $X_i$ is a $WCF$-space. -/
theorem isWCFSpace_sigma_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] :
    IsWCFSpace (Σ i, X i) ↔ ∀ i, IsWCFSpace (X i) := by
  rw [isWCFSpace_iff]
  simp only [isWCFSpace_iff, areSetSeparated_iff]
  constructor
  · intro h i A B hA hB hdisj
    obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    let F := sigmaExtendZero i f
    let G := sigmaExtendZero i g
    have hF_coz : F.zeroSetᶜ = Sigma.mk i '' f.zeroSetᶜ := by
      ext p
      rcases p with ⟨j, x⟩
      by_cases hji : j = i
      · subst hji
        simp [F, ContinuousMap.mem_zeroSet_iff, sigmaExtendZero_apply_self]
      · simp only [F, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
          sigmaExtendZero_apply_ne hji, not_true_eq_false, Set.mem_image, Sigma.mk.inj_iff,
          false_iff, not_exists, not_and]
        intro _ _ hij _
        exact hji hij.symm
    have hG_coz : G.zeroSetᶜ = Sigma.mk i '' g.zeroSetᶜ := by
      ext p
      rcases p with ⟨j, x⟩
      by_cases hji : j = i
      · subst hji
        simp [G, ContinuousMap.mem_zeroSet_iff, sigmaExtendZero_apply_self]
      · simp only [G, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
          sigmaExtendZero_apply_ne hji, not_true_eq_false, Set.mem_image, Sigma.mk.inj_iff,
          false_iff, not_exists, not_and]
        intro _ _ hij _
        exact hji hij.symm
    have hFG_disj : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
      rw [hF_coz, hG_coz, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
      have hab : a = b := (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2).symm
      exact Set.disjoint_left.mp hdisj ha (hab ▸ hb)
    obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := h
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG_disj
    obtain ⟨φ₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
    obtain ⟨φ₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
    refine ⟨Sigma.mk i ⁻¹' interior φ₁.zeroSet, ?_, Sigma.mk i ⁻¹' interior φ₂.zeroSet, ?_,
      hZdisj.preimage (Sigma.mk i), ?_, ?_⟩
    · rw [mem_zZeroSets_iff, isZZeroSet_iff]
      refine ⟨φ₁.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, ?_⟩
      exact (isOpenMap_sigmaMk.preimage_interior_eq_interior_preimage
        continuous_sigmaMk φ₁.zeroSet).symm
    · rw [mem_zZeroSets_iff, isZZeroSet_iff]
      refine ⟨φ₂.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, ?_⟩
      exact (isOpenMap_sigmaMk.preimage_interior_eq_interior_preimage
        continuous_sigmaMk φ₂.zeroSet).symm
    · intro x hx
      refine hsub₁ ?_
      change (⟨i, x⟩ : Σ j, X j) ∈ F.zeroSetᶜ
      rw [hF_coz]
      exact ⟨x, hx, rfl⟩
    · intro x hx
      refine hsub₂ ?_
      change (⟨i, x⟩ : Σ j, X j) ∈ G.zeroSetᶜ
      rw [hG_coz]
      exact ⟨x, hx, rfl⟩
  · intro h A B hA hB hdisj
    have hcomp : ∀ i, ∃ Z₁ ∈ zZeroSets (X i), ∃ Z₂ ∈ zZeroSets (X i),
        Disjoint Z₁ Z₂ ∧ Sigma.mk i ⁻¹' A ⊆ Z₁ ∧ Sigma.mk i ⁻¹' B ⊆ Z₂ := by
      intro i
      obtain ⟨F, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      obtain ⟨G, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      exact h i
        (TopologicalSpace.mem_cozeroSets_iff.mpr
          ⟨F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr
          ⟨G.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, rfl⟩)
        (hdisj.preimage (Sigma.mk i))
    choose Z₁ hZ₁ Z₂ hZ₂ hZdisj hsub₁ hsub₂ using hcomp
    have hf : ∀ i, ∃ f : C(X i, ℝ), interior f.zeroSet = Z₁ i :=
      fun i ↦ isZZeroSet_iff.mp (mem_zZeroSets_iff.mp (hZ₁ i))
    have hg : ∀ i, ∃ g : C(X i, ℝ), interior g.zeroSet = Z₂ i :=
      fun i ↦ isZZeroSet_iff.mp (mem_zZeroSets_iff.mp (hZ₂ i))
    choose f hf using hf
    choose g hg using hg
    let F := sigmaGlue f
    let G := sigmaGlue g
    refine ⟨interior F.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨F, rfl⟩),
      interior G.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨G, rfl⟩),
      ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro ⟨i, x⟩ hx₁ hx₂
      rw [interior_zeroSet_sigmaGlue, Set.mem_iUnion] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, y₁, hy₁, h1⟩
      rcases hx₂ with ⟨i₂, y₂, hy₂, h2⟩
      cases h1; cases h2
      rw [hf i] at hy₁
      rw [hg i] at hy₂
      exact Set.disjoint_left.mp (hZdisj i) hy₁ hy₂
    · rintro ⟨i, x⟩ hx
      rw [interior_zeroSet_sigmaGlue, Set.mem_iUnion]
      refine ⟨i, ⟨x, ?_, rfl⟩⟩
      rw [hf i]
      exact hsub₁ i hx
    · rintro ⟨i, x⟩ hx
      rw [interior_zeroSet_sigmaGlue, Set.mem_iUnion]
      refine ⟨i, ⟨x, ?_, rfl⟩⟩
      rw [hg i]
      exact hsub₂ i hx

/-- **Example 3.7 (part 2)**: A disjoint union $\bigsqcup_{i \in I} X_i$ is cozero-complemented
if and only if every summand $X_i$ is cozero-complemented. -/
theorem isCozeroComplemented_sigma_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] :
    IsCozeroComplemented (Σ i, X i) ↔ ∀ i, IsCozeroComplemented (X i) := by
  rw [isCozeroComplemented_iff]
  simp only [isCozeroComplemented_iff]
  constructor
  · intro h i f
    obtain ⟨G, hdisj, hdense⟩ := h (sigmaExtendZero i f)
    refine ⟨G.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, ?_, ?_⟩
    · rw [Set.disjoint_left] at hdisj ⊢
      intro x hfx hgx
      refine hdisj ?_ hgx
      simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk] at hfx ⊢
      rw [sigmaExtendZero_apply_self]
      exact hfx
    · rw [dense_iff_inter_open] at hdense ⊢
      intro U hUo hUne
      obtain ⟨⟨j, y⟩, hy_U, hy_mem⟩ := hdense (Sigma.mk i '' U) (isOpenMap_sigmaMk U hUo)
        (hUne.image _)
      rcases hy_U with ⟨x, hxU, hxy⟩
      cases hxy
      refine ⟨x, hxU, ?_⟩
      rcases hy_mem with hF | hG
      · left
        simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff] at hF ⊢
        rw [sigmaExtendZero_apply_self] at hF
        exact hF
      · right
        exact hG
  · intro h F
    have hg : ∀ i, ∃ g : C(X i, ℝ),
        Disjoint (F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).zeroSetᶜ g.zeroSetᶜ ∧
        Dense ((F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).zeroSetᶜ ∪ g.zeroSetᶜ) :=
      fun i ↦ h i (F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)
    choose g hg_disj hg_dense using hg
    refine ⟨sigmaGlue g, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro ⟨i, x⟩ hFx hGx
      exact Set.disjoint_left.mp (hg_disj i) hFx hGx
    · rw [dense_iff_inter_open]
      intro U hUo hUne
      rcases hUne with ⟨⟨i, x⟩, hxU⟩
      obtain ⟨y, hy_mem, hyU⟩ := dense_iff_inter_open.mp (hg_dense i)
        (Sigma.mk i ⁻¹' U) (hUo.preimage continuous_sigmaMk) ⟨x, hxU⟩
      exact ⟨⟨i, y⟩, hy_mem, hyU⟩

/-- **Example 3.7 (part 3)**: A disjoint union $\bigsqcup_{i \in I} X_i$ is an $F$-space if and
only if every summand $X_i$ is an $F$-space. -/
theorem isFSpace_sigma_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace.IsFSpace (Σ i, X i) ↔ ∀ i, TopologicalSpace.IsFSpace (X i) := by
  rw [isFSpace_iff_disjoint_cozero_completelySeparated]
  simp only [isFSpace_iff_disjoint_cozero_completelySeparated, areCompletelySeparated_iff]
  constructor
  · intro h i A B hA hB hdisj
    obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    let F := sigmaExtendZero i f
    let G := sigmaExtendZero i g
    have hFG_disj : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
      rw [Set.disjoint_left]
      rintro ⟨j, x⟩ hFx hGx
      by_cases hji : j = i
      · subst hji
        simp only [F, G, ContinuousMap.mem_zeroSet_iff, Set.mem_compl_iff,
          sigmaExtendZero_apply_self] at hFx hGx
        exact Set.disjoint_left.mp hdisj hFx hGx
      · simp [F, ContinuousMap.mem_zeroSet_iff, sigmaExtendZero_apply_ne hji] at hFx
    obtain ⟨u, hu01, huA, huB⟩ := h
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG_disj
    refine ⟨u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, fun x ↦ hu01 ⟨i, x⟩,
      fun x hx ↦ huA ⟨i, x⟩ ?_, fun x hx ↦ huB ⟨i, x⟩ ?_⟩
    · change sigmaExtendZero i f ⟨i, x⟩ ≠ 0
      rw [sigmaExtendZero_apply_self]
      exact hx
    · change sigmaExtendZero i g ⟨i, x⟩ ≠ 0
      rw [sigmaExtendZero_apply_self]
      exact hx
  · intro h A B hA hB hdisj
    obtain ⟨F, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨G, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    have hu : ∀ i, ∃ u : C(X i, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∀ x ∈ (F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).zeroSetᶜ, u x = 0) ∧
        (∀ x ∈ (G.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).zeroSetᶜ, u x = 1) :=
      fun i ↦ h i
        (TopologicalSpace.mem_cozeroSets_iff.mpr
          ⟨F.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr
          ⟨G.comp ⟨Sigma.mk i, continuous_sigmaMk⟩, rfl⟩)
        (hdisj.preimage (Sigma.mk i))
    choose u hu01 huA huB using hu
    exact ⟨sigmaGlue u, fun ⟨i, x⟩ ↦ hu01 i x,
      fun ⟨i, x⟩ hx ↦ huA i x hx, fun ⟨i, x⟩ hx ↦ huB i x hx⟩

/-- Binary disjoint-union characterization of $WCF$-spaces (**Example 3.7**). -/
theorem isWCFSpace_sum_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsWCFSpace (X ⊕ Y) ↔ IsWCFSpace X ∧ IsWCFSpace Y := by
  rw [isWCFSpace_iff]
  simp only [isWCFSpace_iff, areSetSeparated_iff]
  constructor
  · intro h
    refine ⟨fun A B hA hB hdisj ↦ ?_, fun A B hA hB hdisj ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim f 0, f.continuous.sumElim continuous_const⟩
      let G : C(X ⊕ Y, ℝ) := ⟨Sum.elim g 0, g.continuous.sumElim continuous_const⟩
      have hFG : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
        rw [Set.disjoint_left]
        rintro (x | y) hF hG
        · exact Set.disjoint_left.mp hdisj hF hG
        · exact hF (by simp [F])
      obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := h
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG
      obtain ⟨φ₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
      obtain ⟨φ₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
      refine ⟨Sum.inl ⁻¹' interior φ₁.zeroSet, ?_, Sum.inl ⁻¹' interior φ₂.zeroSet, ?_,
        hZdisj.preimage Sum.inl, fun x hx ↦ hsub₁ hx, fun x hx ↦ hsub₂ hx⟩
      · rw [mem_zZeroSets_iff, isZZeroSet_iff]
        exact ⟨φ₁.comp ⟨Sum.inl, continuous_inl⟩,
          (isOpenMap_inl.preimage_interior_eq_interior_preimage continuous_inl φ₁.zeroSet).symm⟩
      · rw [mem_zZeroSets_iff, isZZeroSet_iff]
        exact ⟨φ₂.comp ⟨Sum.inl, continuous_inl⟩,
          (isOpenMap_inl.preimage_interior_eq_interior_preimage continuous_inl φ₂.zeroSet).symm⟩
    · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim 0 f, continuous_const.sumElim f.continuous⟩
      let G : C(X ⊕ Y, ℝ) := ⟨Sum.elim 0 g, continuous_const.sumElim g.continuous⟩
      have hFG : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
        rw [Set.disjoint_left]
        rintro (x | y) hF hG
        · exact hF (by change (Sum.elim (0 : X → ℝ) f) (Sum.inl x) = 0; rfl)
        · exact Set.disjoint_left.mp hdisj hF hG
      obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := h
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG
      obtain ⟨φ₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
      obtain ⟨φ₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
      refine ⟨Sum.inr ⁻¹' interior φ₁.zeroSet, ?_, Sum.inr ⁻¹' interior φ₂.zeroSet, ?_,
        hZdisj.preimage Sum.inr, fun y hy ↦ hsub₁ hy, fun y hy ↦ hsub₂ hy⟩
      · rw [mem_zZeroSets_iff, isZZeroSet_iff]
        exact ⟨φ₁.comp ⟨Sum.inr, continuous_inr⟩,
          (isOpenMap_inr.preimage_interior_eq_interior_preimage continuous_inr φ₁.zeroSet).symm⟩
      · rw [mem_zZeroSets_iff, isZZeroSet_iff]
        exact ⟨φ₂.comp ⟨Sum.inr, continuous_inr⟩,
          (isOpenMap_inr.preimage_interior_eq_interior_preimage continuous_inr φ₂.zeroSet).symm⟩
  · rintro ⟨hX, hY⟩ A B hA hB hdisj
    obtain ⟨F, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨G, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    obtain ⟨Z₁x, hZ₁x, Z₂x, hZ₂x, hdisjx, hsub₁x, hsub₂x⟩ := hX
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F.comp ⟨Sum.inl, continuous_inl⟩, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G.comp ⟨Sum.inl, continuous_inl⟩, rfl⟩)
      (hdisj.preimage Sum.inl)
    obtain ⟨Z₁y, hZ₁y, Z₂y, hZ₂y, hdisjy, hsub₁y, hsub₂y⟩ := hY
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F.comp ⟨Sum.inr, continuous_inr⟩, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G.comp ⟨Sum.inr, continuous_inr⟩, rfl⟩)
      (hdisj.preimage Sum.inr)
    obtain ⟨φ₁x, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁x)
    obtain ⟨φ₂x, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂x)
    obtain ⟨φ₁y, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁y)
    obtain ⟨φ₂y, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂y)
    let Φ₁ : C(X ⊕ Y, ℝ) := ⟨Sum.elim φ₁x φ₁y, φ₁x.continuous.sumElim φ₁y.continuous⟩
    let Φ₂ : C(X ⊕ Y, ℝ) := ⟨Sum.elim φ₂x φ₂y, φ₂x.continuous.sumElim φ₂y.continuous⟩
    have hΦ₁_int : interior Φ₁.zeroSet =
        (Sum.inl '' interior φ₁x.zeroSet) ∪ (Sum.inr '' interior φ₁y.zeroSet) := by
      ext z
      cases z with
      | inl x =>
        simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false]
        rw [← Set.mem_preimage,
          isOpenMap_inl.preimage_interior_eq_interior_preimage continuous_inl Φ₁.zeroSet]
        rfl
      | inr y =>
        simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
          Sum.inr.injEq, exists_eq_right, false_or]
        rw [← Set.mem_preimage,
          isOpenMap_inr.preimage_interior_eq_interior_preimage continuous_inr Φ₁.zeroSet]
        rfl
    have hΦ₂_int : interior Φ₂.zeroSet =
        (Sum.inl '' interior φ₂x.zeroSet) ∪ (Sum.inr '' interior φ₂y.zeroSet) := by
      ext z
      cases z with
      | inl x =>
        simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false]
        rw [← Set.mem_preimage,
          isOpenMap_inl.preimage_interior_eq_interior_preimage continuous_inl Φ₂.zeroSet]
        rfl
      | inr y =>
        simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
          Sum.inr.injEq, exists_eq_right, false_or]
        rw [← Set.mem_preimage,
          isOpenMap_inr.preimage_interior_eq_interior_preimage continuous_inr Φ₂.zeroSet]
        rfl
    refine ⟨interior Φ₁.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨Φ₁, rfl⟩),
      interior Φ₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨Φ₂, rfl⟩),
      ?_, ?_, ?_⟩
    · rw [hΦ₁_int, hΦ₂_int, Set.disjoint_left]
      rintro (x | y) hx₁ hx₂
      · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false] at hx₁ hx₂
        exact Set.disjoint_left.mp hdisjx hx₁ hx₂
      · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
          Sum.inr.injEq, exists_eq_right, false_or] at hx₁ hx₂
        exact Set.disjoint_left.mp hdisjy hx₁ hx₂
    · rintro (x | y) hx
      · rw [hΦ₁_int]; exact Or.inl ⟨x, hsub₁x hx, rfl⟩
      · rw [hΦ₁_int]; exact Or.inr ⟨y, hsub₁y hx, rfl⟩
    · rintro (x | y) hx
      · rw [hΦ₂_int]; exact Or.inl ⟨x, hsub₂x hx, rfl⟩
      · rw [hΦ₂_int]; exact Or.inr ⟨y, hsub₂y hx, rfl⟩

/-- Binary disjoint-union characterization of cozero-complemented spaces (**Example 3.7**). -/
theorem isCozeroComplemented_sum_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsCozeroComplemented (X ⊕ Y) ↔ IsCozeroComplemented X ∧ IsCozeroComplemented Y := by
  rw [isCozeroComplemented_iff]
  simp only [isCozeroComplemented_iff]
  constructor
  · intro h
    refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
    · let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim f 0, f.continuous.sumElim continuous_const⟩
      obtain ⟨G, hdisj, hdense⟩ := h F
      refine ⟨G.comp ⟨Sum.inl, continuous_inl⟩, ?_, ?_⟩
      · rw [Set.disjoint_left] at hdisj ⊢
        intro x hfx hgx
        exact hdisj hfx hgx
      · rw [dense_iff_inter_open] at hdense ⊢
        intro U hUo hUne
        obtain ⟨z, hxU, hz_mem⟩ := hdense (Sum.inl '' U) (isOpenMap_inl U hUo)
          (hUne.image _)
        rcases hxU with ⟨x, hxU, rfl⟩
        exact ⟨x, hxU, hz_mem⟩
    · let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim 0 f, continuous_const.sumElim f.continuous⟩
      obtain ⟨G, hdisj, hdense⟩ := h F
      refine ⟨G.comp ⟨Sum.inr, continuous_inr⟩, ?_, ?_⟩
      · rw [Set.disjoint_left] at hdisj ⊢
        intro y hfy hgy
        exact hdisj hfy hgy
      · rw [dense_iff_inter_open] at hdense ⊢
        intro U hUo hUne
        obtain ⟨z, hyU, hz_mem⟩ := hdense (Sum.inr '' U) (isOpenMap_inr U hUo)
          (hUne.image _)
        rcases hyU with ⟨y, hyU, rfl⟩
        exact ⟨y, hyU, hz_mem⟩
  · rintro ⟨hX, hY⟩ F
    obtain ⟨gx, hdisj_x, hdense_x⟩ := hX (F.comp ⟨Sum.inl, continuous_inl⟩)
    obtain ⟨gy, hdisj_y, hdense_y⟩ := hY (F.comp ⟨Sum.inr, continuous_inr⟩)
    refine ⟨⟨Sum.elim gx gy, gx.continuous.sumElim gy.continuous⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro (x | y) hF hG
      · exact Set.disjoint_left.mp hdisj_x hF hG
      · exact Set.disjoint_left.mp hdisj_y hF hG
    · rw [dense_iff_inter_open]
      intro U hUo hUne
      rcases hUne with ⟨x | y, hxU⟩
      · obtain ⟨x', hx'_mem, hx'U⟩ := dense_iff_inter_open.mp hdense_x
          (Sum.inl ⁻¹' U) (hUo.preimage continuous_inl) ⟨x, hxU⟩
        exact ⟨Sum.inl x', hx'_mem, hx'U⟩
      · obtain ⟨y', hy'_mem, hy'U⟩ := dense_iff_inter_open.mp hdense_y
          (Sum.inr ⁻¹' U) (hUo.preimage continuous_inr) ⟨y, hxU⟩
        exact ⟨Sum.inr y', hy'_mem, hy'U⟩

/-- Binary disjoint-union characterization of $F$-spaces (**Example 3.7**). -/
theorem isFSpace_sum_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace.IsFSpace (X ⊕ Y) ↔
      TopologicalSpace.IsFSpace X ∧ TopologicalSpace.IsFSpace Y := by
  rw [isFSpace_iff_disjoint_cozero_completelySeparated]
  simp only [isFSpace_iff_disjoint_cozero_completelySeparated, areCompletelySeparated_iff]
  constructor
  · intro h
    refine ⟨fun A B hA hB hdisj ↦ ?_, fun A B hA hB hdisj ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim f 0, f.continuous.sumElim continuous_const⟩
      let G : C(X ⊕ Y, ℝ) := ⟨Sum.elim g 0, g.continuous.sumElim continuous_const⟩
      have hFG : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
        rw [Set.disjoint_left]
        rintro (x | y) hF hG
        · exact Set.disjoint_left.mp hdisj hF hG
        · exact hF (by simp [F])
      obtain ⟨u, hu01, huA, huB⟩ := h
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG
      exact ⟨u.comp ⟨Sum.inl, continuous_inl⟩, fun x ↦ hu01 (Sum.inl x),
        fun x hx ↦ huA (Sum.inl x) hx, fun x hx ↦ huB (Sum.inl x) hx⟩
    · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      let F : C(X ⊕ Y, ℝ) := ⟨Sum.elim 0 f, continuous_const.sumElim f.continuous⟩
      let G : C(X ⊕ Y, ℝ) := ⟨Sum.elim 0 g, continuous_const.sumElim g.continuous⟩
      have hFG : Disjoint F.zeroSetᶜ G.zeroSetᶜ := by
        rw [Set.disjoint_left]
        rintro (x | y) hF hG
        · exact hF (by change (Sum.elim (0 : X → ℝ) f) (Sum.inl x) = 0; rfl)
        · exact Set.disjoint_left.mp hdisj hF hG
      obtain ⟨u, hu01, huA, huB⟩ := h
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F, rfl⟩)
        (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G, rfl⟩) hFG
      exact ⟨u.comp ⟨Sum.inr, continuous_inr⟩, fun y ↦ hu01 (Sum.inr y),
        fun y hy ↦ huA (Sum.inr y) hy, fun y hy ↦ huB (Sum.inr y) hy⟩
  · rintro ⟨hX, hY⟩ A B hA hB hdisj
    obtain ⟨F, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨G, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    obtain ⟨ux, hux01, huxA, huxB⟩ := hX
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F.comp ⟨Sum.inl, continuous_inl⟩, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G.comp ⟨Sum.inl, continuous_inl⟩, rfl⟩)
      (hdisj.preimage Sum.inl)
    obtain ⟨uy, huy01, huyA, huyB⟩ := hY
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨F.comp ⟨Sum.inr, continuous_inr⟩, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨G.comp ⟨Sum.inr, continuous_inr⟩, rfl⟩)
      (hdisj.preimage Sum.inr)
    refine ⟨⟨Sum.elim ux uy, ux.continuous.sumElim uy.continuous⟩,
      fun z ↦ by cases z with | inl x => exact hux01 x | inr y => exact huy01 y,
      fun z hz ↦ by cases z with | inl x => exact huxA x hz | inr y => exact huyA y hz,
      fun z hz ↦ by cases z with | inl x => exact huxB x hz | inr y => exact huyB y hz⟩

/-- Every pseudometric space is cozero-complemented: for $f \in C(X, \mathbb{R})$, the distance
function $g(x) = \mathrm{dist}(x, \mathrm{coz}(f))$ vanishes on $\overline{\mathrm{coz}(f)}$
and is positive on $(\overline{\mathrm{coz}(f)})^c = \mathrm{int}(Z(f))$. -/
theorem isCozeroComplemented_of_pseudoMetrizable (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] : IsCozeroComplemented X := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rw [isCozeroComplemented_iff]
  intro f
  by_cases hne : f.zeroSetᶜ.Nonempty
  · let g : C(X, ℝ) := ⟨fun x ↦ Metric.infDist x f.zeroSetᶜ, Metric.continuous_infDist_pt _⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hfx hgx
      have h0 : Metric.infDist x f.zeroSetᶜ = 0 := Metric.infDist_zero_of_mem hfx
      exact hgx (by simp [g, ContinuousMap.mem_zeroSet_iff, h0])
    · rw [dense_iff_inter_open]
      intro U hUo hUne
      by_cases hU : (f.zeroSetᶜ ∩ U).Nonempty
      · rcases hU with ⟨x, hxF, hxU⟩
        exact ⟨x, hxU, Set.mem_union_left g.zeroSetᶜ hxF⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hU
        rcases hUne with ⟨x, hxU⟩
        have hdisj : Disjoint f.zeroSetᶜ U := Set.disjoint_iff_inter_eq_empty.mpr hU
        have hx_not_cl : x ∉ closure f.zeroSetᶜ := by
          intro hx_cl
          obtain ⟨y, hyU, hyF⟩ := mem_closure_iff.mp hx_cl U hUo hxU
          exact Set.disjoint_left.mp hdisj hyF hyU
        have hpos : 0 < Metric.infDist x f.zeroSetᶜ := by
          rw [lt_iff_le_and_ne]
          refine ⟨Metric.infDist_nonneg, ?_⟩
          intro h0
          apply hx_not_cl
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨y, hyF, hy_lt⟩ := (Metric.infDist_lt_iff hne).mp (h0 ▸ hε)
          exact ⟨y, hyF, hy_lt⟩
        refine ⟨x, hxU, Set.mem_union_right f.zeroSetᶜ ?_⟩
        change g x ≠ 0
        dsimp only [g, ContinuousMap.coe_mk]
        exact hpos.ne'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, ?_, ?_⟩
    · simp [hne]
    · rw [hne, Set.empty_union]
      have h1 : (1 : C(X, ℝ)).zeroSetᶜ = Set.univ := by
        ext x; simp [ContinuousMap.mem_zeroSet_iff]
      rw [h1]
      exact dense_univ

/-- In particular, $[0, 1]$ is a cozero-complemented space that is not an $F$-space
(**Example 3.7**). -/
theorem isCozeroComplemented_Icc_zero_one : IsCozeroComplemented (Set.Icc (0 : ℝ) 1) :=
  isCozeroComplemented_of_pseudoMetrizable (Set.Icc (0 : ℝ) 1)

/-- **Example 3.7 (conclusion)**: If $X$ is an $F$-space that is not cozero-complemented and $Y$
is a cozero-complemented space that is not an $F$-space, then $X \oplus Y$ is a $WCF$-space that
is neither cozero-complemented nor an $F$-space. -/
theorem isWCFSpace_sum_not_isCozeroComplemented_not_isFSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hXF : TopologicalSpace.IsFSpace X) (hXnc : ¬ IsCozeroComplemented X)
    (hYc : IsCozeroComplemented Y) (hYnF : ¬ TopologicalSpace.IsFSpace Y) :
    IsWCFSpace (X ⊕ Y) ∧ ¬ IsCozeroComplemented (X ⊕ Y) ∧ ¬ TopologicalSpace.IsFSpace (X ⊕ Y) := by
  refine ⟨isWCFSpace_sum_iff.mpr
    ⟨isWCFSpace_of_isFSpace hXF, IsCozeroComplemented.isWCFSpace hYc⟩,
    ?_, ?_⟩
  · intro hsum
    exact hXnc (isCozeroComplemented_sum_iff.mp hsum).1
  · intro hsum
    exact hYnF (isFSpace_sum_iff.mp hsum).2

/-- The Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$, realized as the subspace of
`StoneCech ℕ` complementary to `Set.range stoneCechUnit` (**Example 3.7**). -/
abbrev StoneCechRemainderNat : Type :=
  {p : StoneCech ℕ // p ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)}

private lemma isOpen_singleton_stoneCechUnit (n : ℕ) :
    IsOpen ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
  have hcl : IsClopen ({n} : Set ℕ) := isClopen_discrete {n}
  have heq : ({stoneCechUnit n} : Set (StoneCech ℕ)) =
      TopologicalSpace.stoneCechOpenExt ({n} : Set ℕ) := by
    rw [TopologicalSpace.stoneCechOpenExt_def,
      TopologicalSpace.compl_closure_stoneCechUnit_of_isClopen hcl.compl,
      compl_compl, Set.image_singleton, isClosed_singleton.closure_eq]
  rw [heq]
  exact TopologicalSpace.isOpen_stoneCechOpenExt {n}

private lemma isClosed_compl_range_stoneCechUnit :
    IsClosed {p : StoneCech ℕ | p ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)} := by
  have hopen : IsOpen (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) := by
    have hr : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) =
        ⋃ n : ℕ, {stoneCechUnit n} := by
      ext p
      simp [eq_comm]
    rw [hr]
    exact isOpen_iUnion isOpen_singleton_stoneCechUnit
  exact hopen.isClosed_compl

/-- $\beta\mathbb{N} \setminus \mathbb{N}$ is compact (**Example 3.7**). -/
theorem compactSpace_stoneCechRemainderNat : CompactSpace StoneCechRemainderNat :=
  isCompact_iff_compactSpace.mp isClosed_compl_range_stoneCechUnit.isCompact

/-- $\beta\mathbb{N} \setminus \mathbb{N}$ is a Tychonoff ($T_{3.5}$) space (**Example 3.7**). -/
theorem t35Space_stoneCechRemainderNat : T35Space StoneCechRemainderNat :=
  inferInstance

private lemma isFSpace_of_isCStarEmbedded {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsFSpace X] (s : Set X) (hs : TopologicalSpace.IsCStarEmbedded s) :
    TopologicalSpace.IsFSpace s := by
  rw [isFSpace_iff_disjoint_cozero_completelySeparated]
  intro A B hA hB hdisj
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
  obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
  let h : s →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : s ↦ min 1 |f y| - min 1 |g y|)
    ((continuous_const.min f.continuous.abs).sub (continuous_const.min g.continuous.abs))
    1 fun y ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hf0 : 0 ≤ min 1 |f y| := le_min zero_le_one (abs_nonneg _)
      have hf1 : min 1 |f y| ≤ 1 := min_le_left _ _
      have hg0 : 0 ≤ min 1 |g y| := le_min zero_le_one (abs_nonneg _)
      have hg1 : min 1 |g y| ≤ 1 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
  obtain ⟨H, hH⟩ := TopologicalSpace.isCStarEmbedded_iff.mp hs h
  let H₀ : C(X, ℝ) := H.toContinuousMap
  have hHy : ∀ y : s, H₀ y.1 = min 1 |f y| - min 1 |g y| :=
    fun y ↦ DFunLike.congr_fun hH y
  let Hpos : C(X, ℝ) := ⟨fun x ↦ max 0 (H₀ x), continuous_const.max H₀.continuous⟩
  let Hneg : C(X, ℝ) := ⟨fun x ↦ max 0 (-H₀ x), continuous_const.max H₀.continuous.neg⟩
  have hdisjH : Disjoint Hpos.zeroSetᶜ Hneg.zeroSetᶜ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Hpos, Hneg, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff,
      ContinuousMap.coe_mk, max_eq_left_iff, not_le] at hx1 hx2
    linarith
  obtain ⟨u, hu01, huA, huB⟩ := areCompletelySeparated_iff.mp <|
    isFSpace_iff_disjoint_cozero_completelySeparated.mp ‹_›
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨Hpos, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨Hneg, rfl⟩) hdisjH
  refine areCompletelySeparated_iff.mpr
    ⟨u.comp ⟨Subtype.val, continuous_subtype_val⟩, fun y ↦ hu01 y.1,
      fun y hy ↦ huA y.1 ?_, fun y hy ↦ huB y.1 ?_⟩
  · have hgy : g y = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hdisj hy hne
    have hpos : 0 < H₀ y.1 := by
      rw [hHy y, hgy, abs_zero, min_eq_right zero_le_one, sub_zero]
      exact lt_min zero_lt_one (abs_pos.mpr hy)
    change max 0 (H₀ y.1) ≠ 0
    rw [max_eq_right hpos.le]
    exact hpos.ne'
  · have hfy : f y = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hdisj hne hy
    have hneg : 0 < -H₀ y.1 := by
      rw [hHy y, hfy, abs_zero, min_eq_right zero_le_one, zero_sub, neg_neg]
      exact lt_min zero_lt_one (abs_pos.mpr hy)
    change max 0 (-H₀ y.1) ≠ 0
    rw [max_eq_right hneg.le]
    exact hneg.ne'

/-- $\beta\mathbb{N} \setminus \mathbb{N}$ is an $F$-space (**Example 3.7**). -/
theorem isFSpace_stoneCechRemainderNat :
    TopologicalSpace.IsFSpace StoneCechRemainderNat := by
  have : TopologicalSpace.IsFSpace (StoneCech ℕ) := StoneCech.isFSpace_nat
  have : NormalSpace (StoneCech ℕ) := NormalSpace.of_compactSpace_r1Space
  exact isFSpace_of_isCStarEmbedded _ isClosed_compl_range_stoneCechUnit.isCStarEmbedded

private def remClopen (S : Set ℕ) : Set StoneCechRemainderNat :=
  Subtype.val ⁻¹' closure (stoneCechUnit '' S)

private lemma isClopen_remClopen (S : Set ℕ) : IsClopen (remClopen S) :=
  (TopologicalSpace.isClopen_closure_stoneCechUnit_of_isClopen
    (isClopen_discrete S)).preimage continuous_subtype_val

private lemma nonempty_remClopen_iff_infinite (S : Set ℕ) :
    (remClopen S).Nonempty ↔ S.Infinite := by
  constructor
  · rintro ⟨x, hx⟩ hfin
    have hcl : closure (stoneCechUnit '' S) = stoneCechUnit '' S :=
      (hfin.image stoneCechUnit).isClosed.closure_eq
    have hx' : x.1 ∈ stoneCechUnit '' S := hcl ▸ hx
    rcases hx' with ⟨n, _, hn⟩
    exact x.2 ⟨n, hn⟩
  · intro hinf
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : closure (stoneCechUnit '' S) ⊆ ⋃ n : ℕ, {stoneCechUnit n} := by
      intro p hp
      by_cases hpr : p ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)
      · rcases hpr with ⟨n, rfl⟩
        exact Set.mem_iUnion.mpr ⟨n, rfl⟩
      · have hmem : (⟨p, hpr⟩ : StoneCechRemainderNat) ∈ remClopen S := hp
        rw [hne] at hmem
        exact False.elim hmem
    obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
      (fun n : ℕ ↦ ({stoneCechUnit n} : Set (StoneCech ℕ)))
      isOpen_singleton_stoneCechUnit hsub
    have hS_sub : S ⊆ (t : Set ℕ) := by
      intro n hn
      have hmem := ht (subset_closure ⟨n, hn, rfl⟩)
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hmem
      rcases hmem with ⟨m, hm, hnm⟩
      exact (isEmbedding_stoneCechUnit.injective hnm) ▸ hm
    exact hinf (t.finite_toSet.subset hS_sub)

private lemma remClopen_inter (S₁ S₂ : Set ℕ) :
    remClopen (S₁ ∩ S₂) = remClopen S₁ ∩ remClopen S₂ := by
  simp only [remClopen, TopologicalSpace.closure_stoneCechUnit_inter_of_isClopen
    (isClopen_discrete S₁) (isClopen_discrete S₂), Set.preimage_inter]

private lemma remClopen_compl (S : Set ℕ) :
    remClopen Sᶜ = (remClopen S)ᶜ := by
  simp only [remClopen,
    ← TopologicalSpace.compl_closure_stoneCechUnit_of_isClopen (isClopen_discrete S),
    Set.preimage_compl]

private lemma remClopen_empty : remClopen (∅ : Set ℕ) = ∅ := by
  simp [remClopen]

private lemma exists_remClopen_eq_of_isClopen {W : Set StoneCechRemainderNat}
    (hW : IsClopen W) : ∃ S : Set ℕ, W = remClopen S := by
  have : NormalSpace (StoneCech ℕ) := NormalSpace.of_compactSpace_r1Space
  have hclosed_map :=
    isClosed_compl_range_stoneCechUnit.isClosedEmbedding_subtypeVal.isClosedMap
  have hW1 : IsClosed (Subtype.val '' W) := hclosed_map W hW.isClosed
  have hW2 : IsClosed (Subtype.val '' Wᶜ) := hclosed_map Wᶜ hW.isOpen.isClosed_compl
  have hdisj : Disjoint (Subtype.val '' W) (Subtype.val '' Wᶜ) :=
    (Set.disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right
  obtain ⟨φ, hφ0, hφ1, _⟩ := exists_continuous_zero_one_of_isClosed hW1 hW2 hdisj
  let S : Set ℕ := {n : ℕ | φ (stoneCechUnit n) < 1 / 2}
  refine ⟨S, Set.Subset.antisymm ?_ ?_⟩
  · intro x hxW
    rw [← compl_compl (remClopen S), ← remClopen_compl S]
    intro hxSc
    have hsub_Sc : closure (stoneCechUnit '' Sᶜ) ⊆ {p : StoneCech ℕ | 1 / 2 ≤ φ p} := by
      refine closure_minimal ?_ (isClosed_le continuous_const φ.continuous)
      rintro _ ⟨n, hn, rfl⟩
      have hn' : ¬ φ (stoneCechUnit n) < 1 / 2 := hn
      exact not_lt.mp hn'
    have hle : 1 / 2 ≤ φ x.1 := hsub_Sc hxSc
    have h0 : φ x.1 = 0 := hφ0 ⟨x, hxW, rfl⟩
    linarith
  · intro x hxS
    by_contra hxW
    have hsub_S : closure (stoneCechUnit '' S) ⊆ {p : StoneCech ℕ | φ p ≤ 1 / 2} := by
      refine closure_minimal ?_ (isClosed_le φ.continuous continuous_const)
      rintro _ ⟨n, hn, rfl⟩
      have hn' : φ (stoneCechUnit n) < 1 / 2 := hn
      exact le_of_lt hn'
    have hle : φ x.1 ≤ 1 / 2 := hsub_S hxS
    have h1 : φ x.1 = 1 := hφ1 ⟨x, hxW, rfl⟩
    linarith

private lemma continuous_indicator_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) [DecidablePred (· ∈ U)] :
    Continuous (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) :=
  continuous_if (by simp [hU.frontier_eq]) continuousOn_const continuousOn_const

/-- $\beta\mathbb{N} \setminus \mathbb{N}$ is not cozero-complemented (**Example 3.7**). -/
theorem not_isCozeroComplemented_stoneCechRemainderNat :
    ¬ IsCozeroComplemented StoneCechRemainderNat := by
  classical
  intro hcc
  let A : ℕ → Set ℕ := fun n ↦ Set.range (fun k : ℕ ↦ Nat.pair n k)
  have hA_inj : ∀ n, Function.Injective (fun k : ℕ ↦ Nat.pair n k) :=
    fun n k₁ k₂ h ↦ (Nat.pair_eq_pair.mp h).2
  have hA_inf : ∀ n, (A n).Infinite :=
    fun n ↦ Set.infinite_range_of_injective (hA_inj n)
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
      hmn (Nat.pair_eq_pair.mp (hk₁.trans hk₂.symm)).1
  let U : ℕ → Set StoneCechRemainderNat := fun n ↦ remClopen (A n)
  have hU_clopen : ∀ n, IsClopen (U n) := fun n ↦ isClopen_remClopen (A n)
  have hU_disj : Pairwise (Disjoint on U) := fun m n hmn ↦
    Set.disjoint_iff_inter_eq_empty.mpr
      (by rw [← remClopen_inter, (hA_disj hmn).inter_eq, remClopen_empty])
  have hterm_cont : ∀ n : ℕ, Continuous (fun x : StoneCechRemainderNat ↦
      (1 / 2 : ℝ) ^ n * (if x ∈ U n then (1 : ℝ) else 0)) :=
    fun n ↦ continuous_const.mul (continuous_indicator_of_isClopen (hU_clopen n))
  have hterm_bound : ∀ (n : ℕ) (x : StoneCechRemainderNat),
      ‖(1 / 2 : ℝ) ^ n * (if x ∈ U n then (1 : ℝ) else 0)‖ ≤ (1 / 2 : ℝ) ^ n := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    split_ifs <;> simp
  let f : C(StoneCechRemainderNat, ℝ) :=
    ⟨fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (if x ∈ U n then (1 : ℝ) else 0),
      continuous_tsum hterm_cont summable_geometric_two hterm_bound⟩
  have hf_coz : f.zeroSetᶜ = ⋃ n : ℕ, U n := by
    ext x
    simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, Set.mem_iUnion,
      f, ContinuousMap.coe_mk]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      have hzero : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (if x ∈ U n then (1 : ℝ) else 0)) = 0 := by
        have hfun : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (if x ∈ U n then (1 : ℝ) else 0)) =
            fun _ ↦ 0 := by
          ext n
          simp [hall n]
        rw [hfun, tsum_zero]
      exact hne hzero
    · rintro ⟨n, hxn⟩
      have hsingle : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * (if x ∈ U m then (1 : ℝ) else 0)) =
          (1 / 2 : ℝ) ^ n := by
        rw [tsum_eq_single n (fun m hmn ↦ by
          have hxm : x ∉ U m := fun hm ↦ Set.disjoint_left.mp (hU_disj hmn) hm hxn
          simp [hxm])]
        simp [hxn]
      rw [hsingle]
      positivity
  obtain ⟨g, hdisj_fg, hdense_fg⟩ := hcc.exists_cozero_complement f
  obtain ⟨u, _, hu_f, hu_g⟩ := areCompletelySeparated_iff.mp <|
    isFSpace_iff_disjoint_cozero_completelySeparated.mp isFSpace_stoneCechRemainderNat
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨g, rfl⟩) hdisj_fg
  have hdisj_cl : Disjoint (closure f.zeroSetᶜ) (closure g.zeroSetᶜ) := by
    have hf_sub : closure f.zeroSetᶜ ⊆ u ⁻¹' {0} :=
      closure_minimal hu_f (isClosed_singleton.preimage u.continuous)
    have hg_sub : closure g.zeroSetᶜ ⊆ u ⁻¹' {1} :=
      closure_minimal hu_g (isClosed_singleton.preimage u.continuous)
    exact (Set.disjoint_singleton.mpr zero_ne_one).preimage u |>.mono hf_sub hg_sub
  have hunion_cl : closure f.zeroSetᶜ ∪ closure g.zeroSetᶜ = Set.univ := by
    rw [← closure_union, hdense_fg.closure_eq]
  let W : Set StoneCechRemainderNat := (closure f.zeroSetᶜ)ᶜ
  have hW_eq : W = closure g.zeroSetᶜ :=
    (⟨hdisj_cl, codisjoint_iff.mpr hunion_cl⟩ :
      IsCompl (closure f.zeroSetᶜ) (closure g.zeroSetᶜ)).compl_eq
  have hW_clopen : IsClopen W :=
    ⟨hW_eq ▸ isClosed_closure, isClosed_closure.isOpen_compl⟩
  obtain ⟨S, hWS⟩ := exists_remClopen_eq_of_isClopen hW_clopen
  have hSAn_fin : ∀ n : ℕ, (S ∩ A n).Finite := by
    intro n
    rw [← Set.not_infinite, ← nonempty_remClopen_iff_infinite, remClopen_inter, ← hWS]
    rintro ⟨x, hxW, hxU⟩
    exact hxW (subset_closure (hf_coz ▸ Set.mem_iUnion.mpr ⟨n, hxU⟩))
  have hex_c : ∀ n : ℕ, (A n \ S).Nonempty := fun n ↦ by
    have hdiff_eq : A n \ S = A n \ (S ∩ A n) := by
      ext m
      simp only [Set.mem_sdiff, Set.mem_inter_iff, and_comm]
      tauto
    rw [hdiff_eq]
    exact ((hA_inf n).sdiff (hSAn_fin n)).nonempty
  let c : ℕ → ℕ := fun n ↦ Classical.choose (hex_c n)
  have hc : ∀ n : ℕ, c n ∈ A n \ S := fun n ↦ Classical.choose_spec (hex_c n)
  have hc_inj : Function.Injective c := by
    intro m n hmn
    by_contra hne
    exact Set.disjoint_left.mp (hA_disj hne) (hc m).1 (hmn ▸ (hc n).1)
  let E : Set ℕ := Set.range c
  have hE_inf : E.Infinite := Set.infinite_range_of_injective hc_inj
  obtain ⟨x, hxE⟩ := (nonempty_remClopen_iff_infinite E).mpr hE_inf
  have hxW : x ∉ W := by
    rw [hWS]
    intro hxS
    have hES : E ∩ S = ∅ := by
      ext m
      simp only [E, Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨n, rfl⟩
      exact (hc n).2
    have hmem : x ∈ remClopen (E ∩ S) := remClopen_inter E S ▸ ⟨hxE, hxS⟩
    rw [hES, remClopen_empty] at hmem
    exact hmem
  rw [Set.mem_compl_iff, not_not] at hxW
  obtain ⟨y, hyE, hy_coz⟩ :=
    mem_closure_iff.mp hxW (remClopen E) (isClopen_remClopen E).isOpen hxE
  rw [hf_coz, Set.mem_iUnion] at hy_coz
  rcases hy_coz with ⟨n, hyU⟩
  have hEAn_inf : (E ∩ A n).Infinite :=
    (nonempty_remClopen_iff_infinite (E ∩ A n)).mp
      ⟨y, remClopen_inter E (A n) ▸ ⟨hyE, hyU⟩⟩
  have hEAn_sub : E ∩ A n ⊆ {c n} := by
    rintro _ ⟨⟨k, rfl⟩, hkA⟩
    have hkn : k = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) (hc k).1 hkA
    subst hkn
    rfl
  exact hEAn_inf ((Set.finite_singleton (c n)).subset hEAn_sub)

private lemma t35Space_sum (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y] : T35Space (X ⊕ Y) := by
  have hT1 : T1Space (X ⊕ Y) := by
    refine ⟨fun z ↦ ?_⟩
    rw [isClosed_sum_iff]
    cases z with
    | inl x =>
      have h1 : Sum.inl ⁻¹' ({Sum.inl x} : Set (X ⊕ Y)) = {x} := by ext a; simp
      have h2 : Sum.inr ⁻¹' ({Sum.inl x} : Set (X ⊕ Y)) = ∅ := by ext b; simp
      rw [h1, h2]
      exact ⟨isClosed_singleton, isClosed_empty⟩
    | inr y =>
      have h1 : Sum.inl ⁻¹' ({Sum.inr y} : Set (X ⊕ Y)) = ∅ := by ext a; simp
      have h2 : Sum.inr ⁻¹' ({Sum.inr y} : Set (X ⊕ Y)) = {y} := by ext b; simp
      rw [h1, h2]
      exact ⟨isClosed_empty, isClosed_singleton⟩
  have hCR : CompletelyRegularSpace (X ⊕ Y) := by
    refine ⟨fun z K hKc hzK ↦ ?_⟩
    cases z with
    | inl x =>
      obtain ⟨f, hfc, hfx, hfK⟩ := CompletelyRegularSpace.completely_regular
        x (Sum.inl ⁻¹' K) (hKc.preimage continuous_inl) hzK
      refine ⟨Sum.elim f 1, hfc.sumElim continuous_const, hfx, ?_⟩
      rintro (a | b) hwK
      · exact hfK hwK
      · rfl
    | inr y =>
      obtain ⟨g, hgc, hgy, hgK⟩ := CompletelyRegularSpace.completely_regular
        y (Sum.inr ⁻¹' K) (hKc.preimage continuous_inr) hzK
      refine ⟨Sum.elim 1 g, continuous_const.sumElim hgc, hgy, ?_⟩
      rintro (a | b) hwK
      · rfl
      · exact hgK hwK
  exact ⟨⟩

/-- **Example 3.7 (explicit $T_{3.5}$ separation witness)**: The disjoint union
$(\beta\mathbb{N} \setminus \mathbb{N}) \oplus [0, 1]$ is a $T_{3.5}$ $WCF$-space that is neither
cozero-complemented nor an $F$-space. -/
theorem exists_t35_isWCFSpace_not_isCozeroComplemented_not_isFSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ IsWCFSpace X ∧ ¬ IsCozeroComplemented X ∧ ¬ TopologicalSpace.IsFSpace X := by
  have : T35Space StoneCechRemainderNat := t35Space_stoneCechRemainderNat
  obtain ⟨hWCF, hnc, hnF⟩ := isWCFSpace_sum_not_isCozeroComplemented_not_isFSpace
    isFSpace_stoneCechRemainderNat not_isCozeroComplemented_stoneCechRemainderNat
    isCozeroComplemented_Icc_zero_one TopologicalSpace.not_isFSpace_Icc_zero_one
  exact ⟨StoneCechRemainderNat ⊕ Set.Icc (0 : ℝ) 1, inferInstance,
    t35Space_sum StoneCechRemainderNat (Set.Icc (0 : ℝ) 1), hWCF, hnc, hnF⟩

end Example37

/-! ### 2. Example 3.8: $L(D)$ is a $WCF$-Space but not a $WED$-Space -/

section Example38

private lemma mem_zZeroSets_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) : U ∈ zZeroSets X := by
  obtain ⟨f, hf⟩ :=
    TopologicalSpace.mem_zeroSets_iff.mp (TopologicalSpace.mem_zeroSets_of_isClopen hU)
  exact mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f, by rw [hf, hU.isOpen.interior_eq]⟩)

private lemma isWCFSpace_of_isPSpace {X : Type*} [TopologicalSpace X]
    (hP : TopologicalSpace.IsPSpace X) : IsWCFSpace X := by
  rw [isWCFSpace_iff]
  intro A B hA hB hdisj
  rw [areSetSeparated_iff]
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
  have hZ_open : IsOpen f.zeroSet :=
    hP.isOpen_of_mem_zeroSets (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩)
  exact ⟨f.zeroSetᶜ, mem_zZeroSets_of_isClopen ⟨isClosed_compl_iff.mpr hZ_open,
      f.isClosed_zeroSet.isOpen_compl⟩,
    f.zeroSet, mem_zZeroSets_of_isClopen ⟨f.isClosed_zeroSet, hZ_open⟩,
    disjoint_compl_left, Subset.rfl,
    fun y hyB ↦ by_contra fun hyf ↦ Set.disjoint_left.mp hdisj hyf hyB⟩

/-- **Example 3.8 (part 1)**: For any type $D$, the one-point Lindelöfication
`TopologicalSpace.OnePointLindelof D` is a $P$-space, hence a $WCF$-space. -/
theorem isWCFSpace_onePointLindelof (D : Type*) :
    IsWCFSpace (TopologicalSpace.OnePointLindelof D) :=
  isWCFSpace_of_isPSpace inferInstance

/-- **Example 3.8 (Gillman–Jerison 14.N)**: For any uncountable type $D$, the
one-point Lindelöfication $L(D)$ is not a $WED$-space. -/
theorem not_isWEDSpace_onePointLindelof_of_uncountable (D : Type*) [Uncountable D] :
    ¬ IsWEDSpace (TopologicalSpace.OnePointLindelof D) := by
  rw [isWEDSpace_iff]
  simp only [areSetSeparated_iff]
  intro hWED
  have hinfD : Infinite D := not_finite_iff_infinite.mp fun _ ↦
    not_countable (α := D) inferInstance
  have hcard : #(D ⊕ D) = #D := by
    rw [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk_iff.mpr hinfD)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let D₁ : Set D := Set.range (e ∘ Sum.inl)
  let D₂ : Set D := Set.range (e ∘ Sum.inr)
  have hD₁_unc : ¬ D₁.Countable := by
    intro hcnt
    have : Countable D₁ := hcnt
    have hinj : Function.Injective (fun x : D ↦ (⟨e (Sum.inl x), ⟨x, rfl⟩⟩ : D₁)) :=
      fun x₁ x₂ h ↦ Sum.inl.inj (e.injective (Subtype.ext_iff.mp h))
    exact not_countable (α := D) hinj.countable
  have hD₂_unc : ¬ D₂.Countable := by
    intro hcnt
    have : Countable D₂ := hcnt
    have hinj : Function.Injective (fun y : D ↦ (⟨e (Sum.inr y), ⟨y, rfl⟩⟩ : D₂)) :=
      fun y₁ y₂ h ↦ Sum.inr.inj (e.injective (Subtype.ext_iff.mp h))
    exact not_countable (α := D) hinj.countable
  let A : Set (TopologicalSpace.OnePointLindelof D) :=
    TopologicalSpace.OnePointLindelof.some '' D₁
  let B : Set (TopologicalSpace.OnePointLindelof D) :=
    TopologicalSpace.OnePointLindelof.some '' D₂
  have hAo : IsOpen A := by
    rw [TopologicalSpace.OnePointLindelof.isOpen_iff]
    rintro ⟨d, _, hEq⟩
    exact False.elim (TopologicalSpace.OnePointLindelof.some_ne_infty d hEq)
  have hBo : IsOpen B := by
    rw [TopologicalSpace.OnePointLindelof.isOpen_iff]
    rintro ⟨d, _, hEq⟩
    exact False.elim (TopologicalSpace.OnePointLindelof.some_ne_infty d hEq)
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨d₁, ⟨x, rfl⟩, rfl⟩ ⟨d₂, ⟨y, rfl⟩, hEq⟩
    have hsum : Sum.inl x = Sum.inr y :=
      e.injective (TopologicalSpace.OnePointLindelof.some_inj.mp hEq).symm
    cases hsum
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := hWED hAo hBo hAB
  have hinf_A : TopologicalSpace.OnePointLindelof.infty ∈ closure A := by
    rw [mem_closure_iff]
    intro U hUo hinfU
    rw [TopologicalSpace.OnePointLindelof.isOpen_iff] at hUo
    have hcnt : {d : D | TopologicalSpace.OnePointLindelof.some d ∉ U}.Countable := hUo hinfU
    have hdiff : (D₁ \ {d : D | TopologicalSpace.OnePointLindelof.some d ∉ U}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hD₁_unc (hcnt.mono hempty)
    rcases hdiff with ⟨d, hd₁, hdU⟩
    rw [Set.mem_ofPred_eq, not_not] at hdU
    exact ⟨TopologicalSpace.OnePointLindelof.some d, hdU, ⟨d, hd₁, rfl⟩⟩
  have hinf_B : TopologicalSpace.OnePointLindelof.infty ∈ closure B := by
    rw [mem_closure_iff]
    intro U hUo hinfU
    rw [TopologicalSpace.OnePointLindelof.isOpen_iff] at hUo
    have hcnt : {d : D | TopologicalSpace.OnePointLindelof.some d ∉ U}.Countable := hUo hinfU
    have hdiff : (D₂ \ {d : D | TopologicalSpace.OnePointLindelof.some d ∉ U}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hD₂_unc (hcnt.mono hempty)
    rcases hdiff with ⟨d, hd₂, hdU⟩
    rw [Set.mem_ofPred_eq, not_not] at hdU
    exact ⟨TopologicalSpace.OnePointLindelof.some d, hdU, ⟨d, hd₂, rfl⟩⟩
  obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
  obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
  have hinf₁ : TopologicalSpace.OnePointLindelof.infty ∈ f₁.zeroSet :=
    f₁.isClosed_zeroSet.closure_subset_iff.mpr (hsub₁.trans interior_subset) hinf_A
  have hinf₂ : TopologicalSpace.OnePointLindelof.infty ∈ f₂.zeroSet :=
    f₂.isClosed_zeroSet.closure_subset_iff.mpr (hsub₂.trans interior_subset) hinf_B
  have h12_open : IsOpen (f₁.zeroSet ∩ f₂.zeroSet) :=
    TopologicalSpace.IsPSpace.isOpen_of_mem_zeroSets
      (TopologicalSpace.inter_mem_zeroSets
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₁, rfl⟩)
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₂, rfl⟩))
  have hinf_int : TopologicalSpace.OnePointLindelof.infty ∈
      interior f₁.zeroSet ∩ interior f₂.zeroSet := by
    rw [← interior_inter]
    exact h12_open.interior_eq.symm.subset ⟨hinf₁, hinf₂⟩
  exact Set.disjoint_left.mp hZdisj hinf_int.1 hinf_int.2

/-- **Example 3.8 (Gillman–Jerison 14.N)**: The one-point Lindelöfication
$L(\mathbb{R})$ of the uncountable discrete space $\mathbb{R}$ is a $WCF$-space that is not a
$WED$-space. -/
theorem not_isWEDSpace_onePointLindelof_real :
    ¬ IsWEDSpace (TopologicalSpace.OnePointLindelof ℝ) :=
  not_isWEDSpace_onePointLindelof_of_uncountable ℝ

end Example38

/-! ### 3. Example 3.9: One-Point Compactification of an Uncountable Discrete Space -/

section Example39

private lemma isOpen_singleton_coe_onePoint {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (d : D) : IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) := by
  have h := OnePoint.isOpenEmbedding_coe.isOpenMap ({d} : Set D) (isOpen_discrete {d})
  simpa using h

private lemma finite_compl_preimage_coe_of_isOpen_infty {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] {U : Set (OnePoint D)} (hUo : IsOpen U)
    (hinfU : (OnePoint.infty : OnePoint D) ∈ U) :
    ((fun d : D ↦ (d : OnePoint D)) ⁻¹' U)ᶜ.Finite := by
  obtain ⟨s, ⟨_, hs_comp⟩, hsub⟩ :=
    OnePoint.hasBasis_nhds_infty.mem_iff.mp (hUo.mem_nhds hinfU)
  obtain ⟨t, ht⟩ := hs_comp.elim_finite_subcover (fun d : D ↦ ({d} : Set D))
    (fun d ↦ isOpen_discrete {d}) (fun d _ ↦ Set.mem_iUnion.mpr ⟨d, rfl⟩)
  refine (t.finite_toSet.subset fun d hds ↦ by
    have hd := ht hds
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hd
    rcases hd with ⟨i, hit, rfl⟩; exact hit).subset fun d hd ↦
    by_contra fun hds ↦ hd (hsub (Or.inl ⟨d, hds, rfl⟩))

/-- **Example 3.9 (zero-set characterization, necessity)**: In the one-point compactification
`OnePoint D` of a discrete space $D$, any zero-set containing $\infty$ has countable complement in
$D$. -/
theorem mem_zeroSets_onePoint_countable_compl {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {Z : Set (OnePoint D)} (hZ : Z ∈ TopologicalSpace.zeroSets (OnePoint D))
    (hinf : (OnePoint.infty : OnePoint D) ∈ Z) :
    ((fun d : D ↦ (d : OnePoint D)) ⁻¹' Z : Set D)ᶜ.Countable := by
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ
  have hf0 : f OnePoint.infty = 0 := hinf
  let U : ℕ → Set (OnePoint D) := fun n ↦ {x : OnePoint D | |f x| < 1 / ((n : ℝ) + 1)}
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt f.continuous.abs continuous_const
  have hUinf : ∀ n, (OnePoint.infty : OnePoint D) ∈ U n := fun n ↦ by
    change |f OnePoint.infty| < 1 / ((n : ℝ) + 1); rw [hf0, abs_zero]; positivity
  have hU_cnt : ∀ n, ((fun d : D ↦ (d : OnePoint D)) ⁻¹' (U n) : Set D)ᶜ.Countable :=
    fun n ↦ (finite_compl_preimage_coe_of_isOpen_infty (hUo n) (hUinf n)).countable
  have hsub : ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f.zeroSet : Set D)ᶜ ⊆
      ⋃ n : ℕ, ((fun d : D ↦ (d : OnePoint D)) ⁻¹' (U n) : Set D)ᶜ := by
    intro d hd
    simp only [Set.mem_compl_iff, Set.mem_preimage, ContinuousMap.mem_zeroSet_iff] at hd
    have hpos : 0 < |f (d : OnePoint D)| := abs_pos.mpr hd
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f (d : OnePoint D)|)
    rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    simp only [U, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_lt]
    have hn1 : 1 / |f (d : OnePoint D)| < (n : ℝ) + 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have h1 : 1 < ((n : ℝ) + 1) * |f (d : OnePoint D)| := by
      have := (div_lt_iff₀ hpos).mp hn1; linarith
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  exact (Set.countable_iUnion hU_cnt).mono hsub

/-- **Example 3.9 (full zero-set characterization)**: In the one-point compactification
`OnePoint D` of a discrete space $D$, a subset $Z$ containing $\infty$ is a zero-set if and only
if its complement in $D$ is countable. -/
theorem mem_zeroSets_onePoint_iff_countable_compl {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] {Z : Set (OnePoint D)} (hinf : (OnePoint.infty : OnePoint D) ∈ Z) :
    Z ∈ TopologicalSpace.zeroSets (OnePoint D) ↔
      ((fun d : D ↦ (d : OnePoint D)) ⁻¹' Z : Set D)ᶜ.Countable := by
  refine ⟨fun hZ ↦ mem_zeroSets_onePoint_countable_compl hZ hinf, fun hcnt ↦ ?_⟩
  classical
  let S : Set D := ((fun d : D ↦ (d : OnePoint D)) ⁻¹' Z)ᶜ
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp hcnt
  let fFun : OnePoint D → ℝ :=
    OnePoint.rec 0 (fun d ↦ if d ∈ S then 1 / ((g d : ℝ) + 1) else 0)
  have hf_infty : fFun OnePoint.infty = 0 := rfl
  have hf_coe : ∀ d : D, fFun (d : OnePoint D) = if d ∈ S then 1 / ((g d : ℝ) + 1) else 0 :=
    fun _ ↦ rfl
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro x
    induction x using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hf_infty, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let K : Set D := {d : D | d ∈ S ∧ g d ≤ N}
      have hK_img_fin : (g '' K).Finite := by
        refine (Finset.finite_toSet (Finset.range (N + 1))).subset ?_
        rintro _ ⟨d, ⟨_, hdN⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hdN))
      have hK_fin : K.Finite :=
        hK_img_fin.of_finite_image (hg.mono fun d hd ↦ hd.1)
      refine OnePoint.hasBasis_nhds_infty.mem_iff.mpr
        ⟨K, ⟨isClosed_discrete K, hK_fin.isCompact⟩, ?_⟩
      rintro y (⟨d, hdK, rfl⟩ | rfl)
      · rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, hf_coe]
        split_ifs with hdS
        · have hd_gt : N + 1 ≤ g d := by
            by_contra hle
            exact hdK ⟨hdS, Nat.le_of_not_lt hle⟩
          have hpos : (0 : ℝ) < 1 / ((g d : ℝ) + 1) := by positivity
          rw [abs_of_pos hpos]
          have hle_div : 1 / ((g d : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            refine one_div_le_one_div_of_le (Nat.cast_add_one_pos N) ?_
            have hle_real : (N : ℝ) + 1 ≤ (g d : ℝ) := by exact_mod_cast hd_gt
            linarith
          exact lt_of_le_of_lt hle_div hN
        · rw [abs_zero]
          exact hε
      · rw [Set.mem_ofPred_eq, Real.dist_eq, hf_infty, sub_zero, abs_zero]
        exact hε
    | coe d =>
      exact (continuousAt_const (y := fFun (d : OnePoint D))).congr
        (Filter.eventuallyEq_of_mem
          ((isOpen_singleton_coe_onePoint d).mem_nhds rfl)
          fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy])
  refine TopologicalSpace.mem_zeroSets_iff.mpr ⟨⟨fFun, hf_cont⟩, ?_⟩
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk, hf_infty, hinf]
  | coe d =>
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk, hf_coe]
    split_ifs with hdS
    · have hne : (1 : ℝ) / ((g d : ℝ) + 1) ≠ 0 := by positivity
      refine ⟨fun h ↦ False.elim (hne h), fun hdZ ↦ False.elim (hdS hdZ)⟩
    · refine ⟨fun _ ↦ not_not.mp hdS, fun _ ↦ rfl⟩

/-- **Example 3.9**: The one-point compactification `OnePoint D` of an uncountable discrete space
$D$ is not a $WCF$-space. -/
theorem not_isWCFSpace_onePoint_of_uncountable (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] :
    ¬ IsWCFSpace (OnePoint D) := by
  rw [isWCFSpace_iff]
  simp only [areSetSeparated_iff]
  intro hWCF
  have hinfD : Infinite D := not_finite_iff_infinite.mp fun _ ↦
    not_countable (α := D) inferInstance
  let ι : ℕ ↪ D := @Infinite.natEmbedding D hinfD
  let F : Set (OnePoint D) := Set.range (fun n : ℕ ↦ (ι (2 * n) : OnePoint D))
  let H : Set (OnePoint D) := Set.range (fun n : ℕ ↦ (ι (2 * n + 1) : OnePoint D))
  have hF_coz : F ∈ TopologicalSpace.cozeroSets (OnePoint D) := by
    have heq : F = ⋃ n : ℕ, ({(ι (2 * n) : OnePoint D)} : Set (OnePoint D)) := by ext x; simp [F]
    rw [heq]
    exact TopologicalSpace.iUnion_mem_cozeroSets fun n ↦
      TopologicalSpace.mem_cozeroSets_of_isClopen
        ⟨isClosed_singleton, isOpen_singleton_coe_onePoint (ι (2 * n))⟩
  have hH_coz : H ∈ TopologicalSpace.cozeroSets (OnePoint D) := by
    have heq : H = ⋃ n : ℕ, ({(ι (2 * n + 1) : OnePoint D)} : Set (OnePoint D)) := by
      ext x; simp [H]
    rw [heq]
    exact TopologicalSpace.iUnion_mem_cozeroSets fun n ↦
      TopologicalSpace.mem_cozeroSets_of_isClopen
        ⟨isClosed_singleton, isOpen_singleton_coe_onePoint (ι (2 * n + 1))⟩
  have hFH_disj : Disjoint F H := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨n, hEq⟩
    have hm : 2 * m = 2 * n + 1 := ι.injective (OnePoint.coe_eq_coe.mp hEq.symm)
    omega
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := hWCF hF_coz hH_coz hFH_disj
  have hinf_F : (OnePoint.infty : OnePoint D) ∈ closure F := by
    rw [mem_closure_iff]
    intro U hUo hinfU
    have hfin : ((fun d : D ↦ (d : OnePoint D)) ⁻¹' U)ᶜ.Finite :=
      finite_compl_preimage_coe_of_isOpen_infty hUo hinfU
    have hex : ∃ n : ℕ, ι (2 * n) ∉ ((fun d : D ↦ (d : OnePoint D)) ⁻¹' U)ᶜ := by
      by_contra hall; push Not at hall
      have hinj : Function.Injective (fun n : ℕ ↦ ι (2 * n)) :=
        fun a b hab ↦ by have := ι.injective hab; omega
      exact (Set.infinite_range_of_injective hinj)
        (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
    rcases hex with ⟨n, hn⟩
    rw [Set.mem_compl_iff, Set.mem_preimage, not_not] at hn
    exact ⟨(ι (2 * n) : OnePoint D), hn, ⟨n, rfl⟩⟩
  have hinf_H : (OnePoint.infty : OnePoint D) ∈ closure H := by
    rw [mem_closure_iff]
    intro U hUo hinfU
    have hfin : ((fun d : D ↦ (d : OnePoint D)) ⁻¹' U)ᶜ.Finite :=
      finite_compl_preimage_coe_of_isOpen_infty hUo hinfU
    have hex : ∃ n : ℕ, ι (2 * n + 1) ∉ ((fun d : D ↦ (d : OnePoint D)) ⁻¹' U)ᶜ := by
      by_contra hall; push Not at hall
      have hinj : Function.Injective (fun n : ℕ ↦ ι (2 * n + 1)) :=
        fun a b hab ↦ by have := ι.injective hab; omega
      exact (Set.infinite_range_of_injective hinj)
        (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
    rcases hex with ⟨n, hn⟩
    rw [Set.mem_compl_iff, Set.mem_preimage, not_not] at hn
    exact ⟨(ι (2 * n + 1) : OnePoint D), hn, ⟨n, rfl⟩⟩
  obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
  obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
  have hinf₁ : (OnePoint.infty : OnePoint D) ∈ f₁.zeroSet :=
    f₁.isClosed_zeroSet.closure_subset_iff.mpr (hsub₁.trans interior_subset) hinf_F
  have hinf₂ : (OnePoint.infty : OnePoint D) ∈ f₂.zeroSet :=
    f₂.isClosed_zeroSet.closure_subset_iff.mpr (hsub₂.trans interior_subset) hinf_H
  have hc₁ : ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₁.zeroSet : Set D)ᶜ.Countable :=
    mem_zeroSets_onePoint_countable_compl (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₁, rfl⟩) hinf₁
  have hc₂ : ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₂.zeroSet : Set D)ᶜ.Countable :=
    mem_zeroSets_onePoint_countable_compl (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₂, rfl⟩) hinf₂
  have hc12 : (((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₁.zeroSet : Set D) ∩
      ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₂.zeroSet : Set D))ᶜ.Countable := by
    rw [Set.compl_inter]; exact hc₁.union hc₂
  have hex_d : ∃ d : D, d ∈ ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₁.zeroSet : Set D) ∩
      ((fun d : D ↦ (d : OnePoint D)) ⁻¹' f₂.zeroSet : Set D) := by
    by_contra hall; push Not at hall
    exact not_countable (α := D)
      (Set.countable_univ_iff.mp (hc12.mono fun d _ ↦ hall d))
  rcases hex_d with ⟨d, hd₁, hd₂⟩
  have hd_open : IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) := isOpen_singleton_coe_onePoint d
  have hd_int₁ : (d : OnePoint D) ∈ interior f₁.zeroSet :=
    mem_interior.mpr ⟨{(d : OnePoint D)}, Set.singleton_subset_iff.mpr hd₁, hd_open, rfl⟩
  have hd_int₂ : (d : OnePoint D) ∈ interior f₂.zeroSet :=
    mem_interior.mpr ⟨{(d : OnePoint D)}, Set.singleton_subset_iff.mpr hd₂, hd_open, rfl⟩
  exact Set.disjoint_left.mp hZdisj hd_int₁ hd_int₂

end Example39

end Papers.arxiv_2509_07830
