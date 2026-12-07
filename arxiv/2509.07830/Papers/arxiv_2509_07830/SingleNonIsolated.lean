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

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Spaces with a Unique Non-Isolated Point (Examples 3.10, 3.12 and Proposition 3.11)

This module formalizes Examples 3.10 and 3.12 and Proposition 3.11 of
A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces and its applications*
(`arXiv:2509.07830`):

- **Example 3.10**: for an infinite cardinal $\alpha$ and a set $D$, `CardinalLindelof D α` is a
  $T_{3.5}$ $P$-space (hence a $WCF$-space) whose points of $D$ are isolated, while $\sigma$ is
  non-isolated whenever $\alpha < |D|$.
- **Proposition 3.11**: if $X$ has a unique non-isolated point $\sigma$ which is
  not a $G_\delta$-point, then $X$ is a $WCF$-space if and only if for any two disjoint
  cozero-sets in $X$, at least one is clopen
  (`isWCFSpace_iff_disjoint_cozero_isClopen_of_unique_nonIsolated`).
- **Example 3.12**: adjoining a point $\sigma$ to a space $Y$ whose neighborhoods are
  $\{\sigma\} \cup U$ for dense open $U \subseteq Y$ yields `DenseExtension Y`. We characterize
  complete regularity of `DenseExtension Y` (`completelyRegularSpace_denseExtension_iff`), prove
  `t35Space_denseExtension` and `t35Space_denseExtension_of_disjoint_dense`, prove
  `not_isGδ_denseExtension_sigma` under the paper's countable dense-open intersection hypothesis,
  prove `not_isWCFSpace_denseExtension` (together with counterexamples showing that omitting the
  $T_1$ hypothesis on $Y$ renders both complete regularity and the non-$WCF$ conclusion false, as
  witnessed by an indiscrete two-point space), and instantiate on $Y = \mathbb{R}$
  (`denseExtension_real_not_compact_not_isWCFSpace`).

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Example 3.10, Proposition 3.11
  (`jan`), and Example 3.12.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped Cardinal

/-! ### Private Helpers -/

section PrivateHelpers

private lemma mem_zZeroSets_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) : U ∈ zZeroSets X := by
  obtain ⟨f, hf⟩ :=
    TopologicalSpace.mem_zeroSets_iff.mp (TopologicalSpace.mem_zeroSets_of_isClopen hU)
  exact mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f, by rw [hf, hU.isOpen.interior_eq]⟩)

private lemma isWCFSpace_of_isPSpace {X : Type*} [TopologicalSpace X]
    (hP : TopologicalSpace.IsPSpace X) : IsWCFSpace X := by
  rw [isWCFSpace_iff]
  simp only [areSetSeparated_iff]
  intro A B hA _ hdisj
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
  have hZ_open : IsOpen f.zeroSet :=
    hP.isOpen_of_mem_zeroSets (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩)
  exact ⟨f.zeroSetᶜ, mem_zZeroSets_of_isClopen ⟨isClosed_compl_iff.mpr hZ_open,
      f.isClosed_zeroSet.isOpen_compl⟩,
    f.zeroSet, mem_zZeroSets_of_isClopen ⟨f.isClosed_zeroSet, hZ_open⟩,
    disjoint_compl_left, Subset.rfl,
    fun y hyB ↦ by_contra fun hyf ↦ Set.disjoint_left.mp hdisj hyf hyB⟩

private lemma continuous_indicator_unitInterval {X : Type*} [TopologicalSpace X]
    {W : Set X} [DecidablePred (· ∈ W)] (hWc : IsClopen W) :
    Continuous (fun y : X ↦ if y ∈ W then (0 : unitInterval) else 1) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hzW : z ∈ W
  · exact (continuousAt_const (y := (0 : unitInterval))).congr
      (Filter.eventuallyEq_of_mem (hWc.isOpen.mem_nhds hzW)
        fun y hy ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)).symm)
  · exact (continuousAt_const (y := (1 : unitInterval))).congr
      (Filter.eventuallyEq_of_mem (hWc.isClosed.isOpen_compl.mem_nhds hzW)
        fun y hy ↦ (ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)).symm)

private lemma closure_subset_insert_of_unique_nonIsolated {X : Type*} [TopologicalSpace X]
    {σ : X} (hiso : ∀ x : X, x ≠ σ → IsOpen ({x} : Set X)) (S : Set X) :
    closure S ⊆ insert σ S := by
  intro x hx
  by_cases hxσ : x = σ
  · exact Or.inl hxσ
  · obtain ⟨y, hyx, hyS⟩ := mem_closure_iff.mp hx ({x} : Set X) (hiso x hxσ) rfl
    rw [Set.mem_singleton_iff] at hyx
    subst hyx
    exact Or.inr hyS

private lemma isClopen_of_isOpen_of_notMem_closure {X : Type*} [TopologicalSpace X]
    {σ : X} (hiso : ∀ x : X, x ≠ σ → IsOpen ({x} : Set X)) {U : Set X} (hUo : IsOpen U)
    (hσ : σ ∉ closure U) : IsClopen U := by
  refine ⟨?_, hUo⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rcases closure_subset_insert_of_unique_nonIsolated hiso U hx with rfl | hxU
  · exact False.elim (hσ hx)
  · exact hxU

private lemma dense_compl_singleton_of_not_isOpen {Y : Type*} [TopologicalSpace Y]
    {y : Y} (hy : ¬ IsOpen ({y} : Set Y)) : Dense ({y} : Set Y)ᶜ := by
  rw [dense_iff_closure_eq]
  ext z
  simp only [Set.mem_univ, iff_true]
  by_cases hzy : z = y
  · subst hzy
    by_contra hmem
    apply hy
    have heq : ({z} : Set Y) = (closure ({z} : Set Y)ᶜ)ᶜ := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
      refine ⟨fun h ↦ h ▸ hmem, fun h ↦ ?_⟩
      by_contra hw
      exact h (subset_closure hw)
    rw [heq]
    exact isClosed_closure.isOpen_compl
  · exact subset_closure hzy

private lemma not_isOpen_singleton_of_disjoint_dense {Y : Type*} [TopologicalSpace Y]
    {A B : Set Y} (hA : Dense A) (hB : Dense B) (hAB : Disjoint A B) (y : Y) :
    ¬ IsOpen ({y} : Set Y) := by
  intro hy
  obtain ⟨a, ha_sing, haA⟩ := hA.inter_open_nonempty {y} hy ⟨y, rfl⟩
  obtain ⟨b, hb_sing, hbB⟩ := hB.inter_open_nonempty {y} hy ⟨y, rfl⟩
  rw [Set.mem_singleton_iff] at ha_sing hb_sing
  exact Set.disjoint_left.mp hAB (ha_sing ▸ haA) (hb_sing ▸ hbB)

end PrivateHelpers

/-! ### 1. Example 3.10: Cardinal-Complement One-Point Spaces -/

section Example310

/-- In `CardinalLindelof D α`, every singleton `{CardinalLindelof.ofIsolated d}` is open
(**Example 3.10**). -/
theorem isOpen_singleton_ofIsolated_cardinalLindelof {D : Type*} (α : Cardinal)
    [Fact (ℵ₀ ≤ α)] (d : D) :
    IsOpen ({CardinalLindelof.ofIsolated d} : Set (CardinalLindelof D α)) := by
  rw [CardinalLindelof.isOpen_iff]
  intro hnone
  cases hnone

/-- When $\alpha < |D|$, the distinguished point $\sigma$ of `CardinalLindelof D α` is not
isolated (**Example 3.10**). -/
theorem not_isOpen_singleton_sigma_cardinalLindelof {D : Type*} (α : Cardinal)
    [Fact (ℵ₀ ≤ α)] (hαD : α < #D) :
    ¬ IsOpen ({(CardinalLindelof.sigma : CardinalLindelof D α)} : Set (CardinalLindelof D α)) := by
  rw [CardinalLindelof.isOpen_iff]
  intro hle
  have hle' := hle rfl
  have heq : {d : D | CardinalLindelof.ofIsolated d ∉
      ({(CardinalLindelof.sigma : CardinalLindelof D α)} : Set (CardinalLindelof D α))} =
      Set.univ := by
    ext d
    simp
  rw [heq, Cardinal.mk_univ] at hle'
  exact hαD.not_ge hle'

/-- **Example 3.10 (part 1)**: For any infinite cardinal $\alpha$, `CardinalLindelof D α` is a
$P$-space. -/
theorem isPSpace_cardinalLindelof (D : Type*) (α : Cardinal) [hα : Fact (ℵ₀ ≤ α)] :
    TopologicalSpace.IsPSpace (CardinalLindelof D α) := by
  rw [TopologicalSpace.isPSpace_iff_forall_isOpen_iInter]
  intro U hUo hnone
  rw [Set.mem_iInter] at hnone
  have hsub : {d : D | CardinalLindelof.ofIsolated d ∉ ⋂ n, U n} ⊆
      ⋃ n : ULift ℕ, {d : D | CardinalLindelof.ofIsolated d ∉ U n.down} := by
    intro d hd
    rw [Set.mem_ofPred_eq, Set.mem_iInter, not_forall] at hd
    rcases hd with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨⟨n⟩, hn⟩
  have hsup : (⨆ n : ULift ℕ, #{d : D | CardinalLindelof.ofIsolated d ∉ U n.down}) ≤ α :=
    ciSup_le fun n ↦ hUo n.down (hnone n.down)
  have hmul : #(ULift ℕ) * α = α := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.mul_eq_max le_rfl hα.out, max_eq_right hα.out]
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    ((Cardinal.mk_iUnion_le
      (fun n : ULift ℕ ↦ ({d : D | CardinalLindelof.ofIsolated d ∉ U n.down} : Set D))).trans
      ((mul_le_mul_of_nonneg_left hsup zero_le).trans hmul.le))

/-- **Example 3.10 (part 2)**: For any infinite cardinal $\alpha$, `CardinalLindelof D α` is a
$T_{3.5}$ space. -/
theorem t35Space_cardinalLindelof (D : Type*) (α : Cardinal) [hα : Fact (ℵ₀ ≤ α)] :
    T35Space (CardinalLindelof D α) := by
  have hT1 : T1Space (CardinalLindelof D α) := by
    refine ⟨fun x ↦ ?_⟩
    rw [← isOpen_compl_iff, CardinalLindelof.isOpen_iff]
    intro hnone
    rcases x with ⟨_ | d⟩
    · exact False.elim (hnone rfl)
    · have heq : {d' : D | CardinalLindelof.ofIsolated d' ∉
          ({(⟨Option.some d⟩ : CardinalLindelof D α)} : Set (CardinalLindelof D α))ᶜ} = {d} := by
        ext d'; simp [CardinalLindelof.ext_iff]
      rw [heq, Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0.trans hα.out
  have hCR : CompletelyRegularSpace (CardinalLindelof D α) := by
    classical
    refine ⟨fun x K hKc hxK ↦ ?_⟩
    have ⟨W, hWc, hxW, hWK⟩ :
        ∃ W : Set (CardinalLindelof D α), IsClopen W ∧ x ∈ W ∧ Disjoint W K := by
      rcases x with ⟨_ | d⟩
      · have hKo : IsOpen K := fun hsigma ↦ False.elim (hxK hsigma)
        exact ⟨Kᶜ, ⟨isClosed_compl_iff.mpr hKo, hKc.isOpen_compl⟩, hxK, disjoint_compl_left⟩
      · exact ⟨{CardinalLindelof.ofIsolated d},
          ⟨isClosed_singleton, isOpen_singleton_ofIsolated_cardinalLindelof α d⟩, rfl,
          Set.disjoint_singleton_left.mpr hxK⟩
    exact ⟨_, continuous_indicator_unitInterval hWc,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hxW),
      fun y hyK ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (Set.disjoint_right.mp hWK hyK h)⟩
  exact ⟨⟩

/-- **Example 3.10 (part 3)**: For any infinite cardinal $\alpha$, `CardinalLindelof D α` is a
$WCF$-space. -/
theorem isWCFSpace_cardinalLindelof (D : Type*) (α : Cardinal) [Fact (ℵ₀ ≤ α)] :
    IsWCFSpace (CardinalLindelof D α) :=
  isWCFSpace_of_isPSpace (isPSpace_cardinalLindelof D α)

end Example310

/-! ### 2. Proposition 3.11: Single Non-Isolated Point Characterization -/

section Proposition311

/-- **Proposition 3.11**: Let $X$ be a topological space with a unique
non-isolated point $\sigma$ such that $\{\sigma\}$ is not a $G_\delta$-set. Then $X$ is a
$WCF$-space if and only if for any two disjoint cozero-sets in $X$, at least one of them is
clopen. -/
theorem isWCFSpace_iff_disjoint_cozero_isClopen_of_unique_nonIsolated
    {X : Type*} [TopologicalSpace X] {σ : X}
    (hiso : ∀ x : X, x ≠ σ → IsOpen ({x} : Set X))
    (hnot_Gδ : ¬ IsGδ ({σ} : Set X)) :
    IsWCFSpace X ↔
      ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
        B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → IsClopen A ∨ IsClopen B := by
  rw [isWCFSpace_iff]
  simp only [areSetSeparated_iff]
  constructor
  · intro hWCF A B hA hB hdisj
    by_cases hAcl : IsClopen A
    · exact Or.inl hAcl
    by_cases hBcl : IsClopen B
    · exact Or.inr hBcl
    exfalso
    have hAo : IsOpen A := by
      obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
      exact f.isClosed_zeroSet.isOpen_compl
    have hBo : IsOpen B := by
      obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
      exact g.isClosed_zeroSet.isOpen_compl
    have hσA : σ ∈ closure A := by
      by_contra hσA
      exact hAcl (isClopen_of_isOpen_of_notMem_closure hiso hAo hσA)
    have hσB : σ ∈ closure B := by
      by_contra hσB
      exact hBcl (isClopen_of_isOpen_of_notMem_closure hiso hBo hσB)
    obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hsub₁, hsub₂⟩ := hWCF hA hB hdisj
    obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
    obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
    have hσ₁ : σ ∈ f₁.zeroSet :=
      f₁.isClosed_zeroSet.closure_subset_iff.mpr (hsub₁.trans interior_subset) hσA
    have hσ₂ : σ ∈ f₂.zeroSet :=
      f₂.isClosed_zeroSet.closure_subset_iff.mpr (hsub₂.trans interior_subset) hσB
    have h12_mem : f₁.zeroSet ∩ f₂.zeroSet ∈ TopologicalSpace.zeroSets X :=
      TopologicalSpace.inter_mem_zeroSets
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₁, rfl⟩)
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f₂, rfl⟩)
    obtain ⟨h, hh⟩ := TopologicalSpace.mem_zeroSets_iff.mp h12_mem
    have h12_Gδ : IsGδ (f₁.zeroSet ∩ f₂.zeroSet) := hh ▸ h.isGδ_zeroSet
    have hne_sing : f₁.zeroSet ∩ f₂.zeroSet ≠ {σ} := fun hEq ↦ hnot_Gδ (hEq ▸ h12_Gδ)
    have hex_other : ∃ x ∈ f₁.zeroSet ∩ f₂.zeroSet, x ≠ σ := by
      by_contra hall
      push Not at hall
      apply hne_sing
      ext x
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ ⟨hσ₁, hσ₂⟩⟩
    rcases hex_other with ⟨x, ⟨hx₁, hx₂⟩, hxσ⟩
    have hx_int₁ : x ∈ interior f₁.zeroSet :=
      interior_maximal (Set.singleton_subset_iff.mpr hx₁) (hiso x hxσ) rfl
    have hx_int₂ : x ∈ interior f₂.zeroSet :=
      interior_maximal (Set.singleton_subset_iff.mpr hx₂) (hiso x hxσ) rfl
    exact Set.disjoint_left.mp hZdisj hx_int₁ hx_int₂
  · intro hcl A B hA hB hdisj
    rcases hcl hA hB hdisj with hAcl | hBcl
    · exact ⟨A, mem_zZeroSets_of_isClopen hAcl,
        Aᶜ, mem_zZeroSets_of_isClopen hAcl.compl, disjoint_compl_right,
        Subset.rfl, hdisj.subset_compl_left⟩
    · exact ⟨Bᶜ, mem_zZeroSets_of_isClopen hBcl.compl,
        B, mem_zZeroSets_of_isClopen hBcl, disjoint_compl_left,
        hdisj.subset_compl_right, Subset.rfl⟩

end Proposition311

/-! ### 3. Example 3.12: Dense Extension Spaces -/

section Example312

private lemma isOpen_singleton_ofPoint {Y : Type*} [TopologicalSpace Y] (y : Y) :
    IsOpen ({DenseExtension.ofPoint y} : Set (DenseExtension Y)) := by
  rw [isOpen_denseExtension_iff]
  intro hnone
  cases hnone

private lemma isOpen_insert_sigma_image {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (hVo : IsOpen V) (hVd : Dense V) :
    IsOpen (insert (DenseExtension.sigma : DenseExtension Y) (DenseExtension.ofPoint '' V)) := by
  rw [isOpen_denseExtension_iff]
  intro _
  have hpre : (DenseExtension.ofPoint ⁻¹'
      insert (DenseExtension.sigma : DenseExtension Y) (DenseExtension.ofPoint '' V)) = V := by
    ext y; simp
  rw [hpre, hVo.interior_eq]
  exact hVd

private lemma isClosed_singleton_ofPoint_of_dense_interior_compl {Y : Type*} [TopologicalSpace Y]
    (hdense : ∀ y : Y, Dense (interior ({y} : Set Y)ᶜ)) (y : Y) :
    IsClosed ({DenseExtension.ofPoint y} : Set (DenseExtension Y)) := by
  rw [← isOpen_compl_iff, isOpen_denseExtension_iff]
  intro _
  have hpre : (DenseExtension.ofPoint ⁻¹'
      ({DenseExtension.ofPoint y} : Set (DenseExtension Y))ᶜ) = ({y} : Set Y)ᶜ := by
    ext z; simp
  rw [hpre]
  exact hdense y

private lemma t35Space_denseExtension_of_dense_interior_compl (Y : Type*) [TopologicalSpace Y]
    (hdense : ∀ y : Y, Dense (interior ({y} : Set Y)ᶜ)) :
    T35Space (DenseExtension Y) := by
  have hT1 : T1Space (DenseExtension Y) := by
    refine ⟨fun x ↦ ?_⟩
    rcases x with ⟨_ | y⟩
    · rw [← isOpen_compl_iff, isOpen_denseExtension_iff]
      intro hnone
      exact False.elim (hnone rfl)
    · exact isClosed_singleton_ofPoint_of_dense_interior_compl hdense y
  have hCR : CompletelyRegularSpace (DenseExtension Y) := by
    classical
    refine ⟨fun x K hKc hxK ↦ ?_⟩
    have ⟨W, hWc, hxW, hWK⟩ :
        ∃ W : Set (DenseExtension Y), IsClopen W ∧ x ∈ W ∧ Disjoint W K := by
      rcases x with ⟨_ | y⟩
      · have hKo : IsOpen K := fun hsigma ↦ False.elim (hxK hsigma)
        exact ⟨Kᶜ, ⟨isClosed_compl_iff.mpr hKo, hKc.isOpen_compl⟩, hxK, disjoint_compl_left⟩
      · exact ⟨{DenseExtension.ofPoint y},
          ⟨isClosed_singleton_ofPoint_of_dense_interior_compl hdense y, isOpen_singleton_ofPoint y⟩,
          rfl, Set.disjoint_singleton_left.mpr hxK⟩
    exact ⟨_, continuous_indicator_unitInterval hWc,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hxW),
      fun z hzK ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (Set.disjoint_right.mp hWK hzK h)⟩
  exact ⟨⟩

/-- Characterization of complete regularity for `DenseExtension Y`: `DenseExtension Y` is
completely regular if and only if every point complement in $Y$ has dense interior. -/
theorem completelyRegularSpace_denseExtension_iff (Y : Type*) [TopologicalSpace Y] :
    CompletelyRegularSpace (DenseExtension Y) ↔ ∀ y : Y, Dense (interior ({y} : Set Y)ᶜ) := by
  refine ⟨fun hCR y ↦ ?_, fun hdense ↦
    (t35Space_denseExtension_of_dense_interior_compl Y hdense).toCompletelyRegularSpace⟩
  obtain ⟨hreg⟩ := hCR
  let K : Set (DenseExtension Y) := ({DenseExtension.ofPoint y} : Set (DenseExtension Y))ᶜ
  have hKc : IsClosed K := isClosed_compl_iff.mpr (isOpen_singleton_ofPoint y)
  have hyK : DenseExtension.ofPoint y ∉ K := by simp [K]
  obtain ⟨f, hf_cont, hf0, hf1⟩ := hreg (DenseExtension.ofPoint y) K hKc hyK
  have hσK : (DenseExtension.sigma : DenseExtension Y) ∈ K := by
    simp [K]
  have hfσ : f DenseExtension.sigma = 1 := hf1 hσK
  let W : Set (DenseExtension Y) := (fun z ↦ (f z : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ)
  have hWo : IsOpen W := isOpen_Ioi.preimage (continuous_subtype_val.comp hf_cont)
  have hσW : (DenseExtension.sigma : DenseExtension Y) ∈ W := by
    simp [W, hfσ]
    norm_num
  have hdW : Dense (interior (DenseExtension.ofPoint ⁻¹' W)) :=
    (isOpen_denseExtension_iff.mp hWo) hσW
  have hsub : DenseExtension.ofPoint ⁻¹' W ⊆ ({y} : Set Y)ᶜ := by
    intro z hz hzy
    subst hzy
    simp only [W, Set.mem_preimage, Set.mem_Ioi, hf0] at hz
    change (1 / 2 : ℝ) < (0 : ℝ) at hz
    linarith
  exact hdW.mono (interior_mono hsub)

/-- Counterexample showing that `CompletelyRegularSpace (DenseExtension Y)` does not hold for
arbitrary $T_1$ spaces $Y$ without assuming no isolated points (witnessed by discrete `Bool`). -/
theorem exists_t1Space_denseExtension_not_completelyRegularSpace :
    ¬ (∀ (Y : Type) [TopologicalSpace Y] [T1Space Y],
      CompletelyRegularSpace (DenseExtension Y)) := by
  intro hall
  let t : TopologicalSpace Bool := ⊥
  have hd : @DiscreteTopology Bool t := ⟨rfl⟩
  have ht1 : @T1Space Bool t := ⟨fun b ↦ @isClosed_discrete Bool t hd {b}⟩
  have hdense :=
    (@completelyRegularSpace_denseExtension_iff Bool t).mp (@hall Bool t ht1) true
  rw [@interior_eq_iff_isOpen Bool t _ |>.mpr (@isOpen_discrete Bool t hd _)] at hdense
  have hmem := (@dense_iff_inter_open Bool t _).mp hdense {true}
    (@isOpen_discrete Bool t hd _) ⟨true, rfl⟩
  rcases hmem with ⟨b, hb1, hb2⟩
  exact hb2 hb1

/-- Counterexample showing that `CompletelyRegularSpace (DenseExtension Y)` does not hold for
arbitrary topological spaces $Y$. -/
theorem exists_denseExtension_not_completelyRegularSpace :
    ¬ (∀ (Y : Type) [TopologicalSpace Y], CompletelyRegularSpace (DenseExtension Y)) :=
  fun hall ↦ exists_t1Space_denseExtension_not_completelyRegularSpace fun Y _ _ ↦ hall Y

/-- **Example 3.12 (part 1)**: If $Y$ is a $T_1$ space with no isolated points, then
`DenseExtension Y` is a $T_{3.5}$ space. -/
theorem t35Space_denseExtension (Y : Type*) [TopologicalSpace Y] [T1Space Y]
    (hno_iso : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) :
    T35Space (DenseExtension Y) :=
  t35Space_denseExtension_of_dense_interior_compl Y fun y ↦ by
    rw [isClosed_singleton.isOpen_compl.interior_eq]
    exact dense_compl_singleton_of_not_isOpen (hno_iso y)

/-- **Example 3.12 (part 1, via disjoint dense subsets)**: If $Y$ is a $T_1$ space containing two
disjoint dense subsets $A, B \subseteq Y$, then $Y$ has no isolated points and `DenseExtension Y`
is a $T_{3.5}$ space. -/
theorem t35Space_denseExtension_of_disjoint_dense (Y : Type*) [TopologicalSpace Y] [T1Space Y]
    {A B : Set Y} (hA : Dense A) (hB : Dense B) (hAB : Disjoint A B) :
    T35Space (DenseExtension Y) :=
  t35Space_denseExtension Y (not_isOpen_singleton_of_disjoint_dense hA hB hAB)

/-- **Example 3.12 (part 2)**: If every countable intersection of dense open subsets of $Y$ is
nonempty, then the distinguished point $\sigma$ of `DenseExtension Y` is neither isolated nor a
$G_\delta$-point. -/
theorem not_isGδ_denseExtension_sigma (Y : Type*) [TopologicalSpace Y]
    (hbaire : ∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) →
      (⋂ n, U n).Nonempty) :
    ¬ IsOpen ({(DenseExtension.sigma : DenseExtension Y)} : Set (DenseExtension Y)) ∧
      ¬ IsGδ ({(DenseExtension.sigma : DenseExtension Y)} : Set (DenseExtension Y)) := by
  have hnot_Gδ : ¬ IsGδ ({(DenseExtension.sigma : DenseExtension Y)} : Set (DenseExtension Y)) := by
    intro hG
    rw [isGδ_iff_eq_iInter_nat] at hG
    rcases hG with ⟨U, hUo, hEq⟩
    have hV_open : ∀ n : ℕ, IsOpen (interior (DenseExtension.ofPoint ⁻¹' U n)) :=
      fun _ ↦ isOpen_interior
    have hV_dense : ∀ n : ℕ, Dense (interior (DenseExtension.ofPoint ⁻¹' U n)) := by
      intro n
      refine (isOpen_denseExtension_iff.mp (hUo n)) ?_
      have hmem : (DenseExtension.sigma : DenseExtension Y) ∈ ⋂ m, U m := hEq ▸ rfl
      exact Set.mem_iInter.mp hmem n
    rcases hbaire _ hV_open hV_dense with ⟨y, hy⟩
    have hyU : DenseExtension.ofPoint y ∈ ⋂ n, U n := by
      rw [Set.mem_iInter] at hy ⊢
      intro n
      have hyn : y ∈ DenseExtension.ofPoint ⁻¹' U n := interior_subset (hy n)
      exact hyn
    rw [← hEq] at hyU
    cases hyU
  exact ⟨fun hopen ↦ hnot_Gδ hopen.isGδ, hnot_Gδ⟩

private lemma not_isWCFSpace_denseExtension_of_dense_interior_compl (Y : Type*)
    [TopologicalSpace Y] (hdense : ∀ y : Y, Dense (interior ({y} : Set Y)ᶜ))
    (hbaire : ∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) →
      (⋂ n, U n).Nonempty)
    {A B : Set Y} (hA_cnt : A.Countable) (hA_dense : Dense A)
    (hB_cnt : B.Countable) (hB_dense : Dense B) (hAB_disj : Disjoint A B) :
    ¬ IsWCFSpace (DenseExtension Y) := by
  obtain ⟨y₀, _⟩ := hbaire (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ) (fun _ ↦ dense_univ)
  have hY_ne : Nonempty Y := ⟨y₀⟩
  obtain ⟨_, hnot_Gδ⟩ := not_isGδ_denseExtension_sigma Y hbaire
  rw [isWCFSpace_iff_disjoint_cozero_isClopen_of_unique_nonIsolated
    (fun x hx ↦ by
      rcases x with ⟨_ | y⟩
      · exact False.elim (hx rfl)
      · exact isOpen_singleton_ofPoint y)
    hnot_Gδ]
  intro hcl
  let A' : Set (DenseExtension Y) := DenseExtension.ofPoint '' A
  let B' : Set (DenseExtension Y) := DenseExtension.ofPoint '' B
  have hcoz_of_cnt : ∀ S : Set Y, S.Countable →
      (DenseExtension.ofPoint '' S) ∈ TopologicalSpace.cozeroSets (DenseExtension Y) := by
    intro S hS_cnt
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simpa using TopologicalSpace.mem_cozeroSets_of_isClopen isClopen_empty
    · obtain ⟨f, hf_surj⟩ := hS_cnt.exists_surjective ⟨s₀, hs₀⟩
      have heq : (DenseExtension.ofPoint '' S : Set (DenseExtension Y)) =
          ⋃ n : ℕ, ({DenseExtension.ofPoint (f n).1} : Set (DenseExtension Y)) := by
        ext x
        simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, hyS, rfl⟩
          obtain ⟨n, hn⟩ := hf_surj ⟨y, hyS⟩
          exact ⟨n, congrArg (fun s : S ↦ DenseExtension.ofPoint s.1) hn.symm⟩
        · rintro ⟨n, rfl⟩
          exact ⟨(f n).1, (f n).2, rfl⟩
      rw [heq]
      refine TopologicalSpace.iUnion_mem_cozeroSets fun n ↦
        TopologicalSpace.mem_cozeroSets_of_isClopen ?_
      exact ⟨isClosed_singleton_ofPoint_of_dense_interior_compl hdense (f n).1,
        isOpen_singleton_ofPoint (f n).1⟩
  have hA'_coz : A' ∈ TopologicalSpace.cozeroSets (DenseExtension Y) := hcoz_of_cnt A hA_cnt
  have hB'_coz : B' ∈ TopologicalSpace.cozeroSets (DenseExtension Y) := hcoz_of_cnt B hB_cnt
  have hA'B'_disj : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    have hab : a = b := (DenseExtension.ofPoint_inj.mp hEq).symm
    exact Set.disjoint_left.mp hAB_disj ha (hab ▸ hb)
  have hσ_mem_closure : ∀ S : Set Y, Dense S →
      (DenseExtension.sigma : DenseExtension Y) ∈ closure (DenseExtension.ofPoint '' S) := by
    intro S hS_dense
    rw [mem_closure_iff]
    intro W hWo hσW
    have hd : Dense (interior (DenseExtension.ofPoint ⁻¹' W)) :=
      (isOpen_denseExtension_iff.mp hWo) hσW
    obtain ⟨y, hyW, hyS⟩ := dense_iff_inter_open.mp hS_dense
      (interior (DenseExtension.ofPoint ⁻¹' W)) isOpen_interior hd.nonempty
    have hyW' : y ∈ DenseExtension.ofPoint ⁻¹' W := interior_subset hyW
    exact ⟨DenseExtension.ofPoint y, hyW', ⟨y, hyS, rfl⟩⟩
  have hσ_A' : (DenseExtension.sigma : DenseExtension Y) ∈ closure A' :=
    hσ_mem_closure A hA_dense
  have hσ_B' : (DenseExtension.sigma : DenseExtension Y) ∈ closure B' :=
    hσ_mem_closure B hB_dense
  rcases hcl hA'_coz hB'_coz hA'B'_disj with hA'cl | hB'cl
  · have hσ_in : (DenseExtension.sigma : DenseExtension Y) ∈ A' :=
      hA'cl.isClosed.closure_subset_iff.mpr Subset.rfl hσ_A'
    rcases hσ_in with ⟨y, _, hEq⟩
    cases hEq
  · have hσ_in : (DenseExtension.sigma : DenseExtension Y) ∈ B' :=
      hB'cl.isClosed.closure_subset_iff.mpr Subset.rfl hσ_B'
    rcases hσ_in with ⟨y, _, hEq⟩
    cases hEq

/-- Counterexample showing that `[T1Space Y]` cannot be omitted from
`not_isWCFSpace_denseExtension`: on `Bool` equipped with the indiscrete topology, every countable
intersection of dense open sets is nonempty and `{true}` and `{false}` are disjoint countable
dense subsets, yet every continuous real-valued function on `DenseExtension Bool` is constant, so
`DenseExtension Bool` is a $WCF$-space. -/
theorem exists_nonT1_denseExtension_isWCFSpace :
    ¬ (∀ (Y : Type) [TopologicalSpace Y],
      (∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → (⋂ n, U n).Nonempty) →
      ∀ {A B : Set Y}, A.Countable → Dense A → B.Countable → Dense B → Disjoint A B →
        ¬ IsWCFSpace (DenseExtension Y)) := by
  intro hall
  let t : TopologicalSpace Bool :=
    { IsOpen := fun S ↦ S = ∅ ∨ S = Set.univ
      isOpen_univ := Or.inr rfl
      isOpen_inter := fun s t hs ht ↦ by
        rcases hs with rfl | rfl
        · exact Or.inl (Set.empty_inter _)
        · rcases ht with rfl | rfl
          · exact Or.inl (Set.inter_empty _)
          · exact Or.inr (Set.univ_inter _)
      isOpen_sUnion := fun S hS ↦ by
        by_cases h : Set.univ ∈ S
        · exact Or.inr (Set.eq_univ_iff_forall.mpr fun b ↦ ⟨Set.univ, h, Set.mem_univ b⟩)
        · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun b ⟨s, hs, hbs⟩ ↦ ?_)
          rcases hS s hs with rfl | rfl
          · exact hbs
          · exact h hs }
  have hisOpen_iff : ∀ S : Set Bool, @IsOpen Bool t S ↔ S = ∅ ∨ S = Set.univ := fun _ ↦ Iff.rfl
  have hnot_dense_empty : ¬ @Dense Bool t ∅ := by
    intro hd
    have hcl : @IsClosed Bool t ∅ := ⟨Or.inr Set.compl_empty⟩
    have hmem : true ∈ @closure Bool t ∅ := hd true
    rw [@IsClosed.closure_eq Bool t ∅ hcl] at hmem
    exact hmem
  have hd_eq_univ : ∀ S : Set Bool, @IsOpen Bool t S → @Dense Bool t S → S = Set.univ := by
    intro S hSo hSd
    rcases (hisOpen_iff S).mp hSo with rfl | rfl
    · exact False.elim (hnot_dense_empty hSd)
    · rfl
  have hbaire : ∀ U : ℕ → Set Bool, (∀ n, @IsOpen Bool t (U n)) → (∀ n, @Dense Bool t (U n)) →
      (⋂ n, U n).Nonempty := by
    intro U hUo hUd
    refine ⟨true, Set.mem_iInter.mpr fun n ↦ ?_⟩
    rw [hd_eq_univ (U n) (hUo n) (hUd n)]
    exact Set.mem_univ true
  have hdense_of_ne : ∀ S : Set Bool, S.Nonempty → @Dense Bool t S := by
    intro S ⟨b, hb⟩
    rw [@dense_iff_inter_open Bool t S]
    intro V hVo ⟨v, hv⟩
    have hVne : V ≠ ∅ := fun h ↦ by rw [h] at hv; exact hv
    rcases (hisOpen_iff V).mp hVo with h | rfl
    · exact False.elim (hVne h)
    · exact ⟨b, Set.mem_univ b, hb⟩
  have hnot_wcf :
      ¬ @IsWCFSpace (DenseExtension Bool) (@instTopologicalSpaceDenseExtension Bool t) :=
    @hall Bool t hbaire {true} {false} (Set.countable_singleton true)
      (hdense_of_ne {true} ⟨true, rfl⟩) (Set.countable_singleton false)
      (hdense_of_ne {false} ⟨false, rfl⟩)
      (Set.disjoint_singleton.mpr (by decide : (true : Bool) ≠ false))
  apply hnot_wcf
  let td : TopologicalSpace (DenseExtension Bool) := @instTopologicalSpaceDenseExtension Bool t
  rw [@isWCFSpace_iff (DenseExtension Bool) td]
  have hopen_sigma : ∀ W : Set (DenseExtension Bool),
      @IsOpen (DenseExtension Bool) td W → DenseExtension.sigma ∈ W → W = Set.univ := by
    intro W hWo hσW
    have hd : @Dense Bool t (@interior Bool t (DenseExtension.ofPoint ⁻¹' W)) :=
      ((@isOpen_denseExtension_iff Bool t W).mp hWo) hσW
    have hinter : @interior Bool t (DenseExtension.ofPoint ⁻¹' W) = Set.univ :=
      hd_eq_univ _ (@isOpen_interior Bool t _) hd
    ext x
    simp only [Set.mem_univ, iff_true]
    rcases x with ⟨_ | b⟩
    · exact hσW
    · have hb : b ∈ @interior Bool t (DenseExtension.ofPoint ⁻¹' W) := hinter ▸ Set.mem_univ b
      exact @interior_subset Bool t _ _ hb
  have hconst : ∀ f : @ContinuousMap (DenseExtension Bool) ℝ td _,
      ∀ x, f x = f DenseExtension.sigma := by
    intro f x
    by_contra hne
    let V : Set ℝ := ({f x} : Set ℝ)ᶜ
    have hVo : IsOpen V := isClosed_singleton.isOpen_compl
    have hfσ : f DenseExtension.sigma ∈ V := by simp [V, Ne.symm hne]
    have hpre : f ⁻¹' V = Set.univ :=
      hopen_sigma _ (@Continuous.isOpen_preimage (DenseExtension Bool) ℝ td _ f f.continuous V hVo)
        hfσ
    have hx : x ∈ f ⁻¹' V := hpre ▸ Set.mem_univ x
    exact hx rfl
  have hcoz_cases : ∀ C : Set (DenseExtension Bool),
      C ∈ @TopologicalSpace.cozeroSets (DenseExtension Bool) td → C = ∅ ∨ C = Set.univ := by
    intro C hC
    obtain ⟨f, rfl⟩ := (@TopologicalSpace.mem_cozeroSets_iff (DenseExtension Bool) td C).mp hC
    by_cases hf0 : f DenseExtension.sigma = 0
    · left
      ext x
      simp [hconst f x, hf0]
    · right
      ext x
      simp [hconst f x, hf0]
  intro C D hC hD hCD
  rw [@areSetSeparated_iff (DenseExtension Bool)]
  rcases hcoz_cases C hC with rfl | rfl
  · exact ⟨∅, (@mem_zZeroSets_iff (DenseExtension Bool) td ∅).mpr
        (@empty_isZZeroSet (DenseExtension Bool) td),
      Set.univ, (@mem_zZeroSets_iff (DenseExtension Bool) td Set.univ).mpr
        (@univ_isZZeroSet (DenseExtension Bool) td),
      empty_disjoint _, Subset.rfl, Set.subset_univ D⟩
  · have hD_empty : D = ∅ := Set.univ_disjoint.mp hCD
    subst hD_empty
    exact ⟨Set.univ, (@mem_zZeroSets_iff (DenseExtension Bool) td Set.univ).mpr
        (@univ_isZZeroSet (DenseExtension Bool) td),
      ∅, (@mem_zZeroSets_iff (DenseExtension Bool) td ∅).mpr
        (@empty_isZZeroSet (DenseExtension Bool) td),
      disjoint_empty _, Subset.rfl, Subset.rfl⟩

/-- **Example 3.12 (part 3)**: If $Y$ is a $T_1$ space in which every countable intersection of
dense open subsets is nonempty, and $A, B \subseteq Y$ are two disjoint countable dense subsets,
then `DenseExtension Y` is not a $WCF$-space. -/
theorem not_isWCFSpace_denseExtension (Y : Type*) [TopologicalSpace Y] [T1Space Y]
    (hbaire : ∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) →
      (⋂ n, U n).Nonempty)
    {A B : Set Y} (hA_cnt : A.Countable) (hA_dense : Dense A)
    (hB_cnt : B.Countable) (hB_dense : Dense B) (hAB_disj : Disjoint A B) :
    ¬ IsWCFSpace (DenseExtension Y) :=
  not_isWCFSpace_denseExtension_of_dense_interior_compl Y
    (fun y ↦ by
      rw [isClosed_singleton.isOpen_compl.interior_eq]
      exact dense_compl_singleton_of_not_isOpen
        (not_isOpen_singleton_of_disjoint_dense hA_dense hB_dense hAB_disj y))
    hbaire hA_cnt hA_dense hB_cnt hB_dense hAB_disj

/-- **Example 3.12 (concrete instantiation on $Y = \mathbb{R}$)**: Adjoining a non-isolated point
$\sigma$ to $\mathbb{R}$ via dense open neighborhoods yields a $T_{3.5}$ space that is neither
compact nor a $WCF$-space. -/
theorem denseExtension_real_not_compact_not_isWCFSpace :
    T35Space (DenseExtension ℝ) ∧
      ¬ CompactSpace (DenseExtension ℝ) ∧ ¬ IsWCFSpace (DenseExtension ℝ) := by
  let A : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
  let B : Set ℝ := Set.range (fun q : ℚ ↦ (q : ℝ) + Real.sqrt 2)
  have hA_cnt : A.Countable := Set.countable_range _
  have hB_cnt : B.Countable := Set.countable_range _
  have hA_dense : Dense A := Rat.denseRange_cast
  have hB_dense : Dense B := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hpre_open : IsOpen ((fun x : ℝ ↦ x + Real.sqrt 2) ⁻¹' U) :=
      hUo.preimage (continuous_id.add continuous_const)
    have hpre_ne : ((fun x : ℝ ↦ x + Real.sqrt 2) ⁻¹' U).Nonempty := by
      rcases hUne with ⟨x, hxU⟩
      exact ⟨x - Real.sqrt 2, by simpa using hxU⟩
    obtain ⟨y, hy_pre, ⟨q, rfl⟩⟩ :=
      dense_iff_inter_open.mp Rat.denseRange_cast _ hpre_open hpre_ne
    exact ⟨(q : ℝ) + Real.sqrt 2, hy_pre, ⟨q, rfl⟩⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    have hsqrt : Real.sqrt 2 = ((q₁ - q₂ : ℚ) : ℝ) := by
      push_cast
      linarith
    exact irrational_sqrt_two ⟨q₁ - q₂, hsqrt.symm⟩
  have hnot_comp : ¬ CompactSpace (DenseExtension ℝ) := by
    intro hcomp
    let S : ℕ → Set ℝ := fun n ↦ Set.range (fun m : ℕ ↦ ((n + m : ℕ) : ℝ))
    have hS_closed : ∀ n : ℕ, IsClosed (S n) := by
      intro n
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      by_cases hx_lt : x < (n : ℝ)
      · refine ⟨(n : ℝ) - x, sub_pos.mpr hx_lt, fun y hy ⟨m, hm⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hnm : (n : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n m
        linarith
      · push Not at hx_lt
        let k : ℕ := ⌊x⌋₊
        have hkx : (k : ℝ) ≤ x := Nat.floor_le ((Nat.cast_nonneg n).trans hx_lt)
        have hxk1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
        have hx_ne_k : x ≠ (k : ℝ) := fun hxk ↦ by
          have hnk : n ≤ k := by exact_mod_cast (hxk ▸ hx_lt)
          refine hx ⟨k - n, ?_⟩
          dsimp only
          rw [Nat.add_sub_of_le hnk, hxk]
        have hpos1 : 0 < x - (k : ℝ) := sub_pos.mpr (lt_of_le_of_ne hkx hx_ne_k.symm)
        have hpos2 : 0 < (k : ℝ) + 1 - x := sub_pos.mpr hxk1
        refine ⟨min (x - (k : ℝ)) ((k : ℝ) + 1 - x), lt_min hpos1 hpos2, fun y hy ⟨m, hm⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        dsimp only at hm
        have hmin1 : min (x - (k : ℝ)) ((k : ℝ) + 1 - x) ≤ x - (k : ℝ) := min_le_left _ _
        have hmin2 : min (x - (k : ℝ)) ((k : ℝ) + 1 - x) ≤ (k : ℝ) + 1 - x := min_le_right _ _
        have hy_lo : (k : ℝ) < y := by linarith [hy.1]
        have hy_hi : y < (k : ℝ) + 1 := by linarith [hy.2]
        have hk_lt : k < n + m := by exact_mod_cast (hm ▸ hy_lo)
        have hnm_lt : n + m < k + 1 := by exact_mod_cast (hm ▸ hy_hi)
        omega
    have hS_dense : ∀ n : ℕ, Dense (S n)ᶜ := by
      intro n
      rw [Metric.dense_iff]
      intro x r hr
      let δ : ℝ := min (r / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
      have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      by_cases h1 : x + δ ∉ S n
      · refine ⟨x + δ, ?_, h1⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact hδ_lt
      · push Not at h1
        rcases h1 with ⟨m₁, hm₁⟩
        dsimp only at hm₁
        refine ⟨x - δ, ?_, fun ⟨m₂, hm₂⟩ ↦ ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
          exact hδ_lt
        · dsimp only at hm₂
          have hm_lt : ((n + m₂ : ℕ) : ℝ) < ((n + m₁ : ℕ) : ℝ) := by linarith
          have hm_nat : n + m₂ + 1 ≤ n + m₁ := by exact_mod_cast hm_lt
          have hge1 : ((n + m₂ + 1 : ℕ) : ℝ) ≤ ((n + m₁ : ℕ) : ℝ) := by exact_mod_cast hm_nat
          push_cast at hm₁ hm₂ hge1
          linarith
    let U : ℕ → Set (DenseExtension ℝ) := fun n ↦
      insert DenseExtension.sigma (DenseExtension.ofPoint '' (S n)ᶜ)
    have hUo : ∀ n, IsOpen (U n) := fun n ↦
      isOpen_insert_sigma_image (hS_closed n).isOpen_compl (hS_dense n)
    have hcover : (Set.univ : Set (DenseExtension ℝ)) ⊆ ⋃ n : ℕ, U n := by
      intro x _
      rcases x with ⟨_ | y⟩
      · exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
      · rw [Set.mem_iUnion]
        by_cases hy0 : y < 0
        · refine ⟨0, Or.inr ⟨y, fun ⟨m, hm⟩ ↦ ?_, rfl⟩⟩
          dsimp only at hm
          have hm0 : (0 : ℝ) ≤ ((0 + m : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        · push Not at hy0
          let k : ℕ := ⌊y⌋₊
          refine ⟨k + 1, Or.inr ⟨y, fun ⟨m, hm⟩ ↦ ?_, rfl⟩⟩
          dsimp only at hm
          have hy_lt : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + m : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_right (k + 1) m
          push_cast at hm hkm
          linarith
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
    let m : ℕ := s.sup id + 1
    have hmem : DenseExtension.ofPoint (m : ℝ) ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ _)
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [Set.mem_iUnion] at hi
    rcases hi with ⟨his, hUi⟩
    rcases hUi with hnone | ⟨y, hy_compl, hy_eq⟩
    · cases hnone
    · have hy_val : y = (m : ℝ) := DenseExtension.ofPoint_inj.mp hy_eq
      have hi_le : i ≤ s.sup id := Finset.le_sup (f := id) his
      refine hy_compl ⟨m - i, ?_⟩
      dsimp only
      rw [Nat.add_sub_of_le (hi_le.trans (Nat.le_succ _)), hy_val]
  have hbaire : ∀ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) →
      (⋂ n, U n).Nonempty :=
    fun U hUo hUd ↦ (BaireSpace.baire_property U hUo hUd).nonempty
  exact ⟨t35Space_denseExtension_of_disjoint_dense ℝ hA_dense hB_dense hAB_disj, hnot_comp,
    not_isWCFSpace_denseExtension ℝ hbaire hA_cnt hA_dense hB_cnt hB_dense hAB_disj⟩

end Example312

end Papers.arxiv_2509_07830
