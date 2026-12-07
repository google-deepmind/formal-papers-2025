module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00922.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Clique Partition Restrictions, Prepending, Cut Bounds, and `P₃` Benchmarks

Vertex-removal restriction `Y - C`, clique prepending `cons`, cut-boundary inequalities, and
concrete `pathGraph 3` benchmarks for Galesi, Huynh, Patey, and Ranjbar (`arXiv:2505.00922v2`,
Sections 2, 3, 5, 6, and Appendix A).

## Main declarations

* `Papers.arxiv_2505_00922.CliquePartition.restrictParts`,
  `Papers.arxiv_2505_00922.CliquePartition.restrictedEdgeCount`,
  `Papers.arxiv_2505_00922.CliquePartition.induceCompl`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeCount_induceCompl`:
  restriction `P - C` of a clique partition to the complement of a vertex set `C`.
* `Papers.arxiv_2505_00922.CliquePartition.cons`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeCount_cons`,
  `Papers.arxiv_2505_00922.CliquePartition.deletedEdgeCount_cons`:
  prepending a nonempty clique `X` to a clique partition of `G - X`.
* `Papers.arxiv_2505_00922.CliquePartition.sum_card_inter`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeCount_eq_edgeCount_induceCompl_add`,
  `Papers.arxiv_2505_00922.CliquePartition.sum_card_inter_mul_sdiff_le_cutSize`,
  `Papers.arxiv_2505_00922.CliquePartition.cutEdges_subset_deletedEdges`,
  `Papers.arxiv_2505_00922.CliquePartition.isClusterGraph_of_deletedEdgeCount_eq_zero`:
  edge decomposition and cut-boundary bounds for clique partitions.
* `Papers.arxiv_2505_00922.not_isClusterGraph_pathGraph_three`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_pathGraph_three`,
  `Papers.arxiv_2505_00922.optClusterDeletionEdges_pathGraph_three`:
  concrete `P₃` benchmark verifications.

## Source correspondence

* Section 6 (`\mathcal{Y} - C`): `CliquePartition.restrictParts`,
  `CliquePartition.restrictedEdgeCount`, `CliquePartition.induceCompl`, `CliquePartition.cons`.
* Appendix A (cut-boundary decomposition): `CliquePartition.deletedEdgeCount_cons`,
  `CliquePartition.edgeCount_eq_edgeCount_induceCompl_add`,
  `CliquePartition.sum_card_inter_mul_sdiff_le_cutSize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

/-! ### Restriction `P - C` and prepending `CliquePartition.cons` -/

section RestrictionAndCons

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace CliquePartition

/-- The nonempty sets of the form `Y \ C` for `Y ∈ P.parts`, forming the parts of the
restriction `P - C`. -/
def restrictParts (P : CliquePartition G) (C : Finset V) : Finset (Finset V) :=
  (P.parts.image (· \ C)).filter Finset.Nonempty

/-- Definitional expansion of `CliquePartition.restrictParts`. -/
lemma restrictParts_def (P : CliquePartition G) (C : Finset V) :
    P.restrictParts C = (P.parts.image (· \ C)).filter Finset.Nonempty :=
  rfl

/-- Membership characterization for `P.restrictParts C`. -/
theorem mem_restrictParts_iff (P : CliquePartition G) (C X : Finset V) :
    X ∈ P.restrictParts C ↔ X.Nonempty ∧ ∃ Y ∈ P.parts, Y \ C = X := by
  simp only [restrictParts_def, Finset.mem_filter, Finset.mem_image]
  exact and_comm

/-- The number of internal edges in the restricted clique partition `P - C`. -/
def restrictedEdgeCount (P : CliquePartition G) (C : Finset V) : ℕ :=
  ∑ Y ∈ P.parts, (Y \ C).card.choose 2

/-- Definitional expansion of `CliquePartition.restrictedEdgeCount`. -/
lemma restrictedEdgeCount_def (P : CliquePartition G) (C : Finset V) :
    P.restrictedEdgeCount C = ∑ Y ∈ P.parts, (Y \ C).card.choose 2 :=
  rfl

/-- Summing `X.card.choose 2` over `P.restrictParts C` yields `P.restrictedEdgeCount C`. -/
theorem sum_choose_two_restrictParts (P : CliquePartition G) (C : Finset V) :
    ∑ X ∈ P.restrictParts C, X.card.choose 2 = P.restrictedEdgeCount C := by
  let S := P.parts.filter (fun Y ↦ (Y \ C).Nonempty)
  have himg : P.restrictParts C = S.image (· \ C) := by
    ext X
    rw [mem_restrictParts_iff, Finset.mem_image]
    refine ⟨fun ⟨hXne, Y, hYP, hYX⟩ ↦ ⟨Y, Finset.mem_filter.mpr ⟨hYP, hYX ▸ hXne⟩, hYX⟩,
      fun ⟨Y, hYS, hYX⟩ ↦ ⟨hYX ▸ (Finset.mem_filter.mp hYS).2, Y,
        (Finset.mem_filter.mp hYS).1, hYX⟩⟩
  have hinj : Set.InjOn (· \ C) S := by
    intro Y₁ h₁ Y₂ h₂ hEq
    dsimp only at hEq
    obtain ⟨hY₁, hne₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨v, hv⟩ := hne₁
    have hv₁ : v ∈ Y₁ := (Finset.mem_sdiff.mp hv).1
    have hv₂ : v ∈ Y₂ := (Finset.mem_sdiff.mp (hEq ▸ hv)).1
    by_contra hne
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hY₁ (Finset.mem_filter.mp h₂).1 hne)
      hv₁ hv₂
  rw [himg, Finset.sum_image hinj, restrictedEdgeCount_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun Y hYP hnot ↦ ?_
  have hemp : Y \ C = ∅ := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hYP, Finset.nonempty_iff_ne_empty.mpr hne⟩)
  simp [hemp]

/-- The restriction `P - C` realized as a clique partition of the induced subgraph
`G.induce {v : V | v ∉ C}`. -/
def induceCompl (P : CliquePartition G) (C : Finset V) :
    CliquePartition (G.induce {v : V | v ∉ C}) where
  parts := (P.restrictParts C).image (fun X ↦ X.subtype (· ∉ C))
  nonempty Z hZ := by
    obtain ⟨X, hXR, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨hXne, Y, _, rfl⟩ := (P.mem_restrictParts_iff C X).mp hXR
    obtain ⟨v, hv⟩ := hXne
    exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_subtype.mpr hv⟩
  pairwiseDisjoint := by
    intro Z₁ h₁ Z₂ h₂ hne
    obtain ⟨X₁, hX₁R, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨X₂, hX₂R, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨_, Y₁, hY₁, rfl⟩ := (P.mem_restrictParts_iff C X₁).mp hX₁R
    obtain ⟨_, Y₂, hY₂, rfl⟩ := (P.mem_restrictParts_iff C X₂).mp hX₂R
    refine Finset.disjoint_left.mpr fun ⟨v, hv⟩ hv₁ hv₂ ↦ hne ?_
    dsimp only [id_eq] at hv₁ hv₂
    rw [Finset.mem_subtype] at hv₁ hv₂
    have hYeq : Y₁ = Y₂ := by
      by_contra hYne
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hY₁ hY₂ hYne)
        (Finset.mem_sdiff.mp hv₁).1 (Finset.mem_sdiff.mp hv₂).1
    rw [hYeq]
  biUnion_eq_univ := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, iff_true]
    have hv' : v ∈ P.parts.biUnion id := by
      rw [P.biUnion_eq_univ]
      exact Finset.mem_univ v
    obtain ⟨Y, hYP, hvY⟩ := Finset.mem_biUnion.mp hv'
    have hvYC : v ∈ Y \ C := Finset.mem_sdiff.mpr ⟨hvY, hv⟩
    exact Finset.mem_biUnion.mpr ⟨(Y \ C).subtype (· ∉ C),
      Finset.mem_image_of_mem _ ((P.mem_restrictParts_iff C (Y \ C)).mpr ⟨⟨v, hvYC⟩, Y, hYP, rfl⟩),
      Finset.mem_subtype.mpr hvYC⟩
  isClique Z hZ := by
    obtain ⟨X, hXR, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨_, Y, hYP, rfl⟩ := (P.mem_restrictParts_iff C X).mp hXR
    intro ⟨u, hu⟩ huZ ⟨v, hv⟩ hvZ hne
    rw [Finset.mem_coe, Finset.mem_subtype] at huZ hvZ
    exact P.isClique hYP (Finset.mem_sdiff.mp huZ).1 (Finset.mem_sdiff.mp hvZ).1
      (fun heq ↦ hne (Subtype.ext heq))

/-- Membership characterization for `(P.induceCompl C).parts`. -/
theorem mem_induceCompl_parts_iff (P : CliquePartition G) (C : Finset V)
    (Z : Finset {v : V | v ∉ C}) :
    Z ∈ (P.induceCompl C).parts ↔
      Z.Nonempty ∧ ∃ Y ∈ P.parts, (Y \ C).subtype (· ∉ C) = Z := by
  dsimp only [induceCompl]
  simp only [Finset.mem_image, mem_restrictParts_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, ⟨hXne, Y, hYP, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hXne
    exact ⟨⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_subtype.mpr hv⟩, Y, hYP, rfl⟩
  · rintro ⟨hZne, Y, hYP, rfl⟩
    obtain ⟨⟨v, hv⟩, hvY⟩ := hZne
    exact ⟨Y \ C, ⟨⟨v, Finset.mem_subtype.mp hvY⟩, Y, hYP, rfl⟩, rfl⟩

/-- The internal edge count of `P.induceCompl C` equals `P.restrictedEdgeCount C`. -/
theorem edgeCount_induceCompl (P : CliquePartition G) (C : Finset V) :
    (P.induceCompl C).edgeCount = P.restrictedEdgeCount C := by
  rw [edgeCount_def]
  dsimp only [induceCompl]
  have hinj : Set.InjOn (fun X : Finset V ↦ X.subtype (· ∉ C)) (P.restrictParts C) := by
    intro X₁ h₁ X₂ h₂ hEq
    dsimp only at hEq
    obtain ⟨_, Y₁, _, rfl⟩ := (P.mem_restrictParts_iff C X₁).mp h₁
    obtain ⟨_, Y₂, _, rfl⟩ := (P.mem_restrictParts_iff C X₂).mp h₂
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hv' : (⟨v, (Finset.mem_sdiff.mp hv).2⟩ : {v : V | v ∉ C}) ∈
          (Y₁ \ C).subtype (· ∉ C) := Finset.mem_subtype.mpr hv
      rw [hEq, Finset.mem_subtype] at hv'
      exact hv'
    · have hv' : (⟨v, (Finset.mem_sdiff.mp hv).2⟩ : {v : V | v ∉ C}) ∈
          (Y₂ \ C).subtype (· ∉ C) := Finset.mem_subtype.mpr hv
      rw [← hEq, Finset.mem_subtype] at hv'
      exact hv'
  rw [Finset.sum_image (f := fun Z : Finset {v : V | v ∉ C} ↦ Z.card.choose 2) hinj,
    ← P.sum_choose_two_restrictParts C]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  obtain ⟨_, Y, _, rfl⟩ := (P.mem_restrictParts_iff C X).mp hX
  have hmap : ((Y \ C).subtype (· ∉ C)).map (Embedding.subtype _) = Y \ C :=
    Finset.subtype_map_of_mem fun v hv ↦ (Finset.mem_sdiff.mp hv).2
  have hcard : ((Y \ C).subtype (· ∉ C)).card = (Y \ C).card := by
    conv_rhs => rw [← hmap, Finset.card_map]
  rw [hcard]

/-- The restricted edge count `P.restrictedEdgeCount C` is bounded above by
`optCliquePartitionEdges (G.induce {v : V | v ∉ C})`. -/
theorem restrictedEdgeCount_le_optCliquePartitionEdges_induce (P : CliquePartition G)
    (C : Finset V) :
    P.restrictedEdgeCount C ≤ optCliquePartitionEdges (G.induce {v : V | v ∉ C}) := by
  rw [← P.edgeCount_induceCompl C]
  exact (P.induceCompl C).edgeCount_le_optCliquePartitionEdges

/-- Prepending a nonempty clique `X` to a clique partition `P'` of `G.induce {v : V | v ∉ X}`
produces a clique partition of `G`. -/
def cons {X : Finset V} (hX : G.IsClique (X : Set V)) (hXne : X.Nonempty)
    (P' : CliquePartition (G.induce {v : V | v ∉ X})) : CliquePartition G where
  parts := insert X (P'.parts.image (Finset.map (Embedding.subtype _)))
  nonempty Y hY := by
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact hXne
    · obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hY'
      exact (P'.nonempty hZ).map
  pairwiseDisjoint := by
    have hdisj_img : ∀ Z ∈ P'.parts, Disjoint X (Z.map (Embedding.subtype _)) := fun Z _ ↦
      Finset.disjoint_left.mpr fun v hvX hvZ ↦
        Finset.property_of_mem_map_subtype Z hvZ hvX
    rw [Finset.coe_insert]
    refine Set.PairwiseDisjoint.insert ?_ fun Y hY _ ↦ ?_
    · intro Y₁ h₁ Y₂ h₂ hne
      obtain ⟨Z₁, hZ₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨Z₂, hZ₂, rfl⟩ := Finset.mem_image.mp h₂
      exact (Finset.disjoint_map _).mpr
        (P'.pairwiseDisjoint hZ₁ hZ₂ (fun hEq ↦ hne (by rw [hEq])))
    · obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hY
      exact hdisj_img Z hZ
  biUnion_eq_univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_cases hv : v ∈ X
    · exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_insert_self _ _, hv⟩
    · have hv' : (⟨v, hv⟩ : {v : V | v ∉ X}) ∈ P'.parts.biUnion id := by
        rw [P'.biUnion_eq_univ]
        exact Finset.mem_univ _
      obtain ⟨Z, hZ, hvZ⟩ := Finset.mem_biUnion.mp hv'
      exact Finset.mem_biUnion.mpr ⟨Z.map (Embedding.subtype _),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hZ),
        Finset.mem_map.mpr ⟨⟨v, hv⟩, hvZ, rfl⟩⟩
  isClique Y hY := by
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact hX
    · obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hY'
      rw [Finset.coe_map]
      exact isClique_induce_iff.mp (P'.isClique hZ)

/-- Membership characterization for the parts of `CliquePartition.cons hX hXne P'`. -/
theorem mem_cons_parts_iff {X : Finset V} (hX : G.IsClique (X : Set V)) (hXne : X.Nonempty)
    (P' : CliquePartition (G.induce {v : V | v ∉ X})) {Y : Finset V} :
    Y ∈ (cons hX hXne P').parts ↔
      Y = X ∨ ∃ Z ∈ P'.parts, Z.map (Embedding.subtype _) = Y := by
  dsimp only [cons]
  simp only [Finset.mem_insert, Finset.mem_image]

/-- The internal edge count of `CliquePartition.cons hX hXne P'` equals
`X.card.choose 2 + P'.edgeCount`. -/
theorem edgeCount_cons {X : Finset V} (hX : G.IsClique (X : Set V)) (hXne : X.Nonempty)
    (P' : CliquePartition (G.induce {v : V | v ∉ X})) :
    (cons hX hXne P').edgeCount = X.card.choose 2 + P'.edgeCount := by
  rw [edgeCount_def]
  dsimp only [cons]
  have hnot : X ∉ P'.parts.image (Finset.map (Embedding.subtype _)) := by
    intro hmem
    obtain ⟨Z, _, hZX⟩ := Finset.mem_image.mp hmem
    obtain ⟨v, hv⟩ := hXne
    have hvZ : v ∈ Z.map (Embedding.subtype _) := by rw [hZX]; exact hv
    exact Finset.property_of_mem_map_subtype Z hvZ hv
  rw [Finset.sum_insert hnot,
    Finset.sum_image (f := fun Y : Finset V ↦ Y.card.choose 2) (by
      intro Z₁ _ Z₂ _ hEq
      exact Finset.map_injective _ hEq)]
  simp_rw [Finset.card_map]
  rfl

/-- The deleted edge count of `CliquePartition.cons hX hXne P'` decomposes as the cut boundary
`cutSize G X` plus `P'.deletedEdgeCount`. -/
theorem deletedEdgeCount_cons [DecidableRel G.Adj] {X : Finset V} (hX : G.IsClique (X : Set V))
    (hXne : X.Nonempty) (P' : CliquePartition (G.induce {v : V | v ∉ X})) :
    (cons hX hXne P').deletedEdgeCount = cutSize G X + P'.deletedEdgeCount := by
  let P := cons hX hXne P'
  let mapE : Sym2 {v : V | v ∉ X} → Sym2 V := Sym2.map Subtype.val
  have hinj : Injective mapE := Sym2.map.injective Subtype.val_injective
  let D' : Finset (Sym2 V) := P'.deletedEdges.image mapE
  have hdisj : Disjoint (cutEdges G X) D' := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨_, (⟨hu, _⟩ | ⟨_, hv⟩)⟩ := (mem_cutEdges_iff G X).mp he1
    · obtain ⟨e', _, heq⟩ := Finset.mem_image.mp he2
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact a.2 (ha ▸ hu)
      · exact b.2 (hb ▸ hu)
    · obtain ⟨e', _, heq⟩ := Finset.mem_image.mp he2
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact b.2 (hb ▸ hv)
      · exact a.2 (ha ▸ hv)
  have hunion : P.deletedEdges = cutEdges G X ∪ D' := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_union, P.deletedEdges_def, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet,
      P.mem_internalEdges_iff, mem_cutEdges_iff G X, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, hnot⟩
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · exact (hnot ⟨hadj.ne, X, (mem_cons_parts_iff hX hXne P').mpr (Or.inl rfl),
          hu, hv⟩).elim
      · exact Or.inl ⟨hadj, Or.inl ⟨hu, hv⟩⟩
      · exact Or.inl ⟨hadj, Or.inr ⟨hu, hv⟩⟩
      · refine Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [P'.mem_deletedEdges_iff]
        refine ⟨hadj, fun heq ↦ hnot ⟨hadj.ne, ?_⟩⟩
        refine ⟨(P'.partOf ⟨u, hu⟩).map (Embedding.subtype _),
          (mem_cons_parts_iff hX hXne P').mpr (Or.inr ⟨_, P'.partOf_mem_parts _, rfl⟩), ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨⟨u, hu⟩, P'.mem_partOf _, rfl⟩
        · exact Finset.mem_map.mpr ⟨⟨v, hv⟩, heq ▸ P'.mem_partOf _, rfl⟩
    · rintro (⟨hadj, hmem⟩ | ⟨e', he', heq⟩)
      · refine ⟨hadj, fun ⟨_, Y, hYP, huY, hvY⟩ ↦ ?_⟩
        rcases (mem_cons_parts_iff hX hXne P').mp hYP with rfl | ⟨Z, _, rfl⟩
        · rcases hmem with ⟨_, hv⟩ | ⟨hu, _⟩
          · exact hv hvY
          · exact hu huY
        · rcases hmem with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact Finset.property_of_mem_map_subtype Z huY hu
          · exact Finset.property_of_mem_map_subtype Z hvY hv
      · induction e' using Sym2.ind with | _ a b =>
        obtain ⟨hadj', hne'⟩ := P'.mem_deletedEdges_iff.mp he'
        have hadj : G.Adj u v := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj'
          · exact hadj'.symm
        refine ⟨hadj, fun ⟨_, Y, hYP, huY, hvY⟩ ↦ hne' ?_⟩
        rcases (mem_cons_parts_iff hX hXne P').mp hYP with rfl | ⟨Z, hZ, rfl⟩
        · rcases Sym2.eq_iff.mp heq with ⟨hau, _⟩ | ⟨hav, _⟩
          · exact (a.2 (hau ▸ huY)).elim
          · exact (a.2 (hav ▸ hvY)).elim
        · have haZ : a ∈ Z := by
            rcases Sym2.eq_iff.mp heq with ⟨hau, _⟩ | ⟨hav, _⟩
            · obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp huY
              exact Subtype.ext (hxa.trans hau.symm) ▸ hx
            · obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp hvY
              exact Subtype.ext (hxa.trans hav.symm) ▸ hx
          have hbZ : b ∈ Z := by
            rcases Sym2.eq_iff.mp heq with ⟨_, hbv⟩ | ⟨_, hbu⟩
            · obtain ⟨x, hx, hxb⟩ := Finset.mem_map.mp hvY
              exact Subtype.ext (hxb.trans hbv.symm) ▸ hx
            · obtain ⟨x, hx, hxb⟩ := Finset.mem_map.mp huY
              exact Subtype.ext (hxb.trans hbu.symm) ▸ hx
          rw [P'.partOf_eq_iff.mpr ⟨hZ, haZ⟩, P'.partOf_eq_iff.mpr ⟨hZ, hbZ⟩]
  rw [← P.card_deletedEdges, hunion, Finset.card_union_of_disjoint hdisj, cutSize_def,
    ← P'.card_deletedEdges, Finset.card_image_of_injective _ hinj]

/-! ### Edge decomposition and cut-boundary lemmas -/

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, Nat.choose_succ_succ (a + b) 1, Nat.choose_succ_succ a 1]
    change (a + b).choose 1 + (a + b).choose 2 =
      (a.choose 1 + a.choose 2) + b.choose 2 + (a + 1) * b
    rw [ih, Nat.choose_one_right, Nat.choose_one_right, Nat.add_mul, Nat.one_mul]
    omega

/-- For any clique partition `Q` of `G` and any vertex subset `X`, the sizes of the intersections
`Y ∩ X` across `Y ∈ Q.parts` sum to `X.card`. -/
theorem sum_card_inter (Q : CliquePartition G) (X : Finset V) :
    ∑ Y ∈ Q.parts, (Y ∩ X).card = X.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨_, _, _, hvX⟩ ↦ hvX,
      fun hvX ↦ ⟨Q.partOf v, Q.partOf_mem_parts v, Q.mem_partOf v, hvX⟩⟩
  · intro Y₁ h₁ Y₂ h₂ hne
    exact (Q.pairwiseDisjoint h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left

/-- For any clique partition `Q` of `G` and any vertex subset `X`, the internal edge count of `Q`
decomposes into `(Q.induceCompl X).edgeCount` plus the intra-part edges inside `X` and between
`Y ∩ X` and `Y \ X`. -/
theorem edgeCount_eq_edgeCount_induceCompl_add (Q : CliquePartition G) (X : Finset V) :
    Q.edgeCount =
      (Q.induceCompl X).edgeCount +
        (∑ Y ∈ Q.parts, (Y ∩ X).card.choose 2) +
        (∑ Y ∈ Q.parts, (Y ∩ X).card * (Y \ X).card) := by
  rw [Q.edgeCount_induceCompl X, Q.restrictedEdgeCount_def X, Q.edgeCount_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  have hcard : Y.card = (Y ∩ X).card + (Y \ X).card := by
    rw [Finset.card_inter_add_card_sdiff]
  rw [hcard, choose_two_add]
  omega

/-- For any clique partition `Q` of `G` and any vertex subset `X`, the number of pairs in
`(Y ∩ X) × (Y \ X)` across all cliques `Y ∈ Q.parts` is at most `cutSize G X`. -/
theorem sum_card_inter_mul_sdiff_le_cutSize [DecidableRel G.Adj] (Q : CliquePartition G)
    (X : Finset V) :
    ∑ Y ∈ Q.parts, (Y ∩ X).card * (Y \ X).card ≤ cutSize G X := by
  let E : Finset V → Finset (Sym2 V) :=
    fun Y ↦ ((Y ∩ X) ×ˢ (Y \ X)).image Sym2.mk.uncurry
  have hcard : ∀ Y ∈ Q.parts, (E Y).card = (Y ∩ X).card * (Y \ X).card := by
    intro Y _
    dsimp [E]
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at h₁ h₂
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h₂.2.2 h₁.1.2).elim
  have hdisj : (Q.parts : Set (Finset V)).PairwiseDisjoint E := by
    intro Y₁ h₁ Y₂ h₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨⟨u₁, v₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨u₂, v₂⟩, hp₂, hEq⟩ := Finset.mem_image.mp he₂
    rw [Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp (Q.pairwiseDisjoint h₁ h₂ hne) hp₁.1.1 hp₂.1.1
    · exact (hp₁.2.2 hp₂.1.2).elim
  have hsub : Q.parts.biUnion E ⊆ cutEdges G X := by
    intro e he
    obtain ⟨Y, hYQ, heY⟩ := Finset.mem_biUnion.mp he
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp heY
    rw [Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp
    have hne : u ≠ v := fun h ↦ hp.2.2 (h ▸ hp.1.2)
    exact (mem_cutEdges_iff G X).mpr ⟨Q.isClique hYQ hp.1.1 hp.2.1 hne, Or.inl ⟨hp.1.2, hp.2.2⟩⟩
  calc ∑ Y ∈ Q.parts, (Y ∩ X).card * (Y \ X).card
      = ∑ Y ∈ Q.parts, (E Y).card := Finset.sum_congr rfl fun Y hY ↦ (hcard Y hY).symm
    _ = (Q.parts.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (cutEdges G X).card := Finset.card_le_card hsub
    _ = cutSize G X := rfl

/-- For any part `X ∈ P.parts` of a clique partition `P`, every cut edge in `cutEdges G X` is a
deleted edge of `P`. -/
theorem cutEdges_subset_deletedEdges [DecidableRel G.Adj] (P : CliquePartition G)
    {X : Finset V} (hX : X ∈ P.parts) :
    cutEdges G X ⊆ P.deletedEdges := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_cutEdges_iff G X] at he
  rw [P.mem_deletedEdges_iff]
  refine ⟨he.1, fun hpart ↦ ?_⟩
  rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hpu : P.partOf u = X := P.partOf_eq_iff.mpr ⟨hX, hu⟩
    have hvX : v ∈ X := hpu ▸ hpart ▸ P.mem_partOf v
    exact hv hvX
  · have hpv : P.partOf v = X := P.partOf_eq_iff.mpr ⟨hX, hv⟩
    have huX : u ∈ X := hpv ▸ hpart.symm ▸ P.mem_partOf u
    exact hu huX

/-- For any part `X ∈ P.parts` of a clique partition `P`, `cutSize G X ≤ P.deletedEdgeCount`. -/
theorem cutSize_le_deletedEdgeCount_of_mem_parts [DecidableRel G.Adj] (P : CliquePartition G)
    {X : Finset V} (hX : X ∈ P.parts) :
    cutSize G X ≤ P.deletedEdgeCount := by
  rw [cutSize_def, ← P.card_deletedEdges]
  exact Finset.card_le_card (P.cutEdges_subset_deletedEdges hX)

/-- If a clique partition `P` of `G` deletes `0` edges, then `G` is a cluster graph. -/
theorem isClusterGraph_of_deletedEdgeCount_eq_zero [DecidableRel G.Adj] (P : CliquePartition G)
    (h : P.deletedEdgeCount = 0) :
    G.IsClusterGraph := by
  have hemp : P.deletedEdges = ∅ :=
    Finset.card_eq_zero.mp (P.card_deletedEdges.trans h)
  have hcl := P.isClusterGraph_deleteEdges
  rwa [hemp, Finset.coe_empty, deleteEdges_empty] at hcl

end CliquePartition

end RestrictionAndCons

/-! ### Concrete `P₃` benchmark checks -/

section Benchmarks

/-- The `3`-vertex path `pathGraph 3` is not a cluster graph. -/
theorem not_isClusterGraph_pathGraph_three : ¬ (pathGraph 3).IsClusterGraph := by
  decide

/-- The optimal clique partition of `pathGraph 3` has `1` internal edge. -/
theorem optCliquePartitionEdges_pathGraph_three :
    optCliquePartitionEdges (pathGraph 3) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition (pathGraph 3)
    rw [← hP]
    by_contra! hgt
    have hle : P.edgeCount ≤ (pathGraph 3).edgeFinset.card := P.edgeCount_le_card_edgeFinset
    have hcard : (pathGraph 3).edgeFinset.card = 2 := by decide
    have h2 : P.edgeCount = 2 := by omega
    rw [← P.card_internalEdges] at h2
    have heq : P.internalEdges = (pathGraph 3).edgeFinset :=
      Finset.eq_of_subset_of_card_le P.internalEdges_subset_edgeFinset (by omega)
    have h01 : s((0 : Fin 3), 1) ∈ P.internalEdges := by rw [heq]; decide
    have h12 : s((1 : Fin 3), 2) ∈ P.internalEdges := by rw [heq]; decide
    obtain ⟨_, h01p⟩ := P.mem_internalEdges_iff_partOf.mp h01
    obtain ⟨_, h12p⟩ := P.mem_internalEdges_iff_partOf.mp h12
    have hadj02 : (pathGraph 3).Adj 0 2 := P.adj_of_partOf_eq (h01p.trans h12p) (by decide)
    exact (by decide : ¬ (pathGraph 3).Adj 0 2) hadj02
  · have hclique : (pathGraph 3).IsClique (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      decide
    let P' : CliquePartition ((pathGraph 3).induce {v : Fin 3 | v ∉ ({0, 1} : Finset (Fin 3))}) :=
      CliquePartition.singletons _
    let P := CliquePartition.cons hclique (by simp) P'
    have hle := P.edgeCount_le_optCliquePartitionEdges
    have hcnt : P.edgeCount = 1 := by
      rw [CliquePartition.edgeCount_cons, CliquePartition.edgeCount_singletons]
      decide
    omega

/-- The optimal cluster deletion of `pathGraph 3` deletes `1` edge. -/
theorem optClusterDeletionEdges_pathGraph_three :
    optClusterDeletionEdges (pathGraph 3) = 1 := by
  have hdual := optCliquePartitionEdges_add_optClusterDeletionEdges (pathGraph 3)
  rw [optCliquePartitionEdges_pathGraph_three] at hdual
  have hcard : (pathGraph 3).edgeFinset.card = 2 := by decide
  omega

end Benchmarks

end Papers.arxiv_2505_00922
