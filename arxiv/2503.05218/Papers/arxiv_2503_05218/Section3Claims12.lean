module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_05218.Defs
public import Papers.arxiv_2503_05218.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Helper Lemmas and Claims (`S₁`, `S₂`)

This module formalizes the tripartite density deletion helpers, seeing-triangle pigeonhole
lemmas, and Claims `S₁` and `S₂` from Section 3 of Mingyang Guo and Klas Markström,
*Density conditions for $k$ vertex-disjoint triangles in tripartite graphs*
(`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), strictly under standard Lean axioms.

## Main declarations

- `claim_s1_cover`: `Eq. (14)` (`S₁` cover bound, `arxiv.tex:504-515`).
- `claim_s2_empty`: `Claim 1` (`arxiv.tex:520-525`).
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section TripartiteAndDensityHelpers

/-- Deleting one triangle preserves `(k, n)`-cyclicity for `k - 1`. -/
lemma isKNCyclic_pred {k n : ℕ} {α β γ : ℝ} (hk : 2 ≤ k)
    (h : IsKNCyclic k n α β γ) : IsKNCyclic (k - 1) n α β γ := by
  rw [isKNCyclic_iff] at h ⊢
  rcases h with ⟨hα, hβ, hγ, _, hkn, h1, h2, h3, h4, h5, h6⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcast : ((k - 1 - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ 1)
  have hdiv : ((k - 1 - 1 : ℕ) : ℝ) / n ≤ ((k - 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right hcast hn0
  refine ⟨hα, hβ, hγ, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [hα.1, hβ.1, hγ.1]

/-- Inducing a tripartite graph onto a subset `s` preserves `IsTripartiteWith`. -/
lemma isTripartiteWith_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    (s : Set V) [DecidablePred (· ∈ s)] :
    (G.induce s).IsTripartiteWith (A.subtype (· ∈ s)) (B.subtype (· ∈ s))
      (C.subtype (· ∈ s)) := by
  rw [SimpleGraph.isTripartiteWith_iff] at hG ⊢
  rcases hG with ⟨hAB, hAC, hBC, huniv, hAi, hBi, hCi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x hxA hxB ↦
      Finset.disjoint_left.mp hAB (Finset.mem_subtype.mp hxA) (Finset.mem_subtype.mp hxB)
  · exact Finset.disjoint_left.mpr fun x hxA hxC ↦
      Finset.disjoint_left.mp hAC (Finset.mem_subtype.mp hxA) (Finset.mem_subtype.mp hxC)
  · exact Finset.disjoint_left.mpr fun x hxB hxC ↦
      Finset.disjoint_left.mp hBC (Finset.mem_subtype.mp hxB) (Finset.mem_subtype.mp hxC)
  · ext x
    simp only [Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    have hx : x.1 ∈ A ∪ B ∪ C := huniv.symm ▸ Finset.mem_univ x.1
    simpa only [Finset.mem_union] using hx
  · exact fun u hu v hv ↦ hAi u.1 (Finset.mem_subtype.mp hu) v.1 (Finset.mem_subtype.mp hv)
  · exact fun u hu v hv ↦ hBi u.1 (Finset.mem_subtype.mp hu) v.1 (Finset.mem_subtype.mp hv)
  · exact fun u hu v hv ↦ hCi u.1 (Finset.mem_subtype.mp hu) v.1 (Finset.mem_subtype.mp hv)

/-- Deleting edge set `Q` reduces `edgeDensity X Y` by at most `|Q_XY| / (|X||Y|)`. -/
lemma edgeDensity_deleteEdges_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (Q : Set (Sym2 V))).Adj]
    {X Y : Finset V} (hXY : Disjoint X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (G.edgeDensity X Y : ℝ) -
        ((Q.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card : ℝ) /
          ((X.card : ℝ) * (Y.card : ℝ)) ≤
      ((G.deleteEdges (Q : Set (Sym2 V))).edgeDensity X Y : ℝ) := by
  let QXY := Q.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))
  let diff := G.interedges X Y \ (G.deleteEdges (Q : Set (Sym2 V))).interedges X Y
  have hsub : G.interedges X Y ⊆
      (G.deleteEdges (Q : Set (Sym2 V))).interedges X Y ∪ diff := fun e he ↦ by
    by_cases hmem : e ∈ (G.deleteEdges (Q : Set (Sym2 V))).interedges X Y
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hmem⟩)
  have hdiff_le : diff.card ≤ QXY.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · have hp' := (Finset.mem_sdiff.mp hp).1
      have hpnot := (Finset.mem_sdiff.mp hp).2
      rw [SimpleGraph.mem_interedges_iff] at hp' hpnot
      have hQ : s(p.1, p.2) ∈ Q := by
        by_contra hnot
        exact hpnot ⟨hp'.1, hp'.2.1, SimpleGraph.deleteEdges_adj.mpr ⟨hp'.2.2, hnot⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQ, p.1, hp'.1, p.2, hp'.2.1, rfl⟩)
    · have h1 := (SimpleGraph.mem_interedges_iff G).mp (Finset.mem_sdiff.mp hp₁).1
      have h2 := (SimpleGraph.mem_interedges_iff G).mp (Finset.mem_sdiff.mp hp₂).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact Prod.ext ha hb
      · exact False.elim (Finset.disjoint_left.mp hXY h1.1 (ha ▸ h2.2.1))
  have hcard : (G.interedges X Y).card ≤
      ((G.deleteEdges (Q : Set (Sym2 V))).interedges X Y).card + QXY.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hdiff_le _))
  have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hX.card_pos) (Nat.cast_pos.mpr hY.card_pos)
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
  push_cast
  have hcardR : ((G.interedges X Y).card : ℝ) - (QXY.card : ℝ) ≤
      (((G.deleteEdges (Q : Set (Sym2 V))).interedges X Y).card : ℝ) := by
    have : ((G.interedges X Y).card : ℝ) ≤
        (((G.deleteEdges (Q : Set (Sym2 V))).interedges X Y).card : ℝ) + (QXY.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hcardR hXY_pos.le

/-- There exists a part permutation ordering the `V₀`-deleted bipartite densities. -/
lemma exists_perm_ordered_sdiff_densities {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C V₀ : Finset V) :
    ∃ U V' W : Finset V,
      ({U, V', W} : Finset (Finset V)) = {A, B, C} ∧
      (G.edgeDensity (V' \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (V' \ V₀) : ℝ) ∧
      (G.edgeDensity (V' \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) ∧
      (G.edgeDensity (U \ V₀) (W \ V₀) : ℝ) ≤ (G.edgeDensity (U \ V₀) (V' \ V₀) : ℝ) := by
  have hAB : (G.edgeDensity (B \ V₀) (A \ V₀) : ℝ) =
      (G.edgeDensity (A \ V₀) (B \ V₀) : ℝ) := by rw [G.edgeDensity_comm]
  have hAC : (G.edgeDensity (C \ V₀) (A \ V₀) : ℝ) =
      (G.edgeDensity (A \ V₀) (C \ V₀) : ℝ) := by rw [G.edgeDensity_comm]
  have hBC : (G.edgeDensity (C \ V₀) (B \ V₀) : ℝ) =
      (G.edgeDensity (B \ V₀) (C \ V₀) : ℝ) := by rw [G.edgeDensity_comm]
  rcases le_total (G.edgeDensity (B \ V₀) (C \ V₀) : ℝ)
      (G.edgeDensity (A \ V₀) (B \ V₀) : ℝ) with h1 | h1
  · rcases le_total (G.edgeDensity (B \ V₀) (C \ V₀) : ℝ)
        (G.edgeDensity (A \ V₀) (C \ V₀) : ℝ) with h2 | h2
    · rcases le_total (G.edgeDensity (A \ V₀) (C \ V₀) : ℝ)
          (G.edgeDensity (A \ V₀) (B \ V₀) : ℝ) with h3 | h3
      · exact ⟨A, B, C, rfl, h1, h2, h3⟩
      · exact ⟨A, C, B, by ext; simp; tauto, by linarith [h2, hBC],
          by linarith [h1, hBC], h3⟩
    · exact ⟨B, A, C, by ext; simp; tauto, by linarith [h1, h2, hAB], h2,
        by linarith [h1, hAB]⟩
  · rcases le_total (G.edgeDensity (A \ V₀) (C \ V₀) : ℝ)
        (G.edgeDensity (A \ V₀) (B \ V₀) : ℝ) with h2 | h2
    · exact ⟨B, C, A, by ext; simp; tauto, by linarith [hAC, h1, h2],
        by linarith [hAB, hAC, h2], by linarith [hAB, hBC, h1]⟩
    · rcases le_total (G.edgeDensity (B \ V₀) (C \ V₀) : ℝ)
          (G.edgeDensity (A \ V₀) (C \ V₀) : ℝ) with h3 | h3
      · exact ⟨C, A, B, by ext; simp; tauto, by linarith [h2, hAC],
          by linarith [h1, hBC], by linarith [h3, hAC, hBC]⟩
      · exact ⟨C, B, A, by ext; simp; tauto, by linarith [hAB, hBC, h1],
          by linarith [hAB, hAC, h2], by linarith [hAC, hBC, h3]⟩

/-- Part permutation preserves `IsTripartiteWith` and equal part cardinalities. -/
lemma tripartite_card_of_perm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C U V' W : Finset V} {n : ℕ} (hn : 0 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hperm : ({U, V', W} : Finset (Finset V)) = {A, B, C}) :
    G.IsTripartiteWith U V' W ∧ U.card = n ∧ V'.card = n ∧ W.card = n := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hA.symm ▸ hn)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (hB.symm ▸ hn)
  have hAB : A ≠ B := fun h ↦ Finset.disjoint_left.mp hG.1 ha (h ▸ ha)
  have hAC : A ≠ C := fun h ↦ Finset.disjoint_left.mp hG.2.1 ha (h ▸ ha)
  have hBC : B ≠ C := fun h ↦ Finset.disjoint_left.mp hG.2.2.1 hb (h ▸ hb)
  have hcard3 : ({U, V', W} : Finset (Finset V)).card = 3 := by
    rw [hperm, Finset.card_insert_of_notMem, Finset.card_pair hBC]; simp [hAB, hAC]
  have hUV : U ≠ V' := fun h ↦ by
    have : ({U, V', W} : Finset (Finset V)).card ≤ 2 := by
      simpa only [h, Finset.insert_idem] using Finset.card_le_two
    omega
  have hUW : U ≠ W := fun h ↦ by
    have hset : ({U, V', W} : Finset (Finset V)) = {U, V'} := by rw [h]; ext; simp; tauto
    have : ({U, V', W} : Finset (Finset V)).card ≤ 2 := hset ▸ Finset.card_le_two
    omega
  have hVW : V' ≠ W := fun h ↦ by
    have hset : ({U, V', W} : Finset (Finset V)) = {U, V'} := by rw [h]; ext; simp
    have : ({U, V', W} : Finset (Finset V)).card ≤ 2 := hset ▸ Finset.card_le_two
    omega
  have hUmem : U ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
  have hVmem : V' ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
  have hWmem : W ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hUmem hVmem hWmem
  rcases hUmem with hU | hU | hU <;> rcases hVmem with hV | hV | hV <;>
    rcases hWmem with hW | hW | hW
  all_goals try first
    | exact absurd (hU.trans hV.symm) hUV | exact absurd (hU.trans hW.symm) hUW
    | exact absurd (hV.trans hW.symm) hVW
  · rw [hU, hV, hW]; exact ⟨hG, hA, hB, hC⟩
  · rw [hU, hV, hW]; exact ⟨hG.symm_yz, hA, hC, hB⟩
  · rw [hU, hV, hW]; exact ⟨hG.symm_xy, hB, hA, hC⟩
  · rw [hU, hV, hW]; exact ⟨hG.rotate_left, hB, hC, hA⟩
  · rw [hU, hV, hW]; exact ⟨hG.rotate_right, hC, hA, hB⟩
  · rw [hU, hV, hW]; exact ⟨hG.symm_xy.rotate_right, hC, hB, hA⟩

private lemma hasDisjointTriangles_of_union {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {𝓣₁ 𝓣₂ : Finset (Finset V)} (h1 : ∀ T ∈ 𝓣₁, G.IsNClique 3 T)
    (h2 : ∀ T ∈ 𝓣₂, G.IsNClique 3 T)
    (hd1 : (𝓣₁ : Set (Finset V)).Pairwise Disjoint)
    (hd2 : (𝓣₂ : Set (Finset V)).Pairwise Disjoint)
    (hd12 : ∀ T₁ ∈ 𝓣₁, ∀ T₂ ∈ 𝓣₂, Disjoint T₁ T₂)
    (hcard : 𝓣₁.card + 𝓣₂.card = k) : HasDisjointTriangles G k := by
  classical
  have hdisj : Disjoint 𝓣₁ 𝓣₂ := Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(h1 T hT1).card_eq]; decide : 0 < T.card)
    exact Finset.disjoint_left.mp (hd12 T hT1 T hT2) hv hv
  rw [hasDisjointTriangles_def]
  refine ⟨𝓣₁ ∪ 𝓣₂, by rw [Finset.card_union_of_disjoint hdisj, hcard], fun T hT ↦ ?_,
    fun T hT S hS hne ↦ ?_⟩
  · rcases Finset.mem_union.mp hT with h | h
    · exact h1 T h
    · exact h2 T h
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hT) with hT' | hT' <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hS) with hS' | hS'
    · exact hd1 hT' hS' hne
    · exact hd12 T hT' S hS'
    · exact (hd12 S hS' T hT').symm
    · exact hd2 hT' hS' hne

end TripartiteAndDensityHelpers

section GoodTrianglesAndMatchingPigeonhole

/-- Vertex `v` is seen by at least three disjoint edges outside `S` (`arxiv.tex:210-212`). -/
def SeenByThreeDisjointEdges {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ Disjoint M.verts (S : Set V) ∧
    (∀ x y, M.Adj x y → EdgeSeesVertex G x y v) ∧ 3 ≤ M.edgeSet.ncard

/-- Vertices `u` and `v` lie in the same tripartite part among `A, B, C`. -/
def SamePart {V : Type*} (A B C : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ C ∧ v ∈ C)

/-- Unfolding lemma for `SamePart`. -/
@[simp]
lemma samePart_iff {V : Type*} (A B C : Finset V) (u v : V) :
    SamePart A B C u v ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ C ∧ v ∈ C) := Iff.rfl

/-- `SamePart` is reflexive on vertices of a tripartite graph. -/
lemma samePart_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C) (v : V) :
    SamePart A B C v v := by
  rcases hG.mem_parts v with h | h | h <;> simp [SamePart, h]

/-- `SamePart` is symmetric. -/
lemma samePart_symm {V : Type*} {A B C : Finset V} {u v : V}
    (h : SamePart A B C u v) : SamePart A B C v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [SamePart, h1, h2]

/-- `SamePart` is transitive when parts `A, B, C` are pairwise disjoint. -/
lemma samePart_trans {V : Type*} {A B C : Finset V} {u v w : V}
    (hG : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (h1 : SamePart A B C u v) (h2 : SamePart A B C v w) : SamePart A B C u w := by
  rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases h2 with ⟨hv', hw⟩ | ⟨hv', hw⟩ | ⟨hv', hw⟩
  · exact Or.inl ⟨hu, hw⟩
  · exact False.elim (Finset.disjoint_left.mp hG.1 hv hv')
  · exact False.elim (Finset.disjoint_left.mp hG.2.1 hv hv')
  · exact False.elim (Finset.disjoint_left.mp hG.1 hv' hv)
  · exact Or.inr (Or.inl ⟨hu, hw⟩)
  · exact False.elim (Finset.disjoint_left.mp hG.2.2 hv hv')
  · exact False.elim (Finset.disjoint_left.mp hG.2.1 hv' hv)
  · exact False.elim (Finset.disjoint_left.mp hG.2.2 hv' hv)
  · exact Or.inr (Or.inr ⟨hu, hw⟩)

/-- Adjacent vertices in a tripartite graph cannot lie in the same part. -/
lemma not_samePart_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {u v : V} (hadj : G.Adj u v) : ¬ SamePart A B C u v := by
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact hG.2.2.2.2.1 u hu v hv hadj
  · exact hG.2.2.2.2.2.1 u hu v hv hadj
  · exact hG.2.2.2.2.2.2 u hu v hv hadj

/-- A vertex seen by 3 disjoint edges outside `S` is seen by an edge avoiding `S ∪ F`. -/
lemma exists_edge_avoiding_of_seenByThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {S : Finset V} (F : Finset V) {v : V} (hv : SeenByThreeDisjointEdges G S v)
    (hF : ∀ S' ⊆ F, (∀ w ∈ S', ¬ SamePart A B C v w) → S'.card ≤ 2) :
    ∃ x y : V, x ∉ S ∧ y ∉ S ∧ x ∉ F ∧ y ∉ F ∧ EdgeSeesVertex G x y v := by
  classical
  rcases hv with ⟨M, hM, hdisj, hsees, hcard⟩
  let Efin : Finset (Sym2 V) := (Set.toFinite M.edgeSet).toFinset
  have hEcard : 3 ≤ Efin.card := by
    rwa [← Set.ncard_eq_toFinset_card M.edgeSet (Set.toFinite _)]
  let F' : Finset V := F.filter (fun w ↦ ¬ SamePart A B C v w)
  have hF'card : F'.card ≤ 2 :=
    hF F' (Finset.filter_subset _ _) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
  by_contra! hall
  have hex : ∀ e : Efin, ∃ w ∈ F', w ∈ e.1 := by
    rintro ⟨e, he⟩
    have heM : e ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : M.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp heM
      have hxS : x ∉ S := Set.disjoint_left.mp hdisj hxy.fst_mem
      have hyS : y ∉ S := Set.disjoint_left.mp hdisj hxy.snd_mem
      have hsee : EdgeSeesVertex G x y v := hsees x y hxy
      have hsee' := (edgeSeesVertex_iff G x y v).mp hsee
      by_cases hxF : x ∈ F
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxF, not_samePart_of_adj hG hsee'.2.1.symm⟩,
          Sym2.mem_mk_left x y⟩
      · by_cases hyF : y ∈ F
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyF, not_samePart_of_adj hG hsee'.2.2.symm⟩,
            Sym2.mem_mk_right x y⟩
        · exact False.elim (hall x y hxS hyS hxF hyF hsee)
  choose φ hφF hφmem using hex
  let φ' : Efin → F' := fun e ↦ ⟨φ e, hφF e⟩
  have hφ_inj : Function.Injective φ' := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    have heqw : φ ⟨e₁, he₁⟩ = φ ⟨e₂, he₂⟩ := congrArg Subtype.val heq
    have he₁M : e₁ ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he₁
    have he₂M : e₂ ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have h1 : M.Adj x₁ y₁ := SimpleGraph.Subgraph.mem_edgeSet.mp he₁M
        have h2 : M.Adj x₂ y₂ := SimpleGraph.Subgraph.mem_edgeSet.mp he₂M
        have hm1 : φ ⟨s(x₁, y₁), he₁⟩ ∈ s(x₁, y₁) := hφmem ⟨s(x₁, y₁), he₁⟩
        have hm2 : φ ⟨s(x₂, y₂), he₂⟩ ∈ s(x₂, y₂) := hφmem ⟨s(x₂, y₂), he₂⟩
        rw [heqw] at hm1
        generalize hw_eq : φ ⟨s(x₂, y₂), he₂⟩ = w at hm1 hm2
        have ex_adj : ∀ {a b : V}, M.Adj a b → w ∈ s(a, b) →
            ∃ z, M.Adj w z ∧ s(a, b) = s(w, z) := fun {a b} hab hwab ↦ by
          rcases Sym2.mem_iff.mp hwab with rfl | rfl
          exacts [⟨b, hab, rfl⟩, ⟨a, hab.symm, Sym2.eq_swap⟩]
        rcases ex_adj h1 hm1 with ⟨z₁, hz₁, hs1⟩
        rcases ex_adj h2 hm2 with ⟨z₂, hz₂, hs2⟩
        rw [(hM hz₁.fst_mem).unique hz₁ hz₂] at hs1
        exact Subtype.ext (hs1.trans hs2.symm)
  have hle := Fintype.card_le_of_injective φ' hφ_inj
  simp only [Fintype.card_coe] at hle
  omega

private lemma samePart_or_of_edgeSeesVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {u v x y : V} (huv : ¬ SamePart A B C u v) (hsee : EdgeSeesVertex G x y u) :
    SamePart A B C v x ∨ SamePart A B C v y := by
  have hsee' := (edgeSeesVertex_iff G x y u).mp hsee
  have hxu := not_samePart_of_adj hG hsee'.2.1.symm
  have hyu := not_samePart_of_adj hG hsee'.2.2.symm
  have hxy := not_samePart_of_adj hG hsee'.1
  rcases hG.mem_parts u with hu | hu | hu <;> rcases hG.mem_parts x with hx | hx | hx <;>
    rcases hG.mem_parts y with hy | hy | hy <;> rcases hG.mem_parts v with hv | hv | hv <;>
    simp_all [SamePart]

private lemma pair_flt_le1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {u v x y : V} (S' : Finset V) (hsub : S' ⊆ {x, y}) (huv : ¬ SamePart A B C u v)
    (hsee : EdgeSeesVertex G x y u) (hnp : ∀ w ∈ S', ¬ SamePart A B C v w) : S'.card ≤ 1 := by
  rcases samePart_or_of_edgeSeesVertex hG huv hsee with hvx | hvy <;>
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      rcases Finset.mem_insert.mp (hsub ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
      · rfl
      · first
        | exact absurd hvx (hnp a ha)
        | exact absurd (Finset.mem_singleton.mp hb' ▸ hvy) (hnp b hb)
      · first
        | exact absurd hvx (hnp b hb)
        | exact absurd (Finset.mem_singleton.mp ha' ▸ hvy) (hnp a ha)
      · exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm

private lemma seeing_pair_disj {V : Type*} [DecidableEq V] {V𝓣 : Finset V}
    {u v x₁ y₁ x₂ y₂ : V} (huv : u ≠ v) (huV : u ∈ V𝓣) (hvV : v ∈ V𝓣)
    (hx₁ : x₁ ∉ V𝓣) (hy₁ : y₁ ∉ V𝓣) (hx₂ : x₂ ∉ V𝓣) (hy₂ : y₂ ∉ V𝓣)
    (hx2p : x₂ ∉ ({x₁, y₁} : Finset V)) (hy2p : y₂ ∉ ({x₁, y₁} : Finset V)) :
    Disjoint ({u, x₁, y₁} : Finset V) {v, x₂, y₂} := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 hx2p hy2p
  rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
  · exact huv h
  · exact hx₂ (h ▸ huV)
  · exact hy₂ (h ▸ huV)
  · exact hx₁ (h.symm ▸ hvV)
  · exact hx2p (Or.inl h.symm)
  · exact hy2p (Or.inl h.symm)
  · exact hy₁ (h.symm ▸ hvV)
  · exact hx2p (Or.inr h.symm)
  · exact hy2p (Or.inr h.symm)

private lemma exists_disjoint_seeing_triangles_of_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {V𝓣 F S : Finset V} (hseen : ∀ v ∈ S, SeenByThreeDisjointEdges G V𝓣 v)
    (hSV : S ⊆ V𝓣) (hcard : S.card + F.card ≤ 3)
    (hnot3 : ¬ (S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, SamePart A B C u v))
    (hnot2 : ¬ (S.card = 2 ∧ F.card = 1 ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ f ∈ F,
      u ≠ v ∧ SamePart A B C u v ∧ ¬ SamePart A B C u f)) :
    ∃ 𝓣new : Finset (Finset V), 𝓣new.card = S.card ∧
      (∀ P ∈ 𝓣new, G.IsNClique 3 P) ∧ (𝓣new : Set (Finset V)).Pairwise Disjoint ∧
      (∀ P ∈ 𝓣new, ∀ z ∈ P, z ∈ S ∨ (z ∉ V𝓣 ∧ z ∉ F)) := by
  classical
  have mk_tri : ∀ {v x y : V}, EdgeSeesVertex G x y v → G.IsNClique 3 {v, x, y} := fun hsee ↦
    let h := (edgeSeesVertex_iff G _ _ _).mp hsee
    SimpleGraph.is3Clique_triple_iff.mpr ⟨h.2.1.symm, h.2.2.symm, h.1⟩
  have hmem3 : ∀ {v x y : V}, v ∈ S → x ∉ V𝓣 → y ∉ V𝓣 → x ∉ F → y ∉ F →
      ∀ z ∈ ({v, x, y} : Finset V), z ∈ S ∨ (z ∉ V𝓣 ∧ z ∉ F) := fun hv hx hy hxF hyF z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [Or.inl hv, Or.inr ⟨hx, hxF⟩, Or.inr ⟨hy, hyF⟩]
  rcases Nat.lt_or_ge S.card 2 with hSlt2 | hSge2
  · rcases Nat.eq_zero_or_pos S.card with h0 | _
    · exact ⟨∅, by simp [h0], by simp, by simp, by simp⟩
    · obtain ⟨v₀, hSv₀⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      have hv₀S : v₀ ∈ S := hSv₀ ▸ Finset.mem_singleton_self v₀
      obtain ⟨x₀, y₀, hx0, hy0, hxF, hyF, hsee0⟩ := exists_edge_avoiding_of_seenByThree hG F
        (hseen v₀ hv₀S) (fun S' hsub _ ↦ (Finset.card_le_card hsub).trans (by omega))
      exact ⟨{ {v₀, x₀, y₀} }, by simp [hSv₀],
        fun P hP ↦ (Finset.mem_singleton.mp hP) ▸ mk_tri hsee0, by simp,
        fun P hP ↦ (Finset.mem_singleton.mp hP) ▸ hmem3 hv₀S hx0 hy0 hxF hyF⟩
  · rcases eq_or_ne S.card 2 with hS2 | hSne2
    · obtain ⟨u₀, u₁, hune, hSu⟩ := Finset.card_eq_two.mp hS2
      have hu₀S : u₀ ∈ S := hSu ▸ Finset.mem_insert_self u₀ {u₁}
      have hu₁S : u₁ ∈ S := hSu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      have hF1 : F.card ≤ 1 := by omega
      obtain ⟨x₀, y₀, hx0, hy0, hxF, hyF, hsee0⟩ := exists_edge_avoiding_of_seenByThree hG F
        (hseen u₀ hu₀S) (fun S' hsub _ ↦ (Finset.card_le_card hsub).trans (by omega))
      obtain ⟨x₁, y₁, hx1, hy1, hx1F, hy1F, hsee1⟩ := exists_edge_avoiding_of_seenByThree hG
        (F ∪ {x₀, y₀}) (hseen u₁ hu₁S) fun S' hsub hnp ↦ by
          have hc1 := (Finset.card_le_card (show S' ⊆ (S' ∩ F) ∪ (S' ∩ {x₀, y₀}) from fun w hw ↦
            (Finset.mem_union.mp (hsub hw)).elim
              (fun h ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩))
              (fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)))).trans
            (Finset.card_union_le _ _)
          by_cases hsame : SamePart A B C u₀ u₁
          · have hSF : (S' ∩ F).card = 0 := Finset.card_eq_zero.mpr <|
              Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦
                have hfS' := (Finset.mem_inter.mp hf).1
                have hfF := (Finset.mem_inter.mp hf).2
                have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨f, hfF⟩
                hnot2 ⟨hS2, by omega, u₀, hu₀S, u₁, hu₁S, f, hfF, hune, hsame, fun huf ↦
                  hnp f hfS' (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm hsame) huf)⟩
            have hp2 : (S' ∩ {x₀, y₀}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
            omega
          · have hp1 := pair_flt_le1 hG (S' ∩ {x₀, y₀}) Finset.inter_subset_right hsame hsee0
              (fun w hw ↦ hnp w (Finset.mem_inter.mp hw).1)
            have hSF : (S' ∩ F).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans hF1
            omega
      have hd01 := seeing_pair_disj hune (hSV hu₀S) (hSV hu₁S) hx0 hy0 hx1 hy1
        (fun h ↦ hx1F (Finset.mem_union_right _ h)) (fun h ↦ hy1F (Finset.mem_union_right _ h))
      have hne01 : ({u₀, x₀, y₀} : Finset V) ≠ {u₁, x₁, y₁} := fun h ↦
        Finset.disjoint_left.mp hd01 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      refine ⟨{ {u₀, x₀, y₀}, {u₁, x₁, y₁} }, by rw [Finset.card_pair hne01, hS2], fun P hP ↦ ?_,
        fun P₁ h1 P₂ h2 hne ↦ ?_, fun P hP ↦ ?_⟩
      · exact (Finset.mem_insert.mp hP).elim (· ▸ mk_tri hsee0)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ mk_tri hsee1)
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        exacts [absurd rfl hne, hd01, hd01.symm, absurd rfl hne]
      · exact (Finset.mem_insert.mp hP).elim (· ▸ hmem3 hu₀S hx0 hy0 hxF hyF)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ hmem3 hu₁S hx1 hy1
            (fun h ↦ hx1F (Finset.mem_union_left _ h)) (fun h ↦ hy1F (Finset.mem_union_left _ h)))
    · have hS3 : S.card = 3 := by omega
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hF0
      obtain ⟨w₀, hw₀S, w₂, hw₂S, hw₀₂⟩ : ∃ u ∈ S, ∃ v ∈ S, ¬ SamePart A B C u v := by
        by_contra! hall; exact hnot3 ⟨hS3, hall⟩
      have hne02 : w₀ ≠ w₂ := fun heq ↦ hw₀₂ (heq ▸ samePart_refl hG w₀)
      obtain ⟨w₁, hw₁eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne02.symm, hw₂S⟩),
          Finset.card_erase_of_mem hw₀S, hS3])
      have hw₁m := Finset.mem_erase.mp (hw₁eq ▸ Finset.mem_singleton_self w₁)
      have hw₁m2 := Finset.mem_erase.mp hw₁m.2
      obtain ⟨u₀, u₁, u₂, hu₀S, hu₁S, hu₂S, hu₀₁, hu₀₂, hu₁₂, hu₀₂_np, hu₁₂_np⟩ :
          ∃ u₀ u₁ u₂ : V, u₀ ∈ S ∧ u₁ ∈ S ∧ u₂ ∈ S ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
            ¬ SamePart A B C u₀ u₂ ∧ ¬ SamePart A B C u₁ u₂ := by
        by_cases h12 : SamePart A B C w₁ w₂
        · exact ⟨w₁, w₂, w₀, hw₁m2.2, hw₂S, hw₀S, hw₁m.1, hw₁m2.1, hne02.symm,
            fun h ↦ hw₀₂ (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm h) h12),
            fun h ↦ hw₀₂ (samePart_symm h)⟩
        · exact ⟨w₀, w₁, w₂, hw₀S, hw₁m2.2, hw₂S, hw₁m2.1.symm, hne02, hw₁m.1, hw₀₂, h12⟩
      obtain ⟨x₀, y₀, hx0, hy0, _, _, hsee0⟩ := exists_edge_avoiding_of_seenByThree hG ∅
        (hseen u₀ hu₀S) (fun S' hsub _ ↦ (Finset.card_le_card hsub).trans (by simp))
      obtain ⟨x₁, y₁, hx1, hy1, hx1_0, hy1_0, hsee1⟩ := exists_edge_avoiding_of_seenByThree hG
        {x₀, y₀} (hseen u₁ hu₁S)
        (fun S' hsub _ ↦ (Finset.card_le_card hsub).trans Finset.card_le_two)
      obtain ⟨x₂, y₂, hx2, hy2, hx2_f, hy2_f, hsee2⟩ := exists_edge_avoiding_of_seenByThree hG
        ({x₀, y₀} ∪ {x₁, y₁}) (hseen u₂ hu₂S) fun S' hsub hnp ↦ by
          have hc1 := (Finset.card_le_card
            (show S' ⊆ (S' ∩ {x₀, y₀}) ∪ (S' ∩ {x₁, y₁}) from fun w hw ↦
            (Finset.mem_union.mp (hsub hw)).elim
              (fun h ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩))
              (fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)))).trans
            (Finset.card_union_le _ _)
          have hp0 := pair_flt_le1 hG (S' ∩ {x₀, y₀}) Finset.inter_subset_right hu₀₂_np hsee0
            (fun w hw ↦ hnp w (Finset.mem_inter.mp hw).1)
          have hp1 := pair_flt_le1 hG (S' ∩ {x₁, y₁}) Finset.inter_subset_right hu₁₂_np hsee1
            (fun w hw ↦ hnp w (Finset.mem_inter.mp hw).1)
          omega
      have hd01 := seeing_pair_disj hu₀₁ (hSV hu₀S) (hSV hu₁S) hx0 hy0 hx1 hy1 hx1_0 hy1_0
      have hd02 := seeing_pair_disj hu₀₂ (hSV hu₀S) (hSV hu₂S) hx0 hy0 hx2 hy2
        (fun h ↦ hx2_f (Finset.mem_union_left _ h)) (fun h ↦ hy2_f (Finset.mem_union_left _ h))
      have hd12 := seeing_pair_disj hu₁₂ (hSV hu₁S) (hSV hu₂S) hx1 hy1 hx2 hy2
        (fun h ↦ hx2_f (Finset.mem_union_right _ h)) (fun h ↦ hy2_f (Finset.mem_union_right _ h))
      have hne01 : ({u₀, x₀, y₀} : Finset V) ≠ {u₁, x₁, y₁} := fun h ↦
        Finset.disjoint_left.mp hd01 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      have hne02' : ({u₀, x₀, y₀} : Finset V) ≠ {u₂, x₂, y₂} := fun h ↦
        Finset.disjoint_left.mp hd02 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      have hne12' : ({u₁, x₁, y₁} : Finset V) ≠ {u₂, x₂, y₂} := fun h ↦
        Finset.disjoint_left.mp hd12 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      refine ⟨{ {u₀, x₀, y₀}, {u₁, x₁, y₁}, {u₂, x₂, y₂} }, ?_, fun P hP ↦ ?_,
        fun P₁ h1 P₂ h2 hne ↦ ?_, fun P hP ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne01, hne02']), Finset.card_pair hne12', hS3]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl
        exacts [mk_tri hsee0, mk_tri hsee1, mk_tri hsee2]
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        exacts [absurd rfl hne, hd01, hd02, hd01.symm, absurd rfl hne, hd12,
          hd02.symm, hd12.symm, absurd rfl hne]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl
        exacts [hmem3 hu₀S hx0 hy0 (Finset.notMem_empty _) (Finset.notMem_empty _),
          hmem3 hu₁S hx1 hy1 (Finset.notMem_empty _) (Finset.notMem_empty _),
          hmem3 hu₂S hx2 hy2 (Finset.notMem_empty _) (Finset.notMem_empty _)]

end GoodTrianglesAndMatchingPigeonhole

section ClaimS1AndClaimS2

/-- Number of triangles in `𝓣₁` meeting `X` is at most `(X ∩ 𝓣.biUnion id).card`. -/
lemma card_filter_not_disjoint_le {V : Type*} [DecidableEq V]
    {𝓣 𝓣₁ : Finset (Finset V)} (h𝓣₁ : 𝓣₁ ⊆ 𝓣)
    (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint) (X : Finset V) :
    (𝓣₁.filter (fun T ↦ ¬ Disjoint T X)).card ≤ (X ∩ 𝓣.biUnion id).card := by
  classical
  let owner (z : V) : Finset V := if h : ∃ T ∈ 𝓣, z ∈ T then h.choose else ∅
  have hsub : 𝓣₁.filter (fun T ↦ ¬ Disjoint T X) ⊆ (X ∩ 𝓣.biUnion id).image owner := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT₁, hnd⟩
    obtain ⟨z, hzT, hzX⟩ := Finset.not_disjoint_iff.mp hnd
    have hT𝓣 : T ∈ 𝓣 := h𝓣₁ hT₁
    have hex : ∃ T' ∈ 𝓣, z ∈ T' := ⟨T, hT𝓣, hzT⟩
    have hch : owner z = T := by
      simp only [owner, hex, dite_true]
      by_contra hne
      exact Finset.disjoint_left.mp (h𝓣disj hex.choose_spec.1 hT𝓣 hne) hex.choose_spec.2 hzT
    exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr
      ⟨hzX, Finset.mem_biUnion.mpr ⟨T, hT𝓣, hzT⟩⟩, hch⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma mem_biUnion_of_clique {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hno : ¬ HasDisjointTriangles G k) {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (hk : 1 ≤ k) (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint) {T : Finset V} (hT : G.IsNClique 3 T) :
    ¬ Disjoint T (𝓣.biUnion id) := fun hdisj ↦
  hno (hasDisjointTriangles_of_union (𝓣₁ := {T}) (𝓣₂ := 𝓣)
    (fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ hT) h𝓣cl (by simp) h𝓣disj
    (fun _ hS T' hT' ↦ (Finset.mem_singleton.mp hS) ▸
      hdisj.mono_right (Finset.subset_biUnion_of_mem id hT'))
    (by rw [Finset.card_singleton, h𝓣card]; omega))

private lemma existsUnique_samePart_of_is3Clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {T : Finset V} (hT : G.IsNClique 3 T) (w : V) :
    ∃! u : V, u ∈ T ∧ SamePart A B C u w := by
  classical
  obtain ⟨⟨a, b, c⟩, ⟨ht, hTeq⟩, _⟩ :=
    hG.existsUnique_mem_tripartiteTriangleFinset (SimpleGraph.mem_cliqueFinset_iff.mpr hT)
  rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht
  rcases ht with ⟨haA, hbB, hcC, -, -, -⟩
  dsimp only at haA hbB hcC hTeq
  have huniq : ∀ {u₁ u₂ : V}, u₁ ∈ T → SamePart A B C u₁ w →
      u₂ ∈ T → SamePart A B C u₂ w → u₁ = u₂ := fun hu₁ hsp₁ hu₂ hsp₂ ↦ by
    by_contra hne
    exact not_samePart_of_adj hG (hT.1 hu₁ hu₂ hne)
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ hsp₁ (samePart_symm hsp₂))
  rcases hG.mem_parts w with hw | hw | hw
  · exact ⟨a, ⟨by rw [hTeq]; simp, Or.inl ⟨haA, hw⟩⟩,
      fun u hu ↦ huniq hu.1 hu.2 (by rw [hTeq]; simp) (Or.inl ⟨haA, hw⟩)⟩
  · exact ⟨b, ⟨by rw [hTeq]; simp, Or.inr (Or.inl ⟨hbB, hw⟩)⟩,
      fun u hu ↦ huniq hu.1 hu.2 (by rw [hTeq]; simp) (Or.inr (Or.inl ⟨hbB, hw⟩))⟩
  · exact ⟨c, ⟨by rw [hTeq]; simp, Or.inr (Or.inr ⟨hcC, hw⟩)⟩,
      fun u hu ↦ huniq hu.1 hu.2 (by rw [hTeq]; simp) (Or.inr (Or.inr ⟨hcC, hw⟩))⟩

/-- Unique vertex of `T` lying in the same tripartite part as `w`. -/
noncomputable def matchPartVtx {V : Type*} [Nonempty V] (A B C T : Finset V) (w : V) : V :=
  Classical.epsilon (fun u ↦ u ∈ T ∧ SamePart A B C u w)

/-- `matchPartVtx A B C T w` lies in `T` and in the same part as `w`. -/
lemma matchPartVtx_spec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {T : Finset V} (hT : G.IsNClique 3 T) (w : V) :
    matchPartVtx A B C T w ∈ T ∧ SamePart A B C (matchPartVtx A B C T w) w :=
  Classical.epsilon_spec (existsUnique_samePart_of_is3Clique hG hT w).exists

/-- Uniqueness of the vertex of `T` in the same part as `w`. -/
lemma matchPartVtx_unique {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {T : Finset V} (hT : G.IsNClique 3 T) {w u : V}
    (huT : u ∈ T) (hsp : SamePart A B C u w) :
    u = matchPartVtx A B C T w :=
  (existsUnique_samePart_of_is3Clique hG hT w).unique ⟨huT, hsp⟩ (matchPartVtx_spec hG hT w)

private lemma card_biUnion_inter_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (𝓣₀ : Finset (Finset V))
    (h𝓣₀ : ∀ T ∈ 𝓣₀, G.IsNClique 3 T) {X Y : Finset V}
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) :
    ((G.edgeFinset.filter (fun e ↦
        ∃ u ∈ 𝓣₀.biUnion id, ∃ v ∈ 𝓣₀.biUnion id, e = s(u, v))).filter
      (fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y))).card ≤ 𝓣₀.card * 𝓣₀.card := by
  let V₀ := 𝓣₀.biUnion id
  have hsub : ((G.edgeFinset.filter (fun e ↦ ∃ u ∈ V₀, ∃ v ∈ V₀, e = s(u, v))).filter
      (fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y))) ⊆
      ((V₀ ∩ X) ×ˢ (V₀ ∩ Y)).image (fun p ↦ s(p.1, p.2)) := fun e he ↦ by
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨u, hu, v, hv, rfl⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨x, hx, y, hy, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hu, hx⟩, Finset.mem_inter.mpr ⟨hv, hy⟩⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hv, hx⟩, Finset.mem_inter.mpr ⟨hu, hy⟩⟩, Sym2.eq_swap⟩
  have hpart_le : ∀ Z : Finset V, (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) → (V₀ ∩ Z).card ≤ 𝓣₀.card :=
    fun Z hZ ↦ by
      have hsubZ : V₀ ∩ Z ⊆ 𝓣₀.biUnion (fun T ↦ T ∩ Z) := fun w hw ↦ by
        rcases Finset.mem_inter.mp hw with ⟨hwV, hwZ⟩
        rcases Finset.mem_biUnion.mp hwV with ⟨T, hT, hwT⟩
        exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_inter.mpr ⟨hwT, hwZ⟩⟩
      refine ((Finset.card_le_card hsubZ).trans Finset.card_biUnion_le).trans ?_
      calc
        ∑ T ∈ 𝓣₀, (T ∩ Z).card ≤ ∑ _T ∈ 𝓣₀, 1 := Finset.sum_le_sum fun T hT ↦
          Finset.card_le_one.mpr fun a ha b hb ↦ by
            by_contra hne
            exact hZ a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
              ((h𝓣₀ T hT).1 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hne)
        _ = 𝓣₀.card := by simp
  have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product] at hc1
  exact hc1.trans (Nat.mul_le_mul (hpart_le X hXind) (hpart_le Y hYind))

/-- Replacing seeing-vertex triangles with `𝓣new ∪ 𝓣extra` yields `k` disjoint triangles. -/
lemma contradict_via_seeing_triangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 𝓣₁ 𝓣rem 𝓣extra : Finset (Finset V)} (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint) (h𝓣₁ : 𝓣₁ ⊆ 𝓣)
    {vGood : Finset V → V}
    (hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G (𝓣.biUnion id) (vGood T))
    {𝓘 : Finset (Finset V)} (h𝓘sub : 𝓘 ⊆ 𝓣₁) {F : Finset V}
    (hSF_le : (𝓘.image vGood).card + F.card ≤ 3)
    (hnot3 : ¬ ((𝓘.image vGood).card = 3 ∧
      ∀ u ∈ 𝓘.image vGood, ∀ v ∈ 𝓘.image vGood, SamePart A B C u v))
    (hnot2 : ¬ ((𝓘.image vGood).card = 2 ∧ F.card = 1 ∧ ∃ u ∈ 𝓘.image vGood,
      ∃ v ∈ 𝓘.image vGood, ∃ f ∈ F, u ≠ v ∧ SamePart A B C u v ∧ ¬ SamePart A B C u f))
    (hrem_sub : 𝓣rem ⊆ 𝓣) (hrem_disj_𝓘 : Disjoint 𝓣rem 𝓘)
    (hextra_cl : ∀ T ∈ 𝓣extra, G.IsNClique 3 T)
    (hextra_disj : (𝓣extra : Set (Finset V)).Pairwise Disjoint)
    (hextra_sub : ∀ T ∈ 𝓣extra, T ⊆ 𝓣.biUnion id ∪ F)
    (hextra_not_V₁ : ∀ T ∈ 𝓣extra, Disjoint T (𝓣₁.image vGood))
    (hextra_rem : ∀ P ∈ 𝓣extra, ∀ T ∈ 𝓣rem, Disjoint P T)
    (hcard_sum : 𝓣rem.card + (𝓘.image vGood).card + 𝓣extra.card = k) : False := by
  classical
  let V𝓣 := 𝓣.biUnion id
  let S := 𝓘.image vGood
  have hseen : ∀ v ∈ S, SeenByThreeDisjointEdges G V𝓣 v := fun v hv ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
    exact (hvGood T (h𝓘sub hT)).2
  have hSV : S ⊆ V𝓣 := fun v hv ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨T, h𝓣₁ (h𝓘sub hT), (hvGood T (h𝓘sub hT)).1⟩
  obtain ⟨𝓣new, h𝓣new_card, h𝓣new_cl, h𝓣new_disj, h𝓣new_sub⟩ :=
    exists_disjoint_seeing_triangles_of_le_three hG hseen hSV hSF_le hnot3 hnot2
  have hrem_new : ∀ T ∈ 𝓣rem, ∀ P ∈ 𝓣new, Disjoint T P := fun T hT P hP ↦
    Finset.disjoint_left.mpr fun z hzT hzP ↦ by
      rcases h𝓣new_sub P hP z hzP with hzS | ⟨hzV, _⟩
      · obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hzS
        have hTne : T ≠ T₀ := fun h ↦ Finset.disjoint_left.mp hrem_disj_𝓘 hT (h ▸ hT₀)
        exact Finset.disjoint_left.mp (h𝓣disj (hrem_sub hT) (h𝓣₁ (h𝓘sub hT₀)) hTne)
          hzT (hvGood T₀ (h𝓘sub hT₀)).1
      · exact hzV (Finset.mem_biUnion.mpr ⟨T, hrem_sub hT, hzT⟩)
  have hdisj_rn : Disjoint 𝓣rem 𝓣new := Finset.disjoint_left.mpr fun T hT hP ↦ by
    obtain ⟨z, hz⟩ :=
      Finset.card_pos.mp (by rw [(h𝓣cl T (hrem_sub hT)).card_eq]; decide : 0 < T.card)
    exact Finset.disjoint_left.mp (hrem_new T hT T hP) hz hz
  refine hno (hasDisjointTriangles_of_union (𝓣₁ := 𝓣rem ∪ 𝓣new) (𝓣₂ := 𝓣extra)
    (fun T hT ↦ (Finset.mem_union.mp hT).elim (fun h ↦ h𝓣cl T (hrem_sub h)) (h𝓣new_cl T))
    hextra_cl
    (fun T hT S' hS' hne ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hT) with h1 | h1 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hS') with h2 | h2
      exacts [h𝓣disj (hrem_sub h1) (hrem_sub h2) hne, hrem_new T h1 S' h2,
        (hrem_new S' h2 T h1).symm, h𝓣new_disj h1 h2 hne])
    hextra_disj
    (fun T hT P hP ↦ by
      rcases Finset.mem_union.mp hT with h | h
      · exact (hextra_rem P hP T h).symm
      · exact Finset.disjoint_left.mpr fun z hzT hzP ↦ by
          rcases h𝓣new_sub T h z hzT with hzS | ⟨hzV, hzF⟩
          · exact Finset.disjoint_left.mp (hextra_not_V₁ P hP) hzP
              (Finset.image_subset_image h𝓘sub hzS)
          · exact (Finset.mem_union.mp (hextra_sub P hP hzP)).elim hzV hzF)
    (by rw [Finset.card_union_of_disjoint hdisj_rn, h𝓣new_card, hcard_sum]))

/-- `Claim 1` (`arxiv.tex:520-525`): no `K_3` disjoint from `V₁ ∪ V(𝓣₂)`. -/
lemma claim_s2_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} (h𝓣₁ : 𝓣₁ ⊆ 𝓣) (h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁)
    {vGood : Finset V → V}
    (hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G (𝓣.biUnion id) (vGood T))
    {T : Finset V} (hT : G.IsNClique 3 T)
    (hTV₁ : Disjoint T (𝓣₁.image vGood)) (hTV₂ : Disjoint T (𝓣₂.biUnion id)) :
    False := by
  classical
  let V𝓣 := 𝓣.biUnion id
  let 𝓘 := 𝓣₁.filter (fun Tᵢ ↦ ¬ Disjoint Tᵢ T)
  have h𝓘sub : 𝓘 ⊆ 𝓣₁ := Finset.filter_subset _ _
  have h𝓘sub𝓣 : 𝓘 ⊆ 𝓣 := h𝓘sub.trans h𝓣₁
  have hvGood_inj : Set.InjOn vGood (𝓘 : Set (Finset V)) := fun T₁ h₁ T₂ h₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (h𝓣disj (h𝓘sub𝓣 h₁) (h𝓘sub𝓣 h₂) hne)
      (hvGood T₁ (h𝓘sub h₁)).1 (heq ▸ (hvGood T₂ (h𝓘sub h₂)).1)
  let S := 𝓘.image vGood
  let F : Finset V := T \ V𝓣
  have hS_card : S.card = 𝓘.card := Finset.card_image_of_injOn hvGood_inj
  have h𝓘_le_TV := card_filter_not_disjoint_le h𝓣₁ h𝓣disj T
  have hSF_le : S.card + F.card ≤ 3 := by
    have hs := Finset.card_inter_add_card_sdiff T V𝓣
    change 𝓘.card ≤ (T ∩ V𝓣).card at h𝓘_le_TV
    rw [hT.card_eq] at hs
    rw [hS_card]
    dsimp [F, V𝓣] at *
    omega
  have kill_samePart : ∀ u : V, (∀ z ∈ S, SamePart A B C z u) →
      ∀ w ∈ T, SamePart A B C w u → w ∈ F := fun u hSu w hwT hwu ↦ by
    by_contra hwF
    have hwV : w ∈ V𝓣 := by_contra fun hn ↦ hwF (Finset.mem_sdiff.mpr ⟨hwT, hn⟩)
    obtain ⟨T', hT', hwT'⟩ := Finset.mem_biUnion.mp hwV
    have hT'₁ : T' ∈ 𝓣₁ := by
      by_contra hn
      exact Finset.disjoint_left.mp hTV₂ hwT
        (Finset.mem_biUnion.mpr ⟨T', h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT', hn⟩, hwT'⟩)
    have hT'𝓘 : T' ∈ 𝓘 := Finset.mem_filter.mpr ⟨hT'₁, Finset.not_disjoint_iff.mpr ⟨w, hwT', hwT⟩⟩
    have hsp : SamePart A B C (vGood T') w := samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩
      (hSu _ (Finset.mem_image_of_mem vGood hT'𝓘)) (samePart_symm hwu)
    have heq : vGood T' = w := by
      by_contra hne
      exact not_samePart_of_adj hG ((h𝓣cl T' hT').1 (hvGood T' hT'₁).1 hwT' hne) hsp
    exact Finset.disjoint_left.mp hTV₁ hwT (heq ▸ Finset.mem_image_of_mem vGood hT'₁)
  have hnot3 : ¬ (S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, SamePart A B C u v) := by
    rintro ⟨hS3, hall⟩
    obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝓘.card)
    obtain ⟨w₀, _⟩ := Finset.card_pos.mp (by rw [hT.card_eq]; decide : 0 < T.card)
    have hw := @matchPartVtx_spec V _ _ ⟨w₀⟩ G A B C hG T hT (vGood T₀)
    have hwF := kill_samePart (vGood T₀)
      (fun z hz ↦ hall z hz _ (Finset.mem_image_of_mem vGood hT₀)) _ hw.1 hw.2
    have hs := Finset.card_inter_add_card_sdiff T V𝓣; rw [hT.card_eq] at hs
    have h3 : 3 ≤ (T ∩ V𝓣).card := hS3 ▸ hS_card ▸ h𝓘_le_TV
    have hF0 : F.card = 0 := by dsimp [F]; omega
    exact absurd (Finset.card_pos.mpr ⟨_, hwF⟩) (by omega)
  have hnot2 : ¬ (S.card = 2 ∧ F.card = 1 ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ f ∈ F,
      u ≠ v ∧ SamePart A B C u v ∧ ¬ SamePart A B C u f) := by
    rintro ⟨hS2, hF1, u, huS, v, hvS, f, hfF, huv, huv_sp, huf_np⟩
    have hSeq : ({u, v} : Finset V) = S := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩)
      (by rw [Finset.card_pair huv, hS2])
    have hw := @matchPartVtx_spec V _ _ ⟨u⟩ G A B C hG T hT u
    have hwF := kill_samePart u (fun z hz ↦ by
      rw [← hSeq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzv
      exacts [hzu ▸ samePart_refl hG _, hzv ▸ samePart_symm huv_sp]) _ hw.1 hw.2
    have hFeq : F = {f} := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_singleton.mpr (Finset.card_le_one.mp hF1.le x hx f hfF))
      (by rw [Finset.card_singleton, hF1])
    exact huf_np (samePart_symm ((Finset.mem_singleton.mp (hFeq ▸ hwF)) ▸ hw.2))
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    exact hno (hasDisjointTriangles_zero G)
  have hle_k : 𝓘.card ≤ k - 1 := h𝓣card ▸ Finset.card_le_card h𝓘sub𝓣
  exact contradict_via_seeing_triangles hG hno h𝓣cl h𝓣disj h𝓣₁ hvGood h𝓘sub hSF_le hnot3 hnot2
    Finset.sdiff_subset disjoint_sdiff_self_left
    (fun S' hS' ↦ (Finset.mem_singleton.mp hS') ▸ hT) (by simp)
    (fun S' hS' ↦ (Finset.mem_singleton.mp hS') ▸ fun w hwT ↦ by
      by_cases hwV : w ∈ V𝓣
      · exact Finset.mem_union_left _ hwV
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwT, hwV⟩))
    (fun S' hS' ↦ (Finset.mem_singleton.mp hS') ▸ hTV₁)
    (fun P hP T' hT' ↦ (Finset.mem_singleton.mp hP) ▸ by
      rcases Finset.mem_sdiff.mp hT' with ⟨hT'𝓣, hT'n⟩
      by_cases hT'₁ : T' ∈ 𝓣₁
      · exact (by
          by_contra hnd
          exact hT'n (Finset.mem_filter.mpr ⟨hT'₁, hnd⟩) : Disjoint T' T).symm
      · exact hTV₂.mono_right (Finset.subset_biUnion_of_mem id
          (h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT'𝓣, hT'₁⟩)))
    (by rw [Finset.card_sdiff_of_subset h𝓘sub𝓣, h𝓣card, Finset.card_singleton, hS_card]; omega)

private lemma claim_s1_cover_ti {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₂ : Finset (Finset V)} (h𝓣₂_sub : 𝓣₂ ⊆ 𝓣)
    (h𝓣₂_not : ∀ T ∈ 𝓣₂, ∀ v ∈ T, ¬ SeenByThreeDisjointEdges G (𝓣.biUnion id) v)
    {Tᵢ : Finset V} (hTᵢ : Tᵢ ∈ 𝓣₂) (s : Set V)
    (hs : ∀ z, z ∈ s ↔ z ∈ Tᵢ ∪ (Finset.univ \ 𝓣.biUnion id)) :
    ∃ Eᵢ : Finset (Sym2 V), Eᵢ ⊆ G.edgeFinset ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))).card ≤ 2 ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ B, ∃ v ∈ C, e = s(u, v))).card ≤ 2 ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ C, e = s(u, v))).card ≤ 2 ∧
      (∀ T : Finset V, G.IsNClique 3 T → T ⊆ Tᵢ ∪ (Finset.univ \ 𝓣.biUnion id) →
        (T ∩ Tᵢ).card ≤ 1 → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ Eᵢ) := by
  classical
  let V𝓣 := 𝓣.biUnion id
  let R := Finset.univ \ V𝓣
  have hTᵢ𝓣 : Tᵢ ∈ 𝓣 := h𝓣₂_sub hTᵢ
  have hTᵢcl : G.IsNClique 3 Tᵢ := h𝓣cl Tᵢ hTᵢ𝓣
  let Hᵢ := G.induce s
  let Tᵢ' : Finset s := Tᵢ.subtype (· ∈ s)
  have hHᵢ := isTripartiteWith_induce G hG s
  have hTᵢ' : Hᵢ.IsNClique 3 Tᵢ' := ⟨fun x hx y hy hne ↦ hTᵢcl.1
    (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (Subtype.coe_ne_coe.mpr hne), by
    rw [← hTᵢcl.card_eq]
    exact Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (hs x).mpr (Finset.mem_union_left _ hx)⟩, Finset.mem_subtype.mpr hx, rfl⟩)⟩
  have hno2 : ¬ HasDisjointTriangles Hᵢ 2 := by
    rw [hasDisjointTriangles_iff_fin]
    rintro ⟨P, hPcl, hPdisj⟩
    let toV : Fin 2 → Finset V := fun i ↦ (P i).map (Function.Embedding.subtype _)
    have htoV_cl : ∀ i, G.IsNClique 3 (toV i) := fun i ↦
      ⟨fun x hx y hy hne ↦ by
        rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
        exact (hPcl i).1 hx' hy' (fun heq ↦ hne (heq ▸ rfl)),
        by rw [Finset.card_map, (hPcl i).card_eq]⟩
    have htoV_disj : ∀ i j, i ≠ j → Disjoint (toV i) (toV j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases Finset.mem_map.mp hx1 with ⟨x', hx', rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨y', hy', heq⟩
        exact Finset.disjoint_left.mp (hPdisj hij) hx' (Subtype.ext heq.symm ▸ hy')
    have htoV_erase : ∀ i, ∀ T' ∈ 𝓣.erase Tᵢ, Disjoint (toV i) T' := fun i T' hT' ↦
      Finset.disjoint_left.mpr fun x hxP hxT' ↦ by
        rcases Finset.mem_map.mp hxP with ⟨x', _, rfl⟩
        rcases Finset.mem_union.mp ((hs x'.1).mp x'.2) with hxTᵢ | hxR
        · exact Finset.disjoint_left.mp (h𝓣disj (Finset.mem_erase.mp hT').2 hTᵢ𝓣
            (Finset.mem_erase.mp hT').1) hxT' hxTᵢ
        · exact (Finset.mem_sdiff.mp hxR).2
            (Finset.mem_biUnion.mpr ⟨T', (Finset.mem_erase.mp hT').2, hxT'⟩)
    have h01 : toV 0 ≠ toV 1 := fun h ↦ by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [(htoV_cl 0).card_eq]; decide : 0 < (toV 0).card)
      exact Finset.disjoint_left.mp (htoV_disj 0 1 (by decide)) hz (h ▸ hz)
    exact hno (hasDisjointTriangles_of_union (𝓣₁ := {toV 0, toV 1}) (𝓣₂ := 𝓣.erase Tᵢ)
      (fun S hS ↦ (Finset.mem_insert.mp hS).elim (· ▸ htoV_cl 0)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ htoV_cl 1))
      (fun S hS ↦ h𝓣cl S (Finset.mem_erase.mp hS).2)
      (fun S₁ h₁ S₂ h₂ hne ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        exacts [absurd rfl hne, htoV_disj 0 1 (by decide), htoV_disj 1 0 (by decide),
          absurd rfl hne])
      (h𝓣disj.mono (Finset.erase_subset _ _))
      (fun S hS T' hT' ↦ (Finset.mem_insert.mp hS).elim (· ▸ htoV_erase 0 T' hT')
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ htoV_erase 1 T' hT'))
      (by
        rw [Finset.card_pair h01, Finset.card_erase_of_mem hTᵢ𝓣, h𝓣card]
        have : 1 ≤ 𝓣.card := Finset.card_pos.mpr ⟨Tᵢ, hTᵢ𝓣⟩
        omega))
  have hseen : ∀ v ∈ Tᵢ', ∀ M : Hᵢ.Subgraph, M.IsMatching → Disjoint M.verts (Tᵢ' : Set s) →
      (∀ x y, M.Adj x y → EdgeSeesVertex Hᵢ x y v) → M.edgeSet.ncard ≤ 2 := by
    intro v hv M hM hMdisj hMsees
    let M' : G.Subgraph :=
      { verts := Subtype.val '' M.verts
        Adj := fun x y ↦ ∃ a b : s, a.1 = x ∧ b.1 = y ∧ M.Adj a b
        adj_sub := by rintro x y ⟨a, b, rfl, rfl, hab⟩; exact M.adj_sub hab
        edge_vert := by rintro x y ⟨a, b, rfl, rfl, hab⟩; exact ⟨a, hab.fst_mem, rfl⟩
        symm := ⟨by rintro x y ⟨a, b, rfl, rfl, hab⟩; exact ⟨b, a, rfl, rfl, hab.symm⟩⟩ }
    have hM'_match : M'.IsMatching := fun x ⟨a, ha, hx⟩ ↦ by
      obtain ⟨b, hb⟩ := hM ha
      exact ⟨b.1, ⟨a, b, hx, rfl, hb.1⟩, fun y ⟨a', b', ha', heq, hab'⟩ ↦
        heq ▸ congrArg Subtype.val (hb.2 b' (Subtype.ext (ha'.trans hx.symm) ▸ hab'))⟩
    have hM'_disj : Disjoint M'.verts (V𝓣 : Set V) := Set.disjoint_left.mpr
      fun x ⟨a, haM, hx⟩ haV ↦ (Finset.mem_union.mp ((hs a.1).mp a.2)).elim
        (fun haTᵢ ↦
          Set.disjoint_left.mp hMdisj haM (Finset.mem_coe.mpr (Finset.mem_subtype.mpr haTᵢ)))
        (fun haR ↦ (Finset.mem_sdiff.mp haR).2 (hx ▸ haV))
    have hncard_eq : M'.edgeSet.ncard = M.edgeSet.ncard := by
      have himg : M'.edgeSet = Sym2.map Subtype.val '' M.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [M', Set.mem_image, SimpleGraph.Subgraph.mem_edgeSet]
          refine ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨s(a, b), hab, ha ▸ hb ▸ rfl⟩, fun ⟨e', he', heq⟩ ↦ ?_⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(x, y) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            exacts [⟨a, b, ha, hb, he'⟩, ⟨b, a, hb, ha, he'.symm⟩]
      rw [himg]
      exact Set.ncard_image_of_injective M.edgeSet (Sym2.map.injective Subtype.val_injective)
    by_contra! hlt
    exact h𝓣₂_not Tᵢ hTᵢ v.1 (Finset.mem_subtype.mp hv) ⟨M', hM'_match, hM'_disj,
      fun x y ⟨a, b, ha, hb, hab⟩ ↦ ha ▸ hb ▸
        (edgeSeesVertex_iff G a.1 b.1 v.1).mpr ((edgeSeesVertex_iff Hᵢ a b v).mp (hMsees a b hab)),
      by omega⟩
  obtain ⟨E₀', hE₀'sub, _, hAB, hBC, hAC, hcf⟩ :=
    exists_deleteEdges_cliqueFree_of_intersecting_triangles Hᵢ hHᵢ hTᵢ' hno2 hseen
  let Eᵢ : Finset (Sym2 V) := E₀'.image (Sym2.map Subtype.val)
  have hcard_le : ∀ {X Y : Finset V},
      (E₀'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
        ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).card ≤ 2 →
      (Eᵢ.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 2 := fun {X Y} hle ↦ by
    have hsub : Eᵢ.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ⊆
        (E₀'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
          ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).image (Sym2.map Subtype.val) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heE, u, huX, v, hvY, rfl⟩
      rcases Finset.mem_image.mp heE with ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ a b =>
        change s(a.1, b.1) = s(u, v) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Finset.mem_image.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨he',
            a, Finset.mem_subtype.mpr (ha.symm ▸ huX),
            b, Finset.mem_subtype.mpr (hb.symm ▸ hvY), rfl⟩, congr_arg₂ (fun x y ↦ s(x, y)) ha hb⟩
        · exact Finset.mem_image.mpr ⟨s(b, a), Finset.mem_filter.mpr ⟨Sym2.eq_swap ▸ he',
            b, Finset.mem_subtype.mpr (hb.symm ▸ huX),
            a, Finset.mem_subtype.mpr (ha.symm ▸ hvY), rfl⟩,
            by change s(b.1, a.1) = s(u, v); rw [ha, hb, Sym2.eq_swap]⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hle
  refine ⟨Eᵢ, fun e he ↦ ?_, hcard_le hAB, hcard_le hBC, hcard_le hAC, fun T hT hTS hTTᵢ ↦ ?_⟩
  · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) ∈ G.edgeFinset
      exact SimpleGraph.mem_edgeFinset.mpr
        (by exact (SimpleGraph.mem_edgeFinset.mp (hE₀'sub he') : G.Adj a.1 b.1))
  · let T' : Finset s := T.subtype (· ∈ s)
    have hT'card : T'.card = 3 := by
      rw [← hT.card_eq]
      exact Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (hs x).mpr (hTS hx)⟩, Finset.mem_subtype.mpr hx, rfl⟩)
    by_contra! hnoE
    apply hcf T'
    refine ⟨fun x hx y hy hne ↦ ?_, hT'card⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hT.1 (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
      (Subtype.coe_ne_coe.mpr hne), ?_⟩
    rintro (heE | heTᵢ)
    · exact hnoE x.1 (Finset.mem_subtype.mp hx) y.1 (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hne) (Finset.mem_image.mpr ⟨s(x, y), heE, rfl⟩)
    · rw [Set.mk_mem_sym2_iff] at heTᵢ
      exact hne (Subtype.ext (Finset.card_le_one.mp hTTᵢ x.1
        (Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp hx, Finset.mem_subtype.mp heTᵢ.1⟩)
        y.1 (Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp hy, Finset.mem_subtype.mp heTᵢ.2⟩)))

/-- `Eq. (14)` (`S₁` cover bound, `arxiv.tex:504-515`): edge cover of `S₁` triangles. -/
lemma claim_s1_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} (h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁)
    (h𝓣₂_not : ∀ T ∈ 𝓣₂, ∀ v ∈ T, ¬ SeenByThreeDisjointEdges G (𝓣.biUnion id) v)
    (vGood : Finset V → V) :
    ∃ Q₁ : Finset (Sym2 V), Q₁ ⊆ G.edgeFinset ∧
      (∀ T : Finset V, G.IsNClique 3 T → Disjoint T (𝓣₁.image vGood) →
        (Disjoint T (𝓣₁.biUnion id \ 𝓣₁.image vGood) ∨ 2 ≤ (T ∩ 𝓣₂.biUnion id).card) →
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ Q₁) ∧
      (Q₁.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))).card ≤
        𝓣₂.card * 𝓣₂.card + 2 * 𝓣₂.card ∧
      (Q₁.filter (fun e ↦ ∃ u ∈ B, ∃ v ∈ C, e = s(u, v))).card ≤
        𝓣₂.card * 𝓣₂.card + 2 * 𝓣₂.card ∧
      (Q₁.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ C, e = s(u, v))).card ≤
        𝓣₂.card * 𝓣₂.card + 2 * 𝓣₂.card := by
  classical
  let V𝓣 := 𝓣.biUnion id
  let R : Finset V := Finset.univ \ V𝓣
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    exact hno (hasDisjointTriangles_zero G)
  have h𝓣₂_sub : 𝓣₂ ⊆ 𝓣 := h𝓣₂ ▸ Finset.sdiff_subset
  have hex_Ti : ∀ Tᵢ ∈ 𝓣₂, ∃ Eᵢ : Finset (Sym2 V), Eᵢ ⊆ G.edgeFinset ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))).card ≤ 2 ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ B, ∃ v ∈ C, e = s(u, v))).card ≤ 2 ∧
      (Eᵢ.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ C, e = s(u, v))).card ≤ 2 ∧
      (∀ T : Finset V, G.IsNClique 3 T → T ⊆ Tᵢ ∪ R → (T ∩ Tᵢ).card ≤ 1 →
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ Eᵢ) := fun Tᵢ hTᵢ ↦
    claim_s1_cover_ti G hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₂_sub h𝓣₂_not hTᵢ
      ((Tᵢ ∪ R : Finset V) : Set V) (fun _ ↦ Finset.mem_coe)
  let E_of (Tᵢ : Finset V) : Finset (Sym2 V) :=
    if h : Tᵢ ∈ 𝓣₂ then (hex_Ti Tᵢ h).choose else ∅
  have hE_sub : ∀ Tᵢ ∈ 𝓣₂, E_of Tᵢ ⊆ G.edgeFinset := fun Tᵢ hTᵢ ↦ by
    simp only [E_of, hTᵢ, dite_true]; exact (hex_Ti Tᵢ hTᵢ).choose_spec.1
  have hE_cov : ∀ Tᵢ ∈ 𝓣₂, ∀ T : Finset V, G.IsNClique 3 T → T ⊆ Tᵢ ∪ R → (T ∩ Tᵢ).card ≤ 1 →
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ E_of Tᵢ := fun Tᵢ hTᵢ ↦ by
    simp only [E_of, hTᵢ, dite_true]; exact (hex_Ti Tᵢ hTᵢ).choose_spec.2.2.2.2
  let Q₁ := (G.edgeFinset.filter (fun e ↦ ∃ u ∈ 𝓣₂.biUnion id, ∃ v ∈ 𝓣₂.biUnion id, e = s(u, v))) ∪
    𝓣₂.biUnion E_of
  have hQ₁_pair : ∀ {X Y : Finset V}, (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      (∀ Tᵢ ∈ 𝓣₂, ((E_of Tᵢ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 2) →
      (Q₁.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤
        𝓣₂.card * 𝓣₂.card + 2 * 𝓣₂.card := fun {X Y} hXind hYind hEi_le ↦ by
    have hbound := card_biUnion_inter_part G 𝓣₂
      (fun T hT ↦ h𝓣cl T (h𝓣₂_sub hT)) hXind hYind
    rw [Finset.filter_union, Finset.filter_biUnion]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hbound ?_)
    calc
      (𝓣₂.biUnion (fun Tᵢ ↦ (E_of Tᵢ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)))).card
        ≤ ∑ Tᵢ ∈ 𝓣₂, ((E_of Tᵢ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _Tᵢ ∈ 𝓣₂, 2 := Finset.sum_le_sum hEi_le
      _ = 2 * 𝓣₂.card := by simp [Nat.mul_comm]
  refine ⟨Q₁, fun e he ↦ (Finset.mem_union.mp he).elim (fun h ↦ (Finset.mem_filter.mp h).1)
    (fun h ↦ let ⟨Tᵢ, hTᵢ, heT⟩ := Finset.mem_biUnion.mp h; hE_sub Tᵢ hTᵢ heT),
    fun T hT hTV₁ hcase ↦ ?_,
    hQ₁_pair hG.2.2.2.2.1 hG.2.2.2.2.2.1 (fun Tᵢ hTᵢ ↦ by
      simp only [E_of, hTᵢ, dite_true]; exact (hex_Ti Tᵢ hTᵢ).choose_spec.2.1),
    hQ₁_pair hG.2.2.2.2.2.1 hG.2.2.2.2.2.2 (fun Tᵢ hTᵢ ↦ by
      simp only [E_of, hTᵢ, dite_true]; exact (hex_Ti Tᵢ hTᵢ).choose_spec.2.2.1),
    hQ₁_pair hG.2.2.2.2.1 hG.2.2.2.2.2.2 (fun Tᵢ hTᵢ ↦ by
      simp only [E_of, hTᵢ, dite_true]; exact (hex_Ti Tᵢ hTᵢ).choose_spec.2.2.2.1)⟩
  by_cases h2 : 2 ≤ (T ∩ 𝓣₂.biUnion id).card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T ∩ 𝓣₂.biUnion id).card)
    exact ⟨x, (Finset.mem_inter.mp hx).1, y, (Finset.mem_inter.mp hy).1, hxy,
      Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (hT.1 (Finset.mem_inter.mp hx).1
          (Finset.mem_inter.mp hy).1 hxy), x, (Finset.mem_inter.mp hx).2,
          y, (Finset.mem_inter.mp hy).2, rfl⟩)⟩
  · have hTV₂_disj := hcase.resolve_right h2
    have hdisj_T₁ : Disjoint T (𝓣₁.biUnion id) := Finset.disjoint_left.mpr fun w hwT hw1 ↦ by
      by_cases hmv : w ∈ 𝓣₁.image vGood
      · exact Finset.disjoint_left.mp hTV₁ hwT hmv
      · exact Finset.disjoint_left.mp hTV₂_disj hwT (Finset.mem_sdiff.mpr ⟨hw1, hmv⟩)
    have hmeet_T₂ : ¬ Disjoint T (𝓣₂.biUnion id) := fun hd ↦
      mem_biUnion_of_clique hno h𝓣card hk1 h𝓣cl h𝓣disj hT <| Finset.disjoint_right.mpr fun w hw ↦ by
        rcases Finset.mem_biUnion.mp hw with ⟨T', hT', hwT'⟩
        by_cases hT'₁ : T' ∈ 𝓣₁
        · exact Finset.disjoint_right.mp hdisj_T₁ (Finset.mem_biUnion.mpr ⟨T', hT'₁, hwT'⟩)
        · exact Finset.disjoint_right.mp hd (Finset.mem_biUnion.mpr
            ⟨T', h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT', hT'₁⟩, hwT'⟩)
    obtain ⟨w, hwT, hw2⟩ := Finset.not_disjoint_iff.mp hmeet_T₂
    obtain ⟨Tᵢ, hTᵢ, hwTᵢ⟩ := Finset.mem_biUnion.mp hw2
    have hT₂_one : (T ∩ 𝓣₂.biUnion id).card = 1 := by
      have : 0 < (T ∩ 𝓣₂.biUnion id).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwT, hw2⟩⟩
      omega
    have hTS : T ⊆ Tᵢ ∪ R := fun z hzT ↦ by
      by_cases hzw : z = w
      · exact Finset.mem_union_left _ (hzw ▸ hwTᵢ)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzV ↦ ?_⟩)
        obtain ⟨T', hT', hzT'⟩ := Finset.mem_biUnion.mp hzV
        by_cases hT'₁ : T' ∈ 𝓣₁
        · exact Finset.disjoint_left.mp hdisj_T₁ hzT (Finset.mem_biUnion.mpr ⟨T', hT'₁, hzT'⟩)
        · exact hzw (Finset.card_le_one.mp hT₂_one.le z (Finset.mem_inter.mpr ⟨hzT,
            Finset.mem_biUnion.mpr ⟨T', h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT', hT'₁⟩, hzT'⟩⟩)
            w (Finset.mem_inter.mpr ⟨hwT, hw2⟩))
    have hsub_inter : T ∩ Tᵢ ⊆ T ∩ 𝓣₂.biUnion id :=
      Finset.inter_subset_inter_left (Finset.subset_biUnion_of_mem id hTᵢ)
    obtain ⟨x, hxT, y, hyT, hxy, hxe⟩ :=
      hE_cov Tᵢ hTᵢ T hT hTS ((Finset.card_le_card hsub_inter).trans hT₂_one.le)
    exact ⟨x, hxT, y, hyT, hxy, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ, hxe⟩)⟩

end ClaimS1AndClaimS2

end Papers.arxiv_2503_05218
