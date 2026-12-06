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
public import Papers.arxiv_2503_05218.TriangleFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Main Triangle-Factor Theorem, Edge-Number Theorem, Tightness, and Disproofs

This module completes the formalization of Section 4 and its corresponding introduction results
from Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint triangles in
tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), strictly under standard Lean
axioms.

## Main declarations

- `triangleFactor_of_factorDensityCond`: repaired Section 4 `Theorem 4.2` (`arxiv.tex:605-633`,
  `672-676`), combining the boundary completeness case with covering small-degree (`< n / 2`)
  and large-deficit (`≤ 4n / 5`) vertices and finishing the balanced remainder via Hall's theorem.
- `factorDensityCond_of_factorEdgeCond`, `triangleFactor_of_factorEdgeCond`: equivalence with
  the edge-count formulation and repaired `Theorem 1.5` (`arxiv.tex:163-175`,
  `604`).
- `factorTightPartA`, `factorTightPartB`, `factorTightPartC`, `factorTightGraph`,
  `factorTightGraph_isTripartiteWith`, `factorEdgeCond_tightness`: explicit tightness
  construction from the Section 1 `Remark` (`arxiv.tex:178-180`, on `Theorem 1.5`)
  achieving equality in the first edge-number inequality and strict inequality in the other two
  without a triangle-factor.
- `literalFactorDensityCond_counterexample`, `not_literal_triangleFactor_of_densityCond`,
  `literalFactorEdgeCond_counterexample`, `not_literal_triangleFactor_of_edgeCond`: disproofs of
  the literal statements omitting `1 - 1 / n ≤ α, β, γ` and `0 ≤ α', β', γ'`.
- `exists_nonvacuous_factorDensityCond_and_factorEdgeCond`: non-vacuity witness on the complete
  balanced tripartite graph on `Fin (3 * 241)`.

## Source correspondence and formalization notes

- `arxiv.tex:605-633, 672-676`: Section 4 `Theorem 4.2` requires `1 - 1 / n ≤ α, β, γ`
  (`FactorDensityCond`) and `|S'_{ij}| ≤ 5` (so `|T₁ ∪ T₂| ≤ 18` rather than `12`); both leave
  ample room under `n > 240`.
- `arxiv.tex:163-175`: `Theorem 1.5` requires `0 ≤ α', β', γ'` (`FactorEdgeCond`).
- `arxiv.tex:178-180`: `Remark` writes `\beta^2` for `\beta n^2` and omits
  `E(G[B, C]) = (B × C) \ (B₁ × C₁)`; `factorTightGraph` implements the intended construction.
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section MainFactorDensityTheorem

variable {V : Type*}

private def largeDeficitVerts (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) : Finset V :=
  (U ∪ W).filter fun v ↦ 5 * partCrossDegree G U W v ≤ 4 * n

private lemma mem_largeDeficitVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) (v : V) :
    v ∈ largeDeficitVerts G U W n ↔ v ∈ U ∪ W ∧ 5 * partCrossDegree G U W v ≤ 4 * n := by
  simp [largeDeficitVerts]

private lemma sum_crossDegree_eq_card_interedges_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : ∑ u ∈ U, G.crossDegree W u = (G.interedges U W).card := by
  rw [SimpleGraph.sum_crossDegree_eq_card_filter_product, SimpleGraph.interedges_def]

private lemma card_interedges_compl_le_sub_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hdisj : Disjoint U W)
    (hU : U.card = n) (hW : W.card = n) (hn : 1 ≤ n)
    (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card) :
    (Gᶜ.interedges U W).card ≤ n - 1 := by
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl G hdisj
  rw [hU, hW] at hsum
  have hsq : n * n = n * (n - 1) + n := by zify [hn]; ring
  omega

private lemma card_side_largeDeficit [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W A : Finset V} {n : ℕ} (hdisj : Disjoint U W) (hAW : A ⊆ U)
    (hW : W.card = n) (hdeg : ∀ u ∈ A, 5 * G.crossDegree W u ≤ 4 * n) :
    A.card * n ≤ 5 * (Gᶜ.interedges A W).card := by
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl G (hdisj.mono_left hAW)
  rw [hW, ← sum_crossDegree_eq_card_interedges_main] at hsum
  have hmul : 5 * ∑ u ∈ A, G.crossDegree W u ≤ A.card * (4 * n) := by
    have hsum5 : ∑ u ∈ A, 5 * G.crossDegree W u ≤ ∑ _u ∈ A, 4 * n :=
      Finset.sum_le_sum fun u hu ↦ hdeg u hu
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum5
    exact hsum5
  have h5sum : 5 * (∑ u ∈ A, G.crossDegree W u) + 5 * (Gᶜ.interedges A W).card =
      5 * (A.card * n) := by omega
  have h4n : A.card * (4 * n) = 4 * (A.card * n) := by ring
  omega

private lemma card_largeDeficitVerts_le_five [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hdisj : Disjoint U W)
    (hU : U.card = n) (hW : W.card = n) (hn : 240 < n)
    (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card) :
    (largeDeficitVerts G U W n).card ≤ 5 := by
  set S' := largeDeficitVerts G U W n
  set A' := S' ∩ U
  set B' := S' ∩ W
  have hS'_sub : S' ⊆ U ∪ W := Finset.filter_subset _ _
  have hS'_eq : S' = A' ∪ B' := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, A', B']
    exact ⟨fun hv ↦ (Finset.mem_union.mp (hS'_sub hv)).elim
      (fun hu ↦ Or.inl ⟨hv, hu⟩) (fun hw ↦ Or.inr ⟨hv, hw⟩), fun h ↦ h.elim And.left And.left⟩
  have hAB'_disj : Disjoint A' B' :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hS'_card : S'.card = A'.card + B'.card := by
    rw [hS'_eq, Finset.card_union_of_disjoint hAB'_disj]
  have hcompl_le := card_interedges_compl_le_sub_one G hdisj hU hW (by omega) hedges
  have hA'_deg : ∀ u ∈ A', 5 * G.crossDegree W u ≤ 4 * n := fun u hu ↦ by
    have hmem := (mem_largeDeficitVerts_iff G U W n u).mp (Finset.mem_inter.mp hu).1
    simpa [partCrossDegree_left G (Finset.mem_inter.mp hu).2] using hmem.2
  have hB'_deg : ∀ w ∈ B', 5 * G.crossDegree U w ≤ 4 * n := fun w hw ↦ by
    have hmem := (mem_largeDeficitVerts_iff G U W n w).mp (Finset.mem_inter.mp hw).1
    simpa [partCrossDegree_right G hdisj (Finset.mem_inter.mp hw).2] using hmem.2
  have hEA_bound := card_side_largeDeficit G hdisj Finset.inter_subset_right hW hA'_deg
  have hEB_bound' := card_side_largeDeficit G hdisj.symm Finset.inter_subset_right hU hB'_deg
  have hEB_card_eq : (Gᶜ.interedges B' U).card = (Gᶜ.interedges U B').card :=
    card_interedges_comm Gᶜ B' U
  rw [hEB_card_eq] at hEB_bound'
  set EA := Gᶜ.interedges A' W
  set EB := Gᶜ.interedges U B'
  change A'.card * n ≤ 5 * EA.card at hEA_bound
  change B'.card * n ≤ 5 * EB.card at hEB_bound'
  have hEA_sub : EA ⊆ Gᶜ.interedges U W :=
    Gᶜ.interedges_mono Finset.inter_subset_right Finset.Subset.rfl
  have hEB_sub : EB ⊆ Gᶜ.interedges U W :=
    Gᶜ.interedges_mono Finset.Subset.rfl Finset.inter_subset_right
  have hEA_le : EA.card ≤ n - 1 := (Finset.card_le_card hEA_sub).trans hcompl_le
  have hEB_le : EB.card ≤ n - 1 := (Finset.card_le_card hEB_sub).trans hcompl_le
  have hA'_le4 : A'.card ≤ 4 := by
    by_contra hlt
    have h5 : 5 ≤ A'.card := by omega
    have := Nat.mul_le_mul_right n h5
    omega
  have hB'_le4 : B'.card ≤ 4 := by
    by_contra hlt
    have h5 : 5 ≤ B'.card := by omega
    have := Nat.mul_le_mul_right n h5
    omega
  have hunion_le : (EA ∪ EB).card ≤ n - 1 :=
    (Finset.card_le_card (Finset.union_subset hEA_sub hEB_sub)).trans hcompl_le
  have hinter_le : (EA ∩ EB).card ≤ A'.card * B'.card := by
    have hsub : EA ∩ EB ⊆ A' ×ˢ B' := fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_inter] at hab
      exact Finset.mem_product.mpr
        ⟨((SimpleGraph.mk_mem_interedges_iff Gᶜ).mp hab.1).1,
         ((SimpleGraph.mk_mem_interedges_iff Gᶜ).mp hab.2).2.1⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_product A' B').le
  have hinc := Finset.card_union_add_card_inter EA EB
  have hmul_ab : A'.card * B'.card ≤ 16 := Nat.mul_le_mul hA'_le4 hB'_le4
  by_contra h6
  have hge6 : 6 ≤ A'.card + B'.card := by omega
  have h6n : 6 * n ≤ (A'.card + B'.card) * n := Nat.mul_le_mul_right n hge6
  have hup : (A'.card + B'.card) * n ≤ 5 * (n - 1) + 5 * 16 := by nlinarith
  omega

private lemma triangleFactor_of_boundary_ordered [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ} (hn : 0 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ))
    (heAC : (G.interedges A C).card = n * (n - 1) + 1)
    (heBC : (G.interedges B C).card = n * (n - 1) + 1) :
    HasTriangleFactor G n := by
  rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with ⟨hAB, hAC, hBC, _, _, _, _⟩
  have hdens' := factorDensityCond_graph_rot_right G hdens
  have hineq := factorDensityCond_interedges_ineq hn hC hA hB hdens'
    (by rw [card_interedges_comm, heAC]; omega)
    (by rw [card_interedges_comm, heBC]; omega)
  rw [card_interedges_comm G C A, card_interedges_comm G C B, heAC, heBC] at hineq
  have hsub1 : n * (n - 1) + 1 - n * (n - 1) = 1 := by omega
  rw [hsub1, one_mul] at hineq
  have hAB_full : n * n ≤ (G.interedges A B).card := by omega
  have hsub_prod : G.interedges A B ⊆ A ×ˢ B := fun p hp ↦ by
    have hp' := (SimpleGraph.mk_mem_interedges_iff G).mp hp
    exact Finset.mem_product.mpr ⟨hp'.1, hp'.2.1⟩
  have hEq_prod : G.interedges A B = A ×ˢ B :=
    Finset.eq_of_subset_of_card_le hsub_prod (by rw [Finset.card_product, hA, hB]; exact hAB_full)
  have hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := fun x hx y hy ↦
    ((SimpleGraph.mk_mem_interedges_iff G).mp
      (hEq_prod ▸ Finset.mem_product.mpr ⟨hx, hy⟩)).2.2
  have hgt23 : n * (n - 1) < (G.interedges B C).card := by omega
  have hgt13 : n * (n - 1) < (G.interedges A C).card := by omega
  have hM23 := exists_perfectMatching_between_of_interedges_gt hBC hB hC hn hgt23
  have hM13 := exists_perfectMatching_between_of_interedges_gt hAC hA hC hn hgt13
  exact triangleFactor_of_complete_and_perfectMatchings G hG hA hB hC hcomp hM23 hM13

private lemma card_biUnion_triangles_inter_le {G : SimpleGraph V} [DecidableEq V]
    {W : Finset V} (hW : ∀ u ∈ W, ∀ w ∈ W, ¬ G.Adj u w)
    {𝓣 : Finset (Finset V)} (hcl : ∀ T ∈ 𝓣, G.IsNClique 3 T) :
    (𝓣.biUnion id ∩ W).card ≤ 𝓣.card := by
  rw [Finset.biUnion_inter]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ T ∈ 𝓣, (T ∩ W).card
      ≤ ∑ _T ∈ 𝓣, 1 := Finset.sum_le_sum fun T hT ↦ Finset.card_le_one.mpr fun u hu w hw ↦ by
        by_contra hne
        have hu' := Finset.mem_inter.mp hu
        have hw' := Finset.mem_inter.mp hw
        exact hW u hu'.2 w hw'.2 ((hcl T hT).1 hu'.1 hw'.1 hne)
    _ = 𝓣.card := by simp

private lemma exists_disjoint_triangle_of_not_small_ordered [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ}
    (hn : 240 < n) (hG : G.IsTripartiteWith A B C)
    (hB : B.card = n) (hC : C.card = n)
    (heBC : n * (n - 1) + 1 ≤ (G.interedges B C).card)
    {𝓣 : Finset (Finset V)} (h𝓣_card : 𝓣.card ≤ 17)
    (h𝓣_cl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    {v : V} (hvA : v ∈ A) (hvU : v ∉ 𝓣.biUnion id)
    (hvAB : v ∉ smallCrossDegreeVerts G A B n)
    (hvAC : v ∉ smallCrossDegreeVerts G A C n) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ v ∈ T ∧ ∀ T₀ ∈ 𝓣, Disjoint T₀ T := by
  classical
  rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with
    ⟨_, _, hBC, _, _, hB_ind, hC_ind⟩
  have hdB : n ≤ 2 * G.crossDegree B v := by
    have hnot := mt (fun h ↦ (mem_smallCrossDegreeVerts_iff G A B n v).mpr
      ⟨Finset.mem_union_left _ hvA, h⟩) hvAB
    rw [partCrossDegree_left G hvA] at hnot
    omega
  have hdC : n ≤ 2 * G.crossDegree C v := by
    have hnot := mt (fun h ↦ (mem_smallCrossDegreeVerts_iff G A C n v).mpr
      ⟨Finset.mem_union_left _ hvA, h⟩) hvAC
    rw [partCrossDegree_left G hvA] at hnot
    omega
  set B' := G.crossNeighbors B v \ 𝓣.biUnion id
  set C' := G.crossNeighbors C v \ 𝓣.biUnion id
  have hB'_sub : B' ⊆ B := fun b hb ↦
    ((SimpleGraph.mem_crossNeighbors_iff G B v b).mp (Finset.mem_sdiff.mp hb).1).1
  have hC'_sub : C' ⊆ C := fun c hc ↦
    ((SimpleGraph.mem_crossNeighbors_iff G C v c).mp (Finset.mem_sdiff.mp hc).1).1
  have hU_B := card_biUnion_triangles_inter_le hB_ind h𝓣_cl
  have hU_C := card_biUnion_triangles_inter_le hC_ind h𝓣_cl
  have hB'_card : G.crossDegree B v - 𝓣.card ≤ B'.card := by
    have h1 := Finset.card_le_card (fun b hb ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).2,
      ((SimpleGraph.mem_crossNeighbors_iff G B v b).mp (Finset.mem_inter.mp hb).1).1⟩ :
        G.crossNeighbors B v ∩ 𝓣.biUnion id ⊆ 𝓣.biUnion id ∩ B)
    have h2 := Finset.card_sdiff_add_card_inter (G.crossNeighbors B v) (𝓣.biUnion id)
    change B'.card + (G.crossNeighbors B v ∩ 𝓣.biUnion id).card =
      (G.crossNeighbors B v).card at h2
    have h3 := G.crossDegree_def B v
    omega
  have hC'_card : G.crossDegree C v - 𝓣.card ≤ C'.card := by
    have h1 := Finset.card_le_card (fun c hc ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).2,
      ((SimpleGraph.mem_crossNeighbors_iff G C v c).mp (Finset.mem_inter.mp hc).1).1⟩ :
        G.crossNeighbors C v ∩ 𝓣.biUnion id ⊆ 𝓣.biUnion id ∩ C)
    have h2 := Finset.card_sdiff_add_card_inter (G.crossNeighbors C v) (𝓣.biUnion id)
    change C'.card + (G.crossNeighbors C v ∩ 𝓣.biUnion id).card =
      (G.crossNeighbors C v).card at h2
    have h3 := G.crossDegree_def C v
    omega
  have hB'_ge : n - 34 ≤ 2 * B'.card := by omega
  have hC'_ge : n - 34 ≤ 2 * C'.card := by omega
  have hcompl_BC := card_interedges_compl_le_sub_one G hBC hB hC (by omega) heBC
  have hcompl_sub : (Gᶜ.interedges B' C').card ≤ n - 1 :=
    (Finset.card_le_card (Gᶜ.interedges_mono hB'_sub hC'_sub)).trans hcompl_BC
  have hsum' := SimpleGraph.card_interedges_add_card_interedges_compl G (hBC.mono hB'_sub hC'_sub)
  have hlt : (Gᶜ.interedges B' C').card < B'.card * C'.card := by
    have h4 : 4 * (n - 1) < (n - 34) * (n - 34) := by
      zify [(by omega : 34 ≤ n), (by omega : 1 ≤ n)]; nlinarith
    have hmul := Nat.mul_le_mul hB'_ge hC'_ge
    nlinarith
  obtain ⟨⟨b, c⟩, hbc⟩ := Finset.card_pos.mp (by omega : 0 < (G.interedges B' C').card)
  rw [SimpleGraph.mk_mem_interedges_iff] at hbc
  have hb_mem := (SimpleGraph.mem_crossNeighbors_iff G B v b).mp (Finset.mem_sdiff.mp hbc.1).1
  have hc_mem := (SimpleGraph.mem_crossNeighbors_iff G C v c).mp (Finset.mem_sdiff.mp hbc.2.1).1
  refine ⟨{v, b, c}, SimpleGraph.is3Clique_triple_iff.mpr ⟨hb_mem.2, hc_mem.2, hbc.2.2⟩,
    by simp, fun T₀ hT₀ ↦ ?_⟩
  refine Finset.disjoint_right.mpr fun x hx hmem ↦ ?_
  have hxU : x ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨T₀, hT₀, hmem⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hvU hxU
  · exact (Finset.mem_sdiff.mp hbc.1).2 hxU
  · exact (Finset.mem_sdiff.mp hbc.2.1).2 hxU

private lemma exists_cover_largeDeficit [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 240 < n)
    (hG : G.IsTripartiteWith V₁ V₂ V₃) (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (he12 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₂).card)
    (he13 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₃).card)
    (he23 : n * (n - 1) + 1 ≤ (G.interedges V₂ V₃).card)
    {𝓣₁ : Finset (Finset V)} (h𝓣₁_card : 𝓣₁.card ≤ 3)
    (h𝓣₁_cl : ∀ T ∈ 𝓣₁, G.IsNClique 3 T)
    (h𝓣₁_pw : (𝓣₁ : Set (Finset V)).Pairwise Disjoint)
    (h𝓣₁_cov : smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n ⊆ 𝓣₁.biUnion id) :
    ∃ 𝓣 : Finset (Finset V), 𝓣.card ≤ 18 ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧
      (𝓣 : Set (Finset V)).Pairwise Disjoint ∧
      largeDeficitVerts G V₁ V₂ n ∪ largeDeficitVerts G V₁ V₃ n ∪
        largeDeficitVerts G V₂ V₃ n ⊆ 𝓣.biUnion id := by
  classical
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  set S := smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
    smallCrossDegreeVerts G V₂ V₃ n
  set S' := largeDeficitVerts G V₁ V₂ n ∪ largeDeficitVerts G V₁ V₃ n ∪
    largeDeficitVerts G V₂ V₃ n
  have hS'_card : S'.card ≤ 15 := by
    have c1 := card_largeDeficitVerts_le_five G h12 h1 h2 hn he12
    have c2 := card_largeDeficitVerts_le_five G h13 h1 h3 hn he13
    have c3 := card_largeDeficitVerts_le_five G h23 h2 h3 hn he23
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (by omega)) c3)
  have hstep : ∀ k : ℕ, ∀ 𝓣 : Finset (Finset V),
      (S' \ 𝓣.biUnion id).card ≤ k →
      (∀ T ∈ 𝓣, G.IsNClique 3 T) →
      (𝓣 : Set (Finset V)).Pairwise Disjoint →
      S ⊆ 𝓣.biUnion id →
      𝓣.card + (S' \ 𝓣.biUnion id).card ≤ 18 →
      ∃ 𝓣' : Finset (Finset V), 𝓣'.card ≤ 18 ∧ (∀ T ∈ 𝓣', G.IsNClique 3 T) ∧
        (𝓣' : Set (Finset V)).Pairwise Disjoint ∧ S' ⊆ 𝓣'.biUnion id := by
    intro k
    induction k with
    | zero =>
      intro 𝓣 hk hcl hpw _ hbound
      have h0 : S' \ 𝓣.biUnion id = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨𝓣, by omega, hcl, hpw, Finset.sdiff_eq_empty_iff_subset.mp h0⟩
    | succ k ih =>
      intro 𝓣 hk hcl hpw hcov hbound
      by_cases hle : (S' \ 𝓣.biUnion id).card ≤ k
      · exact ih 𝓣 hle hcl hpw hcov hbound
      have hpos : 0 < (S' \ 𝓣.biUnion id).card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hvS' := (Finset.mem_sdiff.mp hv).1
      have hvU : v ∉ 𝓣.biUnion id := (Finset.mem_sdiff.mp hv).2
      have hvS : v ∉ S := fun h ↦ hvU (hcov h)
      have hv12 : v ∉ smallCrossDegreeVerts G V₁ V₂ n := fun h ↦
        hvS (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hv13 : v ∉ smallCrossDegreeVerts G V₁ V₃ n := fun h ↦
        hvS (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hv23 : v ∉ smallCrossDegreeVerts G V₂ V₃ n := fun h ↦
        hvS (Finset.mem_union_right _ h)
      have h𝓣_17 : 𝓣.card ≤ 17 := by omega
      have hT : ∃ T : Finset V, G.IsNClique 3 T ∧ v ∈ T ∧ ∀ T₀ ∈ 𝓣, Disjoint T₀ T := by
        rcases hG.mem_parts v with hv1 | hv2 | hv3
        · exact exists_disjoint_triangle_of_not_small_ordered G hn hG h2 h3 he23 h𝓣_17 hcl
            hv1 hvU hv12 hv13
        · exact exists_disjoint_triangle_of_not_small_ordered G hn hG.symm_xy h1 h3 he13 h𝓣_17 hcl
            hv2 hvU (by rwa [smallCrossDegreeVerts_comm G h12 n]) hv23
        · exact exists_disjoint_triangle_of_not_small_ordered G hn hG.rotate_right h1 h2 he12
            h𝓣_17 hcl hv3 hvU (by rw [smallCrossDegreeVerts_comm G h13 n]; exact hv13)
            (by rw [smallCrossDegreeVerts_comm G h23 n]; exact hv23)
      obtain ⟨T, hTcl, hvT, hTdisj⟩ := hT
      have hpw' : ((insert T 𝓣 : Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint := by
        rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        exact ⟨hpw, fun T₀ hT₀ _ ↦ (hTdisj T₀ hT₀).symm⟩
      have hcov' : S ⊆ (insert T 𝓣).biUnion id := hcov.trans fun w hw ↦ by
        obtain ⟨T₀, hT₀, hw₀⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_biUnion.mpr ⟨T₀, Finset.mem_insert_of_mem hT₀, hw₀⟩
      have hsdiff_sub : S' \ (insert T 𝓣).biUnion id ⊆ (S' \ 𝓣.biUnion id).erase v := by
        intro w hw
        obtain ⟨hwS', hwU'⟩ := Finset.mem_sdiff.mp hw
        have hwv : w ≠ v := fun h ↦
          hwU' (Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_self _ _, h ▸ hvT⟩)
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨hwS', fun hwU ↦ hwU' <| by
          obtain ⟨T₀, hT₀, h⟩ := Finset.mem_biUnion.mp hwU
          exact Finset.mem_biUnion.mpr ⟨T₀, Finset.mem_insert_of_mem hT₀, h⟩⟩⟩
      have hsdiff_le : (S' \ (insert T 𝓣).biUnion id).card ≤ (S' \ 𝓣.biUnion id).card - 1 := by
        have := Finset.card_le_card hsdiff_sub
        rwa [Finset.card_erase_of_mem hv] at this
      have hcard_ins : (insert T 𝓣).card ≤ 𝓣.card + 1 := Finset.card_insert_le T 𝓣
      refine ih (insert T 𝓣) (by omega)
        (fun T₀ hT₀ ↦ (Finset.mem_insert.mp hT₀).elim (fun h ↦ h ▸ hTcl) (hcl T₀))
        hpw' hcov' (by omega)
  have hdiff_le : (S' \ 𝓣₁.biUnion id).card ≤ 15 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hS'_card
  exact hstep 15 𝓣₁ hdiff_le h𝓣₁_cl h𝓣₁_pw h𝓣₁_cov (by omega)

private lemma card_inter_biUnion_triangles_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ V₃ : Finset V} (hG : G.IsTripartiteWith V₁ V₂ V₃)
    {𝓣 : Finset (Finset V)} (hcl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (hdisj : (𝓣 : Set (Finset V)).Pairwise Disjoint) :
    (𝓣.biUnion id ∩ V₁).card = 𝓣.card ∧
    (𝓣.biUnion id ∩ V₂).card = 𝓣.card ∧
    (𝓣.biUnion id ∩ V₃).card = 𝓣.card := by
  classical
  have one : ∀ T ∈ 𝓣, (T ∩ V₁).card = 1 ∧ (T ∩ V₂).card = 1 ∧ (T ∩ V₃).card = 1 :=
    fun T hT ↦ by
      obtain ⟨⟨v₁, v₂, v₃⟩, ⟨hm, hTeq⟩, _⟩ :=
        hG.existsUnique_mem_tripartiteTriangleFinset
          (SimpleGraph.mem_cliqueFinset_iff.mpr (hcl T hT))
      rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at hm
      rcases hm with ⟨hv₁, hv₂, hv₃, _, _, _⟩
      rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
      dsimp only at hv₁ hv₂ hv₃ hTeq
      have aux : ∀ {a b c : V} {A B C : Finset V}, a ∈ A → b ∈ B → c ∈ C →
          Disjoint A B → Disjoint A C → ({a, b, c} ∩ A).card = 1 :=
        fun {a b c A B C} ha hb hc hAB hAC ↦ by
          suffices ({a, b, c} : Finset V) ∩ A = {a} by rw [this, Finset.card_singleton]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩
          rcases hx with rfl | rfl | rfl
          · rfl
          · exact absurd hb (Finset.disjoint_left.mp hAB hxA)
          · exact absurd hc (Finset.disjoint_left.mp hAC hxA)
      have h2 : T = {v₂, v₁, v₃} := by rw [hTeq, Finset.insert_comm]
      have h3 : T = {v₃, v₁, v₂} := by rw [hTeq]; ext; simp [or_comm, or_left_comm]
      exact ⟨hTeq ▸ aux hv₁ hv₂ hv₃ h12 h13, h2 ▸ aux hv₂ hv₁ hv₃ h12.symm h23,
        h3 ▸ aux hv₃ hv₁ hv₂ h13.symm h23.symm⟩
  have sum_eq : ∀ W : Finset V, (∀ T ∈ 𝓣, (T ∩ W).card = 1) →
      (𝓣.biUnion id ∩ W).card = 𝓣.card := fun W hW ↦ by
    rw [Finset.biUnion_inter]
    change (𝓣.biUnion fun T ↦ T ∩ W).card = 𝓣.card
    rw [Finset.card_biUnion fun T₁ h1 T₂ h2 hne ↦
      (hdisj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left]
    simp [Finset.sum_congr rfl fun T hT ↦ hW T hT]
  exact ⟨sum_eq V₁ fun T hT ↦ (one T hT).1, sum_eq V₂ fun T hT ↦ (one T hT).2.1,
    sum_eq V₃ fun T hT ↦ (one T hT).2.2⟩

private lemma triangleFactor_of_general [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 240 < n)
    (hG : G.IsTripartiteWith V₁ V₂ V₃) (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (he12 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₂).card)
    (he13 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₃).card)
    (he23 : n * (n - 1) + 1 ≤ (G.interedges V₂ V₃).card)
    (htwo : (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card) ∨
      (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card) ∨
      (n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card)) :
    HasTriangleFactor G n := by
  classical
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  obtain ⟨𝓣₁, h𝓣₁_card, h𝓣₁_cl, h𝓣₁_pw, h𝓣₁_cov, _⟩ :=
    exists_disjoint_triangles_cover_small_degree G hn hG h1 h2 h3 hdens htwo
  obtain ⟨𝓣, h𝓣_card, h𝓣_cl, h𝓣_pw, h𝓣_cov⟩ := exists_cover_largeDeficit G hn hG h1 h2 h3
    he12 he13 he23 h𝓣₁_card h𝓣₁_cl h𝓣₁_pw h𝓣₁_cov
  have hU_inter := card_inter_biUnion_triangles_eq hG h𝓣_cl h𝓣_pw
  set U := 𝓣.biUnion id
  set t := 𝓣.card
  set m := n - t
  have hUV₁ : (U ∩ V₁).card = t := hU_inter.1
  have hUV₂ : (U ∩ V₂).card = t := hU_inter.2.1
  have hUV₃ : (U ∩ V₃).card = t := hU_inter.2.2
  set R₁ := V₁ \ U
  set R₂ := V₂ \ U
  set R₃ := V₃ \ U
  have hR₁_card : R₁.card = m := by
    have hs := Finset.card_sdiff_add_card_inter V₁ U
    rw [Finset.inter_comm] at hs
    change R₁.card + (U ∩ V₁).card = V₁.card at hs
    omega
  have hR₂_card : R₂.card = m := by
    have hs := Finset.card_sdiff_add_card_inter V₂ U
    rw [Finset.inter_comm] at hs
    change R₂.card + (U ∩ V₂).card = V₂.card at hs
    omega
  have hR₃_card : R₃.card = m := by
    have hs := Finset.card_sdiff_add_card_inter V₃ U
    rw [Finset.inter_comm] at hs
    change R₃.card + (U ∩ V₃).card = V₃.card at hs
    omega
  have hR12 : Disjoint R₁ R₂ := h12.mono Finset.sdiff_subset Finset.sdiff_subset
  have hR13 : Disjoint R₁ R₃ := h13.mono Finset.sdiff_subset Finset.sdiff_subset
  have hR23 : Disjoint R₂ R₃ := h23.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdeg_rem : ∀ {A B : Finset V}, Disjoint A B → (U ∩ B).card = t →
      (∀ v ∈ A \ U, 4 * n < 5 * partCrossDegree G A B v) →
      ∀ v ∈ A \ U, 4 * n + 1 ≤ 5 * (G.neighborsIn (B \ U) {v}).card + 5 * t := by
    intro A B hAB hUB hlarge v hv
    have hvA := (Finset.mem_sdiff.mp hv).1
    have h4n := hlarge v hv
    rw [partCrossDegree_left G hvA] at h4n
    have hnb_sub : G.crossNeighbors B v \ U ⊆ G.neighborsIn (B \ U) {v} := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborsIn]
      have h1 := (SimpleGraph.mem_crossNeighbors_iff G B v w).mp (Finset.mem_sdiff.mp hw).1
      exact ⟨Finset.mem_sdiff.mpr ⟨h1.1, (Finset.mem_sdiff.mp hw).2⟩, v,
        Finset.mem_singleton_self _, h1.2⟩
    have hle_inter := Finset.card_le_card (fun w hw ↦ Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hw).2,
       ((SimpleGraph.mem_crossNeighbors_iff G B v w).mp (Finset.mem_inter.mp hw).1).1⟩ :
        G.crossNeighbors B v ∩ U ⊆ U ∩ B)
    have hsum := Finset.card_sdiff_add_card_inter (G.crossNeighbors B v) U
    have hcd := G.crossDegree_def B v
    have hnb_card := Finset.card_le_card hnb_sub
    omega
  have hnot_12 : ∀ v ∈ R₁, 4 * n < 5 * partCrossDegree G V₁ V₂ v := fun v hv ↦ by
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_largeDeficitVerts_iff G V₁ V₂ n v).mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1, by omega⟩))))
  have hnot_21 : ∀ v ∈ R₂, 4 * n < 5 * partCrossDegree G V₂ V₁ v := fun v hv ↦ by
    rw [partCrossDegree_comm G h12]
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_largeDeficitVerts_iff G V₁ V₂ n v).mpr
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1, by omega⟩))))
  have hnot_13 : ∀ v ∈ R₁, 4 * n < 5 * partCrossDegree G V₁ V₃ v := fun v hv ↦ by
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_largeDeficitVerts_iff G V₁ V₃ n v).mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1, by omega⟩))))
  have hnot_31 : ∀ v ∈ R₃, 4 * n < 5 * partCrossDegree G V₃ V₁ v := fun v hv ↦ by
    rw [partCrossDegree_comm G h13]
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_largeDeficitVerts_iff G V₁ V₃ n v).mpr
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1, by omega⟩))))
  have hnot_23 : ∀ v ∈ R₂, 4 * n < 5 * partCrossDegree G V₂ V₃ v := fun v hv ↦ by
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_right _
      ((mem_largeDeficitVerts_iff G V₂ V₃ n v).mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1, by omega⟩)))
  have hnot_32 : ∀ v ∈ R₃, 4 * n < 5 * partCrossDegree G V₃ V₂ v := fun v hv ↦ by
    rw [partCrossDegree_comm G h23]
    by_contra hle
    exact (Finset.mem_sdiff.mp hv).2 (h𝓣_cov (Finset.mem_union_right _
      ((mem_largeDeficitVerts_iff G V₂ V₃ n v).mpr
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1, by omega⟩)))
  have hd12 : ∀ u ∈ R₁, m ≤ 2 * (G.neighborsIn R₂ {u}).card := fun u hu ↦ by
    have hrem : 4 * n + 1 ≤ 5 * (G.neighborsIn R₂ {u}).card + 5 * t :=
      hdeg_rem h12 hUV₂ hnot_12 u hu
    omega
  have hd21 : ∀ w ∈ R₂, m ≤ 2 * (G.neighborsIn R₁ {w}).card := fun w hw ↦ by
    have hrem : 4 * n + 1 ≤ 5 * (G.neighborsIn R₁ {w}).card + 5 * t :=
      hdeg_rem h12.symm hUV₁ hnot_21 w hw
    omega
  obtain ⟨f, hf_adj, hf_bij⟩ :=
    exists_bijOn_matching_of_hall_degree hR12 hR₁_card hR₂_card hd12 hd21
  let H : SimpleGraph V :=
    { Adj := fun u w ↦ (u ∈ R₁ ∧ w ∈ R₃ ∧ G.Adj u w ∧ G.Adj (f u) w) ∨
        (w ∈ R₁ ∧ u ∈ R₃ ∧ G.Adj w u ∧ G.Adj (f w) u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ h.elim (fun h1 ↦ Finset.disjoint_left.mp hR13 h1.1 h1.2.1)
        (fun h1 ↦ Finset.disjoint_left.mp hR13 h1.1 h1.2.1)⟩ }
  have hall_comb : ∀ {W A B : Finset V}, W.card = m → A ⊆ W → B ⊆ W →
      4 * n + 1 ≤ 5 * A.card + 5 * t → 4 * n + 1 ≤ 5 * B.card + 5 * t →
      m ≤ 2 * (A ∩ B).card := fun {W A B} hW hAW hBW hA hB ↦ by
    have h1 := Finset.card_le_card (Finset.union_subset hAW hBW)
    have h2 := Finset.card_union_add_card_inter A B
    omega
  have hH1 : ∀ u ∈ R₁, m ≤ 2 * (H.neighborsIn R₃ {u}).card := fun u hu ↦ by
    have hsub : G.neighborsIn R₃ {u} ∩ G.neighborsIn R₃ {f u} ⊆ H.neighborsIn R₃ {u} :=
        fun w hw ↦ by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborsIn, SimpleGraph.mem_neighborsIn] at hw
      rcases hw with ⟨⟨hwR, x1, hx1, hadj1⟩, ⟨_, x2, hx2, hadj2⟩⟩
      rw [Finset.mem_singleton] at hx1 hx2
      rw [hx1] at hadj1
      rw [hx2] at hadj2
      exact SimpleGraph.mem_neighborsIn.mpr ⟨hwR, u, Finset.mem_singleton_self _,
        Or.inl ⟨hu, hwR, hadj1, hadj2⟩⟩
    have hm1 := hall_comb hR₃_card (SimpleGraph.neighborsIn_subset G R₃ {u})
      (SimpleGraph.neighborsIn_subset G R₃ {f u})
      (hdeg_rem h13 hUV₃ hnot_13 u hu)
      (hdeg_rem h23 hUV₃ hnot_23 (f u) (hf_adj u hu).1)
    have hcard := Finset.card_le_card hsub
    omega
  have hH3 : ∀ w ∈ R₃, m ≤ 2 * (H.neighborsIn R₁ {w}).card := fun w hw ↦ by
    set A₁ := G.neighborsIn R₁ {w}
    set A₂ := R₁.filter (fun u ↦ f u ∈ G.neighborsIn R₂ {w})
    have hA₂_card : A₂.card = (G.neighborsIn R₂ {w}).card := by
      have himg : A₂.image f = G.neighborsIn R₂ {w} := by
        ext y
        simp only [Finset.mem_image, A₂, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hy⟩, rfl⟩; exact hy
        · intro hy
          have hyR₂ : y ∈ R₂ := SimpleGraph.neighborsIn_subset G R₂ {w} hy
          obtain ⟨u, huR₁, rfl⟩ := hf_bij.2.2 hyR₂
          exact ⟨u, ⟨huR₁, hy⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injOn (hf_bij.injOn.mono (Finset.filter_subset _ _))]
    have hsub : A₁ ∩ A₂ ⊆ H.neighborsIn R₁ {w} := fun u hu ↦ by
      rw [Finset.mem_inter] at hu
      have h1 := SimpleGraph.mem_neighborsIn.mp hu.1
      have h2 := Finset.mem_filter.mp hu.2
      have h3 := SimpleGraph.mem_neighborsIn.mp h2.2
      rcases h1 with ⟨huR₁, x1, hx1, hadj1⟩
      rcases h3 with ⟨_, x2, hx2, hadj2⟩
      rw [Finset.mem_singleton] at hx1 hx2
      rw [hx1] at hadj1
      rw [hx2] at hadj2
      exact SimpleGraph.mem_neighborsIn.mpr ⟨huR₁, w, Finset.mem_singleton_self _,
        Or.inr ⟨huR₁, hw, hadj1.symm, hadj2.symm⟩⟩
    have hm1 := hall_comb hR₁_card (SimpleGraph.neighborsIn_subset G R₁ {w})
      (Finset.filter_subset _ _)
      (hdeg_rem h13.symm hUV₁ hnot_31 w hw)
      (by rw [hA₂_card]; exact hdeg_rem h23.symm hUV₂ hnot_32 w hw)
    change m ≤ 2 * (A₁ ∩ A₂).card at hm1
    have hcard : (A₁ ∩ A₂).card ≤ (H.neighborsIn R₁ {w}).card := Finset.card_le_card hsub
    omega
  obtain ⟨g, hg_adj, hg_bij⟩ :=
    exists_bijOn_matching_of_hall_degree hR13 hR₁_card hR₃_card hH1 hH3
  let tri : V → Finset V := fun u ↦ {u, f u, g u}
  have htri_inj : Set.InjOn tri (R₁ : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hm : u₁ ∈ tri u₂ := heq ▸ by simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · rfl
    · exact absurd (h ▸ (hf_adj u₂ hu₂).1) (Finset.disjoint_left.mp hR12 hu₁)
    · exact absurd (h ▸ (hg_adj u₂ hu₂).1) (Finset.disjoint_left.mp hR13 hu₁)
  let 𝓣₃ : Finset (Finset V) := R₁.image tri
  have h𝓣₃_card : 𝓣₃.card = m := by rw [Finset.card_image_of_injOn htri_inj, hR₁_card]
  have h𝓣₃_cl : ∀ T ∈ 𝓣₃, G.IsNClique 3 T := fun T hT ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT
    have hadj_H : H.Adj u (g u) := (hg_adj u hu).2
    have hfg : G.Adj u (g u) ∧ G.Adj (f u) (g u) := by
      rcases hadj_H with ⟨_, _, h1, h2⟩ | ⟨_, huR₃, _⟩
      · exact ⟨h1, h2⟩
      · exact absurd huR₃ (Finset.disjoint_left.mp hR13 hu)
    exact SimpleGraph.is3Clique_triple_iff.mpr ⟨(hf_adj u hu).2, hfg.1, hfg.2⟩
  have h𝓣₃_pw : (𝓣₃ : Set (Finset V)).Pairwise Disjoint := fun T₁ hT₁ T₂ hT₂ hne ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT₂
    have huv : u ≠ v := fun h ↦ hne (congrArg tri h)
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact huv h
    · exact Finset.disjoint_left.mp hR12 hu (h ▸ (hf_adj v hv).1)
    · exact Finset.disjoint_left.mp hR13 hu (h ▸ (hg_adj v hv).1)
    · exact Finset.disjoint_left.mp hR12 hv (h ▸ (hf_adj u hu).1)
    · exact huv (hf_bij.injOn hu hv h)
    · exact Finset.disjoint_left.mp hR23 (hf_adj u hu).1 (h ▸ (hg_adj v hv).1)
    · exact Finset.disjoint_left.mp hR13 hv (h ▸ (hg_adj u hu).1)
    · exact Finset.disjoint_left.mp hR23 (hf_adj v hv).1 (h ▸ (hg_adj u hu).1)
    · exact huv (hg_bij.injOn hu hv h)
  have hcross_disj : ∀ T ∈ 𝓣, ∀ T' ∈ 𝓣₃, Disjoint T T' := fun T hT T' hT' ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT'
    refine Finset.disjoint_right.mpr fun x hx hmem ↦ ?_
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨T, hT, hmem⟩
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hu).2 hxU
    · exact (Finset.mem_sdiff.mp (hf_adj u hu).1).2 hxU
    · exact (Finset.mem_sdiff.mp (hg_adj u hu).1).2 hxU
  have h𝓣_disj_𝓣₃ : Disjoint 𝓣 𝓣₃ := Finset.disjoint_left.mpr fun T hT hT' ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(h𝓣_cl T hT).card_eq]; decide : 0 < T.card)
    exact Finset.disjoint_left.mp (hcross_disj T hT T hT') hx hx
  rw [hasTriangleFactor_iff, hasDisjointTriangles_def]
  refine ⟨𝓣 ∪ 𝓣₃, ?_, fun T hT ↦ (Finset.mem_union.mp hT).elim (h𝓣_cl T) (h𝓣₃_cl T), ?_⟩
  · rw [Finset.card_union_of_disjoint h𝓣_disj_𝓣₃, h𝓣₃_card]
    omega
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_union.mp hT₁ with h1 | h1 <;> rcases Finset.mem_union.mp hT₂ with h2 | h2
    · exact h𝓣_pw h1 h2 hne
    · exact hcross_disj T₁ h1 T₂ h2
    · exact (hcross_disj T₂ h2 T₁ h1).symm
    · exact h𝓣₃_pw h1 h2 hne

/-- If a balanced tripartite graph on parts of size `n > 240` satisfies `FactorDensityCond`, then
it contains a triangle-factor. -/
theorem triangleFactor_of_factorDensityCond
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ)) :
    HasTriangleFactor G n := by
  have hedge := interedges_ge_of_factorDensityCond (by omega) h1 h2 h3 hdens
  by_cases htwo : (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
      n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card) ∨
    (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
      n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card) ∨
    (n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card ∧
      n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card)
  · exact triangleFactor_of_general G hn hG h1 h2 h3 hdens hedge.1 hedge.2.1 hedge.2.2 htwo
  · have hbound : ((G.interedges V₁ V₃).card = n * (n - 1) + 1 ∧
        (G.interedges V₂ V₃).card = n * (n - 1) + 1) ∨
      ((G.interedges V₁ V₂).card = n * (n - 1) + 1 ∧
        (G.interedges V₂ V₃).card = n * (n - 1) + 1) ∨
      ((G.interedges V₁ V₂).card = n * (n - 1) + 1 ∧
        (G.interedges V₁ V₃).card = n * (n - 1) + 1) := by omega
    rcases hbound with ⟨h13, h23⟩ | ⟨h12, h23⟩ | ⟨h12, h13⟩
    · exact triangleFactor_of_boundary_ordered G (by omega) hG h1 h2 h3 hdens h13 h23
    · exact triangleFactor_of_boundary_ordered G (by omega) hG.symm_yz h1 h3 h2
        (factorDensityCond_graph_swap_yz G hdens) h12 (by rwa [card_interedges_comm])
    · exact triangleFactor_of_boundary_ordered G (by omega) hG.rotate_left h2 h3 h1
        (factorDensityCond_graph_rot_left G hdens)
        (by rwa [card_interedges_comm]) (by rwa [card_interedges_comm])

end MainFactorDensityTheorem

section FactorEdgeTheorem

/-- Translation from the edge-number hypothesis `FactorEdgeCond` to `FactorDensityCond` via
`ρ = 1 - 1 / n + ρ' * n ^ (δ - 2)`. -/
theorem factorDensityCond_of_factorEdgeCond {n : ℕ} (hn : 0 < n)
    {α β γ α' β' γ' δa δb δc : ℝ}
    (hα : α = 1 - 1 / (n : ℝ) + α' * (n : ℝ) ^ (δa - 2))
    (hβ : β = 1 - 1 / (n : ℝ) + β' * (n : ℝ) ^ (δb - 2))
    (hγ : γ = 1 - 1 / (n : ℝ) + γ' * (n : ℝ) ^ (δc - 2))
    (hedge : FactorEdgeCond n α' β' γ' δa δb δc) :
    FactorDensityCond n α β γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [factorEdgeCond_iff, literalFactorEdgeCond_iff] at hedge
  rcases hedge with ⟨⟨he1, he2, he3⟩, hα0, hβ0, hγ0⟩
  have lin : ∀ ρ' δ : ℝ, (1 - 1 / (n : ℝ) + ρ' * (n : ℝ) ^ (δ - 2)) * (n : ℝ) - ((n : ℝ) - 1) =
      ρ' * (n : ℝ) ^ (δ - 1) := fun ρ' δ ↦ by
    have hr : (n : ℝ) ^ (δ - 2) * (n : ℝ) = (n : ℝ) ^ (δ - 1) := by
      calc (n : ℝ) ^ (δ - 2) * (n : ℝ) = (n : ℝ) ^ (δ - 2) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (δ - 2 + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (δ - 1) := by ring_nf
    calc (1 - 1 / (n : ℝ) + ρ' * (n : ℝ) ^ (δ - 2)) * (n : ℝ) - ((n : ℝ) - 1)
        = (n : ℝ) - 1 + ρ' * ((n : ℝ) ^ (δ - 2) * (n : ℝ)) - ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne']
      _ = ρ' * (n : ℝ) ^ (δ - 1) := by rw [hr]; ring
  have ineq_step : ∀ {p' q' r' δp δq δr : ℝ},
      p' * q' * (n : ℝ) ^ (δp + δq - 1) + r' * (n : ℝ) ^ (δr - 1) > 1 →
      (p' * (n : ℝ) ^ (δp - 1)) * (q' * (n : ℝ) ^ (δq - 1)) +
        (1 - 1 / (n : ℝ) + r' * (n : ℝ) ^ (δr - 2)) > 1 := fun {p' q' r' δp δq δr} hgt ↦ by
    have hpq : (n : ℝ) ^ (δp - 1) * (n : ℝ) ^ (δq - 1) * (n : ℝ) =
        (n : ℝ) ^ (δp + δq - 1) := by
      calc (n : ℝ) ^ (δp - 1) * (n : ℝ) ^ (δq - 1) * (n : ℝ)
          = (n : ℝ) ^ ((δp - 1) + (δq - 1)) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
        _ = (n : ℝ) ^ (δp + δq - 1) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    have hr : (n : ℝ) ^ (δr - 2) * (n : ℝ) = (n : ℝ) ^ (δr - 1) := by
      calc (n : ℝ) ^ (δr - 2) * (n : ℝ) = (n : ℝ) ^ (δr - 2) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (δr - 2 + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (δr - 1) := by ring_nf
    have hmul : ((p' * (n : ℝ) ^ (δp - 1)) * (q' * (n : ℝ) ^ (δq - 1)) +
        (1 - 1 / (n : ℝ) + r' * (n : ℝ) ^ (δr - 2)) - 1) * (n : ℝ) > 0 := by
      have hid : ((p' * (n : ℝ) ^ (δp - 1)) * (q' * (n : ℝ) ^ (δq - 1)) +
          (1 - 1 / (n : ℝ) + r' * (n : ℝ) ^ (δr - 2)) - 1) * (n : ℝ) =
          p' * q' * (n : ℝ) ^ (δp + δq - 1) + r' * (n : ℝ) ^ (δr - 1) - 1 := by
        have hinv : (-(1 / (n : ℝ))) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
        calc ((p' * (n : ℝ) ^ (δp - 1)) * (q' * (n : ℝ) ^ (δq - 1)) +
              (1 - 1 / (n : ℝ) + r' * (n : ℝ) ^ (δr - 2)) - 1) * (n : ℝ)
            = p' * q' * ((n : ℝ) ^ (δp - 1) * (n : ℝ) ^ (δq - 1) * (n : ℝ)) +
              r' * ((n : ℝ) ^ (δr - 2) * (n : ℝ)) + (-(1 / (n : ℝ))) * (n : ℝ) := by ring
          _ = p' * q' * (n : ℝ) ^ (δp + δq - 1) + r' * (n : ℝ) ^ (δr - 1) - 1 := by
            rw [hpq, hr, hinv]; ring
      linarith
    have hdiv := div_pos hmul hn_pos
    rw [mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
    linarith
  rw [factorDensityCond_iff, literalFactorDensityCond_iff, hα, hβ, hγ]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [lin α' δa, lin β' δb]; exact ineq_step he1
  · rw [lin α' δa, lin γ' δc]
    exact ineq_step (by simpa only [mul_comm α' γ', add_comm δa δc] using he3)
  · rw [lin β' δb, lin γ' δc]
    exact ineq_step (by simpa only [mul_comm β' γ', add_comm δb δc] using he2)
  · have : 0 ≤ α' * (n : ℝ) ^ (δa - 2) := mul_nonneg hα0 (Real.rpow_nonneg hn_pos.le _)
    linarith
  · have : 0 ≤ β' * (n : ℝ) ^ (δb - 2) := mul_nonneg hβ0 (Real.rpow_nonneg hn_pos.le _)
    linarith
  · have : 0 ≤ γ' * (n : ℝ) ^ (δc - 2) := mul_nonneg hγ0 (Real.rpow_nonneg hn_pos.le _)
    linarith

/-- If a balanced tripartite graph on parts of size `n > 240` satisfies `FactorEdgeCond`, then
it contains a triangle-factor. -/
theorem triangleFactor_of_factorEdgeCond
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    {α' β' γ' δa δb δc : ℝ}
    (hAB : ((G.interedges V₁ V₂).card : ℝ) = (n : ℝ) ^ 2 - n + α' * (n : ℝ) ^ δa)
    (hAC : ((G.interedges V₁ V₃).card : ℝ) = (n : ℝ) ^ 2 - n + β' * (n : ℝ) ^ δb)
    (hBC : ((G.interedges V₂ V₃).card : ℝ) = (n : ℝ) ^ 2 - n + γ' * (n : ℝ) ^ δc)
    (hedge : FactorEdgeCond n α' β' γ' δa δb δc) :
    HasTriangleFactor G n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdens_eq : ∀ {U W : Finset V} {ρ' δ : ℝ}, U.card = n → W.card = n →
      ((G.interedges U W).card : ℝ) = (n : ℝ) ^ 2 - n + ρ' * (n : ℝ) ^ δ →
      (G.edgeDensity U W : ℝ) = 1 - 1 / (n : ℝ) + ρ' * (n : ℝ) ^ (δ - 2) :=
    fun {U W ρ' δ} hU hW he ↦ by
      rw [edgeDensity_real_eq hU hW, he]
      have hr : (n : ℝ) ^ (δ - 2) = (n : ℝ) ^ δ / ((n : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_two, sq]
      rw [hr]; field_simp [hn_pos.ne']
  exact triangleFactor_of_factorDensityCond G hn hG h1 h2 h3
    (factorDensityCond_of_factorEdgeCond (by omega)
      (hdens_eq h1 h2 hAB) (hdens_eq h1 h3 hAC) (hdens_eq h2 h3 hBC) hedge)

end FactorEdgeTheorem

section TightnessConstruction

/-- First vertex part `[0, n)` of `Fin (3 * n)`. -/
def factorTightPartA (n : ℕ) : Finset (Fin (3 * n)) :=
  Finset.univ.filter fun v : Fin (3 * n) ↦ v.1 < n

/-- Definitional unfolding lemma for `factorTightPartA`. -/
lemma factorTightPartA_def (n : ℕ) :
    factorTightPartA n = Finset.univ.filter fun v : Fin (3 * n) ↦ v.1 < n := by rfl

/-- Membership characterization for `factorTightPartA`. -/
@[simp]
lemma mem_factorTightPartA_iff (n : ℕ) (v : Fin (3 * n)) :
    v ∈ factorTightPartA n ↔ v.1 < n := by
  simp [factorTightPartA_def]

/-- Cardinality of `factorTightPartA`. -/
@[simp]
lemma card_factorTightPartA (n : ℕ) : (factorTightPartA n).card = n := by
  let e : Fin n ≃ {v : Fin (3 * n) // v ∈ factorTightPartA n} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, (mem_factorTightPartA_iff n _).mpr i.2⟩
      invFun := fun v ↦ ⟨v.1.1, (mem_factorTightPartA_iff n v.1).mp v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe (factorTightPartA n)]
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin n)

/-- Second vertex part `[n, 2n)` of `Fin (3 * n)`. -/
def factorTightPartB (n : ℕ) : Finset (Fin (3 * n)) :=
  Finset.univ.filter fun v : Fin (3 * n) ↦ n ≤ v.1 ∧ v.1 < 2 * n

/-- Definitional unfolding lemma for `factorTightPartB`. -/
lemma factorTightPartB_def (n : ℕ) :
    factorTightPartB n = Finset.univ.filter fun v : Fin (3 * n) ↦ n ≤ v.1 ∧ v.1 < 2 * n := by rfl

/-- Membership characterization for `factorTightPartB`. -/
@[simp]
lemma mem_factorTightPartB_iff (n : ℕ) (v : Fin (3 * n)) :
    v ∈ factorTightPartB n ↔ n ≤ v.1 ∧ v.1 < 2 * n := by
  simp [factorTightPartB_def]

/-- Cardinality of `factorTightPartB`. -/
@[simp]
lemma card_factorTightPartB (n : ℕ) : (factorTightPartB n).card = n := by
  let e : Fin n ≃ {v : Fin (3 * n) // v ∈ factorTightPartB n} :=
    { toFun := fun i ↦ ⟨⟨n + i.1, by omega⟩, (mem_factorTightPartB_iff n _).mpr (by dsimp; omega)⟩
      invFun := fun v ↦ ⟨v.1.1 - n, by
        have := (mem_factorTightPartB_iff n v.1).mp v.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have := (mem_factorTightPartB_iff n v.1).mp v.2; dsimp; omega)) }
  rw [← Fintype.card_coe (factorTightPartB n)]
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin n)

/-- Third vertex part `[2n, 3n)` of `Fin (3 * n)`. -/
def factorTightPartC (n : ℕ) : Finset (Fin (3 * n)) :=
  Finset.univ.filter fun v : Fin (3 * n) ↦ 2 * n ≤ v.1

/-- Definitional unfolding lemma for `factorTightPartC`. -/
lemma factorTightPartC_def (n : ℕ) :
    factorTightPartC n = Finset.univ.filter fun v : Fin (3 * n) ↦ 2 * n ≤ v.1 := by rfl

/-- Membership characterization for `factorTightPartC`. -/
@[simp]
lemma mem_factorTightPartC_iff (n : ℕ) (v : Fin (3 * n)) :
    v ∈ factorTightPartC n ↔ 2 * n ≤ v.1 := by
  simp [factorTightPartC_def]

/-- Cardinality of `factorTightPartC`. -/
@[simp]
lemma card_factorTightPartC (n : ℕ) : (factorTightPartC n).card = n := by
  let e : Fin n ≃ {v : Fin (3 * n) // v ∈ factorTightPartC n} :=
    { toFun := fun i ↦
        ⟨⟨2 * n + i.1, by omega⟩, (mem_factorTightPartC_iff n _).mpr (by dsimp; omega)⟩
      invFun := fun v ↦ ⟨v.1.1 - 2 * n, by
        have := (mem_factorTightPartC_iff n v.1).mp v.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have := (mem_factorTightPartC_iff n v.1).mp v.2; dsimp; omega)) }
  rw [← Fintype.card_coe (factorTightPartC n)]
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin n)

/-- Explicit tripartite tightness graph on `Fin (3 * n)` where vertex `0` is joined only to
`b₁` vertices in the second part and `c₁` vertices in the third part, while all edges between
those two subsets are removed. -/
def factorTightGraph (n b₁ c₁ : ℕ) : SimpleGraph (Fin (3 * n)) where
  Adj u v :=
    ((u.1 < n ∧ n ≤ v.1 ∧ v.1 < 2 * n ∧ (0 < u.1 ∨ v.1 < n + b₁)) ∨
      (u.1 < n ∧ 2 * n ≤ v.1 ∧ (0 < u.1 ∨ v.1 < 2 * n + c₁)) ∨
      (n ≤ u.1 ∧ u.1 < 2 * n ∧ 2 * n ≤ v.1 ∧ (n + b₁ ≤ u.1 ∨ 2 * n + c₁ ≤ v.1))) ∨
    ((v.1 < n ∧ n ≤ u.1 ∧ u.1 < 2 * n ∧ (0 < v.1 ∨ u.1 < n + b₁)) ∨
      (v.1 < n ∧ 2 * n ≤ u.1 ∧ (0 < v.1 ∨ u.1 < 2 * n + c₁)) ∨
      (n ≤ v.1 ∧ v.1 < 2 * n ∧ 2 * n ≤ u.1 ∧ (n + b₁ ≤ v.1 ∨ 2 * n + c₁ ≤ u.1)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by omega⟩

/-- Definitional unfolding lemma for `factorTightGraph`. -/
lemma factorTightGraph_def (n b₁ c₁ : ℕ) :
    factorTightGraph n b₁ c₁ =
      { Adj := fun u v ↦
          ((u.1 < n ∧ n ≤ v.1 ∧ v.1 < 2 * n ∧ (0 < u.1 ∨ v.1 < n + b₁)) ∨
            (u.1 < n ∧ 2 * n ≤ v.1 ∧ (0 < u.1 ∨ v.1 < 2 * n + c₁)) ∨
            (n ≤ u.1 ∧ u.1 < 2 * n ∧ 2 * n ≤ v.1 ∧ (n + b₁ ≤ u.1 ∨ 2 * n + c₁ ≤ v.1))) ∨
          ((v.1 < n ∧ n ≤ u.1 ∧ u.1 < 2 * n ∧ (0 < v.1 ∨ u.1 < n + b₁)) ∨
            (v.1 < n ∧ 2 * n ≤ u.1 ∧ (0 < v.1 ∨ u.1 < 2 * n + c₁)) ∨
            (n ≤ v.1 ∧ v.1 < 2 * n ∧ 2 * n ≤ u.1 ∧ (n + b₁ ≤ v.1 ∨ 2 * n + c₁ ≤ u.1)))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ by omega⟩ } := by rfl

/-- Adjacency characterization for `factorTightGraph`. -/
@[simp]
lemma factorTightGraph_adj (n b₁ c₁ : ℕ) (u v : Fin (3 * n)) :
    (factorTightGraph n b₁ c₁).Adj u v ↔
      ((u.1 < n ∧ n ≤ v.1 ∧ v.1 < 2 * n ∧ (0 < u.1 ∨ v.1 < n + b₁)) ∨
        (u.1 < n ∧ 2 * n ≤ v.1 ∧ (0 < u.1 ∨ v.1 < 2 * n + c₁)) ∨
        (n ≤ u.1 ∧ u.1 < 2 * n ∧ 2 * n ≤ v.1 ∧ (n + b₁ ≤ u.1 ∨ 2 * n + c₁ ≤ v.1))) ∨
      ((v.1 < n ∧ n ≤ u.1 ∧ u.1 < 2 * n ∧ (0 < v.1 ∨ u.1 < n + b₁)) ∨
        (v.1 < n ∧ 2 * n ≤ u.1 ∧ (0 < v.1 ∨ u.1 < 2 * n + c₁)) ∨
        (n ≤ v.1 ∧ v.1 < 2 * n ∧ 2 * n ≤ u.1 ∧ (n + b₁ ≤ v.1 ∨ 2 * n + c₁ ≤ u.1))) := by
  rw [factorTightGraph_def]

/-- `DecidableRel` instance for `(factorTightGraph n b₁ c₁).Adj`. -/
instance instDecidableRelFactorTightGraph (n b₁ c₁ : ℕ) :
    DecidableRel (factorTightGraph n b₁ c₁).Adj :=
  fun u v ↦ decidable_of_iff _ (factorTightGraph_adj n b₁ c₁ u v).symm

/-- `factorTightGraph n b₁ c₁` is tripartite with parts `factorTightPartA n`,
`factorTightPartB n`, and `factorTightPartC n`. -/
theorem factorTightGraph_isTripartiteWith (n b₁ c₁ : ℕ) :
    (factorTightGraph n b₁ c₁).IsTripartiteWith
      (factorTightPartA n) (factorTightPartB n) (factorTightPartC n) := by
  rw [SimpleGraph.isTripartiteWith_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [mem_factorTightPartA_iff] at hxA; rw [mem_factorTightPartB_iff] at hxB; omega
  · rw [Finset.disjoint_left]
    intro x hxA hxC
    rw [mem_factorTightPartA_iff] at hxA; rw [mem_factorTightPartC_iff] at hxC; omega
  · rw [Finset.disjoint_left]
    intro x hxB hxC
    rw [mem_factorTightPartB_iff] at hxB; rw [mem_factorTightPartC_iff] at hxC; omega
  · ext x
    simp only [Finset.mem_union, mem_factorTightPartA_iff, mem_factorTightPartB_iff,
      mem_factorTightPartC_iff, Finset.mem_univ, iff_true]
    omega
  · intro u hu v hv hadj
    rw [mem_factorTightPartA_iff] at hu hv; rw [factorTightGraph_adj] at hadj; omega
  · intro u hu v hv hadj
    rw [mem_factorTightPartB_iff] at hu hv; rw [factorTightGraph_adj] at hadj; omega
  · intro u hu v hv hadj
    rw [mem_factorTightPartC_iff] at hu hv; rw [factorTightGraph_adj] at hadj; omega

private lemma factorTightGraph_interedges_ab {n b₁ c₁ : ℕ} (hn : 1 ≤ n) (hb : b₁ ≤ n) :
    ((factorTightGraph n b₁ c₁).interedges (factorTightPartA n) (factorTightPartB n)).card =
      n * (n - 1) + b₁ := by
  classical
  have hdisj := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith n b₁ c₁) |>.1
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl
    (factorTightGraph n b₁ c₁) hdisj
  rw [card_factorTightPartA, card_factorTightPartB] at hsum
  let emb : Fin (n - b₁) → Fin (3 * n) × Fin (3 * n) :=
    fun k ↦ (⟨0, by omega⟩, ⟨n + b₁ + k.1, by omega⟩)
  have hemb_inj : Function.Injective emb := fun k₁ k₂ heq ↦ Fin.ext <| by
    have := congrArg (fun p : Fin (3 * n) × Fin (3 * n) ↦ p.2.1) heq
    dsimp [emb] at this
    omega
  have hcompl : (factorTightGraph n b₁ c₁)ᶜ.interedges (factorTightPartA n) (factorTightPartB n) =
      (Finset.univ : Finset (Fin (n - b₁))).image emb := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mk_mem_interedges_iff, SimpleGraph.compl_adj, mem_factorTightPartA_iff,
      mem_factorTightPartB_iff, factorTightGraph_adj, Finset.mem_image]
    constructor
    · rintro ⟨hu, ⟨hv1, hv2⟩, hne, hnot⟩
      have hu0 : u.1 = 0 := by
        by_contra h0; exact hnot (Or.inl (Or.inl ⟨hu, hv1, hv2, Or.inl (by omega)⟩))
      have hv_ge : n + b₁ ≤ v.1 := by
        by_contra hlt; exact hnot (Or.inl (Or.inl ⟨hu, hv1, hv2, Or.inr (by omega)⟩))
      refine ⟨⟨v.1 - (n + b₁), by omega⟩, Finset.mem_univ _, Prod.ext (Fin.ext hu0.symm)
        (Fin.ext (by dsimp [emb]; omega))⟩
    · rintro ⟨k, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      refine ⟨by dsimp [emb]; omega, ⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp [emb] at this; omega, ?_⟩
      dsimp [emb]; omega
  rw [hcompl, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ,
    Fintype.card_fin] at hsum
  have : n * n = n * (n - 1) + n := by zify [hn]; ring
  omega

private lemma factorTightGraph_interedges_ac {n b₁ c₁ : ℕ} (hn : 1 ≤ n) (hc : c₁ ≤ n) :
    ((factorTightGraph n b₁ c₁).interedges (factorTightPartA n) (factorTightPartC n)).card =
      n * (n - 1) + c₁ := by
  classical
  have hdisj := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith n b₁ c₁) |>.2.1
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl
    (factorTightGraph n b₁ c₁) hdisj
  rw [card_factorTightPartA, card_factorTightPartC] at hsum
  let emb : Fin (n - c₁) → Fin (3 * n) × Fin (3 * n) :=
    fun k ↦ (⟨0, by omega⟩, ⟨2 * n + c₁ + k.1, by omega⟩)
  have hemb_inj : Function.Injective emb := fun k₁ k₂ heq ↦ Fin.ext <| by
    have := congrArg (fun p : Fin (3 * n) × Fin (3 * n) ↦ p.2.1) heq
    dsimp [emb] at this
    omega
  have hcompl : (factorTightGraph n b₁ c₁)ᶜ.interedges (factorTightPartA n) (factorTightPartC n) =
      (Finset.univ : Finset (Fin (n - c₁))).image emb := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mk_mem_interedges_iff, SimpleGraph.compl_adj, mem_factorTightPartA_iff,
      mem_factorTightPartC_iff, factorTightGraph_adj, Finset.mem_image]
    constructor
    · rintro ⟨hu, hv, hne, hnot⟩
      have hu0 : u.1 = 0 := by
        by_contra h0; exact hnot (Or.inl (Or.inr (Or.inl ⟨hu, hv, Or.inl (by omega)⟩)))
      have hv_ge : 2 * n + c₁ ≤ v.1 := by
        by_contra hlt; exact hnot (Or.inl (Or.inr (Or.inl ⟨hu, hv, Or.inr (by omega)⟩)))
      refine ⟨⟨v.1 - (2 * n + c₁), by omega⟩, Finset.mem_univ _, Prod.ext (Fin.ext hu0.symm)
        (Fin.ext (by dsimp [emb]; omega))⟩
    · rintro ⟨k, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      refine ⟨by dsimp [emb]; omega, by dsimp [emb]; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp [emb] at this; omega, ?_⟩
      dsimp [emb]; omega
  rw [hcompl, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ,
    Fintype.card_fin] at hsum
  have : n * n = n * (n - 1) + n := by zify [hn]; ring
  omega

private lemma factorTightGraph_interedges_bc {n b₁ c₁ : ℕ} (hn : 1 ≤ n)
    (hb : b₁ ≤ n) (hc : c₁ ≤ n) (hbc : b₁ * c₁ ≤ n) :
    ((factorTightGraph n b₁ c₁).interedges (factorTightPartB n) (factorTightPartC n)).card =
      n * (n - 1) + (n - b₁ * c₁) := by
  classical
  have hdisj := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith n b₁ c₁) |>.2.2.1
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl
    (factorTightGraph n b₁ c₁) hdisj
  rw [card_factorTightPartB, card_factorTightPartC] at hsum
  let emb : Fin b₁ × Fin c₁ → Fin (3 * n) × Fin (3 * n) :=
    fun p ↦ (⟨n + p.1.1, by omega⟩, ⟨2 * n + p.2.1, by omega⟩)
  have hemb_inj : Function.Injective emb := fun p₁ p₂ heq ↦ by
    have h1 := congrArg (fun p : Fin (3 * n) × Fin (3 * n) ↦ p.1.1) heq
    have h2 := congrArg (fun p : Fin (3 * n) × Fin (3 * n) ↦ p.2.1) heq
    dsimp [emb] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hcompl : (factorTightGraph n b₁ c₁)ᶜ.interedges (factorTightPartB n) (factorTightPartC n) =
      (Finset.univ : Finset (Fin b₁ × Fin c₁)).image emb := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mk_mem_interedges_iff, SimpleGraph.compl_adj, mem_factorTightPartB_iff,
      mem_factorTightPartC_iff, factorTightGraph_adj, Finset.mem_image]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hv, _, hnot⟩
      have hbc_lt : u.1 < n + b₁ ∧ v.1 < 2 * n + c₁ := by
        by_contra h
        exact hnot (Or.inl (Or.inr (Or.inr ⟨hu1, hu2, hv, by omega⟩)))
      refine ⟨(⟨u.1 - n, by omega⟩, ⟨v.1 - 2 * n, by omega⟩), Finset.mem_univ _,
        Prod.ext (Fin.ext (by dsimp [emb]; omega)) (Fin.ext (by dsimp [emb]; omega))⟩
    · rintro ⟨⟨i, j⟩, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      refine ⟨⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩, by dsimp [emb]; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp [emb] at this; omega, ?_⟩
      dsimp [emb]; omega
  rw [hcompl, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hsum
  have : n * n = n * (n - 1) + n := by zify [hn]; ring
  omega

private lemma factorTightGraph_not_hasTriangleFactor {n b₁ c₁ : ℕ} (hn : 1 ≤ n) :
    ¬ HasTriangleFactor (factorTightGraph n b₁ c₁) n := by
  rw [hasTriangleFactor_iff, hasDisjointTriangles_def]
  rintro ⟨𝓣, hcard, hcl, hpw⟩
  have hsum : (𝓣.biUnion id).card = 3 * n := by
    change (𝓣.biUnion fun T ↦ T).card = 3 * n
    rw [Finset.card_biUnion fun T₁ h₁ T₂ h₂ hne ↦ hpw h₁ h₂ hne]
    calc ∑ T ∈ 𝓣, T.card = ∑ _T ∈ 𝓣, 3 := Finset.sum_congr rfl fun T hT ↦ (hcl T hT).card_eq
      _ = 3 * n := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
  have huniv : 𝓣.biUnion id = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let x : Fin (3 * n) := ⟨0, by omega⟩
  have hx : x ∈ 𝓣.biUnion id := huniv ▸ Finset.mem_univ x
  obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
  have htrip := factorTightGraph_isTripartiteWith n b₁ c₁
  obtain ⟨⟨a, b, c⟩, ⟨hm, hTeq⟩, _⟩ := htrip.existsUnique_mem_tripartiteTriangleFinset
    (SimpleGraph.mem_cliqueFinset_iff.mpr (hcl T hT))
  rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at hm
  rcases hm with ⟨ha, hb, hc, hab_dir, hbc, hca⟩
  dsimp only at ha hb hc hab_dir hbc hca hTeq
  have hxa : x = a := by
    rw [hTeq] at hxT
    rcases Finset.mem_insert.mp hxT with h | hx'
    · exact h
    · rcases Finset.mem_insert.mp hx' with h | hx''
      · rw [← h] at hb; rw [mem_factorTightPartB_iff] at hb; dsimp [x] at hb; omega
      · rw [← Finset.mem_singleton.mp hx''] at hc
        rw [mem_factorTightPartC_iff] at hc; dsimp [x] at hc; omega
  have hab : (factorTightGraph n b₁ c₁).Adj x b := hxa ▸ hab_dir
  have hac : (factorTightGraph n b₁ c₁).Adj x c := hxa ▸ hca.symm
  rw [mem_factorTightPartB_iff] at hb
  rw [mem_factorTightPartC_iff] at hc
  rw [factorTightGraph_adj] at hab hac hbc
  dsimp [x] at hab hac
  omega

/-- Explicit tightness witness: for every `n ≥ 7`, `factorTightGraph n 2 2` is balanced
tripartite with `0 ≤ α', β', γ'`, equality `α' * β' * n ^ (δa + δb - 1) + γ' * n ^ (δc - 1) = 1`,
strict inequality `> 1` in the other two cyclic edge-number conditions, matching interedge
counts `n ^ 2 - n + ρ' * n ^ δ`, and no triangle-factor. -/
theorem factorEdgeCond_tightness {n : ℕ} (hn : 7 ≤ n) :
    let G := factorTightGraph n 2 2
    let A := factorTightPartA n
    let B := factorTightPartB n
    let C := factorTightPartC n
    let α' : ℝ := 2
    let β' : ℝ := 2
    let γ' : ℝ := (n : ℝ) - 4
    let δa : ℝ := 0
    let δb : ℝ := 0
    let δc : ℝ := 0
    G.IsTripartiteWith A B C ∧ A.card = n ∧ B.card = n ∧ C.card = n ∧
    0 ≤ α' ∧ 0 ≤ β' ∧ 0 ≤ γ' ∧
    ((G.interedges A B).card : ℝ) = (n : ℝ) ^ 2 - n + α' * (n : ℝ) ^ δa ∧
    ((G.interedges A C).card : ℝ) = (n : ℝ) ^ 2 - n + β' * (n : ℝ) ^ δb ∧
    ((G.interedges B C).card : ℝ) = (n : ℝ) ^ 2 - n + γ' * (n : ℝ) ^ δc ∧
    α' * β' * (n : ℝ) ^ (δa + δb - 1) + γ' * (n : ℝ) ^ (δc - 1) = 1 ∧
    γ' * β' * (n : ℝ) ^ (δc + δb - 1) + α' * (n : ℝ) ^ (δa - 1) > 1 ∧
    α' * γ' * (n : ℝ) ^ (δa + δc - 1) + β' * (n : ℝ) ^ (δb - 1) > 1 ∧
    ¬ HasTriangleFactor G n := by
  dsimp only
  have hn_r : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hab := factorTightGraph_interedges_ab (n := n) (b₁ := 2) (c₁ := 2) (by omega) (by omega)
  have hac := factorTightGraph_interedges_ac (n := n) (b₁ := 2) (c₁ := 2) (by omega) (by omega)
  have hbc := factorTightGraph_interedges_bc (n := n) (b₁ := 2) (c₁ := 2)
    (by omega) (by omega) (by omega) (by omega)
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨factorTightGraph_isTripartiteWith n 2 2, card_factorTightPartA n,
    card_factorTightPartB n, card_factorTightPartC n, by norm_num, by norm_num,
    by linarith, ?_, ?_, ?_, ?_, ?_, ?_,
    factorTightGraph_not_hasTriangleFactor (by omega)⟩
  · rw [hab, Nat.cast_add, hcast, Real.rpow_zero]; ring
  · rw [hac, Nat.cast_add, hcast, Real.rpow_zero]; ring
  · rw [hbc, Nat.cast_add, hcast, Nat.cast_sub (by omega), Real.rpow_zero]; ring
  · rw [show (0 : ℝ) + 0 - 1 = -1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num,
      Real.rpow_neg_one]
    field_simp [hn_pos.ne']
    ring
  · rw [show (0 : ℝ) + 0 - 1 = -1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num,
      Real.rpow_neg_one]
    have hdiff : ((n : ℝ) - 4) * 2 * (n : ℝ)⁻¹ + 2 * (n : ℝ)⁻¹ - 1 = ((n : ℝ) - 6) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hpos : 0 < ((n : ℝ) - 6) / (n : ℝ) := div_pos (by linarith) hn_pos
    linarith
  · rw [show (0 : ℝ) + 0 - 1 = -1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num,
      Real.rpow_neg_one]
    have hdiff : 2 * ((n : ℝ) - 4) * (n : ℝ)⁻¹ + 2 * (n : ℝ)⁻¹ - 1 = ((n : ℝ) - 6) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hpos : 0 < ((n : ℝ) - 6) / (n : ℝ) := div_pos (by linarith) hn_pos
    linarith

end TightnessConstruction

section LiteralDisproofsAndNonVacuity

private lemma bot_isTripartiteWith_parts {V : Type*} [Fintype V] [DecidableEq V]
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ) :
    (⊥ : SimpleGraph V).IsTripartiteWith A B C := by
  rw [SimpleGraph.isTripartiteWith_iff]
  exact ⟨hAB, hAC, hBC, huniv, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

private lemma bot_not_hasTriangleFactor {V : Type*} {n : ℕ} (hn : 0 < n) :
    ¬ HasTriangleFactor (⊥ : SimpleGraph V) n := by
  rw [hasTriangleFactor_iff, hasDisjointTriangles_def]
  rintro ⟨𝓣, hcard, hcl, _⟩
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (hcard.symm ▸ hn)
  have hT3 := (hcl T hT).card_eq
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) u
  exact (hcl T hT).1 hv hu hvu

private lemma bot_interedges_empty {V : Type*} (A B : Finset V) :
    ((⊥ : SimpleGraph V).interedges A B) = ∅ := by
  ext ⟨u, v⟩
  simp [SimpleGraph.mk_mem_interedges_iff]

private lemma bot_edgeDensity_zero {V : Type*} (A B : Finset V) :
    ((⊥ : SimpleGraph V).edgeDensity A B : ℝ) = 0 := by
  rw [SimpleGraph.edgeDensity_def, bot_interedges_empty]
  simp

/-- Counterexample on `(⊥ : SimpleGraph (Fin (3 * 241)))` refuting the literal density-condition
statement without `1 - 1 / n ≤ α, β, γ`. -/
theorem literalFactorDensityCond_counterexample :
    let G : SimpleGraph (Fin (3 * 241)) := ⊥
    let V₁ := factorTightPartA 241
    let V₂ := factorTightPartB 241
    let V₃ := factorTightPartC 241
    G.IsTripartiteWith V₁ V₂ V₃ ∧ V₁.card = 241 ∧ V₂.card = 241 ∧ V₃.card = 241 ∧
    (G.edgeDensity V₁ V₂ : ℝ) = 0 ∧ (G.edgeDensity V₁ V₃ : ℝ) = 0 ∧
    (G.edgeDensity V₂ V₃ : ℝ) = 0 ∧
    LiteralFactorDensityCond 241 0 0 0 ∧ ¬ HasTriangleFactor G 241 := by
  have htrip := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith 241 2 2)
  refine ⟨bot_isTripartiteWith_parts htrip.1 htrip.2.1 htrip.2.2.1 htrip.2.2.2.1,
    card_factorTightPartA 241, card_factorTightPartB 241, card_factorTightPartC 241,
    bot_edgeDensity_zero _ _, bot_edgeDensity_zero _ _, bot_edgeDensity_zero _ _, ?_,
    bot_not_hasTriangleFactor (by omega)⟩
  rw [literalFactorDensityCond_iff]
  norm_num

/-- Universal negation of the literal density-condition statement without `1 - 1 / n ≤ α, β, γ`,
proved under standard Lean axioms. -/
theorem not_literal_triangleFactor_of_densityCond :
    ¬ (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {V₁ V₂ V₃ : Finset V} {n : ℕ}, 240 < n → G.IsTripartiteWith V₁ V₂ V₃ →
      V₁.card = n → V₂.card = n → V₃.card = n →
      LiteralFactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
        (G.edgeDensity V₂ V₃ : ℝ) →
      HasTriangleFactor G n) := by
  intro h
  let emb : Fin (3 * 241) ↪ ULift (Fin (3 * 241)) := ⟨ULift.up, ULift.up_injective⟩
  let V₁ := (factorTightPartA 241).map emb
  let V₂ := (factorTightPartB 241).map emb
  let V₃ := (factorTightPartC 241).map emb
  have htrip := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith 241 2 2)
  have h12 : Disjoint V₁ V₂ := Finset.disjoint_map emb |>.mpr htrip.1
  have h13 : Disjoint V₁ V₃ := Finset.disjoint_map emb |>.mpr htrip.2.1
  have h23 : Disjoint V₂ V₃ := Finset.disjoint_map emb |>.mpr htrip.2.2.1
  have huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ := by
    ext ⟨x⟩
    have hx : x ∈ factorTightPartA 241 ∪ factorTightPartB 241 ∪ factorTightPartC 241 :=
      htrip.2.2.2.1.symm ▸ Finset.mem_univ x
    simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      iff_true, emb] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
  have htf := h (⊥ : SimpleGraph (ULift (Fin (3 * 241)))) (by omega : 240 < 241)
    (bot_isTripartiteWith_parts h12 h13 h23 huniv)
    (by rw [Finset.card_map, card_factorTightPartA])
    (by rw [Finset.card_map, card_factorTightPartB])
    (by rw [Finset.card_map, card_factorTightPartC]) (by
      rw [bot_edgeDensity_zero, bot_edgeDensity_zero, bot_edgeDensity_zero,
        literalFactorDensityCond_iff]
      norm_num)
  exact bot_not_hasTriangleFactor (by omega : 0 < 241) htf

/-- Counterexample on `(⊥ : SimpleGraph (Fin (3 * 241)))` refuting the literal edge-number
statement without `0 ≤ α', β', γ'`. -/
theorem literalFactorEdgeCond_counterexample :
    let G : SimpleGraph (Fin (3 * 241)) := ⊥
    let V₁ := factorTightPartA 241
    let V₂ := factorTightPartB 241
    let V₃ := factorTightPartC 241
    let α' : ℝ := -240
    let β' : ℝ := -240
    let γ' : ℝ := -240
    let δa : ℝ := 1
    let δb : ℝ := 1
    let δc : ℝ := 1
    G.IsTripartiteWith V₁ V₂ V₃ ∧ V₁.card = 241 ∧ V₂.card = 241 ∧ V₃.card = 241 ∧
    ((G.interedges V₁ V₂).card : ℝ) = (241 : ℝ) ^ 2 - 241 + α' * (241 : ℝ) ^ δa ∧
    ((G.interedges V₁ V₃).card : ℝ) = (241 : ℝ) ^ 2 - 241 + β' * (241 : ℝ) ^ δb ∧
    ((G.interedges V₂ V₃).card : ℝ) = (241 : ℝ) ^ 2 - 241 + γ' * (241 : ℝ) ^ δc ∧
    LiteralFactorEdgeCond 241 α' β' γ' δa δb δc ∧ ¬ HasTriangleFactor G 241 := by
  have htrip := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith 241 2 2)
  refine ⟨bot_isTripartiteWith_parts htrip.1 htrip.2.1 htrip.2.2.1 htrip.2.2.2.1,
    card_factorTightPartA 241, card_factorTightPartB 241, card_factorTightPartC 241,
    ?_, ?_, ?_, ?_, bot_not_hasTriangleFactor (by omega)⟩
  · rw [bot_interedges_empty, Finset.card_empty, Nat.cast_zero, Real.rpow_one]; norm_num
  · rw [bot_interedges_empty, Finset.card_empty, Nat.cast_zero, Real.rpow_one]; norm_num
  · rw [bot_interedges_empty, Finset.card_empty, Nat.cast_zero, Real.rpow_one]; norm_num
  · rw [literalFactorEdgeCond_iff, show (1 : ℝ) + 1 - 1 = 1 by norm_num,
      show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_one, Real.rpow_zero]
    norm_num

/-- Universal negation of the literal edge-number statement without `0 ≤ α', β', γ'`,
proved under standard Lean axioms. -/
theorem not_literal_triangleFactor_of_edgeCond :
    ¬ (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {V₁ V₂ V₃ : Finset V} {n : ℕ}, 240 < n → G.IsTripartiteWith V₁ V₂ V₃ →
      V₁.card = n → V₂.card = n → V₃.card = n →
      ∀ {α' β' γ' δa δb δc : ℝ},
        ((G.interedges V₁ V₂).card : ℝ) = (n : ℝ) ^ 2 - n + α' * (n : ℝ) ^ δa →
        ((G.interedges V₁ V₃).card : ℝ) = (n : ℝ) ^ 2 - n + β' * (n : ℝ) ^ δb →
        ((G.interedges V₂ V₃).card : ℝ) = (n : ℝ) ^ 2 - n + γ' * (n : ℝ) ^ δc →
        LiteralFactorEdgeCond n α' β' γ' δa δb δc →
        HasTriangleFactor G n) := by
  intro h
  let emb : Fin (3 * 241) ↪ ULift (Fin (3 * 241)) := ⟨ULift.up, ULift.up_injective⟩
  let V₁ := (factorTightPartA 241).map emb
  let V₂ := (factorTightPartB 241).map emb
  let V₃ := (factorTightPartC 241).map emb
  have htrip := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith 241 2 2)
  have h12 : Disjoint V₁ V₂ := Finset.disjoint_map emb |>.mpr htrip.1
  have h13 : Disjoint V₁ V₃ := Finset.disjoint_map emb |>.mpr htrip.2.1
  have h23 : Disjoint V₂ V₃ := Finset.disjoint_map emb |>.mpr htrip.2.2.1
  have huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ := by
    ext ⟨x⟩
    have hx : x ∈ factorTightPartA 241 ∪ factorTightPartB 241 ∪ factorTightPartC 241 :=
      htrip.2.2.2.1.symm ▸ Finset.mem_univ x
    simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      iff_true, emb] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
  have hedge : ((⊥ : SimpleGraph (ULift (Fin (3 * 241)))).interedges V₁ V₂).card = 0 := by
    rw [bot_interedges_empty, Finset.card_empty]
  have hedge13 : ((⊥ : SimpleGraph (ULift (Fin (3 * 241)))).interedges V₁ V₃).card = 0 := by
    rw [bot_interedges_empty, Finset.card_empty]
  have hedge23 : ((⊥ : SimpleGraph (ULift (Fin (3 * 241)))).interedges V₂ V₃).card = 0 := by
    rw [bot_interedges_empty, Finset.card_empty]
  have htf := h (⊥ : SimpleGraph (ULift (Fin (3 * 241)))) (by omega : 240 < 241)
    (bot_isTripartiteWith_parts h12 h13 h23 huniv)
    (by rw [Finset.card_map, card_factorTightPartA])
    (by rw [Finset.card_map, card_factorTightPartB])
    (by rw [Finset.card_map, card_factorTightPartC])
    (α' := -240) (β' := -240) (γ' := -240) (δa := 1) (δb := 1) (δc := 1)
    (by rw [hedge, Nat.cast_zero, Real.rpow_one]; norm_num)
    (by rw [hedge13, Nat.cast_zero, Real.rpow_one]; norm_num)
    (by rw [hedge23, Nat.cast_zero, Real.rpow_one]; norm_num)
    (by rw [literalFactorEdgeCond_iff, show (1 : ℝ) + 1 - 1 = 1 by norm_num,
        show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_one, Real.rpow_zero]; norm_num)
  exact bot_not_hasTriangleFactor (by omega : 0 < 241) htf

private def completeTripartite241 : SimpleGraph (Fin (3 * 241)) where
  Adj u v := u.1 / 241 ≠ v.1 / 241
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelCompleteTripartite241 :
    DecidableRel completeTripartite241.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 / 241 ≠ v.1 / 241))

/-- Joint non-vacuity witness: the complete balanced tripartite graph on `Fin (3 * 241)`
satisfies both `FactorDensityCond` and `FactorEdgeCond` (and has a triangle-factor). -/
theorem exists_nonvacuous_factorDensityCond_and_factorEdgeCond :
    ∃ (G : SimpleGraph (Fin (3 * 241))) (_ : DecidableRel G.Adj)
      (V₁ V₂ V₃ : Finset (Fin (3 * 241))) (α' β' γ' δa δb δc : ℝ),
      G.IsTripartiteWith V₁ V₂ V₃ ∧ V₁.card = 241 ∧ V₂.card = 241 ∧ V₃.card = 241 ∧
      FactorDensityCond 241 (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
        (G.edgeDensity V₂ V₃ : ℝ) ∧
      ((G.interedges V₁ V₂).card : ℝ) = (241 : ℝ) ^ 2 - 241 + α' * (241 : ℝ) ^ δa ∧
      ((G.interedges V₁ V₃).card : ℝ) = (241 : ℝ) ^ 2 - 241 + β' * (241 : ℝ) ^ δb ∧
      ((G.interedges V₂ V₃).card : ℝ) = (241 : ℝ) ^ 2 - 241 + γ' * (241 : ℝ) ^ δc ∧
      FactorEdgeCond 241 α' β' γ' δa δb δc ∧
      HasTriangleFactor G 241 := by
  let V₁ := factorTightPartA 241
  let V₂ := factorTightPartB 241
  let V₃ := factorTightPartC 241
  have htrip := (SimpleGraph.isTripartiteWith_iff _ _ _ _).mp
    (factorTightGraph_isTripartiteWith 241 2 2)
  have hK_trip : completeTripartite241.IsTripartiteWith V₁ V₂ V₃ := by
    rw [SimpleGraph.isTripartiteWith_iff]
    refine ⟨htrip.1, htrip.2.1, htrip.2.2.1, htrip.2.2.2.1, ?_, ?_, ?_⟩
    · intro u hu v hv hadj
      rw [mem_factorTightPartA_iff] at hu hv
      exact hadj (by omega)
    · intro u hu v hv hadj
      rw [mem_factorTightPartB_iff] at hu hv
      exact hadj (by omega)
    · intro u hu v hv hadj
      rw [mem_factorTightPartC_iff] at hu hv
      exact hadj (by omega)
  have hcard12 : (completeTripartite241.interedges V₁ V₂).card = 241 * 241 := by
    have heq : completeTripartite241.interedges V₁ V₂ = V₁ ×ˢ V₂ := by
      ext ⟨u, v⟩
      rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_product]
      dsimp only
      refine ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, ?_⟩⟩
      rw [mem_factorTightPartA_iff] at hu; rw [mem_factorTightPartB_iff] at hv
      change u.1 / 241 ≠ v.1 / 241; omega
    rw [heq, Finset.card_product, card_factorTightPartA, card_factorTightPartB]
  have hcard13 : (completeTripartite241.interedges V₁ V₃).card = 241 * 241 := by
    have heq : completeTripartite241.interedges V₁ V₃ = V₁ ×ˢ V₃ := by
      ext ⟨u, v⟩
      rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_product]
      dsimp only
      refine ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, ?_⟩⟩
      rw [mem_factorTightPartA_iff] at hu; rw [mem_factorTightPartC_iff] at hv
      change u.1 / 241 ≠ v.1 / 241; omega
    rw [heq, Finset.card_product, card_factorTightPartA, card_factorTightPartC]
  have hcard23 : (completeTripartite241.interedges V₂ V₃).card = 241 * 241 := by
    have heq : completeTripartite241.interedges V₂ V₃ = V₂ ×ˢ V₃ := by
      ext ⟨u, v⟩
      rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_product]
      dsimp only
      refine ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, ?_⟩⟩
      rw [mem_factorTightPartB_iff] at hu; rw [mem_factorTightPartC_iff] at hv
      change u.1 / 241 ≠ v.1 / 241; omega
    rw [heq, Finset.card_product, card_factorTightPartB, card_factorTightPartC]
  have hd12 : (completeTripartite241.edgeDensity V₁ V₂ : ℝ) = 1 := by
    rw [edgeDensity_real_eq (card_factorTightPartA 241) (card_factorTightPartB 241), hcard12]
    norm_num
  have hd13 : (completeTripartite241.edgeDensity V₁ V₃ : ℝ) = 1 := by
    rw [edgeDensity_real_eq (card_factorTightPartA 241) (card_factorTightPartC 241), hcard13]
    norm_num
  have hd23 : (completeTripartite241.edgeDensity V₂ V₃ : ℝ) = 1 := by
    rw [edgeDensity_real_eq (card_factorTightPartB 241) (card_factorTightPartC 241), hcard23]
    norm_num
  have hdens : FactorDensityCond 241 (completeTripartite241.edgeDensity V₁ V₂ : ℝ)
      (completeTripartite241.edgeDensity V₁ V₃ : ℝ)
      (completeTripartite241.edgeDensity V₂ V₃ : ℝ) := by
    rw [hd12, hd13, hd23, factorDensityCond_iff, literalFactorDensityCond_iff]
    norm_num
  have hedge : FactorEdgeCond 241 1 1 1 1 1 1 := by
    rw [factorEdgeCond_iff, literalFactorEdgeCond_iff, show (1 : ℝ) + 1 - 1 = 1 by norm_num,
      show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_one, Real.rpow_zero]
    norm_num
  exact ⟨completeTripartite241, instDecidableRelCompleteTripartite241, V₁, V₂, V₃,
    1, 1, 1, 1, 1, 1, hK_trip,
    card_factorTightPartA 241, card_factorTightPartB 241, card_factorTightPartC 241,
    hdens,
    by rw [hcard12, Real.rpow_one]; norm_num,
    by rw [hcard13, Real.rpow_one]; norm_num,
    by rw [hcard23, Real.rpow_one]; norm_num,
    hedge,
    triangleFactor_of_factorDensityCond completeTripartite241 (by omega) hK_trip
      (card_factorTightPartA 241) (card_factorTightPartB 241) (card_factorTightPartC 241) hdens⟩

end LiteralDisproofsAndNonVacuity

end Papers.arxiv_2503_05218
