module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KTree
public import PaperLib.Combinatorics.SimpleGraph.PartialKTree
public import Papers.arxiv_2509_16816.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tree Decompositions, Treewidth, $k$-Trees, and Partial $k$-Trees

This module formalizes Section 2 of Bafna and Amirian (`arXiv:2509.16816v2`):

1. **Tree decompositions and treewidth**: bridge between `SimpleGraph.IsTreeDecomposition`
   and the path-compactness condition (`γ(u₁) ∩ γ(u₃) ⊆ γ(u₂)` along unique tree paths),
   plus width bounds on canonical `PaperLib` carriers.
2. **$k$-trees and partial $k$-trees**: edge count `k * m - (k + 1).choose 2` for $k$-trees and
   edge upper bound `|E(H)| ≤ k * m - (k + 1).choose 2` for partial $k$-trees on canonical
   `SimpleGraph.IsKTree` and `SimpleGraph.IsPartialKTree`.
3. **Worked examples from Section 2**: the 7-vertex graph of Figure 1 with its two distinct
   width-2 / width-3 tree decompositions from Table 1 (and path-compactness refutations of the
   raw printed bags), the 8-vertex graph of Figure 2 with its width-2 tree decomposition from
   Table 2 and exact treewidth `2`, and the 8-vertex 3-tree of Figure 3.

## Main declarations

* `Papers.arxiv_2509_16816.isTreeDecomposition_iff_pathCompact`: path-compactness characterization
  of tree decompositions.
* `Papers.arxiv_2509_16816.kTree_card_edgeFinset`,
  `Papers.arxiv_2509_16816.partialKTree_card_edgeFinset_le`: exact edge count for $k$-trees
  and edge upper bound for partial $k$-trees.
* `Papers.arxiv_2509_16816.fig1Graph`, `Papers.arxiv_2509_16816.fig2Graph`,
  `Papers.arxiv_2509_16816.fig3KTree`: worked example graphs and verified decompositions.

## Source correspondence

* Definition 1:
  `isTreeDecomposition_iff_pathCompact` on `SimpleGraph.IsTreeDecomposition`.
* Figure 1 & Table 1:
  `fig1Graph`, `fig1Tree1`, `fig1Bag1Raw`, `not_fig1_isTreeDecomposition_raw_one`, `fig1Bag1`,
  `fig1_isTreeDecompositionOfWidthLe_one`, `fig1Tree2`, `fig1Bag2Raw`,
  `not_fig1_isTreeDecomposition_raw_two`, `fig1Bag2`, `fig1_isTreeDecompositionOfWidthLe_two`.
* Definition 2:
  `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.treewidth`.
* Figure 2 & Table 2:
  `fig2Graph`, `fig2Tree`, `fig2BagRaw`, `not_fig2_isTreeDecomposition_raw`, `fig2Bag`,
  `fig2_isTreeDecompositionOfWidthLe`, `fig2Graph_treewidth_eq_two`.
* Section 2.2 & Theorem 3 (`main.tex:308`):
  `SimpleGraph.IsKTree`, `SimpleGraph.IsPartialKTree`, `kTree_card_edgeFinset`,
  `partialKTree_card_edgeFinset_le`.
* Figure 3: `fig3KTree`, `fig3KTree_isKTree`, `fig3KTree_card_edgeFinset`.

## Formalization Notes

* Table 1 (`main.tex:146–200`) omits `v₇ = 6` from intermediate separator bags of `T₁` and `T₂`
  (`not_fig1_isTreeDecomposition_raw_one`, `not_fig1_isTreeDecomposition_raw_two`), repaired in
  `fig1Bag1` and `fig1Bag2`.
* Table 2 (`main.tex:265–272`) omits `v₈ = 7` from intermediate separator bags of `T₁`
  (`not_fig2_isTreeDecomposition_raw`), repaired in `fig2Bag`.
* Table 2 caption (`main.tex:289`) labels Figure 2 as having `tw=1`, whereas Figure 2 contains a
  4-cycle and has `tw = 2` (matching `main.tex:283`); proven in `fig2Graph_treewidth_eq_two`.
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph

section TreeDecompositionBridge

variable {V I : Type*}

/-- **Definition 1 (Path-compactness form)**: `(T, γ)` is a tree decomposition of `G` if and
only if `T` is a tree, the bags `γ u` cover `V`, every edge of `G` has both endpoints in some
bag, and whenever `u₂` lies on the unique path between `u₁` and `u₃` in `T`,
`γ u₁ ∩ γ u₃ ⊆ γ u₂`. -/
theorem isTreeDecomposition_iff_pathCompact (G : SimpleGraph V) (T : SimpleGraph I)
    (γ : I → Set V) :
    G.IsTreeDecomposition T γ ↔
      T.IsTree ∧ (⋃ u, γ u) = Set.univ ∧
        (∀ ⦃x y : V⦄, G.Adj x y → ∃ u : I, x ∈ γ u ∧ y ∈ γ u) ∧
        (∀ ⦃u₁ u₂ u₃ : I⦄ ⦃p : T.Walk u₁ u₃⦄, p.IsPath → u₂ ∈ p.support →
          γ u₁ ∩ γ u₃ ⊆ γ u₂) := by
  rw [SimpleGraph.isTreeDecomposition_iff]
  refine and_congr_right fun hT ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hfiber u₁ u₂ u₃ p hp hu₂ v ⟨hv₁, hv₃⟩ ↦ ?_, fun hpath v ↦ ?_⟩
  · exact (hT.preconnected_induce_iff_forall_isPath_subset.mp (hfiber v)) hv₁ hv₃ hp hu₂
  · exact hT.preconnected_induce_iff_forall_isPath_subset.mpr
      fun u₁ u₃ hu₁ hu₃ p hp u₂ hu₂ ↦ hpath hp hu₂ ⟨hu₁, hu₃⟩

end TreeDecompositionBridge

section KTrees

/-- **Theorem 3 (`k`-tree edge count, `main.tex:308`)**: every `k`-tree `G` of order `m` has
`k * m - (k + 1).choose 2` edges. -/
theorem kTree_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsKTree k) :
    G.edgeFinset.card = k * Fintype.card V - (k + 1).choose 2 :=
  hG.card_edgeFinset

/-- **Theorem 3 (Partial `k`-tree edge upper bound, `main.tex:308`)**: any partial `k`-tree `H` of
order `m` has at most `k * m - (k + 1).choose 2` edges. -/
theorem partialKTree_card_edgeFinset_le {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {k : ℕ} (hH : H.IsPartialKTree k) :
    H.edgeFinset.card ≤ k * Fintype.card V - (k + 1).choose 2 :=
  hH.card_edgeFinset_le

end KTrees

section WorkedExamples

private lemma isTree_of_parent {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (parent : Fin n → Fin n)
    (hpar_lt : ∀ i : Fin n, 0 < i.1 → (parent i).1 < i.1)
    (hpar_adj : ∀ i : Fin n, 0 < i.1 → T.Adj (parent i) i)
    (hcard : T.edgeFinset.card + 1 = n) : T.IsTree := by
  have hreach0 : ∀ k : ℕ, ∀ hk : k < n, T.Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact Reachable.refl _
      | succ m =>
        let i : Fin n := ⟨m + 1, hk⟩
        have hlt := hpar_lt i (Nat.succ_pos m)
        exact (ih (parent i).1 hlt (parent i).2).trans (hpar_adj i (Nat.succ_pos m)).reachable
  have hconn : T.Connected :=
    (connected_iff _).mpr
      ⟨fun u v ↦ (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2), ⟨⟨0, hn⟩⟩⟩
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hconn, hcard⟩

private lemma isTree_of_fin_parent {n : ℕ} (hn : 1 ≤ n) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (par : Fin n → Fin n) (edges : Finset (Sym2 (Fin n)))
    (hedge_eq : ∀ a b : Fin n, s(a, b) ∈ T.edgeFinset ↔ s(a, b) ∈ edges)
    (hlt : ∀ i : Fin n, 0 < i.1 → (par i).1 < i.1)
    (hadj : ∀ i : Fin n, 0 < i.1 → T.Adj (par i) i)
    (hcard : edges.card + 1 = n) : T.IsTree := by
  have hfin : T.edgeFinset = edges := by
    ext e
    induction e using Sym2.ind with
    | h a b => exact hedge_eq a b
  exact isTree_of_parent hn T par hlt hadj (by rw [hfin]; exact hcard)

private lemma reachable_induce_of_root {n m : ℕ} (T : SimpleGraph (Fin n))
    (bag : Fin n → Finset (Fin m)) (root : Fin m → Fin n)
    (hroot : ∀ v, v ∈ bag (root v))
    (hstep : ∀ v x (hx : v ∈ bag x),
      (T.induce {t | v ∈ bag t}).Reachable ⟨root v, hroot v⟩ ⟨x, hx⟩)
    (v : Fin m) {u w : {t : Fin n | v ∈ (bag t : Set (Fin m))}} :
    (T.induce {t : Fin n | v ∈ (bag t : Set (Fin m))}).Reachable u w :=
  (Reachable.symm (hstep v u.1 u.2)).trans (hstep v w.1 w.2)

private lemma reachable_induce_via {n m : ℕ} (T : SimpleGraph (Fin n))
    (bag : Fin n → Finset (Fin m)) (v : Fin m)
    {a c : {t : Fin n | v ∈ (bag t : Set (Fin m))}}
    (b : Fin n) (hb : v ∈ bag b) (hab : T.Adj a.1 b) (hbc : T.Adj b c.1) :
    (T.induce {t : Fin n | v ∈ (bag t : Set (Fin m))}).Reachable a c :=
  (Adj.reachable (SimpleGraph.induce_adj.mpr hab :
      (T.induce {t : Fin n | v ∈ (bag t : Set (Fin m))}).Adj a ⟨b, hb⟩)).trans
    (Adj.reachable (SimpleGraph.induce_adj.mpr hbc :
      (T.induce {t : Fin n | v ∈ (bag t : Set (Fin m))}).Adj ⟨b, hb⟩ c))

/-- **Figure 1**: 7-vertex, 8-edge graph on `{v₁, …, v₇}`
(represented as `0, …, 6 : Fin 7`). -/
@[expose] def fig1Graph : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (3, 5), (4, 6), (5, 6)]

/-- First decomposition tree `T₁` in Table 1 (`6` nodes). -/
@[expose] def fig1Tree1 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (1, 2), (1, 3), (2, 4), (3, 5)]

/-- Literal bag assignment `γ₁` printed in Table 1 row 1 (omitting `v₇ = 6` from separator
bags `1, 2, 3`). -/
@[expose] def fig1Bag1Raw : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 3}
  | 2 => {3, 4}
  | 3 => {3, 5}
  | 4 => {4, 6}
  | 5 => {5, 6}

/-- Repaired bag assignment `γ₁` for `fig1Tree1` restoring `v₇ = 6` on `{1, 2, 3}` while
preserving width `2` (max bag size `3`). -/
@[expose] def fig1Bag1 : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 3, 6}
  | 2 => {3, 4, 6}
  | 3 => {3, 5, 6}
  | 4 => {4, 6}
  | 5 => {5, 6}

instance instDecidableAdjFig1Graph : DecidableRel fig1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (3, 5), (4, 6), (5, 6)] ∨
     (v, u) ∈ [(0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (3, 5), (4, 6), (5, 6)])))

instance instDecidableAdjFig1Tree1 : DecidableRel fig1Tree1.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(0, 1), (1, 2), (1, 3), (2, 4), (3, 5)] ∨
     (v, u) ∈ [(0, 1), (1, 2), (1, 3), (2, 4), (3, 5)])))

/-- **Table 1 (row 1 bag counterexample)**: the literal bags `fig1Bag1Raw` printed in Table 1
row 1 do not satisfy path-compactness for `v₇ = 6`, which lies in bags `4` and `5` but not on
the intermediate path `4 - 2 - 1 - 3 - 5`. -/
theorem not_fig1_isTreeDecomposition_raw_one :
    ¬ fig1Graph.IsTreeDecomposition fig1Tree1 (fun t ↦ (fig1Bag1Raw t : Set (Fin 7))) := by
  intro htd
  have hcomp := (isTreeDecomposition_iff_pathCompact _ _ _).mp htd |>.2.2.2
  have hadj42 : fig1Tree1.Adj 4 2 := by decide
  have hadj21 : fig1Tree1.Adj 2 1 := by decide
  have hadj13 : fig1Tree1.Adj 1 3 := by decide
  have hadj35 : fig1Tree1.Adj 3 5 := by decide
  let p : fig1Tree1.Walk 4 5 :=
    Walk.cons hadj42 (Walk.cons hadj21 (Walk.cons hadj13 (Walk.cons hadj35 Walk.nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p]
  have hsub := hcomp (u₁ := 4) (u₂ := 2) (u₃ := 5) hp (by simp [p])
  have hmem : (6 : Fin 7) ∈ (fig1Bag1Raw 4 : Set (Fin 7)) ∩ (fig1Bag1Raw 5 : Set (Fin 7)) := by
    decide
  exact absurd (hsub hmem) (by decide)

/-- **Table 1 (row 1, repaired)**: `(fig1Tree1, fig1Bag1)` is a tree decomposition of
`fig1Graph` of width `2`. -/
theorem fig1_isTreeDecompositionOfWidthLe_one :
    fig1Graph.IsTreeDecompositionOfWidthLe fig1Tree1 (fun t ↦ (fig1Bag1 t : Set (Fin 7))) 2 := by
  let par : Fin 6 → Fin 6
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
    | 4 => 2
    | 5 => 3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isTree_of_fin_parent (by omega) fig1Tree1 par
      {s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(3, 5)}
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (by decide)
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    revert v; decide
  · intro u v; revert u v; decide
  · let root : Fin 7 → Fin 6
      | 0 | 1 | 2 => 0
      | 3 | 6 => 1
      | 4 => 2
      | 5 => 3
    refine fun v u w ↦ reachable_induce_of_root fig1Tree1 fig1Bag1 root
      (fun x ↦ by fin_cases x <;> decide) (fun x t ht ↦ ?_) v
    fin_cases x <;> fin_cases t <;>
      first
      | exact absurd ht (by decide)
      | exact Reachable.refl _
      | exact Adj.reachable (SimpleGraph.induce_adj.mpr (by simp only [root]; decide))
      | exact reachable_induce_via fig1Tree1 fig1Bag1 _ 2 (by decide)
          (by simp only [root]; decide) (by dsimp only; decide)
      | exact reachable_induce_via fig1Tree1 fig1Bag1 _ 3 (by decide)
          (by simp only [root]; decide) (by dsimp only; decide)
  · intro t
    refine ⟨(fig1Bag1 t).finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]
    fin_cases t <;> decide

/-- Second decomposition tree `T₂` in Table 1 (`5` nodes). -/
@[expose] def fig1Tree2 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (1, 2), (2, 3), (2, 4)]

instance instDecidableAdjFig1Tree2 : DecidableRel fig1Tree2.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(0, 1), (1, 2), (2, 3), (2, 4)] ∨
     (v, u) ∈ [(0, 1), (1, 2), (2, 3), (2, 4)])))

/-- Literal bag assignment `γ₂` printed in Table 1 row 2 (omitting `v₇ = 6` from separator
bag `2`). -/
@[expose] def fig1Bag2Raw : Fin 5 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 3}
  | 2 => {3, 4, 5}
  | 3 => {4, 6}
  | 4 => {5, 6}

/-- Repaired bag assignment `γ₂` for `fig1Tree2` restoring `v₇ = 6` on separator bag `2`
(width `3`, max bag size `4`). -/
@[expose] def fig1Bag2 : Fin 5 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 3}
  | 2 => {3, 4, 5, 6}
  | 3 => {4, 6}
  | 4 => {5, 6}

/-- **Table 1 (row 2 bag counterexample)**: the literal bags `fig1Bag2Raw` printed in Table 1
row 2 do not satisfy path-compactness for `v₇ = 6`, which lies in bags `3` and `4` but not on
the intermediate path `3 - 2 - 4`. -/
theorem not_fig1_isTreeDecomposition_raw_two :
    ¬ fig1Graph.IsTreeDecomposition fig1Tree2 (fun t ↦ (fig1Bag2Raw t : Set (Fin 7))) := by
  intro htd
  have hcomp := (isTreeDecomposition_iff_pathCompact _ _ _).mp htd |>.2.2.2
  have hadj32 : fig1Tree2.Adj 3 2 := by decide
  have hadj24 : fig1Tree2.Adj 2 4 := by decide
  let p : fig1Tree2.Walk 3 4 := Walk.cons hadj32 (Walk.cons hadj24 Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p]
  have hsub := hcomp (u₁ := 3) (u₂ := 2) (u₃ := 4) hp (by simp [p])
  have hmem : (6 : Fin 7) ∈ (fig1Bag2Raw 3 : Set (Fin 7)) ∩ (fig1Bag2Raw 4 : Set (Fin 7)) := by
    decide
  exact absurd (hsub hmem) (by decide)

/-- **Table 1 (row 2, repaired)**: `(fig1Tree2, fig1Bag2)` is a second distinct tree
decomposition of `fig1Graph` (of width `3`). -/
theorem fig1_isTreeDecompositionOfWidthLe_two :
    fig1Graph.IsTreeDecompositionOfWidthLe fig1Tree2 (fun t ↦ (fig1Bag2 t : Set (Fin 7))) 3 := by
  let par : Fin 5 → Fin 5
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isTree_of_fin_parent (by omega) fig1Tree2 par
      {s(0, 1), s(1, 2), s(2, 3), s(2, 4)}
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (by decide)
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    revert v; decide
  · intro u v; revert u v; decide
  · let root : Fin 7 → Fin 5
      | 0 | 1 | 2 => 0
      | 3 => 1
      | 4 | 5 | 6 => 2
    refine fun v u w ↦ reachable_induce_of_root fig1Tree2 fig1Bag2 root
      (fun x ↦ by fin_cases x <;> decide) (fun x t ht ↦ ?_) v
    fin_cases x <;> fin_cases t <;>
      first
      | exact absurd ht (by decide)
      | exact Reachable.refl _
      | exact Adj.reachable (SimpleGraph.induce_adj.mpr (by simp only [root]; decide))
  · intro t
    refine ⟨(fig1Bag2 t).finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]
    fin_cases t <;> decide

/-- **Figure 2**: 8-vertex, 9-edge graph on `{v₁, …, v₈}`
(represented as `0, …, 7 : Fin 8`). -/
@[expose] def fig2Graph : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(1, 3), (3, 2), (1, 0), (2, 0), (3, 4), (4, 5), (4, 6), (5, 7), (6, 7)]

instance instDecidableAdjFig2Graph : DecidableRel fig2Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(1, 3), (3, 2), (1, 0), (2, 0), (3, 4), (4, 5), (4, 6), (5, 7), (6, 7)] ∨
     (v, u) ∈ [(1, 3), (3, 2), (1, 0), (2, 0), (3, 4), (4, 5), (4, 6), (5, 7), (6, 7)])))

/-- Decomposition tree `T₁` in Table 2 (`7` nodes). -/
@[expose] def fig2Tree : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 6)]

instance instDecidableAdjFig2Tree : DecidableRel fig2Tree.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 6)] ∨
     (v, u) ∈ [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 6)])))

/-- Literal bag assignment printed in Table 2 (omitting `v₈ = 7` from intermediate bags
`2, 3, 4`). -/
@[expose] def fig2BagRaw : Fin 7 → Finset (Fin 8)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {3, 4}
  | 3 => {4, 5}
  | 4 => {4, 6}
  | 5 => {5, 7}
  | 6 => {6, 7}

/-- **Table 2 bag counterexample**: the literal bags `fig2BagRaw` printed in Table 2 do not
satisfy path-compactness for `v₈ = 7`, which lies in bags `5` and `6` but not on the
intermediate path `5 - 3 - 2 - 4 - 6`. -/
theorem not_fig2_isTreeDecomposition_raw :
    ¬ fig2Graph.IsTreeDecomposition fig2Tree (fun t ↦ (fig2BagRaw t : Set (Fin 8))) := by
  intro htd
  have hcomp := (isTreeDecomposition_iff_pathCompact _ _ _).mp htd |>.2.2.2
  have hadj53 : fig2Tree.Adj 5 3 := by decide
  have hadj32 : fig2Tree.Adj 3 2 := by decide
  have hadj24 : fig2Tree.Adj 2 4 := by decide
  have hadj46 : fig2Tree.Adj 4 6 := by decide
  let p : fig2Tree.Walk 5 6 :=
    Walk.cons hadj53 (Walk.cons hadj32 (Walk.cons hadj24 (Walk.cons hadj46 Walk.nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p]
  have hsub := hcomp (u₁ := 5) (u₂ := 3) (u₃ := 6) hp (by simp [p])
  have hmem : (7 : Fin 8) ∈ (fig2BagRaw 5 : Set (Fin 8)) ∩ (fig2BagRaw 6 : Set (Fin 8)) := by
    decide
  exact absurd (hsub hmem) (by decide)

/-- Repaired bag assignment `γ₁` for `fig2Tree` restoring `v₈ = 7` on the path `{2, 3, 4}`
while preserving maximum bag size `3` (width `2`). -/
@[expose] def fig2Bag : Fin 7 → Finset (Fin 8)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {3, 4, 7}
  | 3 => {4, 5, 7}
  | 4 => {4, 6, 7}
  | 5 => {5, 7}
  | 6 => {6, 7}

/-- **Table 2 repaired verification**: `(fig2Tree, fig2Bag)` is a valid tree decomposition of
`fig2Graph` of width `2` (`w(T₁, γ₁) = max |γ₁(y)| - 1 = 2`). -/
theorem fig2_isTreeDecompositionOfWidthLe :
    fig2Graph.IsTreeDecompositionOfWidthLe fig2Tree (fun t ↦ (fig2Bag t : Set (Fin 8))) 2 := by
  let par : Fin 7 → Fin 7
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 2
    | 5 => 3
    | 6 => 4
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isTree_of_fin_parent (by omega) fig2Tree par
      {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 5), s(4, 6)}
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (fun i hi ↦ by fin_cases i <;> simp at hi <;> exact (by dsimp only [par]; decide))
      (by decide)
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    revert v; decide
  · intro u v; revert u v; decide
  · let root : Fin 8 → Fin 7
      | 0 | 1 | 2 => 0
      | 3 => 1
      | 4 | 7 => 2
      | 5 => 3
      | 6 => 4
    refine fun v u w ↦ reachable_induce_of_root fig2Tree fig2Bag root
      (fun x ↦ by fin_cases x <;> decide) (fun x t ht ↦ ?_) v
    fin_cases x <;> fin_cases t <;>
      first
      | exact absurd ht (by decide)
      | exact Reachable.refl _
      | exact Adj.reachable (SimpleGraph.induce_adj.mpr (by simp only [root]; decide))
      | exact reachable_induce_via fig2Tree fig2Bag _ 3 (by decide)
          (by simp only [root]; decide) (by dsimp only; decide)
      | exact reachable_induce_via fig2Tree fig2Bag _ 4 (by decide)
          (by simp only [root]; decide) (by dsimp only; decide)
  · intro t
    refine ⟨(fig2Bag t).finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]
    fin_cases t <;> decide

/-- **Figure 2 exact treewidth**: `fig2Graph` has treewidth `2` (not `1`, as stated in Table 2's
caption), because it contains the 4-cycle `0 - 1 - 3 - 2 - 0` and admits the width-2
decomposition `fig2_isTreeDecompositionOfWidthLe`. -/
theorem fig2Graph_treewidth_eq_two : fig2Graph.treewidth = 2 := by
  apply le_antisymm
  · exact SimpleGraph.treewidth_le_iff.mpr
      ⟨7, fig2Tree, fun t ↦ (fig2Bag t : Set (Fin 8)), fig2_isTreeDecompositionOfWidthLe⟩
  · by_contra hlt
    have hle1 : fig2Graph.treewidth ≤ 1 := by omega
    have hacyc : fig2Graph.IsAcyclic := SimpleGraph.treewidth_le_one_iff_isAcyclic.mp hle1
    have hadj01 : fig2Graph.Adj 0 1 := by decide
    have hadj13 : fig2Graph.Adj 1 3 := by decide
    have hadj32 : fig2Graph.Adj 3 2 := by decide
    have hadj20 : fig2Graph.Adj 2 0 := by decide
    let c : fig2Graph.Walk 0 0 :=
      Walk.cons hadj01 (Walk.cons hadj13 (Walk.cons hadj32 (Walk.cons hadj20 Walk.nil)))
    have hcyc : c.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      simp [c]
    exact hacyc c hcyc

/-- **Figure 3**: 8-vertex 3-tree starting from the 4-clique `{0, 1, 2, 3}` and attaching
`4` to `{0, 2, 3}`, `5` to `{1, 2, 3}`, `6` to `{0, 1, 3}`, and `7` to `{0, 1, 2}`. -/
@[expose] def fig3KTree : SimpleGraph (Fin 8) :=
  graphOfEdges 8
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
     (0, 4), (2, 4), (3, 4),
     (1, 5), (2, 5), (3, 5),
     (0, 6), (1, 6), (3, 6),
     (0, 7), (1, 7), (2, 7)]

instance instDecidableAdjFig3KTree : DecidableRel fig3KTree.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u, v) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
       (0, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5),
       (0, 6), (1, 6), (3, 6), (0, 7), (1, 7), (2, 7)] ∨
     (v, u) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
       (0, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5),
       (0, 6), (1, 6), (3, 6), (0, 7), (1, 7), (2, 7)])))

private local instance instDecidableRelComap {V W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : V → W) : DecidableRel (G.comap f).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj (f u) (f v)))

private def induceNeLastIso {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G.induce {x : Fin (n + 1) | x ≠ Fin.last n} ≃g G.comap Fin.castSucc where
  toFun x := ⟨x.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.2) (Fin.val_ne_of_ne x.2)⟩
  invFun i := ⟨i.castSucc, Fin.castSucc_lt_last i |>.ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := Iff.rfl

private lemma isKTree_peel_last {n k : ℕ} (hk : k < n) (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (U : Finset (Fin (n + 1)))
    (hN : decide (∀ u : Fin (n + 1), G.Adj (Fin.last n) u ↔ u ∈ U) = true)
    (hUcard : U.card = k)
    (hUcl : decide (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) = true)
    (hPrev : (G.comap Fin.castSucc).IsKTree k) : G.IsKTree k := by
  rw [SimpleGraph.isKTree_iff]
  refine .inr ⟨?_, Fin.last n, U, of_decide_eq_true hN, hUcard, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · intro x hx y hy hxy
    exact of_decide_eq_true hUcl x hx y hy hxy
  · exact (induceNeLastIso G).isKTree_iff.mpr hPrev

/-- `fig3KTree` is a 3-tree on `Fin 8`. -/
theorem fig3KTree_isKTree : fig3KTree.IsKTree 3 := by
  refine isKTree_peel_last (by omega) fig3KTree {0, 1, 2} (by decide) (by decide) (by decide) ?_
  refine isKTree_peel_last (by omega) _ {0, 1, 3} (by decide) (by decide) (by decide) ?_
  refine isKTree_peel_last (by omega) _ {1, 2, 3} (by decide) (by decide) (by decide) ?_
  refine isKTree_peel_last (by omega) _ {0, 2, 3} (by decide) (by decide) (by decide) ?_
  have htop : (((fig3KTree.comap Fin.castSucc).comap Fin.castSucc).comap
      Fin.castSucc).comap Fin.castSucc = (⊤ : SimpleGraph (Fin 4)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  rw [htop]
  exact SimpleGraph.isKTree_three_top_fin_four

/-- `fig3KTree` has `18 = 3 * 8 - (4).choose 2` edges. -/
theorem fig3KTree_card_edgeFinset : fig3KTree.edgeFinset.card = 18 := by
  rw [kTree_card_edgeFinset fig3KTree_isKTree, Fintype.card_fin]
  norm_num [Nat.choose_two_right]

end WorkedExamples

end Papers.arxiv_2509_16816
