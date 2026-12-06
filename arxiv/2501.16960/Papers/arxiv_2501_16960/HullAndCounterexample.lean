module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijo S. Anand, Manoj Changat, Mitre C.
   Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla, "Partitions and covers in $\Delta$
   convexity", arXiv:2501.16960v2, https://arxiv.org/abs/2501.16960. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2501_16960.Defs
import Mathlib.Tactic.FinCases

/-!
# Convex 2-Covers, Hull Numbers, and Converse Counterexamples

This module formalizes Lemma 10 (`partition.tex`, lines 419–428), proving `3 ≤ deltaHullNum G` for
finite graphs of order at least `3` with `deltaCoverNum G = 2` (and its corollary for
`deltaPartitionNum G = 2`), together with the faithful 14-vertex graph from Figure 2
(`figLemma2Graph`, `partition.tex`, lines 430–494) and a repaired 14-vertex counterexample graph
(`converseCounterexampleGraph`) proving that the converse of Lemma 10 genuinely fails.

All declarations in this module rely strictly on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_16960.three_le_deltaHullNum_of_deltaCoverNum_eq_two`: Lemma 10 — if `G` has
  order `n ≥ 3` and $\Phi_c(G) = 2$, then $h(G) \ge 3$.
- `Papers.arxiv_2501_16960.three_le_deltaHullNum_of_deltaPartitionNum_eq_two`: corollary — if `G`
  has order `n ≥ 3` and $\Theta_c(G) = 2$, then $h(G) \ge 3$.
- `Papers.arxiv_2501_16960.figLemma2Graph`: faithful 14-vertex simple graph drawn in Figure 2 of
  `partition.tex` (lines 430–494), together with `deltaCoverNum_figLemma2Graph_eq_two`
  ($\Phi_c = 2$, refuting the caption claim $\Phi_c \ge 3$) and
  `deltaHullNum_figLemma2Graph_eq_three` ($h = 3 \ge 3$).
- `Papers.arxiv_2501_16960.converseCounterexampleGraph`: repaired 14-vertex simple graph on five
  $K_4$ cliques and four symmetric solid edges, satisfying
  `converseCounterexampleGraph_deltaHullNum` ($h = 3 \ge 3$) and
  `converseCounterexampleGraph_deltaCoverNum` ($\Phi_c = 3 \ge 3$).

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Section 3, lines 419–494):
  - Lemma 10 (lines 419–425): `three_le_deltaHullNum_of_deltaCoverNum_eq_two`.
  - Inline consequence and converse remark (line 427):
    `three_le_deltaHullNum_of_deltaPartitionNum_eq_two`,
    `exists_converse_counterexample_lem_p2`.
  - Figure 2 (lines 430–494): `figLemma2Cliques`, `figLemma2CenterCycleEdges`, `figLemma2Graph`,
    `deltaCoverNum_figLemma2Graph_eq_two`, `deltaHullNum_figLemma2Graph_eq_three`,
    `converseCounterexampleCliques`, `converseCounterexampleSolidEdges`,
    `converseCounterexampleGraph`, `converseCounterexampleGraph_deltaHullNum`,
    `converseCounterexampleGraph_deltaCoverNum`.

## Formalization notes

- In Figure 2 (`partition.tex`, lines 430–494), the caption claims that the drawn 14-vertex graph
  $G$ (`figLemma2Graph`) satisfies both $h(G) \ge 3$ and $\Phi_c(G) \ge 3$. While $h(G) = 3 \ge 3$
  holds (`deltaHullNum_figLemma2Graph_eq_three`), the central four-cycle
  $\{u_2, v_1, w_4, w_3\}$ lacks the diagonals $u_2 w_4$ and $v_1 w_3$, allowing the two
  $\Delta$-convex sets $S_1 = \{u_1, u_2, u_3, u_4, v_3, w_3, x_1, x_2\}$ and
  $S_2 = \{u_4, v_1, v_2, v_3, v_4, w_4, z_1, z_2\}$ to form a $\Delta$-convex $2$-cover of $G$,
  so $\Phi_c(G) = 2$ (`deltaCoverNum_figLemma2Graph_eq_two`). Replacing the central $C_4$ by a
  $K_4$ on $\{u_2, v_1, w_3, w_4\}$ and retaining the four symmetric auxiliary edges
  $v_3 x_1, v_3 x_2, u_4 z_1, u_4 z_2$ (`converseCounterexampleGraph`) achieves both $h(G) = 3$
  and $\Phi_c(G) = 3$, confirming that the converse of Lemma 10 genuinely fails.
-/

public section

namespace Papers.arxiv_2501_16960

section HullLowerBound

variable {V : Type*}

/-! ### Hull number lower bound for graphs with a Delta-convex 2-cover -/

private lemma fin_two_other (i : Fin 2) : ∃ j : Fin 2, j ≠ i ∧ ∀ k : Fin 2, k = i ∨ k = j := by
  fin_cases i
  · exact ⟨1, by decide, fun k ↦ by fin_cases k <;> simp⟩
  · exact ⟨0, by decide, fun k ↦ by fin_cases k <;> simp⟩

/-- If a finite graph `G` of order at least `3` has $\Delta$-convex cover number
`deltaCoverNum G = 2`, then its $\Delta$-hull number satisfies `3 ≤ deltaHullNum G`. -/
theorem three_le_deltaHullNum_of_deltaCoverNum_eq_two [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hcov : deltaCoverNum G = 2) :
    3 ≤ deltaHullNum G := by
  have hcard2 : 2 ≤ Nat.card V := by omega
  have h2le : 2 ≤ deltaHullNum G := two_le_deltaHullNum G hcard2
  by_contra hlt
  have hhull2 : deltaHullNum G = 2 := by omega
  rcases exists_isDeltaHullSet_ncard_eq_deltaHullNum G with ⟨S, _, hncardS, hS⟩
  rcases Set.ncard_eq_two.mp (hncardS.trans hhull2) with ⟨u₁, u₂, hu₁₂, rfl⟩
  have hS_univ : deltaHull G {u₁, u₂} = Set.univ := isDeltaHullSet_iff.mp hS
  have hnot_conv : ¬ IsDeltaConvex G {u₁, u₂} := by
    intro hconvS
    have heq : ({u₁, u₂} : Set V) = Set.univ := hconvS.deltaHull_eq.symm.trans hS_univ
    have hnc : (Set.univ : Set V).ncard = 2 := heq ▸ Set.ncard_pair hu₁₂
    rw [Set.ncard_univ] at hnc
    omega
  rw [isDeltaConvex_iff_forall_triangle] at hnot_conv
  push Not at hnot_conv
  rcases hnot_conv with ⟨u, v, u₃, hu, hv, huv, huu₃, hvu₃, _⟩
  have htri : G.Adj u₁ u₂ ∧ G.Adj u₁ u₃ ∧ G.Adj u₂ u₃ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv.ne rfl)
    · exact ⟨huv, huu₃, hvu₃⟩
    · exact ⟨huv.symm, hvu₃, huu₃⟩
    · exact False.elim (huv.ne rfl)
  rcases htri with ⟨hu₁₂_adj, hu₁₃_adj, hu₂₃_adj⟩
  have hex := exists_isDeltaConvexCover_deltaCoverNum G hcard2
  rw [hcov] at hex
  rcases hex with ⟨-, V_fam, hV⟩
  have hconv_part : ∀ i : Fin 2, IsDeltaConvex G (V_fam i) := (isDeltaConvexCover_iff.mp hV).1
  have huniv_part : (⋃ i : Fin 2, V_fam i) = Set.univ := (isDeltaConvexCover_iff.mp hV).2.1
  have hmem_part : ∀ x : V, ∃ i : Fin 2, x ∈ V_fam i := fun x ↦
    Set.mem_iUnion.mp (huniv_part.symm ▸ Set.mem_univ x)
  have hnot_both : ∀ i : Fin 2, ¬ (u₁ ∈ V_fam i ∧ u₂ ∈ V_fam i) := by
    rintro i ⟨hu₁i, hu₂i⟩
    have hsub : ({u₁, u₂} : Set V) ⊆ V_fam i := by rintro _ (rfl | rfl) <;> assumption
    have huniv_le : Set.univ ⊆ V_fam i := hS_univ ▸ deltaHull_minimal hsub (hconv_part i)
    exact (hV.ssubset_univ le_rfl i).ne (Set.univ_subset_iff.mp huniv_le)
  rcases hmem_part u₃ with ⟨i, hu₃i⟩
  rcases fin_two_other i with ⟨j, _, hcases⟩
  have hu₁_or_u₂ : u₁ ∈ V_fam i ∨ u₂ ∈ V_fam i := by
    by_contra hnone
    push Not at hnone
    rcases hmem_part u₁ with ⟨k₁, hk₁⟩
    rcases hmem_part u₂ with ⟨k₂, hk₂⟩
    have hu₁j : u₁ ∈ V_fam j := by
      rcases hcases k₁ with rfl | rfl
      · exact False.elim (hnone.1 hk₁)
      · exact hk₁
    have hu₂j : u₂ ∈ V_fam j := by
      rcases hcases k₂ with rfl | rfl
      · exact False.elim (hnone.2 hk₂)
      · exact hk₂
    exact hnot_both j ⟨hu₁j, hu₂j⟩
  rcases hu₁_or_u₂ with hu₁i | hu₂i
  · have hu₂_in : u₂ ∈ deltaInterval G (V_fam i) :=
      mem_deltaInterval_iff.mpr (Or.inr ⟨u₁, hu₁i, u₃, hu₃i, hu₁₃_adj, hu₁₂_adj, hu₂₃_adj.symm⟩)
    rw [isDeltaConvex_iff.mp (hconv_part i)] at hu₂_in
    exact hnot_both i ⟨hu₁i, hu₂_in⟩
  · have hu₁_in : u₁ ∈ deltaInterval G (V_fam i) :=
      mem_deltaInterval_iff.mpr
        (Or.inr ⟨u₂, hu₂i, u₃, hu₃i, hu₂₃_adj, hu₁₂_adj.symm, hu₁₃_adj.symm⟩)
    rw [isDeltaConvex_iff.mp (hconv_part i)] at hu₁_in
    exact hnot_both i ⟨hu₁_in, hu₂i⟩

/-- If a finite graph `G` of order at least `3` has $\Delta$-convex partition number
`deltaPartitionNum G = 2`, then its $\Delta$-hull number satisfies `3 ≤ deltaHullNum G`. -/
theorem three_le_deltaHullNum_of_deltaPartitionNum_eq_two [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hpart : deltaPartitionNum G = 2) :
    3 ≤ deltaHullNum G := by
  have hcard2 : 2 ≤ Nat.card V := by omega
  have hle : deltaCoverNum G ≤ 2 := hpart ▸ deltaCoverNum_le_deltaPartitionNum G hcard2
  have hge : 2 ≤ deltaCoverNum G := two_le_deltaCoverNum G hcard2
  exact three_le_deltaHullNum_of_deltaCoverNum_eq_two hcard (le_antisymm hle hge)

end HullLowerBound

section CounterexampleGraphs

/-! ### Figure 2 graph and repaired converse counterexample -/

private lemma mem_of_triangle {V : Type*} {G : SimpleGraph V} {T : Set V}
    (hT : IsDeltaConvex G T) {u v w : V} (hu : u ∈ T) (hv : v ∈ T)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : w ∈ T :=
  isDeltaConvex_iff_forall_triangle.mp hT hu hv huv huw hvw

private lemma isDeltaConvex_coe_finset_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (s : Finset (Fin n)) :
    IsDeltaConvex G (s : Set (Fin n)) ↔
      ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → ∀ w : Fin n, G.Adj u w → G.Adj v w → w ∈ s := by
  rw [isDeltaConvex_iff_forall_triangle]
  simp only [Finset.mem_coe]
  exact ⟨fun h u hu v hv huv w huw hvw ↦ h hu hv huv huw hvw,
    fun h u v w hu hv huv huw hvw ↦ h u hu v hv huv w huw hvw⟩

/-- Six 4-element vertex subsets on `Fin 14` forming the six `K₄` cliques in Figure 2
(`partition.tex`, lines 430–494), under the vertex indexing `0 = u₁, 1 = u₂, 2 = u₃, 3 = u₄,
4 = v₁, 5 = v₂, 6 = v₃, 7 = v₄, 8 = w₃, 9 = w₄, 10 = x₁, 11 = x₂, 12 = z₁, 13 = z₂`. -/
def figLemma2Cliques : Finset (Finset (Fin 14)) :=
  {{0, 1, 2, 3}, {4, 5, 6, 7}, {2, 3, 10, 11}, {6, 7, 12, 13}, {6, 8, 10, 11}, {3, 9, 12, 13}}

/-- Definitional expansion of `figLemma2Cliques`. -/
theorem figLemma2Cliques_def :
    figLemma2Cliques =
      {{0, 1, 2, 3}, {4, 5, 6, 7}, {2, 3, 10, 11}, {6, 7, 12, 13},
       {6, 8, 10, 11}, {3, 9, 12, 13}} := by rfl

/-- The four edges of the central `C₄` (`u₂–v₁`, `u₂–w₃`, `v₁–w₄`, `w₃–w₄`) in Figure 2
(`partition.tex`, lines 430–494) outside `figLemma2Cliques`. -/
def figLemma2CenterCycleEdges : Finset (Sym2 (Fin 14)) :=
  {s(1, 4), s(1, 8), s(4, 9), s(8, 9)}

/-- Definitional expansion of `figLemma2CenterCycleEdges`. -/
theorem figLemma2CenterCycleEdges_def :
    figLemma2CenterCycleEdges = {s(1, 4), s(1, 8), s(4, 9), s(8, 9)} := by rfl

/-- The faithful 14-vertex simple graph drawn in Figure 2 (`partition.tex`, lines 430–494),
formed by the six `K₄` cliques `figLemma2Cliques` together with the central four-cycle
`figLemma2CenterCycleEdges`. -/
def figLemma2Graph : SimpleGraph (Fin 14) where
  Adj u v :=
    u ≠ v ∧ ((∃ C ∈ figLemma2Cliques, u ∈ C ∧ v ∈ C) ∨ s(u, v) ∈ figLemma2CenterCycleEdges)
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, ⟨C, hC, hu, hv⟩ | hcyc⟩
    · exact ⟨hne.symm, Or.inl ⟨C, hC, hv, hu⟩⟩
    · rw [Sym2.eq_swap] at hcyc
      exact ⟨hne.symm, Or.inr hcyc⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `figLemma2Graph`. -/
@[simp, grind =]
theorem figLemma2Graph_adj_iff {u v : Fin 14} :
    figLemma2Graph.Adj u v ↔
      u ≠ v ∧
        ((∃ C ∈ figLemma2Cliques, u ∈ C ∧ v ∈ C) ∨ s(u, v) ∈ figLemma2CenterCycleEdges) := by
  rfl

/-- Decidability of adjacency in `figLemma2Graph`. -/
scoped instance instDecidableRelFigLemma2GraphAdj : DecidableRel figLemma2Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      (u ≠ v ∧
        ((∃ C ∈ figLemma2Cliques, u ∈ C ∧ v ∈ C) ∨ s(u, v) ∈ figLemma2CenterCycleEdges)))

private def figLemma2CoverPart₀ : Finset (Fin 14) := {0, 1, 2, 3, 6, 8, 10, 11}

private def figLemma2CoverPart₁ : Finset (Fin 14) := {3, 4, 5, 6, 7, 9, 12, 13}

private def figLemma2TwoCoverFinset : Fin 2 → Finset (Fin 14)
  | 0 => figLemma2CoverPart₀
  | 1 => figLemma2CoverPart₁

private lemma isDeltaConvex_figLemma2CoverPart₀ :
    IsDeltaConvex figLemma2Graph (figLemma2CoverPart₀ : Set (Fin 14)) := by
  rw [isDeltaConvex_coe_finset_iff]
  decide

private lemma isDeltaConvex_figLemma2CoverPart₁ :
    IsDeltaConvex figLemma2Graph (figLemma2CoverPart₁ : Set (Fin 14)) := by
  rw [isDeltaConvex_coe_finset_iff]
  decide

private lemma isDeltaConvexCover_figLemma2TwoCover :
    IsDeltaConvexCover figLemma2Graph 2
      (fun i ↦ (figLemma2TwoCoverFinset i : Set (Fin 14))) := by
  rw [isDeltaConvexCover_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isDeltaConvex_figLemma2CoverPart₀
    · exact isDeltaConvex_figLemma2CoverPart₁
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    have hex : ∃ i : Fin 2, x ∈ figLemma2TwoCoverFinset i := by
      revert x; decide
    rcases hex with ⟨i, hxi⟩
    exact ⟨i, hxi⟩
  · intro i hsub
    fin_cases i
    · have h0 : (0 : Fin 14) ∈ (figLemma2TwoCoverFinset 0 : Set (Fin 14)) :=
        Finset.mem_coe.mpr (by decide)
      rcases Set.mem_iUnion₂.mp (hsub h0) with ⟨j, hj0, h0j⟩
      rw [Finset.mem_coe] at h0j
      revert j hj0 h0j; decide
    · have h5 : (5 : Fin 14) ∈ (figLemma2TwoCoverFinset 1 : Set (Fin 14)) :=
        Finset.mem_coe.mpr (by decide)
      rcases Set.mem_iUnion₂.mp (hsub h5) with ⟨j, hj1, h5j⟩
      rw [Finset.mem_coe] at h5j
      revert j hj1 h5j; decide

/-- The Figure 2 graph `figLemma2Graph` admits a $\Delta$-convex 2-cover, so
`deltaCoverNum figLemma2Graph = 2` (refuting the caption claim $\Phi_c \ge 3$). -/
theorem deltaCoverNum_figLemma2Graph_eq_two : deltaCoverNum figLemma2Graph = 2 :=
  le_antisymm
    (isDeltaConvexCover_figLemma2TwoCover.deltaCoverNum_le (by decide))
    (two_le_deltaCoverNum figLemma2Graph (by simp))

/-- In `figLemma2Graph`, the 3-element vertex subset `{0, 1, 4}` (`{u₁, u₂, v₁}`) is a
$\Delta$-hull set. -/
theorem isDeltaHullSet_figLemma2Graph_zero_one_four :
    IsDeltaHullSet figLemma2Graph (({0, 1, 4} : Finset (Fin 14)) : Set (Fin 14)) := by
  rw [isDeltaHullSet_iff]
  set H := deltaHull figLemma2Graph (({0, 1, 4} : Finset (Fin 14)) : Set (Fin 14))
  have hconv : IsDeltaConvex figLemma2Graph H := isDeltaConvex_deltaHull _ _
  have h0 : (0 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h1 : (1 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h4 : (4 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h2 : (2 : Fin 14) ∈ H := mem_of_triangle hconv h0 h1 (by decide) (by decide) (by decide)
  have h3 : (3 : Fin 14) ∈ H := mem_of_triangle hconv h0 h1 (by decide) (by decide) (by decide)
  have h10 : (10 : Fin 14) ∈ H := mem_of_triangle hconv h2 h3 (by decide) (by decide) (by decide)
  have h11 : (11 : Fin 14) ∈ H := mem_of_triangle hconv h2 h3 (by decide) (by decide) (by decide)
  have h6 : (6 : Fin 14) ∈ H := mem_of_triangle hconv h10 h11 (by decide) (by decide) (by decide)
  have h8 : (8 : Fin 14) ∈ H := mem_of_triangle hconv h10 h11 (by decide) (by decide) (by decide)
  have h5 : (5 : Fin 14) ∈ H := mem_of_triangle hconv h4 h6 (by decide) (by decide) (by decide)
  have h7 : (7 : Fin 14) ∈ H := mem_of_triangle hconv h4 h6 (by decide) (by decide) (by decide)
  have h12 : (12 : Fin 14) ∈ H := mem_of_triangle hconv h6 h7 (by decide) (by decide) (by decide)
  have h13 : (13 : Fin 14) ∈ H := mem_of_triangle hconv h6 h7 (by decide) (by decide) (by decide)
  have h9 : (9 : Fin 14) ∈ H := mem_of_triangle hconv h12 h13 (by decide) (by decide) (by decide)
  exact Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> assumption

/-- The Figure 2 graph `figLemma2Graph` has $\Delta$-hull number `3`. -/
theorem deltaHullNum_figLemma2Graph_eq_three : deltaHullNum figLemma2Graph = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := isDeltaHullSet_figLemma2Graph_zero_one_four.deltaHullNum_le
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (by decide)
  · exact three_le_deltaHullNum_of_deltaCoverNum_eq_two
      (by simp : 3 ≤ Nat.card (Fin 14)) deltaCoverNum_figLemma2Graph_eq_two

/-- Five 4-element vertex subsets on `Fin 14` forming the five `K₄` cliques in the repaired
converse counterexample `converseCounterexampleGraph`. -/
def converseCounterexampleCliques : Finset (Finset (Fin 14)) :=
  {{0, 1, 2, 3}, {4, 5, 6, 7}, {1, 4, 8, 9}, {2, 3, 10, 11}, {6, 7, 12, 13}}

/-- Definitional expansion of `converseCounterexampleCliques`. -/
theorem converseCounterexampleCliques_def :
    converseCounterexampleCliques =
      {{0, 1, 2, 3}, {4, 5, 6, 7}, {1, 4, 8, 9}, {2, 3, 10, 11}, {6, 7, 12, 13}} := by rfl

/-- The four symmetric edges (`v₃–x₁`, `v₃–x₂`, `u₄–z₁`, `u₄–z₂`) retained in
`converseCounterexampleGraph` outside `converseCounterexampleCliques`. -/
def converseCounterexampleSolidEdges : Finset (Sym2 (Fin 14)) :=
  {s(10, 6), s(11, 6), s(12, 3), s(13, 3)}

/-- Definitional expansion of `converseCounterexampleSolidEdges`. -/
theorem converseCounterexampleSolidEdges_def :
    converseCounterexampleSolidEdges = {s(10, 6), s(11, 6), s(12, 3), s(13, 3)} := by rfl

/-- Repaired 14-vertex counterexample graph built on the five `K₄` cliques
`converseCounterexampleCliques` and the four edges `converseCounterexampleSolidEdges`, witnessing
that a graph can satisfy both `3 ≤ deltaHullNum G` and `3 ≤ deltaCoverNum G`. -/
def converseCounterexampleGraph : SimpleGraph (Fin 14) where
  Adj u v :=
    u ≠ v ∧
      ((∃ C ∈ converseCounterexampleCliques, u ∈ C ∧ v ∈ C) ∨
        s(u, v) ∈ converseCounterexampleSolidEdges)
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, ⟨C, hC, hu, hv⟩ | hsolid⟩
    · exact ⟨hne.symm, Or.inl ⟨C, hC, hv, hu⟩⟩
    · rw [Sym2.eq_swap] at hsolid
      exact ⟨hne.symm, Or.inr hsolid⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `converseCounterexampleGraph`. -/
@[simp, grind =]
theorem converseCounterexampleGraph_adj_iff {u v : Fin 14} :
    converseCounterexampleGraph.Adj u v ↔
      u ≠ v ∧
        ((∃ C ∈ converseCounterexampleCliques, u ∈ C ∧ v ∈ C) ∨
          s(u, v) ∈ converseCounterexampleSolidEdges) := by
  rfl

/-- Decidability of adjacency in `converseCounterexampleGraph`. -/
scoped instance instDecidableRelConverseCounterexampleGraphAdj :
    DecidableRel converseCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧
      ((∃ C ∈ converseCounterexampleCliques, u ∈ C ∧ v ∈ C) ∨
        s(u, v) ∈ converseCounterexampleSolidEdges)))

private def convPart₀ : Finset (Fin 14) := {0, 1, 2, 3, 6, 10, 11}

private def convPart₁ : Finset (Fin 14) := {3, 4, 5, 6, 7, 12, 13}

private def convPart₂ : Finset (Fin 14) := {1, 4, 8, 9}

private lemma isDeltaConvex_convPart₀ :
    IsDeltaConvex converseCounterexampleGraph (convPart₀ : Set (Fin 14)) := by
  rw [isDeltaConvex_coe_finset_iff]
  decide

private lemma isDeltaConvex_convPart₁ :
    IsDeltaConvex converseCounterexampleGraph (convPart₁ : Set (Fin 14)) := by
  rw [isDeltaConvex_coe_finset_iff]
  decide

private lemma isDeltaConvex_convPart₂ :
    IsDeltaConvex converseCounterexampleGraph (convPart₂ : Set (Fin 14)) := by
  rw [isDeltaConvex_coe_finset_iff]
  decide

private lemma edge_mem_convParts {u v : Fin 14} (huv : converseCounterexampleGraph.Adj u v) :
    (u ∈ convPart₀ ∧ v ∈ convPart₀) ∨
      (u ∈ convPart₁ ∧ v ∈ convPart₁) ∨
      (u ∈ convPart₂ ∧ v ∈ convPart₂) := by
  revert u v huv
  decide

private lemma isDeltaHullSet_converseCounterexampleGraph_zero_one_four :
    IsDeltaHullSet converseCounterexampleGraph
      (({0, 1, 4} : Finset (Fin 14)) : Set (Fin 14)) := by
  rw [isDeltaHullSet_iff]
  set H := deltaHull converseCounterexampleGraph (({0, 1, 4} : Finset (Fin 14)) : Set (Fin 14))
  have hconv : IsDeltaConvex converseCounterexampleGraph H := isDeltaConvex_deltaHull _ _
  have h0 : (0 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h1 : (1 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h4 : (4 : Fin 14) ∈ H := subset_deltaHull _ _ (by decide)
  have h2 : (2 : Fin 14) ∈ H := mem_of_triangle hconv h0 h1 (by decide) (by decide) (by decide)
  have h3 : (3 : Fin 14) ∈ H := mem_of_triangle hconv h0 h1 (by decide) (by decide) (by decide)
  have h8 : (8 : Fin 14) ∈ H := mem_of_triangle hconv h1 h4 (by decide) (by decide) (by decide)
  have h9 : (9 : Fin 14) ∈ H := mem_of_triangle hconv h1 h4 (by decide) (by decide) (by decide)
  have h10 : (10 : Fin 14) ∈ H := mem_of_triangle hconv h2 h3 (by decide) (by decide) (by decide)
  have h11 : (11 : Fin 14) ∈ H := mem_of_triangle hconv h2 h3 (by decide) (by decide) (by decide)
  have h6 : (6 : Fin 14) ∈ H := mem_of_triangle hconv h10 h11 (by decide) (by decide) (by decide)
  have h5 : (5 : Fin 14) ∈ H := mem_of_triangle hconv h4 h6 (by decide) (by decide) (by decide)
  have h7 : (7 : Fin 14) ∈ H := mem_of_triangle hconv h4 h6 (by decide) (by decide) (by decide)
  have h12 : (12 : Fin 14) ∈ H := mem_of_triangle hconv h6 h7 (by decide) (by decide) (by decide)
  have h13 : (13 : Fin 14) ∈ H := mem_of_triangle hconv h6 h7 (by decide) (by decide) (by decide)
  exact Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> assumption

/-- The repaired 14-vertex graph `converseCounterexampleGraph` has $\Delta$-hull number `3`. -/
theorem converseCounterexampleGraph_deltaHullNum :
    deltaHullNum converseCounterexampleGraph = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := isDeltaHullSet_converseCounterexampleGraph_zero_one_four.deltaHullNum_le
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (by decide)
  · have hge2 : 2 ≤ deltaHullNum converseCounterexampleGraph :=
      two_le_deltaHullNum converseCounterexampleGraph (by simp)
    by_contra hlt
    have hhull2 : deltaHullNum converseCounterexampleGraph = 2 := by omega
    rcases exists_isDeltaHullSet_ncard_eq_deltaHullNum converseCounterexampleGraph with
      ⟨S, _, hncardS, hS⟩
    rcases Set.ncard_eq_two.mp (hncardS.trans hhull2) with ⟨u, v, huv_ne, rfl⟩
    have hS_univ : deltaHull converseCounterexampleGraph {u, v} = Set.univ :=
      isDeltaHullSet_iff.mp hS
    by_cases hadj : converseCounterexampleGraph.Adj u v
    · rcases edge_mem_convParts hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hsub : ({u, v} : Set (Fin 14)) ⊆ (convPart₀ : Set (Fin 14)) := by
          rintro _ (rfl | rfl) <;> assumption
        have huniv := hS_univ ▸ deltaHull_minimal hsub isDeltaConvex_convPart₀
        have hmem : (4 : Fin 14) ∈ convPart₀ := huniv (Set.mem_univ 4)
        exact absurd hmem (by decide)
      · have hsub : ({u, v} : Set (Fin 14)) ⊆ (convPart₁ : Set (Fin 14)) := by
          rintro _ (rfl | rfl) <;> assumption
        have huniv := hS_univ ▸ deltaHull_minimal hsub isDeltaConvex_convPart₁
        have hmem : (0 : Fin 14) ∈ convPart₁ := huniv (Set.mem_univ 0)
        exact absurd hmem (by decide)
      · have hsub : ({u, v} : Set (Fin 14)) ⊆ (convPart₂ : Set (Fin 14)) := by
          rintro _ (rfl | rfl) <;> assumption
        have huniv := hS_univ ▸ deltaHull_minimal hsub isDeltaConvex_convPart₂
        have hmem : (0 : Fin 14) ∈ convPart₂ := huniv (Set.mem_univ 0)
        exact absurd hmem (by decide)
    · have hindep : converseCounterexampleGraph.IsIndepSet {u, v} := by
        intro x hx y hy hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hadj
        · exact fun h ↦ hadj h.symm
        · exact False.elim (hxy rfl)
      have heq : ({u, v} : Set (Fin 14)) = Set.univ :=
        (isDeltaConvex_of_isIndepSet hindep).deltaHull_eq.symm.trans hS_univ
      have hnc : (Set.univ : Set (Fin 14)).ncard = 2 := heq ▸ Set.ncard_pair huv_ne
      rw [Set.ncard_univ] at hnc
      simp at hnc

/-- The repaired 14-vertex graph `converseCounterexampleGraph` satisfies
`3 ≤ deltaHullNum converseCounterexampleGraph`. -/
theorem three_le_converseCounterexampleGraph_deltaHullNum :
    3 ≤ deltaHullNum converseCounterexampleGraph := by
  rw [converseCounterexampleGraph_deltaHullNum]

private lemma convPart₀_subset_of_two {T : Set (Fin 14)}
    (hT : IsDeltaConvex converseCounterexampleGraph T)
    (h : ((0 : Fin 14) ∈ T ∧ (1 : Fin 14) ∈ T) ∨
      ((0 : Fin 14) ∈ T ∧ (2 : Fin 14) ∈ T) ∨
      ((1 : Fin 14) ∈ T ∧ (2 : Fin 14) ∈ T)) :
    (convPart₀ : Set (Fin 14)) ⊆ T := by
  have h012 : (0 : Fin 14) ∈ T ∧ (1 : Fin 14) ∈ T ∧ (2 : Fin 14) ∈ T := by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h0, h1, mem_of_triangle hT h0 h1 (by decide) (by decide) (by decide)⟩
    · exact ⟨h0, mem_of_triangle hT h0 h2 (by decide) (by decide) (by decide), h2⟩
    · exact ⟨mem_of_triangle hT h1 h2 (by decide) (by decide) (by decide), h1, h2⟩
  rcases h012 with ⟨h0, h1, h2⟩
  have h3 : (3 : Fin 14) ∈ T := mem_of_triangle hT h0 h1 (by decide) (by decide) (by decide)
  have h10 : (10 : Fin 14) ∈ T := mem_of_triangle hT h2 h3 (by decide) (by decide) (by decide)
  have h11 : (11 : Fin 14) ∈ T := mem_of_triangle hT h2 h3 (by decide) (by decide) (by decide)
  have h6 : (6 : Fin 14) ∈ T := mem_of_triangle hT h10 h11 (by decide) (by decide) (by decide)
  intro x hx
  fin_cases x <;> first | assumption | exact absurd hx (by decide)

private lemma convPart₁_subset_of_two {T : Set (Fin 14)}
    (hT : IsDeltaConvex converseCounterexampleGraph T)
    (h : ((4 : Fin 14) ∈ T ∧ (5 : Fin 14) ∈ T) ∨
      ((4 : Fin 14) ∈ T ∧ (7 : Fin 14) ∈ T) ∨
      ((5 : Fin 14) ∈ T ∧ (7 : Fin 14) ∈ T)) :
    (convPart₁ : Set (Fin 14)) ⊆ T := by
  have h457 : (4 : Fin 14) ∈ T ∧ (5 : Fin 14) ∈ T ∧ (7 : Fin 14) ∈ T := by
    rcases h with ⟨h4, h5⟩ | ⟨h4, h7⟩ | ⟨h5, h7⟩
    · exact ⟨h4, h5, mem_of_triangle hT h4 h5 (by decide) (by decide) (by decide)⟩
    · exact ⟨h4, mem_of_triangle hT h4 h7 (by decide) (by decide) (by decide), h7⟩
    · exact ⟨mem_of_triangle hT h5 h7 (by decide) (by decide) (by decide), h5, h7⟩
  rcases h457 with ⟨h4, h5, h7⟩
  have h6 : (6 : Fin 14) ∈ T := mem_of_triangle hT h4 h5 (by decide) (by decide) (by decide)
  have h12 : (12 : Fin 14) ∈ T := mem_of_triangle hT h6 h7 (by decide) (by decide) (by decide)
  have h13 : (13 : Fin 14) ∈ T := mem_of_triangle hT h6 h7 (by decide) (by decide) (by decide)
  have h3 : (3 : Fin 14) ∈ T := mem_of_triangle hT h12 h13 (by decide) (by decide) (by decide)
  intro x hx
  fin_cases x <;> first | assumption | exact absurd hx (by decide)

private lemma eq_univ_of_convPart₀_and_convPart₁ {T : Set (Fin 14)}
    (hT : IsDeltaConvex converseCounterexampleGraph T)
    (h₀ : (convPart₀ : Set (Fin 14)) ⊆ T) (h₁ : (convPart₁ : Set (Fin 14)) ⊆ T) :
    T = Set.univ := by
  have h1 : (1 : Fin 14) ∈ T := h₀ (by decide)
  have h4 : (4 : Fin 14) ∈ T := h₁ (by decide)
  have h8 : (8 : Fin 14) ∈ T := mem_of_triangle hT h1 h4 (by decide) (by decide) (by decide)
  have h9 : (9 : Fin 14) ∈ T := mem_of_triangle hT h1 h4 (by decide) (by decide) (by decide)
  refine Set.eq_univ_of_forall fun x ↦ ?_
  fin_cases x
  · exact h₀ (by decide)
  · exact h1
  · exact h₀ (by decide)
  · exact h₀ (by decide)
  · exact h4
  · exact h₁ (by decide)
  · exact h₀ (by decide)
  · exact h₁ (by decide)
  · exact h8
  · exact h9
  · exact h₀ (by decide)
  · exact h₀ (by decide)
  · exact h₁ (by decide)
  · exact h₁ (by decide)

private lemma pigeonhole_fin_two_of_three {V : Type*} (A : Fin 2 → Set V)
    (x y z : V) (hx : x ∈ A 0 ∨ x ∈ A 1) (hy : y ∈ A 0 ∨ y ∈ A 1) (hz : z ∈ A 0 ∨ z ∈ A 1) :
    ∃ i : Fin 2, (x ∈ A i ∧ y ∈ A i) ∨ (x ∈ A i ∧ z ∈ A i) ∨ (y ∈ A i ∧ z ∈ A i) := by
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1 <;> rcases hz with hz0 | hz1
  · exact ⟨0, Or.inl ⟨hx0, hy0⟩⟩
  · exact ⟨0, Or.inl ⟨hx0, hy0⟩⟩
  · exact ⟨0, Or.inr (Or.inl ⟨hx0, hz0⟩)⟩
  · exact ⟨1, Or.inr (Or.inr ⟨hy1, hz1⟩)⟩
  · exact ⟨0, Or.inr (Or.inr ⟨hy0, hz0⟩)⟩
  · exact ⟨1, Or.inr (Or.inl ⟨hx1, hz1⟩)⟩
  · exact ⟨1, Or.inl ⟨hx1, hy1⟩⟩
  · exact ⟨1, Or.inl ⟨hx1, hy1⟩⟩

private def converseThreeCoverFinset : Fin 3 → Finset (Fin 14)
  | 0 => convPart₀
  | 1 => convPart₁
  | 2 => convPart₂

private lemma isDeltaConvexCover_converseThreeCover :
    IsDeltaConvexCover converseCounterexampleGraph 3
      (fun i ↦ (converseThreeCoverFinset i : Set (Fin 14))) := by
  rw [isDeltaConvexCover_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isDeltaConvex_convPart₀
    · exact isDeltaConvex_convPart₁
    · exact isDeltaConvex_convPart₂
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    have hex : ∃ i : Fin 3, x ∈ converseThreeCoverFinset i := by
      revert x; decide
    rcases hex with ⟨i, hxi⟩
    exact ⟨i, hxi⟩
  · intro i hsub
    fin_cases i
    · have h0 : (0 : Fin 14) ∈ (converseThreeCoverFinset 0 : Set (Fin 14)) :=
        Finset.mem_coe.mpr (by decide)
      rcases Set.mem_iUnion₂.mp (hsub h0) with ⟨j, hj0, h0j⟩
      rw [Finset.mem_coe] at h0j
      revert j hj0 h0j; decide
    · have h5 : (5 : Fin 14) ∈ (converseThreeCoverFinset 1 : Set (Fin 14)) :=
        Finset.mem_coe.mpr (by decide)
      rcases Set.mem_iUnion₂.mp (hsub h5) with ⟨j, hj1, h5j⟩
      rw [Finset.mem_coe] at h5j
      revert j hj1 h5j; decide
    · have h8 : (8 : Fin 14) ∈ (converseThreeCoverFinset 2 : Set (Fin 14)) :=
        Finset.mem_coe.mpr (by decide)
      rcases Set.mem_iUnion₂.mp (hsub h8) with ⟨j, hj2, h8j⟩
      rw [Finset.mem_coe] at h8j
      revert j hj2 h8j; decide

/-- The repaired 14-vertex graph `converseCounterexampleGraph` satisfies
`3 ≤ deltaCoverNum converseCounterexampleGraph`. -/
theorem three_le_converseCounterexampleGraph_deltaCoverNum :
    3 ≤ deltaCoverNum converseCounterexampleGraph := by
  have hge2 : 2 ≤ deltaCoverNum converseCounterexampleGraph :=
    two_le_deltaCoverNum converseCounterexampleGraph (by simp)
  by_contra hlt
  have hcov2 : deltaCoverNum converseCounterexampleGraph = 2 := by omega
  have hex := exists_isDeltaConvexCover_deltaCoverNum converseCounterexampleGraph (by simp)
  rw [hcov2] at hex
  rcases hex with ⟨-, V_fam, hV⟩
  have hconv : ∀ i : Fin 2, IsDeltaConvex converseCounterexampleGraph (V_fam i) :=
    (isDeltaConvexCover_iff.mp hV).1
  have huniv : (⋃ i : Fin 2, V_fam i) = Set.univ := (isDeltaConvexCover_iff.mp hV).2.1
  have hmem01 : ∀ x : Fin 14, x ∈ V_fam 0 ∨ x ∈ V_fam 1 := by
    intro x
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x) with ⟨i, hxi⟩
    fin_cases i
    · exact Or.inl hxi
    · exact Or.inr hxi
  rcases pigeonhole_fin_two_of_three V_fam 0 1 2 (hmem01 0) (hmem01 1) (hmem01 2) with ⟨a, ha2⟩
  rcases pigeonhole_fin_two_of_three V_fam 4 5 7 (hmem01 4) (hmem01 5) (hmem01 7) with ⟨b, hb2⟩
  have ha : (convPart₀ : Set (Fin 14)) ⊆ V_fam a := convPart₀_subset_of_two (hconv a) ha2
  have hb : (convPart₁ : Set (Fin 14)) ⊆ V_fam b := convPart₁_subset_of_two (hconv b) hb2
  have hnot_b_in_a : ¬ (convPart₁ : Set (Fin 14)) ⊆ V_fam a := fun h ↦
    (hV.ssubset_univ le_rfl a).ne (eq_univ_of_convPart₀_and_convPart₁ (hconv a) ha h)
  have hnot_a_in_b : ¬ (convPart₀ : Set (Fin 14)) ⊆ V_fam b := fun h ↦
    (hV.ssubset_univ le_rfl b).ne (eq_univ_of_convPart₀_and_convPart₁ (hconv b) h hb)
  have hab : a ≠ b := fun heq ↦ hnot_b_in_a (heq ▸ hb)
  have h8ab : (8 : Fin 14) ∈ V_fam a ∨ (8 : Fin 14) ∈ V_fam b := by
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (8 : Fin 14)) with ⟨i, h8i⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
  rcases h8ab with h8a | h8b
  · have h1a : (1 : Fin 14) ∈ V_fam a := ha (by decide)
    have h6a : (6 : Fin 14) ∈ V_fam a := ha (by decide)
    have h4a : (4 : Fin 14) ∈ V_fam a :=
      mem_of_triangle (hconv a) h1a h8a (by decide) (by decide) (by decide)
    have h5a : (5 : Fin 14) ∈ V_fam a :=
      mem_of_triangle (hconv a) h4a h6a (by decide) (by decide) (by decide)
    exact hnot_b_in_a (convPart₁_subset_of_two (hconv a) (Or.inl ⟨h4a, h5a⟩))
  · have h4b : (4 : Fin 14) ∈ V_fam b := hb (by decide)
    have h3b : (3 : Fin 14) ∈ V_fam b := hb (by decide)
    have h1b : (1 : Fin 14) ∈ V_fam b :=
      mem_of_triangle (hconv b) h4b h8b (by decide) (by decide) (by decide)
    have h0b : (0 : Fin 14) ∈ V_fam b :=
      mem_of_triangle (hconv b) h1b h3b (by decide) (by decide) (by decide)
    exact hnot_a_in_b (convPart₀_subset_of_two (hconv b) (Or.inl ⟨h0b, h1b⟩))

/-- The repaired 14-vertex graph `converseCounterexampleGraph` has $\Delta$-convex cover number
`3`. -/
theorem converseCounterexampleGraph_deltaCoverNum :
    deltaCoverNum converseCounterexampleGraph = 3 :=
  le_antisymm
    (isDeltaConvexCover_converseThreeCover.deltaCoverNum_le (by decide))
    three_le_converseCounterexampleGraph_deltaCoverNum

/-- The converse of `three_le_deltaHullNum_of_deltaCoverNum_eq_two` does not hold in general:
there exists a finite graph `G` of order at least `3` satisfying both `3 ≤ deltaHullNum G` and
`3 ≤ deltaCoverNum G`. -/
theorem exists_converse_counterexample_lem_p2 :
    ∃ G : SimpleGraph (Fin 14), 3 ≤ deltaHullNum G ∧ 3 ≤ deltaCoverNum G :=
  ⟨converseCounterexampleGraph,
    three_le_converseCounterexampleGraph_deltaHullNum,
    three_le_converseCounterexampleGraph_deltaCoverNum⟩

end CounterexampleGraphs

end Papers.arxiv_2501_16960
