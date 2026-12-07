module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Awofeso, Patrick Greaves, Oded
   Lachish, Felix Reidl, "A practical algorithm for 2-admissibility", arXiv:2505.03419 (v2),
   https://arxiv.org/abs/2505.03419. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03419.Defs

import Mathlib.Tactic.FinCases

/-!
# Admissibility Measures, Bipartite-Matching Characterizations, and Source Discrepancies

This module formalizes Section 3 (`Admissibility and related measures`), the greedy elimination
characterization at the start of Section 4 (`The theoretical algorithm`), and concrete connected
finite-graph counterexamples for the compiled source discrepancies of `arXiv:2505.03419v2` (*A
practical
algorithm for 2-admissibility*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_03419.strongReachableSet_one_eq_leftNeighborhood`,
  `Papers.arxiv_2505_03419.weakReachableSet_one_eq_leftNeighborhood`,
  `Papers.arxiv_2505_03419.pathPackingNumber_one_prefixSet_eq`,
  `Papers.arxiv_2505_03419.ordered_measures_one_eq`,
  `Papers.arxiv_2505_03419.unordered_measures_one_eq_degeneracy`,
  `Papers.arxiv_2505_03419.ordered_admissibility_hierarchy`,
  `Papers.arxiv_2505_03419.admissibility_hierarchy`,
  `Papers.arxiv_2505_03419.measuresFigureGraph`,
  `Papers.arxiv_2505_03419.measuresFigure_separation`
- `Papers.arxiv_2505_03419.admissibility_gt_of_edgeFinset_gt`,
  `Papers.arxiv_2505_03419.lemma_numberOfEdges`,
  `Papers.arxiv_2505_03419.le_pathPackingNumber_two_of_isValidMatching`,
  `Papers.arxiv_2505_03419.pathPackingNumber_two_eq_of_isMaximumMatching`,
  `Papers.arxiv_2505_03419.lemma_small_pp_small_matching`
- `Papers.arxiv_2505_03419.restrictTwoStepMatching`,
  `Papers.arxiv_2505_03419.card_leftNeighbors_add_size_le_restrictTwoStepMatching`,
  `Papers.arxiv_2505_03419.lemma_cand_stays_cand`,
  `Papers.arxiv_2505_03419.lemma_r_admissibility`
- `Papers.arxiv_2505_03419.errata_twoStepLeftLiteral_counterexample`,
  `Papers.arxiv_2505_03419.errata_lemma_r_admissibility_complement_counterexample`,
  `Papers.arxiv_2505_03419.errata_lemma_r_admissibility_eq_counterexample`,
  `Papers.arxiv_2505_03419.errata_lemma_augmenting_nonmaximal_counterexample`

## Source correspondence

- `\label{sec:measures}` (`main.tex` lines 462–526 & `figures/measures.pdf`):
  `strongReachableSet_one_eq_leftNeighborhood`, `weakReachableSet_one_eq_leftNeighborhood`,
  `pathPackingNumber_one_prefixSet_eq`, `ordered_measures_one_eq`,
  `unordered_measures_one_eq_degeneracy`, `ordered_admissibility_hierarchy`,
  `admissibility_hierarchy`, `measuresFigureGraph`, and `measuresFigure_separation`.
- `\label{lemma:NumberOfEdges}` (`main.tex` lines 545–552):
  `admissibility_gt_of_edgeFinset_gt` and `lemma_numberOfEdges`.
- `\label{lemma:small-pp-small-matching}` (`main.tex` lines 555–578):
  `le_pathPackingNumber_two_of_isValidMatching`,
  `pathPackingNumber_two_eq_of_isMaximumMatching`, and `lemma_small_pp_small_matching`.
- `\label{lemma:Cand-stays-Cand}` (`main.tex` lines 580–601):
  `restrictTwoStepMatching`, `card_leftNeighbors_add_size_le_restrictTwoStepMatching`, and
  `lemma_cand_stays_cand`.
- `\label{lemma:r-admissibility}` (`main.tex` lines 624–663): `lemma_r_admissibility`.

## Formalization Notes

1. In `main.tex` line 433, the literal display formula `twoStepLeftLiteral` omits restricting
   two-step endpoints to $L \setminus \{v\}$; `errata_twoStepLeftLiteral_counterexample`
   refutes Lemma 2 under that literal formula on `pathGraph 4`.
2. In `main.tex` lines 624–628, the compiled statement writes
   $\mathrm{pp}^r_{V \setminus U}(u) \leq p$ and "has $r$-admissibility $p$" instead of
   $\mathrm{pp}^r_U(u) \leq p$ and $\mathrm{adm}_r(G) \leq p$ (as used in lines 648–663 of its
   proof); `errata_lemma_r_admissibility_complement_counterexample` and
   `errata_lemma_r_admissibility_eq_counterexample` witness both discrepancies.
3. In `main.tex` lines 722–725, maximality of the input matching
   $\mathcal{M}_v$ (maintained by Oracle condition (3)) is required for an augmented matching of
   size $|\mathcal{M}_v| + 1$ to remain maximal; `errata_lemma_augmenting_nonmaximal_counterexample`
   exhibits a non-maximal valid input matching on `pathGraph 3`.
-/

public section

namespace Papers.arxiv_2505_03419

open SimpleGraph Finset

/-! ### 1. Generalized Coloring Measures, Degeneracy Collapse, and Figure Witness -/

section MeasuresAndHierarchy

private lemma adj_of_walk_length_le_one {V : Type*} {G : SimpleGraph V} {u w : V} (hne : u ≠ w)
    (p : G.Walk u w) (hlen : p.length ≤ 1) : G.Adj u w := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ _ _ h q =>
    cases q with
    | nil => exact h
    | cons _ _ => simp at hlen

/-- At radius `r = 1`, the strongly `1`-reachable set $S^1_{\mathbb{G}}(u)$ equals the left
neighborhood $N^-(u) = N_G(u) \cap L_u$. -/
theorem strongReachableSet_one_eq_leftNeighborhood {V : Type*} [Preorder V]
    (G : SimpleGraph V) (u : V) :
    G.strongReachableSet 1 u = G.neighborSet u ∩ prefixSet u := by
  ext w
  simp only [mem_strongReachableSet_iff, Set.mem_inter_iff, mem_neighborSet, mem_prefixSet_iff]
  refine ⟨fun ⟨hwu, p, _, hlen, _⟩ ↦ ⟨adj_of_walk_length_le_one hwu.ne' p hlen, hwu⟩,
    fun ⟨hadj, hwu⟩ ↦ ⟨hwu, Walk.cons hadj Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simp, fun x hx hxu hxw ↦ ?_⟩⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl <;> contradiction

/-- At radius `r = 1`, the weakly `1`-reachable set $W^1_{\mathbb{G}}(u)$ equals the left
neighborhood $N^-(u) = N_G(u) \cap L_u$. -/
theorem weakReachableSet_one_eq_leftNeighborhood {V : Type*} [Preorder V]
    (G : SimpleGraph V) (u : V) :
    G.weakReachableSet 1 u = G.neighborSet u ∩ prefixSet u := by
  ext w
  simp only [mem_weakReachableSet_iff, Set.mem_inter_iff, mem_neighborSet, mem_prefixSet_iff]
  refine ⟨fun ⟨hwu, p, _, hlen, _⟩ ↦ ⟨adj_of_walk_length_le_one hwu.ne' p hlen, hwu⟩,
    fun ⟨hadj, hwu⟩ ↦ ⟨hwu, Walk.cons hadj Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simp, fun x hx ↦ ?_⟩⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl
  · exact le_of_lt hwu
  · exact le_rfl

/-- At radius `r = 1`, the prefix path-packing number $\mathrm{pp}^1_{L_u}(u)$ equals the
cardinality $|N^-(u)|$ of the left neighborhood. -/
theorem pathPackingNumber_one_prefixSet_eq {V : Type*} [Preorder V]
    (G : SimpleGraph V) (u : V) :
    G.pathPackingNumber 1 (prefixSet u) u = (G.neighborSet u ∩ prefixSet u).ncard :=
  G.pathPackingNumber_one_eq_ncard (prefixSet u) u

/-- On any finite linearly ordered graph $\mathbb{G}$, the ordered `1`-admissibility, strong
`1`-coloring number, and weak `1`-coloring number coincide:
$\mathrm{adm}_1(\mathbb{G}) = \mathrm{scol}_1(\mathbb{G}) = \mathrm{wcol}_1(\mathbb{G})$. -/
theorem ordered_measures_one_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    G.orderedAdmissibility 1 = G.orderedStrongColoringNumber 1 ∧
      G.orderedStrongColoringNumber 1 = G.orderedWeakColoringNumber 1 :=
  ⟨G.orderedAdmissibility_one_eq_orderedStrongColoringNumber,
    G.orderedStrongColoringNumber_one_eq_orderedWeakColoringNumber⟩

/-- On any finite graph `G`, all three radius-`1` measures equal the degeneracy of `G`:
$\mathrm{adm}_1(G) = \mathrm{scol}_1(G) = \mathrm{wcol}_1(G) = \mathrm{degen}(G)$. -/
theorem unordered_measures_one_eq_degeneracy {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.admissibility 1 = G.degeneracy ∧
      G.strongColoringNumber 1 = G.degeneracy ∧
      G.weakColoringNumber 1 = G.degeneracy :=
  ⟨G.admissibility_one_eq_degeneracy,
    G.strongColoringNumber_one_eq_degeneracy,
    G.weakColoringNumber_one_eq_degeneracy⟩

/-- Generalized coloring hierarchy on an ordered finite graph $\mathbb{G}$: for every `r : ℕ`,
$\mathrm{adm}_r(\mathbb{G}) \le \mathrm{scol}_r(\mathbb{G}) \le \mathrm{wcol}_r(\mathbb{G})
\le (r^2 \mathrm{adm}_r(\mathbb{G}))^r$. -/
theorem ordered_admissibility_hierarchy {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (r : ℕ) :
    G.orderedAdmissibility r ≤ G.orderedStrongColoringNumber r ∧
      G.orderedStrongColoringNumber r ≤ G.orderedWeakColoringNumber r ∧
      G.orderedWeakColoringNumber r ≤ (r ^ 2 * G.orderedAdmissibility r) ^ r :=
  ⟨G.orderedAdmissibility_le_orderedStrongColoringNumber r,
    G.orderedStrongColoringNumber_le_orderedWeakColoringNumber r,
    G.orderedWeakColoringNumber_le_sq_pow r⟩

/-- Generalized coloring hierarchy on an unordered finite graph `G`: for every `r : ℕ`,
$\mathrm{adm}_r(G) \le \mathrm{scol}_r(G) \le \mathrm{wcol}_r(G)
\le (r^2 \mathrm{adm}_r(G))^r$. -/
theorem admissibility_hierarchy {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.admissibility r ≤ G.strongColoringNumber r ∧
      G.strongColoringNumber r ≤ G.weakColoringNumber r ∧
      G.weakColoringNumber r ≤ (r ^ 2 * G.admissibility r) ^ r :=
  ⟨G.admissibility_le_strongColoringNumber r,
    G.strongColoringNumber_le_weakColoringNumber r,
    G.weakColoringNumber_le_sq_pow r⟩

/-- Six-vertex ordered graph on `Fin 6` with edge set
`{s(0, 3), s(1, 5), s(2, 5), s(3, 4), s(4, 5)}` illustrating the strict separation between left
degree, `2`-path-packing number, strong `2`-reachability, and weak `2`-reachability at `x = 4`. -/
def measuresFigureGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 3), s(1, 5), s(2, 5), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

theorem measuresFigureGraph_def :
    measuresFigureGraph =
      SimpleGraph.fromEdgeSet
        (({s(0, 3), s(1, 5), s(2, 5), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) :
          Set (Sym2 (Fin 6))) := by
  rfl

/-- Decidable adjacency on `measuresFigureGraph`. -/
instance instDecidableRelMeasuresFigureGraphAdj : DecidableRel measuresFigureGraph.Adj :=
  inferInstanceAs
    (DecidableRel
      (SimpleGraph.fromEdgeSet
        (({s(0, 3), s(1, 5), s(2, 5), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) :
          Set (Sym2 (Fin 6)))).Adj)

/-- Separation witness at vertex `x = 4` of `measuresFigureGraph` ($L_4 = \{0, 1, 2, 3\}$):
$|N^-(4)| = 1$, $\mathrm{pp}^2_{L_4}(4) = 2$, $|S^2(4)| = 3$, and $|W^2(4)| = 4$. -/
theorem measuresFigure_separation :
    #(measuresFigureGraph.neighborFinset 4 ∩ Finset.univ.filter (· < 4)) = 1 ∧
      measuresFigureGraph.pathPackingNumber 2 (prefixSet (4 : Fin 6)) 4 = 2 ∧
      (measuresFigureGraph.strongReachableSet 2 4).ncard = 3 ∧
      (measuresFigureGraph.weakReachableSet 2 4).ncard = 4 := by
  rw [prefixSet_def]
  exact admissibility_hierarchy_witness_fin_six

end MeasuresAndHierarchy

/-! ### 2. Edge-Density Lower Bound -/

section EdgeDensity

/-- Edge-density lower bound valid for every `p : ℕ` (including `p = 0`) and `1 ≤ r`: if
`p * |V(G)| < |E(G)|`, then `p < G.admissibility r`. -/
theorem admissibility_gt_of_edgeFinset_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {p r : ℕ} (hr : 1 ≤ r) (hedge : p * Fintype.card V < #G.edgeFinset) :
    p < G.admissibility r :=
  G.admissibility_gt_of_card_edgeFinset_gt hr hedge

/-- Edge-density lower bound: for every finite graph `G` and integers `p, r ≥ 1`, if
`‖G‖ > p |G|`, then `adm_r(G) > p`. -/
theorem lemma_numberOfEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hedge : p * Fintype.card V < #G.edgeFinset) :
    p < G.admissibility r := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr hp
  exact admissibility_gt_of_edgeFinset_gt G hr hedge

end EdgeDensity

/-! ### 3. Two-Step Path Packings and Bipartite Matchings -/

section PathPackingAndMatching

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    #(s.filter P) + #(s.filter fun x ↦ ¬ P x) = #s := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁)]
  congr 1; ext x; by_cases hx : P x <;> simp [hx]

variable {V : Type*} [Fintype V] [DecidableEq V]

private def oneStepRootedWalk (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V)
    (u : {x : V // x ∈ leftNeighbors G L v}) : G.RootedWalk v :=
  ⟨u.1, Walk.cons (mem_leftNeighbors_iff.mp u.2).1 Walk.nil⟩

private def twoStepRootedWalk {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V}
    {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M)
    (p : {q : V × V // q ∈ M.pairs}) : G.RootedWalk v :=
  ⟨p.1.2, Walk.cons (mem_rightNeighbors_iff.mp (hM.fst_mem p.2)).1
    (Walk.cons (hM.adj p.2) Walk.nil)⟩

private lemma mem_support_oneStepRootedWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : Finset V} {v : V} (u : {x : V // x ∈ leftNeighbors G L v}) {z : V} :
    z ∈ (oneStepRootedWalk G L v u).walk.support ↔ z = v ∨ z = u.1 := by
  simp [oneStepRootedWalk, Walk.support_cons, Walk.support_nil]

private lemma mem_support_twoStepRootedWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : Finset V} {v : V} {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M)
    (p : {q : V × V // q ∈ M.pairs}) {z : V} :
    z ∈ (twoStepRootedWalk hM p).walk.support ↔ z = v ∨ z = p.1.1 ∨ z = p.1.2 := by
  simp [twoStepRootedWalk, Walk.support_cons, Walk.support_nil]

private lemma leftNeighbors_insert_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (v : V) :
    leftNeighbors G (insert v L) v = leftNeighbors G L v := by
  ext x; simp only [mem_leftNeighbors_iff, mem_insert]
  exact ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, h.resolve_left hadj.ne'⟩,
    fun ⟨hadj, hxL⟩ ↦ ⟨hadj, Or.inr hxL⟩⟩

private lemma rightNeighbors_insert_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (v : V) :
    rightNeighbors G (insert v L) v = rightNeighbors G L v := by
  ext x; simp only [mem_rightNeighbors_iff, mem_insert, not_or]
  exact ⟨fun ⟨hadj, _, hxL⟩ ↦ ⟨hadj, hxL⟩, fun ⟨hadj, hxL⟩ ↦ ⟨hadj, hadj.ne', hxL⟩⟩

private lemma twoStepLeft_insert_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (v : V) :
    twoStepLeft G (insert v L) v = twoStepLeft G L v := by
  ext x; simp only [mem_twoStepLeft_iff, mem_insert, not_or]
  refine ⟨fun ⟨hx, hnadj, hxv, z, ⟨_, hzL⟩, hvz, hzx⟩ ↦
      ⟨hx.resolve_left hxv, hnadj, hxv, z, hzL, hvz, hzx⟩,
    fun ⟨hxL, hnadj, hxv, z, hzL, hvz, hzx⟩ ↦
      ⟨Or.inr hxL, hnadj, hxv, z, ⟨hvz.ne', hzL⟩, hvz, hzx⟩⟩

/-- Bipartite-matching characterization of `2`-path-packing numbers: for `L ⊆ V(G)`, `v ∈ L`, and
any matching `M` between `rightNeighbors G L v` and `twoStepLeft G L v`,
`#(leftNeighbors G L v) + M.size ≤ G.pathPackingNumber 2 (L : Set V) v`, with equality when `M`
is a maximum matching. -/
theorem lemma_small_pp_small_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : Finset V} {v : V} (hv : v ∈ L) {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    (#(leftNeighbors G L v) + M.size ≤ G.pathPackingNumber 2 (L : Set V) v) ∧
      (IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M →
        G.pathPackingNumber 2 (L : Set V) v = #(leftNeighbors G L v) + M.size) := by
  have hlow : #(leftNeighbors G L v) + M.size ≤ G.pathPackingNumber 2 (L : Set V) v := by
    let P₁ : Finset (G.RootedWalk v) :=
      (leftNeighbors G L v).attach.image (oneStepRootedWalk G L v)
    let P₂ : Finset (G.RootedWalk v) := M.pairs.attach.image (twoStepRootedWalk hM)
    have hinj₁ : Function.Injective (oneStepRootedWalk G L v) := fun u₁ u₂ h ↦
      Subtype.ext (congrArg RootedWalk.target h)
    have hinj₂ : Function.Injective (twoStepRootedWalk hM) := fun p₁ p₂ h ↦
      Subtype.ext (hM.eq_of_snd_eq p₁.2 p₂.2 (congrArg RootedWalk.target h))
    have hdisj_P : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      obtain ⟨u, -, rfl⟩ := mem_image.mp hw₁
      obtain ⟨p, -, heq⟩ := mem_image.mp hw₂
      have ht : p.1.2 = u.1 := congrArg RootedWalk.target heq
      exact Finset.disjoint_left.mp (disjoint_leftNeighbors_twoStepLeft G L v)
        u.2 (ht ▸ hM.snd_mem p.2)
    have hcard : #(P₁ ∪ P₂) = #(leftNeighbors G L v) + M.size := by
      rw [card_union_of_disjoint hdisj_P, card_image_of_injective _ hinj₁, card_attach,
        card_image_of_injective _ hinj₂, card_attach, BipartiteMatching.size_def]
    have hpack : G.IsPathPacking 2 (L : Set V) v (P₁ ∪ P₂) := by
      refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne z hz₁ hz₂ ↦ ?_⟩
      · rcases mem_union.mp hw with hw₁ | hw₂
        · obtain ⟨u, -, rfl⟩ := mem_image.mp hw₁
          rcases mem_leftNeighbors_iff.mp u.2 with ⟨hadj, huL⟩
          dsimp only [oneStepRootedWalk]
          have hpath : (Walk.cons hadj Walk.nil).IsPath :=
            Walk.IsPath.cons Walk.IsPath.nil fun hm ↦ hadj.ne (List.mem_singleton.mp hm)
          exact ⟨hpath, by simp, by simp, huL, walk_avoids_cons_nil hadj (L : Set V)⟩
        · obtain ⟨p, -, rfl⟩ := mem_image.mp hw₂
          rcases mem_rightNeighbors_iff.mp (hM.fst_mem p.2) with ⟨hvr, hr_not_L⟩
          rcases mem_twoStepLeft_iff.mp (hM.snd_mem p.2) with ⟨hlL, _, hlv, _⟩
          have hrl : G.Adj p.1.1 p.1.2 := hM.adj p.2
          have hrv : v ≠ p.1.1 := fun h ↦ hr_not_L (h ▸ hv)
          dsimp only [twoStepRootedWalk]
          have hpath₁ : (Walk.cons hrl Walk.nil).IsPath :=
            Walk.IsPath.cons Walk.IsPath.nil fun hm ↦ hrl.ne (List.mem_singleton.mp hm)
          have hpath₂ : (Walk.cons hvr (Walk.cons hrl Walk.nil)).IsPath :=
            Walk.IsPath.cons hpath₁ (by simp [hrv, hlv.symm])
          exact ⟨hpath₂, by simp, by simp, hlL,
            (walk_avoids_cons_cons_nil hvr hrl (L : Set V)).mpr hr_not_L⟩
      · have hcross : ∀ (u : {x : V // x ∈ leftNeighbors G L v})
            (p : {q : V × V // q ∈ M.pairs}) {z : V},
            z ∈ (oneStepRootedWalk G L v u).walk.support →
              z ∈ (twoStepRootedWalk hM p).walk.support → z = v := by
          intro u p z hzu hzp
          rcases (mem_support_oneStepRootedWalk u).mp hzu with h₁' | h₁'
          · exact h₁'
          · rcases (mem_support_twoStepRootedWalk hM p).mp hzp with h₂' | h₂' | h₂'
            · exact h₂'
            · exact (Finset.disjoint_left.mp (disjoint_leftNeighbors_rightNeighbors G L v)
                u.2 (h₁'.symm.trans h₂' ▸ hM.fst_mem p.2)).elim
            · exact (Finset.disjoint_left.mp (disjoint_leftNeighbors_twoStepLeft G L v)
                u.2 (h₁'.symm.trans h₂' ▸ hM.snd_mem p.2)).elim
        rcases mem_union.mp (mem_coe.mp hw₁) with h₁ | h₁ <;>
          rcases mem_union.mp (mem_coe.mp hw₂) with h₂ | h₂
        · obtain ⟨u₁, -, rfl⟩ := mem_image.mp h₁; obtain ⟨u₂, -, rfl⟩ := mem_image.mp h₂
          have hu_ne : u₁.1 ≠ u₂.1 := fun h ↦ hne (congrArg _ (Subtype.ext h))
          rcases (mem_support_oneStepRootedWalk u₁).mp hz₁ with h₁' | h₁' <;>
            rcases (mem_support_oneStepRootedWalk u₂).mp hz₂ with h₂' | h₂'
          exacts [h₁', h₁', h₂', (hu_ne (h₁'.symm.trans h₂')).elim]
        · obtain ⟨u, -, rfl⟩ := mem_image.mp h₁; obtain ⟨p, -, rfl⟩ := mem_image.mp h₂
          exact hcross u p hz₁ hz₂
        · obtain ⟨p, -, rfl⟩ := mem_image.mp h₁; obtain ⟨u, -, rfl⟩ := mem_image.mp h₂
          exact hcross u p hz₂ hz₁
        · obtain ⟨p₁, -, rfl⟩ := mem_image.mp h₁; obtain ⟨p₂, -, rfl⟩ := mem_image.mp h₂
          have hp_ne : p₁.1 ≠ p₂.1 := fun h ↦ hne (congrArg _ (Subtype.ext h))
          rcases (mem_support_twoStepRootedWalk hM p₁).mp hz₁ with h₁' | h₁' | h₁'
          · exact h₁'
          · rcases (mem_support_twoStepRootedWalk hM p₂).mp hz₂ with h₂' | h₂' | h₂'
            exacts [h₂', (hp_ne (hM.eq_of_fst_eq p₁.2 p₂.2 (h₁'.symm.trans h₂'))).elim,
              (hM.fst_ne_snd p₁.2 p₂.2 (h₁'.symm.trans h₂')).elim]
          · rcases (mem_support_twoStepRootedWalk hM p₂).mp hz₂ with h₂' | h₂' | h₂'
            exacts [h₂', (hM.fst_ne_snd p₂.2 p₁.2 (h₂'.symm.trans h₁')).elim,
              (hp_ne (hM.eq_of_snd_eq p₁.2 p₂.2 (h₁'.symm.trans h₂'))).elim]
    rw [← hcard]
    exact le_pathPackingNumber L.finite_toSet hpack
  refine ⟨hlow, fun hmax ↦ le_antisymm ?_ hlow⟩
  obtain ⟨P, hP, hcard⟩ := G.exists_isPathPacking_card_eq 2 (L : Set V) v
  let P₁ := P.filter fun p ↦ p.target ∈ leftNeighbors G L v
  let P₂ := P.filter fun p ↦ p.target ∉ leftNeighbors G L v
  have hP_split : #P₁ + #P₂ = #P := card_filter_add_card_filter_not P _
  have hP₁_le : #P₁ ≤ #(leftNeighbors G L v) :=
    card_le_card_of_injOn RootedWalk.target (fun p hp ↦ (mem_filter.mp hp).2)
      (hP.target_injOn.mono (coe_subset.mpr (filter_subset _ P)))
  have hP₂_decomp : ∀ p ∈ P₂,
      p.walk.getVert 1 ∈ rightNeighbors G L v ∧
        p.target ∈ twoStepLeft G L v ∧
        G.Adj (p.walk.getVert 1) p.target := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP, hnot_nL⟩
    obtain ⟨_, hlen1, hlen2, htL, hav⟩ := hP.1 p hpP
    have hne : p.target ≠ v := hP.target_ne_root hpP
    have hnadj : ¬ G.Adj v p.target := fun hadj ↦
      hnot_nL (mem_leftNeighbors_iff.mpr ⟨hadj, htL⟩)
    rcases p with ⟨t, w⟩
    dsimp only at hlen1 hlen2 htL hav hne hnadj ⊢
    cases w with
    | nil => simp at hlen1
    | @cons _ x _ h₁ q =>
      cases q with
      | nil => exact (hnadj h₁).elim
      | @cons _ _ _ h₂ q' =>
        cases q' with
        | nil =>
          have hx_not_L : x ∉ L := (walk_avoids_cons_cons_nil h₁ h₂ (L : Set V)).mp hav
          exact ⟨mem_rightNeighbors_iff.mpr ⟨h₁, hx_not_L⟩,
            mem_twoStepLeft_iff.mpr ⟨htL, hnadj, hne, x, hx_not_L, h₁, h₂⟩, h₂⟩
        | cons _ _ => simp at hlen2
  let φ : G.RootedWalk v → V × V := fun p ↦ (p.walk.getVert 1, p.target)
  have hφ_fst_eq : ∀ p ∈ P₂, ∀ q ∈ P₂, (φ p).1 = (φ q).1 → p = q := by
    intro p hp q hq heq; by_contra hpq
    have hx_ne_v : p.walk.getVert 1 ≠ v := fun h ↦
      (mem_rightNeighbors_iff.mp (hP₂_decomp p hp).1).2 (h.symm ▸ hv)
    have hx_mem_q : p.walk.getVert 1 ∈ q.walk.support := by
      have h := q.walk.getVert_mem_support 1; dsimp only [φ] at heq; rwa [← heq] at h
    exact hx_ne_v (hP.2 (mem_filter.mp hp).1 (mem_filter.mp hq).1 hpq _
      (p.walk.getVert_mem_support 1) hx_mem_q)
  have hφ_snd_eq : ∀ p ∈ P₂, ∀ q ∈ P₂, (φ p).2 = (φ q).2 → p = q :=
    fun p hp q hq heq ↦ hP.target_injOn (mem_filter.mp hp).1 (mem_filter.mp hq).1 heq
  let M' : BipartiteMatching V := ⟨P₂.image φ⟩
  have hM'_valid : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M' := by
    rw [isValidMatching_iff]
    refine ⟨fun pair hpair ↦ ?_, fun pair₁ hpair₁ pair₂ hpair₂ heq ↦ ?_,
      fun pair₁ hpair₁ pair₂ hpair₂ heq ↦ ?_, fun pair₁ hpair₁ pair₂ hpair₂ ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hpair; exact hP₂_decomp p hp
    · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hpair₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hpair₂
      exact congrArg φ (hφ_fst_eq p₁ hp₁ p₂ hp₂ heq)
    · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hpair₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hpair₂
      exact congrArg φ (hφ_snd_eq p₁ hp₁ p₂ hp₂ heq)
    · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hpair₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hpair₂
      exact Finset.disjoint_iff_ne.mp (disjoint_rightNeighbors_twoStepLeft G L v)
        _ (hP₂_decomp p₁ hp₁).1 _ (hP₂_decomp p₂ hp₂).2.1
  have hP₂_card : #P₂ = M'.size := by
    rw [BipartiteMatching.size_def]
    exact (card_image_of_injOn fun p hp q hq heq ↦
      hφ_snd_eq p hp q hq (congrArg Prod.snd heq)).symm
  have hP₂_le : #P₂ ≤ M.size := hP₂_card ▸ (isMaximumMatching_iff.mp hmax).2 M' hM'_valid
  omega

/-- Any valid matching `M` between `rightNeighbors G L v` and `twoStepLeft G L v` induces a
`(2, L)`-path packing rooted at `v` of size `#(leftNeighbors G L v) + M.size` (valid for arbitrary
`v : V`, without requiring `v ∈ L`). -/
theorem le_pathPackingNumber_two_of_isValidMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : Finset V} {v : V} {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    #(leftNeighbors G L v) + M.size ≤ G.pathPackingNumber 2 (L : Set V) v := by
  have hM' : IsValidMatching G (rightNeighbors G (insert v L) v)
      (twoStepLeft G (insert v L) v) M := by
    rwa [rightNeighbors_insert_self, twoStepLeft_insert_self]
  have h := (lemma_small_pp_small_matching G (mem_insert_self v L) hM').1
  rw [leftNeighbors_insert_self] at h
  have hsdiff : ((insert v L : Finset V) : Set V) \ {v} = (L : Set V) \ {v} := by
    ext x; simp [and_comm]
  rw [← G.pathPackingNumber_sdiff_singleton_self 2 ((insert v L : Finset V) : Set V) v,
    hsdiff, G.pathPackingNumber_sdiff_singleton_self 2 (L : Set V) v] at h
  exact h

/-- When `M` is a maximum matching between `rightNeighbors G L v` and `twoStepLeft G L v`,
`G.pathPackingNumber 2 (L : Set V) v` equals `#(leftNeighbors G L v) + M.size` (valid for arbitrary
`v : V`, without requiring `v ∈ L`). -/
theorem pathPackingNumber_two_eq_of_isMaximumMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : Finset V} {v : V} {M : BipartiteMatching V}
    (hM : IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    G.pathPackingNumber 2 (L : Set V) v = #(leftNeighbors G L v) + M.size := by
  have hM' : IsMaximumMatching G (rightNeighbors G (insert v L) v)
      (twoStepLeft G (insert v L) v) M := by
    rwa [rightNeighbors_insert_self, twoStepLeft_insert_self]
  have h := (lemma_small_pp_small_matching G (mem_insert_self v L)
    (isMaximumMatching_iff.mp hM').1).2 hM'
  rw [leftNeighbors_insert_self] at h
  have hsdiff : ((insert v L : Finset V) : Set V) \ {v} = (L : Set V) \ {v} := by
    ext x; simp [and_comm]
  rw [← G.pathPackingNumber_sdiff_singleton_self 2 ((insert v L : Finset V) : Set V) v,
    hsdiff, G.pathPackingNumber_sdiff_singleton_self 2 (L : Set V) v] at h
  exact h

end PathPackingAndMatching

/-! ### 4. Monotonicity of Candidate Path-Packing Numbers via Matching Restriction -/

section CandidateMonotonicity

/-- Restriction of a matching `M` to pairs remaining between `rightNeighbors G L' v` and
`twoStepLeft G L' v` when expanding `L` to `L'`. -/
def restrictTwoStepMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L' : Finset V) (v : V)
    (M : BipartiteMatching V) : BipartiteMatching V :=
  ⟨M.pairs.filter fun p ↦ p.1 ∈ rightNeighbors G L' v ∧ p.2 ∈ twoStepLeft G L' v⟩

theorem restrictTwoStepMatching_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L' : Finset V) (v : V)
    (M : BipartiteMatching V) :
    restrictTwoStepMatching G L' v M =
      ⟨M.pairs.filter fun p ↦ p.1 ∈ rightNeighbors G L' v ∧ p.2 ∈ twoStepLeft G L' v⟩ := by
  rfl

@[simp, grind =]
theorem mem_pairs_restrictTwoStepMatching_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' : Finset V} {v : V}
    {M : BipartiteMatching V} {p : V × V} :
    p ∈ (restrictTwoStepMatching G L' v M).pairs ↔
      p ∈ M.pairs ∧ p.1 ∈ rightNeighbors G L' v ∧ p.2 ∈ twoStepLeft G L' v := by
  rw [restrictTwoStepMatching_def]; exact mem_filter

/-- Restricting a valid matching for `L` to `L'` produces a valid matching between
`rightNeighbors G L' v` and `twoStepLeft G L' v`. -/
theorem isValidMatching_restrictTwoStepMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L L' : Finset V} {v : V}
    {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    IsValidMatching G (rightNeighbors G L' v) (twoStepLeft G L' v)
      (restrictTwoStepMatching G L' v M) := by
  have hsub : (restrictTwoStepMatching G L' v M).pairs ⊆ M.pairs :=
    fun _ hp ↦ (mem_pairs_restrictTwoStepMatching_iff.mp hp).1
  rw [isValidMatching_iff]
  refine ⟨fun p hp ↦ ?_,
    fun p hp q hq ↦ hM.eq_of_fst_eq (hsub hp) (hsub hq),
    fun p hp q hq ↦ hM.eq_of_snd_eq (hsub hp) (hsub hq),
    fun p hp q hq ↦ hM.fst_ne_snd (hsub hp) (hsub hq)⟩
  rcases mem_pairs_restrictTwoStepMatching_iff.mp hp with ⟨hpM, hp1, hp2⟩
  exact ⟨hp1, hp2, hM.adj hpM⟩

/-- Intermediate matching-restriction inequality `(*)` from the proof of candidate monotonicity:
when `L ⊆ L'`, every edge `(x, y)` of `M` dropped from `restrictTwoStepMatching G L' v M` has
`x ∈ leftNeighbors G L' v \ leftNeighbors G L v`, yielding `#(leftNeighbors G L v) + M.size ≤`
`#(leftNeighbors G L' v) + (restrictTwoStepMatching G L' v M).size`. -/
theorem card_leftNeighbors_add_size_le_restrictTwoStepMatching
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L L' : Finset V} (hLL' : L ⊆ L') (v : V) {M : BipartiteMatching V}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    #(leftNeighbors G L v) + M.size ≤
      #(leftNeighbors G L' v) + (restrictTwoStepMatching G L' v M).size := by
  let D := M.pairs.filter fun p ↦ ¬ (p.1 ∈ rightNeighbors G L' v ∧ p.2 ∈ twoStepLeft G L' v)
  have hsplit : #(restrictTwoStepMatching G L' v M).pairs + #D = #M.pairs := by
    rw [restrictTwoStepMatching_def]; exact card_filter_add_card_filter_not M.pairs _
  have hD_land : ∀ p ∈ D, p.1 ∈ leftNeighbors G L' v \ leftNeighbors G L v := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpM, hnot⟩
    rcases mem_rightNeighbors_iff.mp (hM.fst_mem hpM) with ⟨hvp1, hp1_not_L⟩
    rcases mem_twoStepLeft_iff.mp (hM.snd_mem hpM) with ⟨hp2_L, hnadj, hp2_ne_v, _⟩
    have hp1_L' : p.1 ∈ L' := by
      by_contra hp1_not_L'
      exact hnot ⟨mem_rightNeighbors_iff.mpr ⟨hvp1, hp1_not_L'⟩,
        mem_twoStepLeft_iff.mpr ⟨hLL' hp2_L, hnadj, hp2_ne_v, p.1, hp1_not_L',
          hvp1, hM.adj hpM⟩⟩
    exact mem_sdiff.mpr ⟨mem_leftNeighbors_iff.mpr ⟨hvp1, hp1_L'⟩,
      fun h ↦ hp1_not_L (mem_leftNeighbors_iff.mp h).2⟩
  have hD_le : #D ≤ #(leftNeighbors G L' v \ leftNeighbors G L v) :=
    card_le_card_of_injOn Prod.fst hD_land
      (fun p hp q hq heq ↦ hM.eq_of_fst_eq (mem_filter.mp hp).1 (mem_filter.mp hq).1 heq)
  have hsdiff : #(leftNeighbors G L v) + #(leftNeighbors G L' v \ leftNeighbors G L v) =
      #(leftNeighbors G L' v) := by
    rw [add_comm, card_sdiff_add_card_eq_card (leftNeighbors_mono G hLL' v)]
  rw [BipartiteMatching.size_def, BipartiteMatching.size_def]
  omega

/-- Monotonicity of `2`-path-packing numbers in the target set: for `L ⊆ L'` and `v ∈ L'`,
`G.pathPackingNumber 2 (L : Set V) v ≤ G.pathPackingNumber 2 (L' : Set V) v`, proved via the
matching-restriction inequality `(*)`. -/
theorem lemma_cand_stays_cand {V : Type*} [Finite V] (G : SimpleGraph V)
    {L L' : Finset V} {v : V} (hLL' : L ⊆ L') (hv : v ∈ L') :
    G.pathPackingNumber 2 (L : Set V) v ≤ G.pathPackingNumber 2 (L' : Set V) v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := exists_isMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v)
  have hM_valid : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M :=
    (isMaximumMatching_iff.mp hM).1
  let M' := restrictTwoStepMatching G L' v M
  have hM'_valid : IsValidMatching G (rightNeighbors G L' v) (twoStepLeft G L' v) M' :=
    isValidMatching_restrictTwoStepMatching G hM_valid
  calc G.pathPackingNumber 2 (L : Set V) v
      = #(leftNeighbors G L v) + M.size :=
        pathPackingNumber_two_eq_of_isMaximumMatching G hM
    _ ≤ #(leftNeighbors G L' v) + M'.size :=
        card_leftNeighbors_add_size_le_restrictTwoStepMatching G hLL' v hM_valid
    _ ≤ G.pathPackingNumber 2 (L' : Set V) v :=
        (lemma_small_pp_small_matching G hv hM'_valid).1

end CandidateMonotonicity

/-! ### 5. Elimination Characterization of $r$-Admissibility -/

section EliminationCharacterization

/-- Repaired greedy elimination characterization of $r$-admissibility: for every finite graph `G`
and parameters `r, p : ℕ`, `G.admissibility r ≤ p` holds if and only if every nonempty subset
`U : Finset V` contains a vertex `u ∈ U` with `G.pathPackingNumber r (U : Set V) u ≤ p`. -/
theorem lemma_r_admissibility {V : Type*} [Finite V] (G : SimpleGraph V) (r p : ℕ) :
    G.admissibility r ≤ p ↔
      ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, G.pathPackingNumber r (U : Set V) u ≤ p := by
  have : Fintype V := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨fun _ U ⟨u, hu⟩ ↦ ⟨u, hu, by simp⟩, fun _ ↦ ?_⟩
    rw [admissibility_le_iff, isAdmissible_iff]
    exact ⟨Fintype.card V, (Fintype.equivFin V).symm, fun i ↦ by simp⟩
  · exact G.admissibility_le_iff_forall_nonempty_finset hr

end EliminationCharacterization

/-! ### 6. Genuine-Carrier Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private lemma connected_pathGraph_three : (pathGraph 3).Connected := by
  have h01 : (pathGraph 3).Reachable 0 1 := Adj.reachable (by decide)
  have h12 : (pathGraph 3).Reachable 1 2 := Adj.reachable (by decide)
  refine Connected.mk fun u v ↦ ?_
  have hu : (pathGraph 3).Reachable 0 u := by fin_cases u; exacts [.rfl, h01, h01.trans h12]
  have hv : (pathGraph 3).Reachable 0 v := by fin_cases v; exacts [.rfl, h01, h01.trans h12]
  exact hu.symm.trans hv

private lemma connected_pathGraph_four : (pathGraph 4).Connected := by
  have h01 : (pathGraph 4).Reachable 0 1 := Adj.reachable (by decide)
  have h12 : (pathGraph 4).Reachable 1 2 := Adj.reachable (by decide)
  have h23 : (pathGraph 4).Reachable 2 3 := Adj.reachable (by decide)
  refine Connected.mk fun u v ↦ ?_
  have hu : (pathGraph 4).Reachable 0 u := by
    fin_cases u; exacts [.rfl, h01, h01.trans h12, (h01.trans h12).trans h23]
  have hv : (pathGraph 4).Reachable 0 v := by
    fin_cases v; exacts [.rfl, h01, h01.trans h12, (h01.trans h12).trans h23]
  exact hu.symm.trans hv

private lemma admissibility_two_pathGraph_three : (pathGraph 3).admissibility 2 = 1 := by
  have hgt0 : 0 < (pathGraph 3).admissibility 2 := by
    refine admissibility_gt_of_edgeFinset_gt (pathGraph 3) (p := 0) (r := 2) (by omega) ?_
    rw [zero_mul, Finset.card_pos]
    exact ⟨s(0, 1), mem_edgeFinset.mpr (by simp [pathGraph_adj])⟩
  have hle1 : (pathGraph 3).admissibility 2 ≤ 1 := by
    rw [admissibility_le_iff, isAdmissible_iff]
    refine ⟨3, Equiv.refl (Fin 3), fun i ↦ ?_⟩
    fin_cases i <;> dsimp only
    · simp
    · have hsub : {v : Fin 3 | (Equiv.refl (Fin 3)).symm v < 1} ⊆ ({0} : Set (Fin 3)) := by
        intro v hv; fin_cases v <;> simp_all
      calc (pathGraph 3).pathPackingNumber 2 {v : Fin 3 | (Equiv.refl (Fin 3)).symm v < 1} 1
          ≤ (pathGraph 3).pathPackingNumber 2 ({0} : Set (Fin 3)) 1 :=
            (pathGraph 3).pathPackingNumber_mono_set 2 (Set.finite_singleton 0) hsub 1
        _ ≤ ({0} : Set (Fin 3)).ncard :=
            (pathGraph 3).pathPackingNumber_le_ncard 2 (Set.finite_singleton 0) 1
        _ = 1 := Set.ncard_singleton 0
    · have hsub : {v : Fin 3 | (Equiv.refl (Fin 3)).symm v < 2} ⊆
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := fun v _ ↦ by simp
      have hmax : IsMaximumMatching (pathGraph 3)
          (rightNeighbors (pathGraph 3) Finset.univ 2)
          (twoStepLeft (pathGraph 3) Finset.univ 2) ∅ := by
        rw [isMaximumMatching_iff]
        refine ⟨isValidMatching_empty _ _ _, fun M' hM' ↦ ?_⟩
        have hsub_pairs : M'.pairs = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
          have := hM'.fst_mem hp; simp at this
        simp [BipartiteMatching.size_def, hsub_pairs]
      have huniv : (pathGraph 3).pathPackingNumber 2
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2 = 1 := by
        rw [pathPackingNumber_two_eq_of_isMaximumMatching (pathGraph 3) hmax,
          leftNeighbors_def, BipartiteMatching.size_empty]
        decide
      exact ((pathGraph 3).pathPackingNumber_mono_set 2 Finset.univ.finite_toSet hsub 2).trans
        huniv.le
  omega

/-- Counterexample on connected `pathGraph 4` refuting the lower bound of Lemma 2 when
`twoStepLeftLiteral` (prior to intersecting with $L \setminus \{v\}$) is used: for
`L = {0, 1}` and `v = 1 ∈ L`, the single-edge matching `M = {(2, 3)}` is valid into
`(twoStepLeftLiteral (pathGraph 4) L v).erase v` (and `twoStepLeftLiteral (pathGraph 4) L v`),
yet `(pathGraph 4).pathPackingNumber 2 L v = 1 < 2 = #(leftNeighbors (pathGraph 4) L v) + M.size`.
-/
theorem errata_twoStepLeftLiteral_counterexample :
    let G : SimpleGraph (Fin 4) := pathGraph 4
    let L : Finset (Fin 4) := {0, 1}
    let v : Fin 4 := 1
    G.Connected ∧ v ∈ L ∧ (L.erase v).Nonempty ∧
      ∃ M : BipartiteMatching (Fin 4),
        IsValidMatching G (rightNeighbors G L v) ((twoStepLeftLiteral G L v).erase v) M ∧
        IsValidMatching G (rightNeighbors G L v) (twoStepLeftLiteral G L v) M ∧
        G.pathPackingNumber 2 (L : Set (Fin 4)) v < #(leftNeighbors G L v) + M.size := by
  intro G L v
  have hvalid₁ : IsValidMatching G (rightNeighbors G L v)
      ((twoStepLeftLiteral G L v).erase v) ⟨{(2, 3)}⟩ := by
    rw [isValidMatching_iff]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq _ ↦ ?_, fun p hp q hq _ ↦ ?_, fun p hp q hq ↦ ?_⟩
    · obtain rfl : p = (2, 3) := mem_singleton.mp hp
      refine ⟨mem_rightNeighbors_iff.mpr ⟨by decide, by decide⟩,
        mem_erase.mpr ⟨by decide, mem_twoStepLeftLiteral_iff.mpr
          ⟨by decide, 2, by decide, by decide, by decide⟩⟩,
        by decide⟩
    · rw [mem_singleton.mp hp, mem_singleton.mp hq]
    · rw [mem_singleton.mp hp, mem_singleton.mp hq]
    · rw [mem_singleton.mp hp, mem_singleton.mp hq]; decide
  have hvalid₂ : IsValidMatching G (rightNeighbors G L v)
      (twoStepLeftLiteral G L v) ⟨{(2, 3)}⟩ :=
    hvalid₁.mono Subset.rfl (erase_subset _ _)
  refine ⟨connected_pathGraph_four, by decide, ⟨0, by decide⟩, ⟨{(2, 3)}⟩, hvalid₁, hvalid₂, ?_⟩
  have hsdiff : (L : Set (Fin 4)) \ {v} = ({0} : Set (Fin 4)) := by
    ext x; fin_cases x <;> decide
  have hpp_le : G.pathPackingNumber 2 (L : Set (Fin 4)) v ≤ 1 := by
    rw [← G.pathPackingNumber_sdiff_singleton_self 2 (L : Set (Fin 4)) v, hsdiff]
    exact (G.pathPackingNumber_le_ncard 2 (Set.finite_singleton 0) v).trans
      (Set.ncard_singleton 0).le
  have hrhs : #(leftNeighbors G L v) + (⟨{(2, 3)}⟩ : BipartiteMatching (Fin 4)).size = 2 := by
    rw [leftNeighbors_def, BipartiteMatching.size_def]
    decide
  omega

/-- Counterexample on connected `pathGraph 3` with `r = 2` and `p = 1` refuting the literal
complement target set $V \setminus U$ in the elimination characterization:
`(pathGraph 3).admissibility 2 = 1`, yet for `U = {1}` (`U.Nonempty`),
`¬ ∃ u ∈ U, (pathGraph 3).pathPackingNumber 2 (Finset.univ \ U) u ≤ 1`. -/
theorem errata_lemma_r_admissibility_complement_counterexample :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let U : Finset (Fin 3) := {1}
    G.Connected ∧ G.admissibility 2 = 1 ∧ U.Nonempty ∧
      ¬ ∃ u ∈ U,
        G.pathPackingNumber 2 ((Finset.univ \ U : Finset (Fin 3)) : Set (Fin 3)) u ≤ 1 := by
  intro G U
  refine ⟨connected_pathGraph_three, admissibility_two_pathGraph_three, ⟨1, by decide⟩, ?_⟩
  rintro ⟨u, huU, hle⟩
  obtain rfl : u = 1 := mem_singleton.mp huU
  have hge2 : 2 ≤ G.pathPackingNumber 2
      ((Finset.univ \ U : Finset (Fin 3)) : Set (Fin 3)) 1 := by
    calc 2 = #(G.neighborFinset 1 ∩ (Finset.univ \ U)) := by decide
      _ ≤ G.pathPackingNumber 2 ((Finset.univ \ U : Finset (Fin 3)) : Set (Fin 3)) 1 :=
          G.card_neighborFinset_inter_le_pathPackingNumber (by omega : 1 ≤ 2) (Finset.univ \ U) 1
  omega

/-- Counterexample on `⊥ : SimpleGraph (Fin 2)` (and on connected `pathGraph 3` at `p = 2`)
showing that the elimination condition characterizes `G.admissibility r ≤ p` rather than exact
equality `G.admissibility r = p`. -/
theorem errata_lemma_r_admissibility_eq_counterexample :
    (⊥ : SimpleGraph (Fin 2)).admissibility 2 = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).admissibility 2 ≠ 1 ∧
      (∀ U : Finset (Fin 2), U.Nonempty →
        ∃ u ∈ U, (⊥ : SimpleGraph (Fin 2)).pathPackingNumber 2 (U : Set (Fin 2)) u ≤ 1) ∧
      (pathGraph 3).Connected ∧
      (pathGraph 3).admissibility 2 ≠ 2 ∧
      (∀ U : Finset (Fin 3), U.Nonempty →
        ∃ u ∈ U, (pathGraph 3).pathPackingNumber 2 (U : Set (Fin 3)) u ≤ 2) := by
  have hbot_le : (⊥ : SimpleGraph (Fin 2)).admissibility 2 ≤ 0 := by
    rw [lemma_r_admissibility]; intro U ⟨u, huU⟩
    refine ⟨u, huU, Nat.le_zero.mpr (Nat.eq_zero_of_le_zero
      ((⊥ : SimpleGraph (Fin 2)).pathPackingNumber_le_of_forall 2 (U : Set (Fin 2)) u 0
        fun P hP ↦ ?_))⟩
    have hP0 : P = ∅ := eq_empty_of_forall_notMem fun p hp ↦
      p.walk.adj_getVert_succ (hP.1 p hp).2.1
    simp [hP0]
  have hbot_eq : (⊥ : SimpleGraph (Fin 2)).admissibility 2 = 0 := Nat.eq_zero_of_le_zero hbot_le
  have hbot_one := (lemma_r_admissibility (⊥ : SimpleGraph (Fin 2)) 2 1).mp (by omega)
  have hpath_two := (lemma_r_admissibility (pathGraph 3) 2 2).mp
    (by rw [admissibility_two_pathGraph_three]; omega)
  exact ⟨hbot_eq, by omega, hbot_one, connected_pathGraph_three,
    by rw [admissibility_two_pathGraph_three]; omega, hpath_two⟩

/-- Counterexample on connected `pathGraph 3` showing that without the Oracle invariant that the
input matching `M` is maximal between `rightNeighbors G L v` and `twoStepLeft G L v`, a valid
non-maximum input matching (`M = ∅` on `L = {0, 2}`, `v = 0`) has empty matched-vertex sets while
`rightNeighbors G L v = {1}` and `twoStepLeft G L v = {2}` span an edge in `G`. -/
theorem errata_lemma_augmenting_nonmaximal_counterexample :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let L : Finset (Fin 3) := {0, 2}
    let v : Fin 3 := 0
    let M : BipartiteMatching (Fin 3) := ∅
    G.Connected ∧ v ∈ L ∧
      rightNeighbors G L v = {1} ∧
      twoStepLeft G L v = {2} ∧
      IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M ∧
      ¬ IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M ∧
      ¬ IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M ∧
      M.leftVerts = ∅ ∧ M.rightVerts = ∅ := by
  intro G L v M
  have hR : rightNeighbors G L v = {1} := by rw [rightNeighbors_def]; decide
  have hT : twoStepLeft G L v = {2} := by
    ext x; simp only [mem_twoStepLeft_iff, mem_singleton]
    refine ⟨fun ⟨hxL, hnadj, hxv, _⟩ ↦ ?_, fun hx2 ↦ ?_⟩
    · fin_cases x <;> simp_all [G, L, v]
    · subst hx2; exact ⟨by decide, by decide, by decide, 1, by decide, by decide, by decide⟩
  have hnot_maximal : ¬ IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M := by
    rw [isMaximalMatching_iff]; rintro ⟨_, hcov⟩
    have h12 := hcov 1 (by rw [hR]; simp) 2 (by rw [hT]; simp) (by decide)
    simp [M] at h12
  have hnot_maximum : ¬ IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M :=
    fun hmax ↦ hnot_maximal (hmax.isMaximalMatching (disjoint_rightNeighbors_twoStepLeft G L v))
  exact ⟨connected_pathGraph_three, by decide, hR, hT, isValidMatching_empty G _ _,
    hnot_maximal, hnot_maximum, BipartiteMatching.leftVerts_empty,
    BipartiteMatching.rightVerts_empty⟩

end ErrataCounterexamples

end Papers.arxiv_2505_03419
