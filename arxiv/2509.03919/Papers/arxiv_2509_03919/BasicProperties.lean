module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919, https://arxiv.org/abs/2509.03919, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Order.Antichain
public import Papers.arxiv_2509_03919.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Papers.arxiv_2509_03919.WhenEmpty
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Basic Properties and Induced-Subgraph Universality of Difference Graphs

This module formalizes Section 3 of S. Bera and P. J. Cameron, *"On the difference of the
intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919`), under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Power-graph and $p$-group bridges** (lines 297–323): order-$p$ subgroup counts, Burnside's
   odd-prime cyclicity criterion, completeness of $\mathcal{G}_I(G)$ and $\mathcal{P}(G)$, and the
   dominating-vertex classification (with $\mathbb{Z}_2$ overlap witness and disjoint refinement).
2. **Generator-class structure** (lines 326–342): `genSet a` independence in $\mathbb{D}(G)$ and
   $\mathcal{D}(G)$, and complete bipartite blow-up invariance across generator classes.
3. **Induced-subgraph universality** (Subsection 3.1, lines 344–395): Sperner intersection graphs,
   Sperner representations of finite graphs, embeddings into squarefree cyclic difference graphs,
   and universality of finite nonabelian simple groups $\mathrm{PSL}(2, p)$.

## Main declarations

- `Papers.arxiv_2509_03919.natCard_primeOrderSubgroups_eq_one_or_three_le`,
  `Papers.arxiv_2509_03919.isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one`,
  `Papers.arxiv_2509_03919.intersectionPowerGraph_eq_top_iff`,
  `Papers.arxiv_2509_03919.powerGraph_eq_top_iff`,
  `Papers.arxiv_2509_03919.forall_mem_zpowers_or_iff_cases`,
  `Papers.arxiv_2509_03919.forall_mem_zpowers_or_iff_disjoint_cases`
- `Papers.arxiv_2509_03919.not_diffGraph_adj_of_mem_genSet`,
  `Papers.arxiv_2509_03919.diffGraph_induce_genSet_eq_bot`,
  `Papers.arxiv_2509_03919.diffGraph_adj_of_mem_genSet`
- `Papers.arxiv_2509_03919.spernerIntersectionGraph`,
  `Papers.arxiv_2509_03919.exists_spernerFamily_iso`,
  `Papers.arxiv_2509_03919.exists_cyclic_squarefree_diffGraph_embedding_of_isAntichain`,
  `Papers.arxiv_2509_03919.exists_cyclic_squarefree_diffGraph_embedding`,
  `Papers.arxiv_2509_03919.exists_psl2_isNonabelianSimple_diffGraph_embedding`

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)

- Lines 297–311 (Lemmas 3.1–3.4): `natCard_primeOrderSubgroups_eq_one_or_three_le`,
  `isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one`,
  `isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_eq_one`,
  `intersectionPowerGraph_eq_top_iff`, `powerGraph_eq_top_iff`.
- Lines 314–323 (Lemma 3.5): `forall_mem_zpowers_or_iff_cases`,
  `dom_branches_overlap_zmod2`, `forall_mem_zpowers_or_iff_disjoint_cases`,
  `disjoint_dom_refined_cases`.
- Lines 328–342: `isClique_powerGraph_genSet`,
  `isClique_intersectionPowerGraph_genSet`, `not_undeletedDiffGraph_adj_of_mem_genSet`,
  `not_diffGraph_adj_of_mem_genSet`, `diffGraph_induce_genSet_eq_bot`,
  `undeletedDiffGraph_adj_of_mem_genSet`, `genSet_ne_of_diffGraph_adj`,
  `diffGraph_adj_of_mem_genSet`, `exists_diffGraph_adj_of_mem_genSet`.
- Lines 346–394 (`\label{t:univ}` and Subsection 3.1): `spernerIntersectionGraph`,
  `exists_spernerFamily_iso`, `exists_spernerFamily_embedding`,
  `isEmpty_diffGraphVertex_zmod_prime`,
  `exists_cyclic_squarefree_diffGraph_embedding_of_isAntichain`,
  `exists_cyclic_squarefree_diffGraph_embedding`,
  `exists_psl2_isNonabelianSimple_diffGraph_embedding`.

## Formalization Notes

1. In `\label{l:dom}` (lines 314–323), cases (1) and (3) overlap on cyclic $p$-groups (e.g.
   $G = \mathbb{Z}_2$, $x = 1$; `dom_branches_overlap_zmod2`). Restricting case (2) to nontrivial
   generators of non-$p$-groups and case (3) to $x \neq 1$ yields a pairwise-disjoint 4-way
   partition (`forall_mem_zpowers_or_iff_disjoint_cases`, `disjoint_dom_refined_cases`).
2. In Subsection 3.1 (lines 378–386), the unpadded product $\prod_{x \in X} \mathbb{Z}_{p_x}$ maps
   singletons $F = \{x_0\} \in \mathcal{F}$ to prime-order elements isolated in $\mathbb{D}(G)$
   (`isEmpty_diffGraphVertex_zmod_prime`). Duplicating each $x$ into $(x, 0), (x, 1)$ plus one
   auxiliary prime preserves Sperner non-divisibility and puts all $g(F) \in V(\mathcal{D}(G))$.
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Literature Bridges on $p$-Groups and Power-Graph Completeness / Domination -/

section LiteratureBridges

private lemma exists_prime_isPGroup_and_isCyclic_iff {G : Type*} [Group G] [Finite G] :
    (∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G) ↔
      IsCyclic G ∧ (Subsingleton G ∨ IsPrimePow (Nat.card G)) := by
  refine ⟨fun ⟨p, hp, hPG, hcyc⟩ ↦ ⟨hcyc, ?_⟩, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hPG
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp (by simpa using hk.le))
    · exact Or.inr ((isPrimePow_nat_iff (Nat.card G)).mpr ⟨p, k, hp, hk_pos, hk.symm⟩)
  · rintro ⟨hcyc, hsub | hpp⟩
    · exact ⟨2, Nat.prime_two,
        IsPGroup.of_card (n := 0) (Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩), hcyc⟩
    · obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
      exact ⟨p, hp, IsPGroup.of_card hpk.symm, hcyc⟩

/-- In any nontrivial finite $p$-group `G` (`p` prime), the number of distinct subgroups of `G`
of order `p` is either `1` or at least `3`. -/
theorem natCard_primeOrderSubgroups_eq_one_or_three_le {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    Nat.card (Group.primeOrderSubgroups p G) = 1 ∨
      3 ≤ Nat.card (Group.primeOrderSubgroups p G) := by
  exact Group.natCard_primeOrderSubgroups_eq_one_or_three_le hp hG

/-- If `G` is a finite $p$-group for an odd prime `p` (`p ≠ 2`) with at most one subgroup of
order `p`, then `G` is cyclic. -/
theorem isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one {G : Type*}
    [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hG : IsPGroup p G)
    (hle : Nat.card (Group.primeOrderSubgroups p G) ≤ 1) : IsCyclic G := by
  exact Group.isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one hp hp_odd hG hle

/-- If `G` is a finite $p$-group for an odd prime `p` with a unique subgroup of order `p`, then
`G` is cyclic. -/
theorem isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_eq_one {G : Type*}
    [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hG : IsPGroup p G)
    (huniq : Nat.card (Group.primeOrderSubgroups p G) = 1) : IsCyclic G := by
  exact Group.isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one hp
    (fun h ↦ (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ even_two)) hG huniq.le

/-- For any finite group `G`, the intersection power graph `Group.intersectionPowerGraph G` is
complete if and only if either `G` is a cyclic $p$-group (for some prime `p`) or `G` is a
generalized quaternion group. -/
theorem intersectionPowerGraph_eq_top_iff {G : Type*} [Group G] [Finite G] :
    Group.intersectionPowerGraph G = ⊤ ↔
      (∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G) ∨ Group.IsGeneralizedQuaternion G := by
  rw [Group.intersectionPowerGraph_eq_top_iff, exists_prime_isPGroup_and_isCyclic_iff]

/-- For any finite group `G`, the power graph `Group.powerGraph G` is complete if and only if `G`
is cyclic of order `1` or `p ^ m` for some prime `p` and positive `m : ℕ`. -/
theorem powerGraph_eq_top_iff {G : Type*} [Group G] [Finite G] :
    Group.powerGraph G = ⊤ ↔
      IsCyclic G ∧ (Nat.card G = 1 ∨ ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ Nat.card G = p ^ m) := by
  rw [Group.powerGraph_eq_top_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (hsub | hpp)
    · exact Or.inl (Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩)
    · obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
      exact Or.inr ⟨p, m, hp, hm, hpm.symm⟩
  · rintro (h1 | ⟨p, m, hp, hm, hpm⟩)
    · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp h1.le)
    · exact Or.inr ((isPrimePow_nat_iff (Nat.card G)).mpr ⟨p, m, hp, hm, hpm.symm⟩)

/-- For any finite group `G` and element `x : G`, every `y : G` satisfies
`x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x` if and only if at least one of the following
holds: `x = 1`, `G` is cyclic and `x ∈ cyclicGenSet G`, `G` is a cyclic $p$-group for some prime
`p`, or `G` is a generalized quaternion group with `orderOf x = 2`. -/
theorem forall_mem_zpowers_or_iff_cases {G : Type*} [Group G] [Finite G] (x : G) :
    (∀ y : G, x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x) ↔
      x = 1 ∨ (IsCyclic G ∧ x ∈ cyclicGenSet G) ∨
        (∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G) ∨
        (Group.IsGeneralizedQuaternion G ∧ orderOf x = 2) := by
  rw [← Group.isPowerDominating_iff, Group.isPowerDominating_iff_classification,
    exists_prime_isPGroup_and_isCyclic_iff, mem_cyclicGenSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hx | ⟨hcyc, hpp⟩ | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hcyc, Or.inr hpp⟩))
    · exact Or.inr (Or.inr (Or.inr hq))
  · rcases h with rfl | ⟨-, hx⟩ | ⟨hcyc, hsub | hpp⟩ | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inl (Subsingleton.elim x 1)
    · exact Or.inr (Or.inr (Or.inl ⟨hcyc, hpp⟩))
    · exact Or.inr (Or.inr (Or.inr hq))

/-- On `G = Multiplicative (ZMod 2)` and `x = 1`, `x` is comparable in cyclic-subgroup inclusion
with every element of `G` and simultaneously satisfies both `x = 1` and the cyclic $p$-group
condition (`p = 2`), showing that the unrefined branches overlap on cyclic $p$-groups. -/
theorem dom_branches_overlap_zmod2 :
    let x : Multiplicative (ZMod 2) := 1
    (∀ y : Multiplicative (ZMod 2), x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x) ∧
      x = 1 ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p (Multiplicative (ZMod 2)) ∧
        IsCyclic (Multiplicative (ZMod 2)) := by
  exact ⟨fun _ ↦ Or.inl (one_mem _), rfl, 2, Nat.prime_two,
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; rfl), inferInstance⟩

/-- Sharp 4-case classification of elements `x : G` comparable in cyclic-subgroup inclusion with
every element of a finite group `G`, partitioned into four pairwise-disjoint cases: `x = 1`,
non-identity generator of a cyclic non-$p$-group, non-identity element of a cyclic $p$-group, or
unique involution of a generalized quaternion group. -/
theorem forall_mem_zpowers_or_iff_disjoint_cases {G : Type*} [Group G] [Finite G] (x : G) :
    (∀ y : G, x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x) ↔
      x = 1 ∨ (x ≠ 1 ∧ x ∈ cyclicGenSet G ∧ ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) ∨
        (x ≠ 1 ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G) ∨
        (Group.IsGeneralizedQuaternion G ∧ orderOf x = 2) := by
  rw [forall_mem_zpowers_or_iff_cases]; refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · rcases h with rfl | ⟨hcyc, hxgen⟩ | hpcyc | hq
      · exact (hx1 rfl).elim
      · by_cases hpG : ∃ p : ℕ, p.Prime ∧ IsPGroup p G
        · obtain ⟨p, hp, hPG⟩ := hpG; exact Or.inr (Or.inr (Or.inl ⟨hx1, p, hp, hPG, hcyc⟩))
        · exact Or.inr (Or.inl ⟨hx1, hxgen, hpG⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx1, hpcyc⟩))
      · exact Or.inr (Or.inr (Or.inr hq))
  · rintro (rfl | ⟨-, hxgen, -⟩ | ⟨-, hpcyc⟩ | hq)
    · exact Or.inl rfl
    · rw [mem_cyclicGenSet_iff] at hxgen
      exact Or.inr (Or.inl ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hxgen⟩,
        mem_cyclicGenSet_iff.mpr hxgen⟩)
    · exact Or.inr (Or.inr (Or.inl hpcyc))
    · exact Or.inr (Or.inr (Or.inr hq))

/-- Pairwise mutual exclusivity of the four refined dominating-vertex cases for every group `G`
and element `x : G`. -/
theorem disjoint_dom_refined_cases {G : Type*} [Group G] (x : G) :
    let c₁ := x = 1
    let c₂ := x ≠ 1 ∧ x ∈ cyclicGenSet G ∧ ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G
    let c₃ := x ≠ 1 ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G
    let c₄ := Group.IsGeneralizedQuaternion G ∧ orderOf x = 2
    ¬ (c₁ ∧ c₂) ∧ ¬ (c₁ ∧ c₃) ∧ ¬ (c₁ ∧ c₄) ∧
      ¬ (c₂ ∧ c₃) ∧ ¬ (c₂ ∧ c₄) ∧ ¬ (c₃ ∧ c₄) := by
  refine ⟨fun ⟨h1, hne, _⟩ ↦ hne h1, fun ⟨h1, hne, _⟩ ↦ hne h1, ?_,
    fun ⟨⟨_, _, hnp⟩, _, p, hp, hPG, _⟩ ↦ hnp ⟨p, hp, hPG⟩, ?_,
    fun ⟨⟨_, _, _, _, hcyc⟩, hq, _⟩ ↦ hq.not_isCyclic hcyc⟩
  · rintro ⟨rfl, -, hord⟩; simp at hord
  · rintro ⟨⟨-, hxgen, -⟩, hq, -⟩
    rw [mem_cyclicGenSet_iff] at hxgen
    exact hq.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hxgen⟩)

end LiteratureBridges

/-! ### 2. Generator-Class Independence and Complete Bipartite Blow-up Structure -/

section GeneratorClasses

variable {G : Type*} [Group G]

/-- For every `a : G`, `genSet a` forms a clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_genSet (a : G) : (Group.powerGraph G).IsClique (genSet a) := by
  intro x hx y hy hxy; rw [mem_genSet_iff] at hx hy
  refine Group.powerGraph_adj.mpr ⟨hxy, Or.inl ?_⟩
  have hmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
  rwa [hx, ← hy] at hmem

/-- For every `a : G`, `genSet a` forms a clique in `Group.intersectionPowerGraph G`. -/
theorem isClique_intersectionPowerGraph_genSet (a : G) :
    (Group.intersectionPowerGraph G).IsClique (genSet a) := by
  exact fun _ hx _ hy hxy ↦
    Group.powerGraph_le_intersectionPowerGraph G (isClique_powerGraph_genSet a hx hy hxy)

/-- Elements in the same generator class `genSet a` are non-adjacent in `undeletedDiffGraph G`. -/
theorem not_undeletedDiffGraph_adj_of_mem_genSet {a x y : G}
    (hx : x ∈ genSet a) (hy : y ∈ genSet a) : ¬ (undeletedDiffGraph G).Adj x y := by
  exact fun hadj ↦ (undeletedDiffGraph_adj_iff_sdiff.mp hadj).2
    (isClique_powerGraph_genSet a hx hy ((undeletedDiffGraph G).ne_of_adj hadj))

/-- Vertices in the same generator class `genSet a` are non-adjacent in `diffGraph G`. -/
theorem not_diffGraph_adj_of_mem_genSet {a : G} {u v : diffGraphVertex G}
    (hu : u.1 ∈ genSet a) (hv : v.1 ∈ genSet a) : ¬ (diffGraph G).Adj u v := by
  rw [diffGraph_adj]; exact not_undeletedDiffGraph_adj_of_mem_genSet hu hv

/-- For every `a : G`, `{u | u.1 ∈ genSet a}` induces the edgeless graph `⊥` in `diffGraph G`. -/
theorem diffGraph_induce_genSet_eq_bot (a : G) :
    (diffGraph G).induce {u : diffGraphVertex G | u.1 ∈ genSet a} = ⊥ := by
  ext u v; simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  exact not_diffGraph_adj_of_mem_genSet u.2 v.2

/-- Membership in `diffGraphVertex G` is invariant across each generator class `genSet a`. -/
theorem mem_diffGraphVertex_of_mem_genSet {a x x' : G}
    (hx : x ∈ genSet a) (hx' : x' ∈ genSet a) (hmem : x ∈ diffGraphVertex G) :
    x' ∈ diffGraphVertex G := by
  rw [mem_genSet_iff] at hx hx'
  obtain ⟨z, hz⟩ := mem_diffGraphVertex_iff_exists_adj.mp hmem
  rw [undeletedDiffGraph_adj_iff_zpowers] at hz
  exact mem_diffGraphVertex_iff_exists_adj.mpr
    ⟨z, undeletedDiffGraph_adj_iff_zpowers.mpr (by rwa [hx', ← hx])⟩

/-- Adjacency in `undeletedDiffGraph G` is invariant across `genSet a` and `genSet b`. -/
theorem undeletedDiffGraph_adj_of_mem_genSet {a b x y x' y' : G}
    (hx : x ∈ genSet a) (hy : y ∈ genSet b) (hadj : (undeletedDiffGraph G).Adj x y)
    (hx' : x' ∈ genSet a) (hy' : y' ∈ genSet b) : (undeletedDiffGraph G).Adj x' y' := by
  rw [mem_genSet_iff] at hx hy hx' hy'
  rw [undeletedDiffGraph_adj_iff_zpowers] at hadj ⊢; rwa [hx', hy', ← hx, ← hy]

/-- Adjacent vertices in `genSet a` and `genSet b` force `genSet a ≠ genSet b` and `a ≠ b`. -/
theorem genSet_ne_of_diffGraph_adj {a b : G} {u v : diffGraphVertex G}
    (hu : u.1 ∈ genSet a) (hv : v.1 ∈ genSet b) (hadj : (diffGraph G).Adj u v) :
    genSet a ≠ genSet b ∧ a ≠ b := by
  have hne : genSet a ≠ genSet b := fun heq ↦ not_diffGraph_adj_of_mem_genSet hu (heq ▸ hv) hadj
  exact ⟨hne, fun hab ↦ hne (congrArg genSet hab)⟩

/-- Adjacency in `diffGraph G` is invariant across generator classes `genSet a` and `genSet b`. -/
theorem diffGraph_adj_of_mem_genSet {a b : G} {u v u' v' : diffGraphVertex G}
    (hu : u.1 ∈ genSet a) (hv : v.1 ∈ genSet b) (hadj : (diffGraph G).Adj u v)
    (hu' : u'.1 ∈ genSet a) (hv' : v'.1 ∈ genSet b) : (diffGraph G).Adj u' v' := by
  rw [diffGraph_adj] at hadj ⊢; exact undeletedDiffGraph_adj_of_mem_genSet hu hv hadj hu' hv'

/-- Complete bipartite blow-up property: if `u ∈ genSet a` and `v ∈ genSet b` are adjacent in
`diffGraph G`, then every `x' ∈ genSet a` and `y' ∈ genSet b` belong to `diffGraphVertex G` and
are adjacent in `diffGraph G`. -/
theorem exists_diffGraph_adj_of_mem_genSet {a b : G} {u v : diffGraphVertex G}
    (hu : u.1 ∈ genSet a) (hv : v.1 ∈ genSet b) (hadj : (diffGraph G).Adj u v)
    {x' y' : G} (hx' : x' ∈ genSet a) (hy' : y' ∈ genSet b) :
    ∃ (hx'_mem : x' ∈ diffGraphVertex G) (hy'_mem : y' ∈ diffGraphVertex G),
      (diffGraph G).Adj ⟨x', hx'_mem⟩ ⟨y', hy'_mem⟩ := by
  exact ⟨mem_diffGraphVertex_of_mem_genSet hu hx' u.2,
    mem_diffGraphVertex_of_mem_genSet hv hy' v.2,
    diffGraph_adj_of_mem_genSet hu hv hadj hx' hy'⟩

end GeneratorClasses

/-! ### 3. Sperner Intersection Graphs and Induced-Subgraph Universality -/

section Universality

/-- The intersection graph of a finite family `ℱ : Finset (Finset X)` of finite subsets of `X`:
two distinct members `A, B ∈ ℱ` are adjacent if and only if `(A ∩ B).Nonempty`. -/
def spernerIntersectionGraph {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X)) :
    SimpleGraph ℱ where
  Adj A B := A.1 ≠ B.1 ∧ (A.1 ∩ B.1).Nonempty
  symm := ⟨fun _ _ ⟨hne, hcap⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `spernerIntersectionGraph`. -/
theorem spernerIntersectionGraph_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X)) :
    spernerIntersectionGraph ℱ =
      { Adj := fun A B ↦ A.1 ≠ B.1 ∧ (A.1 ∩ B.1).Nonempty
        symm := ⟨fun _ _ ⟨hne, hcap⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem spernerIntersectionGraph_adj {X : Type*} [DecidableEq X] {ℱ : Finset (Finset X)}
    {A B : ℱ} :
    (spernerIntersectionGraph ℱ).Adj A B ↔ A.1 ≠ B.1 ∧ (A.1 ∩ B.1).Nonempty := by rfl

/-- Every finite graph `Γ : SimpleGraph V` is isomorphic to the intersection graph of a finite
Sperner family `ℱ` of subsets of a finite ground set `X`. -/
theorem exists_spernerFamily_iso.{u} {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (ℱ : Finset (Finset X)),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset X)) ∧ Nonempty (Γ ≃g spernerIntersectionGraph ℱ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let X := V ⊕ ↥Γ.edgeFinset
  let F : V → Finset X := fun v ↦ {Sum.inl v} ∪
    (Finset.univ.filter fun e : ↥Γ.edgeFinset ↦ v ∈ e.1).map Function.Embedding.inr
  have hmem_inl : ∀ {u v : V}, Sum.inl u ∈ F v ↔ u = v := by simp [F]
  have hmem_inr : ∀ {e : ↥Γ.edgeFinset} {v : V}, Sum.inr e ∈ F v ↔ v ∈ e.1 := by simp [F]
  have hnot_sub : ∀ {v w : V}, v ≠ w → ¬ F v ⊆ F w := fun hvw hsub ↦
    hvw (hmem_inl.mp (hsub (hmem_inl.mpr rfl)))
  have hinj : Function.Injective F := fun _ _ hvw ↦ by_contra fun hne ↦ hnot_sub hne hvw.le
  let ℱ : Finset (Finset X) := Finset.univ.image F
  have hℱ_anti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset X)) := fun A hA B hB hAB hsub ↦ by
    rcases Finset.mem_image.mp hA with ⟨v, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨w, -, rfl⟩
    exact hnot_sub (fun h ↦ hAB (congrArg F h)) hsub
  have hbij : Function.Bijective
      (fun v : V ↦ (⟨F v, Finset.mem_image_of_mem F (Finset.mem_univ v)⟩ : ℱ)) :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hA⟩ ↦ by
      rcases Finset.mem_image.mp hA with ⟨v, -, rfl⟩; exact ⟨v, rfl⟩⟩
  refine ⟨X, inferInstance, inferInstance, ℱ, hℱ_anti,
    ⟨{ toEquiv := Equiv.ofBijective _ hbij, map_rel_iff' := fun {v w} ↦ ?_ }⟩⟩
  simp only [Equiv.ofBijective_apply, spernerIntersectionGraph_adj]
  refine ⟨fun ⟨hne_set, ⟨x, hx⟩⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hvw : v ≠ w := fun h ↦ hne_set (congrArg F h)
    obtain ⟨hxv, hxw⟩ := Finset.mem_inter.mp hx
    rcases x with u | e
    · exact (hvw ((hmem_inl.mp hxv).symm.trans (hmem_inl.mp hxw))).elim
    · have he_eq := (Sym2.mem_and_mem_iff hvw).mp ⟨hmem_inr.mp hxv, hmem_inr.mp hxw⟩
      exact Γ.mem_edgeFinset.mp (he_eq ▸ e.2)
  · have hvw : v ≠ w := Γ.ne_of_adj hadj
    let e₀ : ↥Γ.edgeFinset := ⟨s(v, w), Γ.mem_edgeFinset.mpr hadj⟩
    exact ⟨hinj.ne hvw, ⟨Sum.inr e₀, Finset.mem_inter.mpr
      ⟨hmem_inr.mpr (Sym2.mem_mk_left v w), hmem_inr.mpr (Sym2.mem_mk_right v w)⟩⟩⟩

/-- Every finite graph `Γ : SimpleGraph V` embeds as an induced subgraph of the intersection graph
of a finite Sperner family. -/
theorem exists_spernerFamily_embedding.{u} {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (ℱ : Finset (Finset X)),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset X)) ∧ Nonempty (Γ ↪g spernerIntersectionGraph ℱ) := by
  obtain ⟨X, hF, hD, ℱ, hanti, ⟨e⟩⟩ := exists_spernerFamily_iso Γ
  exact ⟨X, hF, hD, ℱ, hanti, ⟨e.toEmbedding⟩⟩

/-- For any prime `p`, `Multiplicative (ZMod p)` has empty difference graph, showing singleton
members in a Sperner family cannot be represented inside an unpadded prime-order factor alone. -/
theorem isEmpty_diffGraphVertex_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsEmpty (diffGraphVertex (Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  refine isEmpty_diffGraphVertex_of_forall_prime_orderOf fun a ha1 ↦ ?_
  have hdvd : orderOf a ∣ p := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard a
  exact ((hp.dvd_iff_eq (mt orderOf_eq_one_iff.mp ha1)).mp hdvd) ▸ hp

private instance instNeZeroNthPrime (i : ℕ) : NeZero (Nat.nth Nat.Prime i) :=
  ⟨(Nat.prime_nth_prime i).ne_zero⟩
private lemma nthPrime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime
private abbrev primeFactorGroup (N : ℕ) : Type :=
  ∀ i : Fin N, Multiplicative (ZMod (Nat.nth Nat.Prime i))

private lemma natCard_primeFactorGroup (N : ℕ) :
    Nat.card (primeFactorGroup N) = ∏ i : Fin N, Nat.nth Nat.Prime i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp [ZMod.card]

private lemma squarefree_natCard_primeFactorGroup (N : ℕ) :
    Squarefree (Nat.card (primeFactorGroup N)) := by
  rw [natCard_primeFactorGroup, Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  obtain ⟨i₀, -, hi₀⟩ := Prime.exists_mem_finset_dvd hq.prime (dvd_of_mul_left_dvd hdvd)
  have hqi₀ : Nat.nth Nat.Prime i₀ = q := ((Nat.prime_nth_prime i₀).dvd_iff_eq hq.ne_one).mp hi₀
  subst hqi₀
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    Nat.mul_dvd_mul_iff_left (Nat.prime_nth_prime i₀).pos] at hdvd
  obtain ⟨j, hj_mem, hj_dvd⟩ := Prime.exists_mem_finset_dvd (Nat.prime_nth_prime i₀).prime hdvd
  have hij_p := ((Nat.prime_nth_prime j).dvd_iff_eq (Nat.prime_nth_prime i₀).ne_one).mp hj_dvd
  exact (Finset.ne_of_mem_erase hj_mem) (Fin.ext (nthPrime_injective hij_p))

private lemma isCyclic_primeFactorGroup (N : ℕ) : IsCyclic (primeFactorGroup N) := by
  let g : primeFactorGroup N := fun _ ↦ Multiplicative.ofAdd 1
  have hord_dvd : ∀ i : Fin N, Nat.nth Nat.Prime i ∣ orderOf g := fun i ↦ by
    let π := Pi.evalMonoidHom (fun j : Fin N ↦ Multiplicative (ZMod (Nat.nth Nat.Prime j))) i
    have hπ : orderOf (π g) = Nat.nth Nat.Prime i := by
      change orderOf (Multiplicative.ofAdd (1 : ZMod (Nat.nth Nat.Prime i))) = _
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact hπ ▸ orderOf_map_dvd π g
  have hcop : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      (Function.onFun IsCoprime fun i : Fin N ↦ (Nat.nth Nat.Prime i : ℤ)) := fun i _ j _ hij ↦
    ((Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr
      fun hp ↦ hij (Fin.ext (nthPrime_injective hp))).isCoprime
  have hprod_dvd : (∏ i : Fin N, Nat.nth Nat.Prime i) ∣ orderOf g := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hcop fun i _ ↦ Int.natCast_dvd_natCast.mpr (hord_dvd i)
  have hord_eq : orderOf g = Nat.card (primeFactorGroup N) :=
    Nat.dvd_antisymm (orderOf_dvd_natCard g) (by rwa [natCard_primeFactorGroup])
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_eq])⟩

private noncomputable def suppElem {N : ℕ} (S : Finset (Fin N)) : primeFactorGroup N :=
  fun i ↦ if i ∈ S then Multiplicative.ofAdd 1 else 1

private lemma suppElem_eq_prod_singleton {N : ℕ} (S : Finset (Fin N)) :
    suppElem S = ∏ i ∈ S, suppElem ({i} : Finset (Fin N)) := by
  ext j; rw [Finset.prod_apply]
  by_cases hj : j ∈ S
  · rw [Finset.prod_eq_single j]
    · simp [suppElem, hj]
    · intro i _ hij; simp [suppElem, hij.symm]
    · exact fun hj' ↦ (hj' hj).elim
  · rw [Finset.prod_eq_one (fun i hi ↦ by simp [suppElem, show j ≠ i from fun h ↦ hj (h ▸ hi)])]
    simp [suppElem, hj]

private lemma pi_zpow_apply {N : ℕ} (f : primeFactorGroup N) (k : ℤ) (i : Fin N) :
    (f ^ k) i = f i ^ k := (Pi.evalMonoidHom _ i).map_zpow f k

private lemma suppElem_singleton_mem_zpowers {N : ℕ} {S : Finset (Fin N)} {i₀ : Fin N}
    (hi₀ : i₀ ∈ S) :
    suppElem ({i₀} : Finset (Fin N)) ∈ Subgroup.zpowers (suppElem S) := by
  let p : Fin N → ℕ := fun j ↦ Nat.nth Nat.Prime j
  have : Fact (p i₀).Prime := ⟨Nat.prime_nth_prime i₀⟩
  let m : ℕ := ∏ j ∈ S.erase i₀, p j
  have hm_not_dvd : ¬ p i₀ ∣ m := fun hdvd ↦ by
    obtain ⟨j, hj, hjdvd⟩ := Prime.exists_mem_finset_dvd (Nat.prime_nth_prime i₀).prime hdvd
    exact (Finset.ne_of_mem_erase hj) (Fin.ext (nthPrime_injective
      (((Nat.prime_nth_prime j).dvd_iff_eq (Nat.prime_nth_prime i₀).ne_one).mp hjdvd)))
  have hm_ne_zero : (m : ZMod (p i₀)) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let c : ℕ := ((m : ZMod (p i₀))⁻¹).val
  refine Subgroup.mem_zpowers_iff.mpr ⟨(m * c : ℕ), ?_⟩
  ext j; rw [zpow_natCast, Pi.pow_apply]
  by_cases hji₀ : j = i₀
  · subst hji₀
    have hj_mem : j ∈ ({j} : Finset (Fin N)) := Finset.mem_singleton_self j
    simp only [suppElem, hi₀, hj_mem, ↓reduceIte]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.natCast_zmod_val,
      mul_inv_cancel₀ hm_ne_zero]
  · have hj_not : j ∉ ({i₀} : Finset (Fin N)) := Finset.notMem_singleton.mpr hji₀
    simp only [suppElem, hj_not, ↓reduceIte]
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      have hpj : p j ∣ m := Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hji₀, hjS⟩)
      rw [(ZMod.natCast_eq_zero_iff (m * c) (p j)).mpr (dvd_mul_of_dvd_left hpj c), ofAdd_zero]
    · simp only [hjS, ↓reduceIte, one_pow]

private lemma suppElem_mem_zpowers_iff {N : ℕ} {S₁ S₂ : Finset (Fin N)} :
    suppElem S₁ ∈ Subgroup.zpowers (suppElem S₂) ↔ S₁ ⊆ S₂ := by
  refine ⟨fun hmem i hi₁ ↦ by_contra fun hi₂ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk_i := congrFun hk i
    rw [pi_zpow_apply] at hk_i
    simp only [suppElem, hi₁, hi₂, ↓reduceIte, one_zpow] at hk_i
    have : Fact (1 < Nat.nth Nat.Prime i) := ⟨(Nat.prime_nth_prime i).one_lt⟩
    exact zero_ne_one (Multiplicative.ofAdd.injective hk_i)
  · rw [suppElem_eq_prod_singleton S₁]
    exact prod_mem fun i hi ↦ suppElem_singleton_mem_zpowers (hsub hi)

private lemma undeletedDiffGraph_adj_suppElem_iff {N : ℕ} {S₁ S₂ : Finset (Fin N)} :
    (undeletedDiffGraph (primeFactorGroup N)).Adj (suppElem S₁) (suppElem S₂) ↔
      (S₁ ∩ S₂).Nonempty ∧ ¬ S₁ ⊆ S₂ ∧ ¬ S₂ ⊆ S₁ := by
  rw [undeletedDiffGraph_adj, suppElem_mem_zpowers_iff, suppElem_mem_zpowers_iff]
  refine and_congr_left fun _ ↦ ⟨fun hne ↦ by_contra fun hemp ↦ ?_, ?_⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (eq_bot_iff.mpr fun w ⟨hw₁, hw₂⟩ ↦ Subgroup.mem_bot.mpr ?_)
    obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw₁
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp hw₂
    ext i
    by_cases hi₁ : i ∈ S₁
    · have hi₂ : i ∉ S₂ := fun hi₂ ↦
        Finset.notMem_empty i (hemp ▸ Finset.mem_inter.mpr ⟨hi₁, hi₂⟩)
      have h_eq := congrFun hk₂ i
      rw [pi_zpow_apply] at h_eq
      simp only [suppElem, hi₂, ↓reduceIte, one_zpow] at h_eq
      exact h_eq.symm
    · rw [pi_zpow_apply]; simp [suppElem, hi₁]
  · rintro ⟨i₀, hi₀⟩ hbot
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi₀
    have hmem : suppElem ({i₀} : Finset (Fin N)) ∈
        Subgroup.zpowers (suppElem S₁) ⊓ Subgroup.zpowers (suppElem S₂) :=
      ⟨suppElem_singleton_mem_zpowers hi₁, suppElem_singleton_mem_zpowers hi₂⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hi := congrFun hmem i₀
    simp only [suppElem, Finset.mem_singleton_self, ↓reduceIte, Pi.one_apply] at hi
    have : Fact (1 < Nat.nth Nat.Prime i₀) := ⟨(Nat.prime_nth_prime i₀).one_lt⟩
    exact one_ne_zero (Multiplicative.ofAdd.injective hi)

/-- The intersection graph of any finite Sperner family `ℱ` embeds as an induced subgraph of
`diffGraph G` for some finite cyclic group `G` of squarefree order. -/
theorem exists_cyclic_squarefree_diffGraph_embedding_of_isAntichain {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X)) (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset X))) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsCyclic G ∧ Squarefree (Nat.card G) ∧
        Nonempty (spernerIntersectionGraph ℱ ↪g diffGraph G) := by
  classical
  by_cases h_empty : (∅ : Finset X) ∈ ℱ
  · have hsub : Subsingleton ℱ := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ Subtype.ext <|
      (by_contra fun hne ↦ hℱ h_empty hA (Ne.symm hne) (Finset.empty_subset A)).trans
      (by_contra fun hne ↦ hℱ h_empty hB (Ne.symm hne) (Finset.empty_subset B)).symm⟩
    have hadj₀ : (undeletedDiffGraph (primeFactorGroup 3)).Adj
        (suppElem {0, 1}) (suppElem {0, 2}) := by
      rw [undeletedDiffGraph_adj_suppElem_iff]; decide
    let v₀ : diffGraphVertex (primeFactorGroup 3) :=
      ⟨suppElem {0, 1}, mem_diffGraphVertex_iff_exists_adj.mpr ⟨suppElem {0, 2}, hadj₀⟩⟩
    exact ⟨primeFactorGroup 3, inferInstance, inferInstance,
      isCyclic_primeFactorGroup 3, squarefree_natCard_primeFactorGroup 3,
      ⟨{ toFun := fun _ ↦ v₀, inj' := fun a b _ ↦ Subsingleton.elim a b
         map_rel_iff' := fun {a b} ↦ by cases Subsingleton.elim a b; simp }⟩⟩
  · let U : Finset X := ℱ.biUnion id
    let eFin := Fintype.equivFin ((↥U × Bool) ⊕ Unit)
    let N := Fintype.card ((↥U × Bool) ⊕ Unit)
    let supp : ℱ → Finset (Fin N) := fun A ↦
      (Finset.univ.filter fun p : ↥U × Bool ↦ p.1.1 ∈ A.1).map
        ⟨fun p ↦ eFin (Sum.inl p), eFin.injective.comp Sum.inl_injective⟩
    have hmem_supp : ∀ (A : ℱ) (x : ↥U) (b : Bool),
        eFin (Sum.inl (x, b)) ∈ supp A ↔ x.1 ∈ A.1 := fun _ _ _ ↦ by simp [supp]
    have hnotMem_unit : ∀ A : ℱ, eFin (Sum.inr ()) ∉ supp A := fun _ ↦ by simp [supp]
    have hsub_iff : ∀ A B : ℱ, supp A ⊆ supp B ↔ A.1 ⊆ B.1 := fun A B ↦
      ⟨fun hsub x hxA ↦ by
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
        exact (hmem_supp B ⟨x, hxU⟩ false).mp (hsub ((hmem_supp A ⟨x, hxU⟩ false).mpr hxA)),
       fun hsub i hi ↦ by
        simp only [supp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨p, hp, rfl⟩ := hi; exact ⟨p, hsub hp, rfl⟩⟩
    have hinter_iff : ∀ A B : ℱ, (supp A ∩ supp B).Nonempty ↔ (A.1 ∩ B.1).Nonempty := fun A B ↦
      ⟨fun ⟨i, hi⟩ ↦ by
        obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
        simp only [supp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
        obtain ⟨⟨x, b⟩, hxA, rfl⟩ := hiA
        exact ⟨x.1, Finset.mem_inter.mpr ⟨hxA, (hmem_supp B x b).mp hiB⟩⟩,
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
        exact ⟨eFin (Sum.inl (⟨x, hxU⟩, false)), Finset.mem_inter.mpr
          ⟨(hmem_supp A ⟨x, hxU⟩ false).mpr hxA, (hmem_supp B ⟨x, hxU⟩ false).mpr hxB⟩⟩⟩
    have hmem_diff : ∀ A : ℱ, suppElem (supp A) ∈ diffGraphVertex (primeFactorGroup N) :=
      fun A ↦ by
        obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦ h_empty (h ▸ A.2)
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
        let i₀ : Fin N := eFin (Sum.inl (⟨x, hxU⟩, false))
        let i₁ : Fin N := eFin (Sum.inl (⟨x, hxU⟩, true))
        let i₂ : Fin N := eFin (Sum.inr ())
        have hi₁_ne_i₀ : i₁ ≠ i₀ := fun h ↦
          Bool.noConfusion (congrArg Prod.snd (Sum.inl_injective (eFin.injective h)))
        have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h ↦ Sum.inl_ne_inr (eFin.injective h)
        refine mem_diffGraphVertex_iff_exists_adj.mpr ⟨suppElem {i₀, i₂}, ?_⟩
        rw [undeletedDiffGraph_adj_suppElem_iff]
        refine ⟨⟨i₀, Finset.mem_inter.mpr ⟨(hmem_supp A ⟨x, hxU⟩ false).mpr hxA, by simp⟩⟩,
          fun hsub ↦ ?_, fun hsub ↦ hnotMem_unit A (hsub (by simp [i₂]))⟩
        have hi₁T : i₁ ∈ ({i₀, i₂} : Finset (Fin N)) := hsub ((hmem_supp A ⟨x, hxU⟩ true).mpr hxA)
        simp [hi₁_ne_i₀, hi₁_ne_i₂] at hi₁T
    refine ⟨primeFactorGroup N, inferInstance, inferInstance,
      isCyclic_primeFactorGroup N, squarefree_natCard_primeFactorGroup N,
      ⟨{ toFun := fun A ↦ ⟨suppElem (supp A), hmem_diff A⟩
         inj' := fun A B h ↦ Subtype.ext <| by
           have heq : suppElem (supp A) = suppElem (supp B) := congrArg Subtype.val h
           exact Finset.Subset.antisymm
             ((hsub_iff A B).mp (suppElem_mem_zpowers_iff.mp
               (heq ▸ Subgroup.mem_zpowers (suppElem (supp A)))))
             ((hsub_iff B A).mp (suppElem_mem_zpowers_iff.mp
               (heq.symm ▸ Subgroup.mem_zpowers (suppElem (supp B)))))
         map_rel_iff' := fun {A B} ↦ ?_ }⟩⟩
    change (diffGraph (primeFactorGroup N)).Adj ⟨suppElem (supp A), hmem_diff A⟩
        ⟨suppElem (supp B), hmem_diff B⟩ ↔ (spernerIntersectionGraph ℱ).Adj A B
    rw [diffGraph_adj, undeletedDiffGraph_adj_suppElem_iff, hsub_iff, hsub_iff,
      hinter_iff, spernerIntersectionGraph_adj]
    exact ⟨fun ⟨hcap, hnAB, _⟩ ↦ ⟨fun h ↦ hnAB h.le, hcap⟩,
      fun ⟨hne, hcap⟩ ↦ ⟨hcap, hℱ A.2 B.2 hne, hℱ B.2 A.2 hne.symm⟩⟩

/-- For every finite graph `Γ : SimpleGraph V`, there exists a finite cyclic group `G` of
squarefree order such that `Γ` embeds as an induced subgraph of `diffGraph G`. -/
theorem exists_cyclic_squarefree_diffGraph_embedding {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsCyclic G ∧ Squarefree (Nat.card G) ∧ Nonempty (Γ ↪g diffGraph G) := by
  obtain ⟨X, _, _, ℱ, hanti, ⟨emb₁⟩⟩ := exists_spernerFamily_embedding Γ
  obtain ⟨G, hGrp, hFin, hCyc, hSq, ⟨emb₂⟩⟩ :=
    exists_cyclic_squarefree_diffGraph_embedding_of_isAntichain ℱ hanti
  exact ⟨G, hGrp, hFin, hCyc, hSq, ⟨emb₁.trans emb₂⟩⟩

/-! ### 4. Universality Among Finite Nonabelian Simple Groups $\mathrm{PSL}(2, p)$ -/

private def diagSL {R : Type*} [CommRing R] : Rˣ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun u := ⟨Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := Subtype.ext <| by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma coe_diagSL_apply {R : Type*} [CommRing R] (u : Rˣ) (i j : Fin 2) :
    (diagSL u : Matrix (Fin 2) (Fin 2) R) i j =
      Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)] i j := rfl

private def diagPSL (p : ℕ) :
    (ZMod p)ˣ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p) :=
  (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))).comp diagSL

private lemma mem_ker_diagPSL_iff {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} :
    u ∈ (diagPSL p).ker ↔ u = 1 ∨ u = -1 := by
  rw [MonoidHom.mem_ker, diagPSL, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  change ((diagSL u : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) =
    ((1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) ↔ _
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | hneg1
    · left; apply Units.ext
      have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) ↦ M.1 0 0) h1.symm
      rwa [coe_diagSL_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    · right; apply Units.ext
      have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) ↦ M.1 0 0) hneg1
      change (1 : ZMod p) = -(diagSL u : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 at h00
      rw [coe_diagSL_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
      exact neg_eq_iff_eq_neg.mp h00.symm
  · rcases h with rfl | rfl
    · exact Or.inl (map_one diagSL).symm
    · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_diagSL_apply]

private lemma isNonabelianSimple_psl2_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  have hcard : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card, ZMod.card]; omega
  have hsimp : IsSimpleGroup PSL2 :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hcard
  refine Group.isNonabelianSimple_iff.mpr ⟨hsimp, fun hcomm ↦ ?_⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, (by norm_cast : (2 : ZMod p) = ((2 : ℕ) : ZMod p)), ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ by have := Nat.le_of_dvd (by decide) hdvd; omega
  let a : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := diagSL (Units.mk0 (2 : ZMod p) h2_ne)
  have ha10 : a 1 0 = 0 := by rw [coe_diagSL_apply, Matrix.diagonal_apply_ne _ (by decide)]
  have ha00 : a 0 0 = 2 := by
    rw [coe_diagSL_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Units.val_mk0]
  have hconj := Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv a ha10 1
  have htriv : (a : PSL2) * Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 * (a : PSL2)⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
    rw [mul_comm (a : PSL2) _, mul_assoc, mul_inv_cancel, mul_one]
  rw [htriv, ha00] at hconj
  have hsub : (2 ^ 2 * 1 - 1 : ZMod p) = 0 :=
    sub_eq_zero.mpr (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hconj).symm
  have h30 : ((3 : ℕ) : ZMod p) = 0 := by norm_num at hsub ⊢; exact hsub
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h30); omega

/-- For every finite graph `Γ : SimpleGraph V`, there exists a prime `p ≥ 5` such that
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)` is a finite nonabelian simple group and `Γ`
embeds as an induced subgraph of its difference graph. -/
theorem exists_psl2_isNonabelianSimple_diffGraph_embedding {V : Type*} [Finite V]
    (Γ : SimpleGraph V) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) ∧
      Nonempty (Γ ↪g diffGraph (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) := by
  classical
  obtain ⟨G, hGrp, hFin, hCyc, -, ⟨embG⟩⟩ := exists_cyclic_squarefree_diffGraph_embedding Γ
  let n : ℕ := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  obtain ⟨p, hp, hgt, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (k := 2 * n) (max 4 (2 * n)) (by positivity)
  have hp5 : 5 ≤ p := by omega
  have hp_gt_2n : 2 * n < p := lt_of_le_of_lt (le_max_right 4 (2 * n)) hgt
  have : Fact p.Prime := ⟨hp⟩
  let PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  refine ⟨p, hp, hp5, isNonabelianSimple_psl2_zmod hp hp5, ?_⟩
  obtain ⟨k, hk_eq⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
  have hk_pos : 0 < k := by by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk_eq; omega
  have h1_ne_neg1 : (1 : (ZMod p)ˣ) ≠ -1 := fun h ↦ by
    have hadd : (1 + 1 : ZMod p) = 0 := add_eq_zero_iff_eq_neg.mpr (congrArg Units.val h)
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num at hadd ⊢; exact hadd
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20); omega
  have hker_card : Nat.card (diagPSL p).ker = 2 := by
    let hequiv : ↥(diagPSL p).ker ≃ Bool :=
      { toFun := fun u ↦ decide (u.1 = 1)
        invFun := fun b ↦ if b then ⟨1, mem_ker_diagPSL_iff.mpr (Or.inl rfl)⟩
          else ⟨-1, mem_ker_diagPSL_iff.mpr (Or.inr rfl)⟩
        left_inv := fun ⟨_, hu⟩ ↦ by
          rcases mem_ker_diagPSL_iff.mp hu with rfl | rfl <;> simp [h1_ne_neg1.symm]
        right_inv := fun b ↦ by cases b <;> simp [h1_ne_neg1.symm] }
    simpa using Nat.card_congr hequiv
  have hquot_eq := Subgroup.card_eq_card_quotient_mul_card_subgroup (diagPSL p).ker
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp, hker_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (diagPSL p)).toEquiv] at hquot_eq
  have hrange_card : Nat.card (diagPSL p).range = n * k :=
    Nat.mul_right_cancel two_pos (by rw [← hquot_eq, hk_eq]; ring)
  have hrange_cyc : IsCyclic (diagPSL p).range :=
    isCyclic_of_surjective _ (diagPSL p).rangeRestrict_surjective
  obtain ⟨g, hg_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hrange_cyc
  have hg_ord : orderOf (g : PSL2) = n * k := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg_top, Subgroup.card_top, hrange_card]
  have hh₀_ord : orderOf ((g : PSL2) ^ k) = n := by
    rw [orderOf_pow' _ hk_pos.ne', hg_ord, Nat.gcd_eq_right (dvd_mul_left k n),
      Nat.mul_div_cancel _ hk_pos]
  let H : Subgroup PSL2 := Subgroup.zpowers ((g : PSL2) ^ k)
  let e : G ≃* H := mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, hh₀_ord])
  exact ⟨(embG.trans (diffGraphIso e).toEmbedding).trans (subgroupDiffGraphEmbedding H)⟩

end Universality

end Papers.arxiv_2509_03919
