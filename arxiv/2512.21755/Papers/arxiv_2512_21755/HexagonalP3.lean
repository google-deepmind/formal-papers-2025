module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chandrakar, "On Shellability of
   3-Cut Complexes of Hexagonal Grid Graphs", arXiv:2512.21755 (v2),
   https://arxiv.org/abs/2512.21755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2512_21755.HexagonalGrid

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Induced $P_3$ Subgraphs and Degree Distribution in $H_{1 \times m \times n}$

This module proves bipartiteness, triangle-freeness, induced-$P_3$ endpoint ordering,
$C_4$-freeness (unique midpoint), $4$-vertex disconnection, exact degree distribution, and the
exact induced-$P_3$ count $\delta_{m,n} = 6mn + 2m + 2n - 4$ for the hexagonal grid graph
`Papers.arxiv_2512_21755.hexGridGraph` under standard Lean axioms, together with the explicit
counterexample for the un-punctured $\mathcal{E}_4$ interval printed in `arXiv:2512.21755v2`,
Definition 2.1.

## Main declarations

* `Papers.arxiv_2512_21755.adj_mem_hexV1_hexV2`,
  `Papers.arxiv_2512_21755.cliqueFree_three_hexGridGraph`: bipartiteness across $V_1 \sqcup V_2$
  and triangle-freeness.
* `Papers.arxiv_2512_21755.IsHexInducedP3`,
  `Papers.arxiv_2512_21755.isHexInducedP3_iff_exists_endpoints`,
  `Papers.arxiv_2512_21755.inducedP3_endpoints_bipartition`,
  `Papers.arxiv_2512_21755.card_common_neighbors_le_one`,
  `Papers.arxiv_2512_21755.inducedP3_midpoint_unique`,
  `Papers.arxiv_2512_21755.exists_subset_card_three_not_isHexInducedP3`: characterization of
  induced $P_3$ subgraphs, unique midpoint / $C_4$-freeness, and $4$-vertex disconnection.
* `Papers.arxiv_2512_21755.card_degree_eq_three_hexGridGraph`,
  `Papers.arxiv_2512_21755.card_degree_eq_two_hexGridGraph`,
  `Papers.arxiv_2512_21755.hexDelta`,
  `Papers.arxiv_2512_21755.card_inducedP3_hexGridGraph`,
  `Papers.arxiv_2512_21755.card_not_inducedP3_hexGridGraph`: exact counts of degree-$3$
  vertices ($2mn - 2$), degree-$2$ vertices ($2m + 2n + 2$), induced $P_3$ subsets
  ($\delta_{m,n} = 6mn + 2m + 2n - 4$), and non-$P_3$ triples ($\eta_{m,n}$).
* `Papers.arxiv_2512_21755.hexGridGraphUnpuncturedE4`,
  `Papers.arxiv_2512_21755.unpuncturedE4_inducedP3_count_ne_hexDelta`: formal counterexample
  at $m = 1, n = 3$ showing that the literal un-punctured $\mathcal{E}_4$ interval produces
  $26 \neq \delta_{1,3} = 22$ induced $P_3$ subgraphs.

## Source correspondence

* Section 2.2, bipartition & Observations 2.1–2.3: `adj_mem_hexV1_hexV2`,
  `neighborFinset_subset_hexV2`, `neighborFinset_subset_hexV1`,
  `inducedP3_endpoints_bipartition`, `card_common_neighbors_le_one`,
  `inducedP3_midpoint_unique`.
* Section 3.1, Lemma 3.1:
  `hexDelta`, `card_degree_eq_three_hexGridGraph`, `card_degree_eq_two_hexGridGraph`,
  `card_inducedP3_hexGridGraph`, `card_not_inducedP3_hexGridGraph`.

## Formalization Notes

* Counterexample `unpuncturedE4_inducedP3_count_ne_hexDelta` shows that for $m = 1, n = 3$, using
  the literal un-punctured interval $[m + 1, n + nm - 2]$ printed in Definition 2.1 introduces the
  spurious edge $\{3, 12\}$ and yields $26$ induced $P_3$ subsets instead of $\delta_{1,3} = 22$.
* In the proof of Lemma 3.1 (`arXiv:2512.21755v2`, Section 3.1), the text prints "$2m + 2n$
  vertices of degree two" while immediately summing their contribution as $2m + 2n + 2$;
  `card_degree_eq_two_hexGridGraph` confirms there are $2m + 2n + 2$ degree-$2$ vertices.
-/

@[expose] public section

namespace Papers.arxiv_2512_21755

/-! ### Section 1: Bipartiteness, Induced $P_3$ Subgraphs, Unique Midpoint, and 4-Vertex Sets -/

/-- Every edge of $H_{1 \times m \times n}$ connects one vertex in $V_1$ and one vertex in $V_2$.
-/
theorem adj_mem_hexV1_hexV2 {m n : ℕ} {u v : HexVertex m n}
    (h : (hexGridGraph m n).Adj u v) :
    (u ∈ hexV1 m n ∧ v ∈ hexV2 m n) ∨ (u ∈ hexV2 m n ∧ v ∈ hexV1 m n) := by
  rcases h with hd | hd
  · have hb := bounds_of_hexDirAdj hd
    exact Or.inl ⟨mem_hexV1_iff.mpr hb.2.1, mem_hexV2_iff.mpr hb.2.2.1⟩
  · have hb := bounds_of_hexDirAdj hd
    exact Or.inr ⟨mem_hexV2_iff.mpr hb.2.2.1, mem_hexV1_iff.mpr hb.2.1⟩

/-- For $u \in V_1$ and $v \in V_2$, adjacency in $H_{1 \times m \times n}$ reduces to
`hexDirAdj m n u.1 v.1`. -/
theorem adj_iff_hexDirAdj_of_mem {m n : ℕ} {u v : HexVertex m n}
    (hu : u ∈ hexV1 m n) (hv : v ∈ hexV2 m n) :
    (hexGridGraph m n).Adj u v ↔ hexDirAdj m n u.1 v.1 := by
  rw [hexGridGraph_adj_iff]
  exact ⟨fun h ↦ h.elim id fun hrev ↦
    False.elim (Nat.lt_asymm (lt_of_mem_hexV1_of_mem_hexV2 hu hv) (lt_of_hexDirAdj hrev)), Or.inl⟩

/-- For $u < v$, adjacency in $H_{1 \times m \times n}$ reduces to `hexDirAdj m n u.1 v.1`. -/
theorem adj_iff_hexDirAdj_of_lt {m n : ℕ} {u v : HexVertex m n} (huv : u < v) :
    (hexGridGraph m n).Adj u v ↔ hexDirAdj m n u.1 v.1 := by
  rw [hexGridGraph_adj_iff]
  exact ⟨fun h ↦ h.elim id fun hrev ↦ False.elim (Nat.lt_asymm huv (lt_of_hexDirAdj hrev)), Or.inl⟩

/-- The open neighborhood of any vertex in $V_1$ is contained in $V_2$. -/
theorem neighborFinset_subset_hexV2 {m n : ℕ} {u : HexVertex m n} (hu : u ∈ hexV1 m n) :
    (hexGridGraph m n).neighborFinset u ⊆ hexV2 m n := by
  intro v hv
  rcases adj_mem_hexV1_hexV2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with
      ⟨_, hv2⟩ | ⟨hu2, _⟩
  · exact hv2
  · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu hu2)

/-- The open neighborhood of any vertex in $V_2$ is contained in $V_1$. -/
theorem neighborFinset_subset_hexV1 {m n : ℕ} {u : HexVertex m n} (hu : u ∈ hexV2 m n) :
    (hexGridGraph m n).neighborFinset u ⊆ hexV1 m n := by
  intro v hv
  rcases adj_mem_hexV1_hexV2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with
      ⟨hu1, _⟩ | ⟨_, hv1⟩
  · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu1 hu)
  · exact hv1

/-- The part $V_1$ is an independent set in $H_{1 \times m \times n}$. -/
theorem isIndepSet_hexV1 (m n : ℕ) :
    (hexGridGraph m n).IsIndepSet (hexV1 m n : Set (HexVertex m n)) := by
  intro u hu v hv _ hadj
  exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hv
    (neighborFinset_subset_hexV2 hu ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))

/-- The part $V_2$ is an independent set in $H_{1 \times m \times n}$. -/
theorem isIndepSet_hexV2 (m n : ℕ) :
    (hexGridGraph m n).IsIndepSet (hexV2 m n : Set (HexVertex m n)) := by
  intro u hu v hv _ hadj
  exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
    (neighborFinset_subset_hexV1 hu ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)) hv

/-- Being bipartite, $H_{1 \times m \times n}$ is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_hexGridGraph (m n : ℕ) : (hexGridGraph m n).CliqueFree 3 := by
  intro t ⟨hclique, hcard⟩
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hab_adj : (hexGridGraph m n).Adj a b := hclique (by simp) (by simp) hab
  have hbc_adj : (hexGridGraph m n).Adj b c := hclique (by simp) (by simp) hbc
  have hac_adj : (hexGridGraph m n).Adj a c := hclique (by simp) (by simp) hac
  rcases adj_mem_hexV1_hexV2 hab_adj with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
  · exact isIndepSet_hexV1 m n ha1
      (neighborFinset_subset_hexV1 hb2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hbc_adj))
      hac hac_adj
  · exact isIndepSet_hexV2 m n ha2
      (neighborFinset_subset_hexV2 hb1 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hbc_adj))
      hac hac_adj

/-- Predicate that a subset `S` of vertices of $H_{1 \times m \times n}$ has cardinality $3$ and
connected induced subgraph (equivalently, induces the $3$-vertex path $P_3$). -/
def IsHexInducedP3 (m n : ℕ) (S : Finset (HexVertex m n)) : Prop :=
  S.card = 3 ∧ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).Connected

/-- Decidable instance for `IsHexInducedP3 m n S`. -/
instance instDecidableIsHexInducedP3 (m n : ℕ) (S : Finset (HexVertex m n)) :
    Decidable (IsHexInducedP3 m n S) :=
  decidable_of_iff (S.card = 3 ∧ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).Connected)
    Iff.rfl

/-- Explicit definition of `IsHexInducedP3`. -/
theorem isHexInducedP3_def (m n : ℕ) (S : Finset (HexVertex m n)) :
    IsHexInducedP3 m n S =
      (S.card = 3 ∧ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).Connected) :=
  rfl

/-- Unfolding equivalence for `IsHexInducedP3`. -/
@[simp, grind =]
theorem isHexInducedP3_iff {m n : ℕ} {S : Finset (HexVertex m n)} :
    IsHexInducedP3 m n S ↔
      S.card = 3 ∧ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).Connected :=
  Iff.rfl

private lemma induce_triple_connected_of_midpoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    (G.induce (({a, b, c} : Finset V) : Set V)).Connected := by
  let S : Set V := ({a, b, c} : Finset V)
  let b' : S := ⟨b, by simp [S]⟩
  have hreach_b : ∀ x : S, (G.induce S).Reachable b' x := by
    rintro ⟨x, hx⟩
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact SimpleGraph.Adj.reachable (G := G.induce S) hab.symm
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := G.induce S) hbc
  exact ⟨fun x y ↦ (hreach_b x).symm.trans (hreach_b y)⟩

private lemma exists_midpoint_of_induce_connected_of_cliqueFree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) {S : Finset V}
    (hcard : S.card = 3) (hconn : (G.induce (S : Set V)).Connected) :
    ∃ a b c : V, a ≠ c ∧ S = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  let T : Set V := ({x, y, z} : Finset V)
  have adj_other : ∀ u : T, ∃ w : T, (G.induce T).Adj u w := by
    intro u
    have hne : ∃ v : T, u ≠ v := by
      by_cases hux : u = ⟨x, by simp [T]⟩
      · subst hux
        exact ⟨⟨y, by simp [T]⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩
      · exact ⟨⟨x, by simp [T]⟩, hux⟩
    rcases hne with ⟨v, huv⟩
    exact (hconn.preconnected u v).nonempty_neighborSet_left huv
  have unpack_adj : ∀ u : V, u ∈ T → ∃ w ∈ ({x, y, z} : Finset V), G.Adj u w := by
    intro u hu
    rcases adj_other ⟨u, hu⟩ with ⟨⟨w, hw⟩, hadj⟩
    exact ⟨w, Finset.mem_coe.mp hw, hadj⟩
  have hx_or : G.Adj x y ∨ G.Adj x z := by
    rcases unpack_adj x (by simp [T]) with ⟨w, hw, hadj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact False.elim (G.loopless.irrefl _ hadj)
    · exact Or.inl hadj
    · exact Or.inr hadj
  have hy_or : G.Adj y x ∨ G.Adj y z := by
    rcases unpack_adj y (by simp [T]) with ⟨w, hw, hadj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact False.elim (G.loopless.irrefl _ hadj)
    · exact Or.inr hadj
  have hz_or : G.Adj z x ∨ G.Adj z y := by
    rcases unpack_adj z (by simp [T]) with ⟨w, hw, hadj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
    · exact False.elim (G.loopless.irrefl _ hadj)
  have not_all3 : ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) := fun ⟨h1, h2, h3⟩ ↦
    hcf {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h3, h2⟩)
  by_cases hxy_adj : G.Adj x y
  · rcases hz_or with hzx | hzy
    · refine ⟨y, x, z, hyz, by ext u; simp [or_left_comm], hxy_adj.symm, hzx.symm,
        fun hyz_adj ↦ not_all3 ⟨hxy_adj, hyz_adj, hzx.symm⟩⟩
    · exact ⟨x, y, z, hxz, rfl, hxy_adj, hzy.symm,
        fun hxz_adj ↦ not_all3 ⟨hxy_adj, hzy.symm, hxz_adj⟩⟩
  · exact ⟨x, z, y, hxy, by ext u; simp [or_comm], hx_or.resolve_left hxy_adj,
      (hy_or.resolve_left fun hyx ↦ hxy_adj hyx.symm).symm, hxy_adj⟩

/-- A subset $S$ induces a $P_3$ in $H_{1 \times m \times n}$ iff $S = \{a, b, c\}$ for ordered
endpoints $a < c$ both adjacent to midpoint $b$ and non-adjacent to each other. -/
theorem isHexInducedP3_iff_exists_endpoints {m n : ℕ} {S : Finset (HexVertex m n)} :
    IsHexInducedP3 m n S ↔
      ∃ a b c : HexVertex m n, a < c ∧ S = {a, b, c} ∧
        (hexGridGraph m n).Adj a b ∧ (hexGridGraph m n).Adj b c ∧
        ¬ (hexGridGraph m n).Adj a c := by
  constructor
  · rintro ⟨hcard, hconn⟩
    obtain ⟨a, b, c, hac_ne, rfl, hab, hbc, hnac⟩ :=
      exists_midpoint_of_induce_connected_of_cliqueFree (cliqueFree_three_hexGridGraph m n)
        hcard hconn
    rcases lt_or_gt_of_ne hac_ne with hlt | hgt
    · exact ⟨a, b, c, hlt, rfl, hab, hbc, hnac⟩
    · exact ⟨c, b, a, hgt, by ext u; simp [or_comm, or_left_comm], hbc.symm, hab.symm,
        fun hca ↦ hnac hca.symm⟩
  · rintro ⟨a, b, c, hac, rfl, hab, hbc, _⟩
    exact ⟨Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, ne_of_lt hac, hbc.ne, rfl⟩,
      induce_triple_connected_of_midpoint hab hbc⟩

/-- Any two distinct vertices $a \neq c$ sharing a common neighbor $b$ in $H_{1 \times m \times n}$
form an induced $P_3$ $\{a, b, c\}$. -/
theorem isHexInducedP3_triple_of_adj {m n : ℕ} {a b c : HexVertex m n}
    (hac : a ≠ c) (hab : (hexGridGraph m n).Adj a b) (hbc : (hexGridGraph m n).Adj b c) :
    IsHexInducedP3 m n {a, b, c} := by
  have hnac : ¬ (hexGridGraph m n).Adj a c := fun hac_adj ↦
    cliqueFree_three_hexGridGraph m n {a, b, c}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac_adj, hbc⟩)
  rw [isHexInducedP3_iff_exists_endpoints]
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · exact ⟨a, b, c, hlt, rfl, hab, hbc, hnac⟩
  · exact ⟨c, b, a, hgt, by ext u; simp [or_comm, or_left_comm], hbc.symm, hab.symm,
      fun hca ↦ hnac hca.symm⟩

private lemma triple_swap_12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext w; simp [or_left_comm]

private lemma triple_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext w; simp [or_comm, or_left_comm]

/-- A $3$-element subset $S$ induces a $P_3$ in $H_{1 \times m \times n}$ iff its induced subgraph
contains at least $2$ edges. -/
theorem isHexInducedP3_iff_two_le_card_edges {m n : ℕ} {S : Finset (HexVertex m n)}
    (hS : S.card = 3) :
    IsHexInducedP3 m n S ↔
      2 ≤ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).edgeFinset.card := by
  constructor
  · intro hp3
    rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, b, c, hac, rfl, hab, hbc, _⟩
    let T : Set (HexVertex m n) := ({a, b, c} : Finset (HexVertex m n))
    let a' : T := ⟨a, by simp [T]⟩
    let b' : T := ⟨b, by simp [T]⟩
    let c' : T := ⟨c, by simp [T]⟩
    have he1 : s(a', b') ∈ ((hexGridGraph m n).induce T).edgeFinset := by
      simpa [SimpleGraph.mem_edgeFinset] using hab
    have he2 : s(b', c') ∈ ((hexGridGraph m n).induce T).edgeFinset := by
      simpa [SimpleGraph.mem_edgeFinset] using hbc
    have hne : s(a', b') ≠ s(b', c') := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hab_eq, _⟩ | ⟨hac_eq, _⟩
      · exact hab.ne (congrArg Subtype.val hab_eq)
      · exact (ne_of_lt hac) (congrArg Subtype.val hac_eq)
    have hsub : ({s(a', b'), s(b', c')} : Finset (Sym2 T)) ⊆
        ((hexGridGraph m n).induce T).edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact he1
      · exact Finset.mem_singleton.mp he' ▸ he2
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
  · intro hle
    have hgt : 1 < ((hexGridGraph m n).induce (S : Set (HexVertex m n))).edgeFinset.card :=
      by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    rcases Finset.card_eq_three.mp hS with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    let T : Set (HexVertex m n) := ({x, y, z} : Finset (HexVertex m n))
    let x' : T := ⟨x, by simp [T]⟩
    let y' : T := ⟨y, by simp [T]⟩
    let z' : T := ⟨z, by simp [T]⟩
    have hmem_pair : ∀ e ∈ ((hexGridGraph m n).induce T).edgeFinset,
        e = s(x', y') ∨ e = s(y', z') ∨ e = s(x', z') := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have huv : u ≠ v := he.ne
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl Sym2.eq_swap
        · exact False.elim (huv rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact False.elim (huv rfl)
    have hadj_of_mem : ∀ u v : T, s(u, v) ∈ ((hexGridGraph m n).induce T).edgeFinset →
        (hexGridGraph m n).Adj u.1 v.1 := fun u v hm ↦ by
      simpa [SimpleGraph.mem_edgeFinset] using hm
    rcases hmem_pair e₁ he₁ with rfl | rfl | rfl <;>
      rcases hmem_pair e₂ he₂ with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact isHexInducedP3_triple_of_adj hxz (hadj_of_mem x' y' he₁) (hadj_of_mem y' z' he₂)
    · rw [triple_swap_12]
      exact isHexInducedP3_triple_of_adj hyz (hadj_of_mem x' y' he₁).symm (hadj_of_mem x' z' he₂)
    · exact isHexInducedP3_triple_of_adj hxz (hadj_of_mem x' y' he₂) (hadj_of_mem y' z' he₁)
    · exact False.elim (hne rfl)
    · rw [triple_rot]
      exact isHexInducedP3_triple_of_adj hxy.symm (hadj_of_mem y' z' he₁)
        (hadj_of_mem x' z' he₂).symm
    · rw [triple_swap_12]
      exact isHexInducedP3_triple_of_adj hyz (hadj_of_mem x' y' he₂).symm (hadj_of_mem x' z' he₁)
    · rw [triple_rot]
      exact isHexInducedP3_triple_of_adj hxy.symm (hadj_of_mem y' z' he₂)
        (hadj_of_mem x' z' he₁).symm
    · exact False.elim (hne rfl)

/-- Endpoint bipartition and vertex ordering on an induced $P_3$ $\{a, b, c\}$ with ordered
endpoints $a < c$ adjacent to midpoint $b$: exclusively either $a, c \in V_1$, $b \in V_2$, and
$a < c < b$, or $a, c \in V_2$, $b \in V_1$, and $b < a < c$. -/
theorem inducedP3_endpoints_bipartition {m n : ℕ} {a b c : HexVertex m n}
    (hac : a < c) (hab : (hexGridGraph m n).Adj a b) (hbc : (hexGridGraph m n).Adj b c) :
    (a ∈ hexV1 m n ∧ c ∈ hexV1 m n ∧ b ∈ hexV2 m n ∧ a < c ∧ c < b) ∨
      (a ∈ hexV2 m n ∧ c ∈ hexV2 m n ∧ b ∈ hexV1 m n ∧ b < a ∧ a < c) := by
  rcases adj_mem_hexV1_hexV2 hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
  · have hc1 := neighborFinset_subset_hexV1 hb2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hbc)
    exact Or.inl ⟨ha1, hc1, hb2, hac, lt_of_mem_hexV1_of_mem_hexV2 hc1 hb2⟩
  · have hc2 := neighborFinset_subset_hexV2 hb1 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hbc)
    exact Or.inr ⟨ha2, hc2, hb1, lt_of_mem_hexV1_of_mem_hexV2 hb1 ha2, hac⟩

/-- Mutual exclusivity of the two endpoint-bipartition cases for an induced $P_3$. -/
theorem not_both_inducedP3_bipartition {m n : ℕ} {a b c : HexVertex m n} :
    ¬ ((a ∈ hexV1 m n ∧ c ∈ hexV1 m n ∧ b ∈ hexV2 m n) ∧
        (a ∈ hexV2 m n ∧ c ∈ hexV2 m n ∧ b ∈ hexV1 m n)) := by
  rintro ⟨⟨ha1, _, _⟩, ⟨ha2, _, _⟩⟩
  exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 ha2

private lemma not_mem_hexE1Indices_of_between {m n i : ℕ}
    (hlo : m + 1 ≤ i) (hhi : i ≤ n + n * m) : i ∉ hexE1Indices m n := by
  rw [mem_hexE1Indices_iff]; omega

private lemma no_four_cycle_hexDirAdj {m n u₁ u₂ v₁ v₂ : ℕ}
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (h11 : hexDirAdj m n u₁ v₁) (h12 : hexDirAdj m n u₁ v₂)
    (h21 : hexDirAdj m n u₂ v₁) (h22 : hexDirAdj m n u₂ v₂) : False := by
  have hnm : n * m = m * n := Nat.mul_comm n m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdir0 : ∀ x y, hexDirAdj 0 n x y → y = x + n ∨ y = x + n + 1 := by
      intro x y hxy
      rcases hxy with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
      · rw [mem_hexE1Indices_iff] at hx; omega
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact False.elim (by have := bounds_of_mem_hexE4Indices hx; omega)
    rcases hdir0 u₁ v₂ h12 with hv2 | hv2 <;> rcases hdir0 u₂ v₁ h21 with hv1 | hv1 <;> omega
  · rcases h22 with ⟨hu2_e1, hv2_eq⟩ | ⟨_, hv2_eq⟩ | ⟨_, hv2_eq⟩ | ⟨_, hv2_eq⟩
    · rcases h21 with ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩
      · omega
      · rcases h12 with ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨hu1_e4, hv2_u1⟩
        · omega
        · omega
        · rcases h11 with ⟨hu1_e1, hv1_u1⟩ | ⟨_, hv1_u1⟩ | ⟨_, hv1_u1⟩ | ⟨_, hv1_u1⟩
          · have hm1 : m = 1 := by omega
            subst hm1; rw [mem_hexE1Indices_iff] at hu1_e1 hu2_e1; omega
          · omega
          · omega
          · omega
        · have hb4 := bounds_of_mem_hexE4Indices hu1_e4
          exact not_mem_hexE1Indices_of_between (by omega) (by omega) hu2_e1
      · omega
      · omega
    · rcases h21 with ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ <;> omega
    · rcases h12 with ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨hu1_e4, hv2_u1⟩
      · omega
      · omega
      · omega
      · have hb4 := bounds_of_mem_hexE4Indices hu1_e4
        rcases h21 with ⟨hu2_e1, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩ | ⟨_, hv1_eq⟩
        · exact not_mem_hexE1Indices_of_between (by omega) (by omega) hu2_e1
        · rcases h11 with ⟨hu1_e1, hv1_u1⟩ | ⟨_, hv1_u1⟩ | ⟨_, hv1_u1⟩ | ⟨_, hv1_u1⟩
          · exact not_mem_hexE1Indices_of_between hb4.2.2.1 (by omega) hu1_e1
          · omega
          · omega
          · omega
        · omega
        · omega
    · rcases h12 with ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ | ⟨_, hv2_u1⟩ <;> omega

/-- $C_4$-freeness of $H_{1 \times m \times n}$: any two distinct vertices have at most one common
neighbor. -/
theorem card_common_neighbors_le_one {m n : ℕ} {a c : HexVertex m n} (hac : a ≠ c) :
    ((hexGridGraph m n).neighborFinset a ∩ (hexGridGraph m n).neighborFinset c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro b₁ hb₁ b₂ hb₂
  by_contra hb_ne
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hb₁ hb₂
  rcases adj_mem_hexV1_hexV2 hb₁.1 with ⟨ha1, hb1_2⟩ | ⟨ha2, hb1_1⟩
  · have hc1 := neighborFinset_subset_hexV1 hb1_2
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hb₁.2.symm)
    have hb2_2 := neighborFinset_subset_hexV2 ha1 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hb₂.1)
    have da1 := (adj_iff_hexDirAdj_of_mem ha1 hb1_2).mp hb₁.1
    have dc1 := (adj_iff_hexDirAdj_of_mem hc1 hb1_2).mp hb₁.2
    have da2 := (adj_iff_hexDirAdj_of_mem ha1 hb2_2).mp hb₂.1
    have dc2 := (adj_iff_hexDirAdj_of_mem hc1 hb2_2).mp hb₂.2
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hac) with hlt_u | hgt_u <;>
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hb_ne) with hlt_v | hgt_v
    · exact no_four_cycle_hexDirAdj hlt_u hlt_v da1 da2 dc1 dc2
    · exact no_four_cycle_hexDirAdj hlt_u hgt_v da2 da1 dc2 dc1
    · exact no_four_cycle_hexDirAdj hgt_u hlt_v dc1 dc2 da1 da2
    · exact no_four_cycle_hexDirAdj hgt_u hgt_v dc2 dc1 da2 da1
  · have hc2 := neighborFinset_subset_hexV2 hb1_1
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hb₁.2.symm)
    have hb2_1 := neighborFinset_subset_hexV1 ha2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hb₂.1)
    have d1a := (adj_iff_hexDirAdj_of_mem hb1_1 ha2).mp hb₁.1.symm
    have d1c := (adj_iff_hexDirAdj_of_mem hb1_1 hc2).mp hb₁.2.symm
    have d2a := (adj_iff_hexDirAdj_of_mem hb2_1 ha2).mp hb₂.1.symm
    have d2c := (adj_iff_hexDirAdj_of_mem hb2_1 hc2).mp hb₂.2.symm
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hb_ne) with hlt_u | hgt_u <;>
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hac) with hlt_v | hgt_v
    · exact no_four_cycle_hexDirAdj hlt_u hlt_v d1a d1c d2a d2c
    · exact no_four_cycle_hexDirAdj hlt_u hgt_v d1c d1a d2c d2a
    · exact no_four_cycle_hexDirAdj hgt_u hlt_v d2a d2c d1a d1c
    · exact no_four_cycle_hexDirAdj hgt_u hgt_v d2c d2a d1c d1a

/-- Unique midpoint property of induced $P_3$ subgraphs in $H_{1 \times m \times n}$: if $a \neq c$
are both adjacent to $b_1$ and both adjacent to $b_2$, then $b_1 = b_2$. -/
theorem inducedP3_midpoint_unique {m n : ℕ} {a b₁ b₂ c : HexVertex m n}
    (hac : a ≠ c)
    (hab₁ : (hexGridGraph m n).Adj a b₁) (hbc₁ : (hexGridGraph m n).Adj b₁ c)
    (hab₂ : (hexGridGraph m n).Adj a b₂) (hbc₂ : (hexGridGraph m n).Adj b₂ c) :
    b₁ = b₂ := by
  have hcard := Finset.card_le_one.mp (card_common_neighbors_le_one hac)
  exact hcard b₁ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hab₁,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc₁.symm⟩)
    b₂ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hab₂,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc₂.symm⟩)

/-- Every subset $Q$ of at least $4$ vertices in $H_{1 \times m \times n}$ contains a $3$-element
subset $S \subseteq Q$ that does not induce a $P_3$ (i.e., is disconnected). -/
theorem exists_subset_card_three_not_isHexInducedP3 {m n : ℕ} {Q : Finset (HexVertex m n)}
    (hQ : 4 ≤ Q.card) :
    ∃ S ⊆ Q, S.card = 3 ∧ ¬ IsHexInducedP3 m n S := by
  obtain ⟨F, hFQ, hF4⟩ := Finset.exists_subset_card_eq hQ
  let F₁ := F ∩ hexV1 m n
  let F₂ := F ∩ hexV2 m n
  have hF_union : F₁ ∪ F₂ = F := by
    rw [← Finset.inter_union_distrib_left, hexV1_union_hexV2, Finset.inter_univ]
  have hF_disj : Disjoint F₁ F₂ :=
    Finset.disjoint_of_subset_right Finset.inter_subset_right
      (Finset.disjoint_of_subset_left Finset.inter_subset_right (disjoint_hexV1_hexV2 m n))
  have hcard_sum : F₁.card + F₂.card = 4 := by
    rw [← Finset.card_union_of_disjoint hF_disj, hF_union, hF4]
  have not_p3_of_indep : ∀ T : Finset (HexVertex m n), T.card = 3 →
      (hexGridGraph m n).IsIndepSet (T : Set (HexVertex m n)) → ¬ IsHexInducedP3 m n T := by
    intro T _ hind hp3
    rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, b, _, _, rfl, hab, _, _⟩
    exact hind (by simp) (by simp) hab.ne hab
  by_cases h1 : 3 ≤ F₁.card
  · obtain ⟨S, hSF₁, hS3⟩ := Finset.exists_subset_card_eq h1
    exact ⟨S, (hSF₁.trans Finset.inter_subset_left).trans hFQ, hS3, not_p3_of_indep S hS3
      ((isIndepSet_hexV1 m n).mono (Finset.coe_subset.mpr (hSF₁.trans Finset.inter_subset_right)))⟩
  · by_cases h2 : 3 ≤ F₂.card
    · obtain ⟨S, hSF₂, hS3⟩ := Finset.exists_subset_card_eq h2
      exact ⟨S, (hSF₂.trans Finset.inter_subset_left).trans hFQ, hS3, not_p3_of_indep S hS3
        ((isIndepSet_hexV2 m n).mono
          (Finset.coe_subset.mpr (hSF₂.trans Finset.inter_subset_right)))⟩
    · rcases Finset.card_eq_two.mp (by omega : F₁.card = 2) with ⟨u₁, u₂, hu_ne, hF1_def⟩
      rcases Finset.card_eq_two.mp (by omega : F₂.card = 2) with ⟨v₁, v₂, hv_ne, hF2_def⟩
      have hu1_mem : u₁ ∈ F₁ := by simp [hF1_def]
      have hu2_mem : u₂ ∈ F₁ := by simp [hF1_def]
      have hv1_mem : v₁ ∈ F₂ := by simp [hF2_def]
      have hv2_mem : v₂ ∈ F₂ := by simp [hF2_def]
      have hu1_v1 : u₁ ∈ hexV1 m n := (Finset.mem_inter.mp hu1_mem).2
      have hu2_v1 : u₂ ∈ hexV1 m n := (Finset.mem_inter.mp hu2_mem).2
      have not_all4 : ¬ ((hexGridGraph m n).Adj u₁ v₁ ∧ (hexGridGraph m n).Adj u₂ v₁ ∧
          (hexGridGraph m n).Adj u₁ v₂ ∧ (hexGridGraph m n).Adj u₂ v₂) := fun ⟨h11, h21, h12, h22⟩ ↦
        hv_ne (inducedP3_midpoint_unique hu_ne h11 h21.symm h12 h22.symm)
      have mk_non_p3 : ∀ v : HexVertex m n, v ∈ F₂ →
          ¬ ((hexGridGraph m n).Adj u₁ v ∧ (hexGridGraph m n).Adj u₂ v) →
          ∃ S ⊆ Q, S.card = 3 ∧ ¬ IsHexInducedP3 m n S := by
        intro v hvF2 hnot_both
        have hv_in_v2 : v ∈ hexV2 m n := (Finset.mem_inter.mp hvF2).2
        have hu1v : u₁ ≠ v := ne_of_lt (lt_of_mem_hexV1_of_mem_hexV2 hu1_v1 hv_in_v2)
        have hu2v : u₂ ≠ v := ne_of_lt (lt_of_mem_hexV1_of_mem_hexV2 hu2_v1 hv_in_v2)
        refine ⟨{u₁, u₂, v}, ?_, Finset.card_eq_three.mpr ⟨u₁, u₂, v, hu_ne, hu1v, hu2v, rfl⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hFQ (Finset.mem_inter.mp hu1_mem).1
          · exact hFQ (Finset.mem_inter.mp hu2_mem).1
          · exact hFQ (Finset.mem_inter.mp hvF2).1
        · intro hp3
          rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, b, c, hac, hS_eq, hab, hbc, _⟩
          have hb_mem : b ∈ ({u₁, u₂, v} : Finset (HexVertex m n)) := hS_eq ▸ by simp
          have ha_mem : a ∈ ({u₁, u₂, v} : Finset (HexVertex m n)) := hS_eq ▸ by simp
          have hc_mem : c ∈ ({u₁, u₂, v} : Finset (HexVertex m n)) := hS_eq ▸ by simp
          rcases inducedP3_endpoints_bipartition hac hab hbc with
              ⟨ha1, hc1, hb2, _, _⟩ | ⟨ha2, hc2, _, _, _⟩
          · have hb_eq : b = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
              rcases hb_mem with rfl | rfl | rfl
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu1_v1 hb2)
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu2_v1 hb2)
              · rfl
            subst hb_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hc_mem
            rcases ha_mem with rfl | rfl | rfl <;> rcases hc_mem with rfl | rfl | rfl
            · exact lt_irrefl _ hac
            · exact hnot_both ⟨hab, hbc.symm⟩
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hc1 hv_in_v2)
            · exact hnot_both ⟨hbc.symm, hab⟩
            · exact lt_irrefl _ hac
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hc1 hv_in_v2)
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hv_in_v2)
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hv_in_v2)
            · exact lt_irrefl _ hac
          · have ha_eq : a = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
              rcases ha_mem with rfl | rfl | rfl
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu1_v1 ha2)
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu2_v1 ha2)
              · rfl
            have hc_eq : c = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl | rfl
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu1_v1 hc2)
              · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hu2_v1 hc2)
              · rfl
            exact (ne_of_lt hac) (ha_eq.trans hc_eq.symm)
      by_cases hb1 : (hexGridGraph m n).Adj u₁ v₁ ∧ (hexGridGraph m n).Adj u₂ v₁
      · exact mk_non_p3 v₂ hv2_mem (fun hb2 ↦ not_all4 ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩)
      · exact mk_non_p3 v₁ hv1_mem hb1

/-! ### Section 2: Vertex Degrees and Induced-$P_3$ Enumeration ($\delta_{m,n}$) -/

/-- General $P_3$-counting identity for any finite triangle-free simple graph: the number of
$3$-vertex subsets whose induced subgraph is connected equals $\sum_v \binom{\deg(v)}{2}$. -/
theorem card_inducedP3_eq_sum_choose_two_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidablePred fun S : Finset V ↦
      S.card = 3 ∧ (G.induce (S : Set V)).Connected]
    (hcf : G.CliqueFree 3) :
    ((Finset.univ.powersetCard 3).filter (fun S : Finset V ↦
      S.card = 3 ∧ (G.induce (S : Set V)).Connected)).card =
      ∑ v : V, (G.degree v).choose 2 := by
  classical
  let T := (Finset.univ : Finset V).sigma (fun v ↦ (G.neighborFinset v).powersetCard 2)
  have hT_card : T.card = ∑ v : V, (G.degree v).choose 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hT_card]
  symm
  refine Finset.card_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_
  · rintro ⟨v, pair⟩ hp
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
    rcases hp with ⟨hsub, hcard2⟩
    have hv_not : v ∉ pair := fun hvm ↦
      G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub hvm))
    have hcard3 : (insert v pair).card = 3 := by
      rw [Finset.card_insert_of_notMem hv_not, hcard2]
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hcard3⟩, hcard3, ?_⟩
    rcases Finset.card_eq_two.mp hcard2 with ⟨u, w, _, rfl⟩
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))
    rw [show (insert v ({u, w} : Finset V) : Finset V) = {u, v, w} by ext z; simp [or_left_comm]]
    exact induce_triple_connected_of_midpoint hvu.symm hvw
  · rintro ⟨v₁, pair₁⟩ hp₁ ⟨v₂, pair₂⟩ hp₂ hins
    dsimp only at hins
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp₁ hp₂
    have hv1_not : v₁ ∉ pair₁ := fun hvm ↦
      G.loopless.irrefl v₁ ((SimpleGraph.mem_neighborFinset _ _ _).mp (hp₁.1 hvm))
    have hv2_not : v₂ ∉ pair₂ := fun hvm ↦
      G.loopless.irrefl v₂ ((SimpleGraph.mem_neighborFinset _ _ _).mp (hp₂.1 hvm))
    have hv_eq : v₁ = v₂ := by
      by_contra hv_ne
      have hv2_mem : v₂ ∈ insert v₁ pair₁ := by rw [hins]; exact Finset.mem_insert_self v₂ pair₂
      have hv2_in : v₂ ∈ pair₁ :=
        (Finset.mem_insert.mp hv2_mem).resolve_left (Ne.symm hv_ne)
      have hadj12 : G.Adj v₁ v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hp₁.1 hv2_in)
      rcases Finset.card_eq_two.mp hp₁.2 with ⟨u, w, huw, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_in
      rcases hv2_in with rfl | rfl
      · have hw_p2 : w ∈ pair₂ := by
          have : w ∈ insert v₁ ({v₂, w} : Finset V) := by simp
          rw [hins] at this
          exact (Finset.mem_insert.mp this).resolve_left huw.symm
        exact hcf {v₁, v₂, w} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hadj12, (SimpleGraph.mem_neighborFinset _ _ _).mp (hp₁.1 (by simp)),
           (SimpleGraph.mem_neighborFinset _ _ _).mp (hp₂.1 hw_p2)⟩)
      · have hu_p2 : u ∈ pair₂ := by
          have : u ∈ insert v₁ ({u, v₂} : Finset V) := by simp
          rw [hins] at this
          exact (Finset.mem_insert.mp this).resolve_left huw
        exact hcf {v₁, v₂, u} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hadj12, (SimpleGraph.mem_neighborFinset _ _ _).mp (hp₁.1 (by simp)),
           (SimpleGraph.mem_neighborFinset _ _ _).mp (hp₂.1 hu_p2)⟩)
    subst hv_eq
    have hp_eq : pair₁ = pair₂ := by
      simpa [Finset.erase_insert hv1_not, Finset.erase_insert hv2_not] using
        congrArg (fun s ↦ Finset.erase s v₁) hins
    subst hp_eq
    rfl
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨a, b, c, hac, rfl, hab, hbc, _⟩ :=
      exists_midpoint_of_induce_connected_of_cliqueFree hcf hS.2.1 hS.2.2
    refine ⟨⟨b, {a, c}⟩, ?_, by ext x; simp [or_left_comm]⟩
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, Finset.card_pair hac⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm
    · have hxc : x = c := Finset.mem_singleton.mp hx'
      subst hxc
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc

private lemma image_val_neighborFinset_of_mem_hexV1 {m n : ℕ} {u : HexVertex m n}
    (hu : u ∈ hexV1 m n) :
    ((hexGridGraph m n).neighborFinset u).image Subtype.val =
      (Finset.Icc 1 (hexVertexCount m n)).filter (hexDirAdj m n u.1) := by
  ext j
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨v, hadj, hval⟩ ↦ hval ▸ ⟨⟨one_le_val v, val_le_hexVertexCount v⟩,
    (adj_iff_hexDirAdj_of_mem hu
      (neighborFinset_subset_hexV2 hu ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))).mp hadj⟩,
    fun ⟨⟨h1, h2⟩, hdir⟩ ↦ ⟨mkHexVertex j h1 h2, Or.inl hdir, rfl⟩⟩

private lemma image_val_neighborFinset_of_mem_hexV2 {m n : ℕ} {v : HexVertex m n}
    (hv : v ∈ hexV2 m n) :
    ((hexGridGraph m n).neighborFinset v).image Subtype.val =
      (Finset.Icc 1 (hexVertexCount m n)).filter (fun i ↦ hexDirAdj m n i v.1) := by
  ext i
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨u, hadj, hval⟩ ↦ hval ▸ ⟨⟨one_le_val u, val_le_hexVertexCount u⟩,
    (adj_iff_hexDirAdj_of_mem
      (neighborFinset_subset_hexV1 hv ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)) hv).mp
      hadj.symm⟩,
    fun ⟨⟨h1, h2⟩, hdir⟩ ↦ ⟨mkHexVertex i h1 h2, Or.inr hdir, rfl⟩⟩

/-- Every vertex of $H_{1 \times m \times n}$ ($m, n \ge 1$) has degree at least $2$. -/
theorem two_le_degree_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (v : HexVertex m n) :
    2 ≤ (hexGridGraph m n).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  have hnm : n * m = m * n := Nat.mul_comm n m
  let H := m + n + m * n
  have pair_le : ∀ {s : Finset ℕ} (a b : ℕ), a ≠ b → a ∈ s → b ∈ s → 2 ≤ s.card := by
    intro s a b hab ha hb
    have hsub : ({a, b} : Finset ℕ) ⊆ s := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · exact Finset.mem_singleton.mp hx' ▸ hb
    exact Finset.card_pair hab ▸ Finset.card_le_card hsub
  rcases mem_hexV1_or_mem_hexV2 v with hv1 | hv2
  · rw [image_val_neighborFinset_of_mem_hexV1 hv1]
    have hi_le : v.1 ≤ H := mem_hexV1_iff.mp hv1
    have hi_lo : 1 ≤ v.1 := one_le_val v
    have mem_of_dir : ∀ j, hexDirAdj m n v.1 j →
        j ∈ (Finset.Icc 1 (hexVertexCount m n)).filter (hexDirAdj m n v.1) := fun j hj ↦ by
      have hb := bounds_of_hexDirAdj hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb.2.2.2⟩, hj⟩
    by_cases h_le_m : v.1 ≤ m
    · exact pair_le (v.1 + H) (v.1 + (H + 1)) (by omega)
        (mem_of_dir _ (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inl ⟨hi_lo, h_le_m⟩), rfl⟩))
        (mem_of_dir _ (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨hi_lo, by omega⟩, rfl⟩))))
    · by_cases h_lt_H : v.1 ≤ H - 1
      · exact pair_le (v.1 + (n + n * m)) (v.1 + (H + 1)) (by omega)
          (mem_of_dir _ (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)))
          (mem_of_dir _
            (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨hi_lo, by omega⟩, rfl⟩))))
      · exact pair_le (v.1 + H) (v.1 + (n + n * m)) (by omega)
          (mem_of_dir _ (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), rfl⟩))
          (mem_of_dir _ (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)))
  · rw [image_val_neighborFinset_of_mem_hexV2 hv2]
    have hj_lo : H + 1 ≤ v.1 := mem_hexV2_iff.mp hv2
    have hj_hi : v.1 ≤ 2 * H := by
      calc v.1 ≤ hexVertexCount m n := val_le_hexVertexCount v
        _ = 2 * H := hexVertexCount_eq_two_mul_hexHalfCount m n
    have mem_of_dir : ∀ i, hexDirAdj m n i v.1 →
        i ∈ (Finset.Icc 1 (hexVertexCount m n)).filter (fun i ↦ hexDirAdj m n i v.1) :=
      fun i hi ↦ by
        have hb := bounds_of_hexDirAdj hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hb.1, by rw [hexVertexCount_eq_two_mul_hexHalfCount]; omega⟩, hi⟩
    by_cases hj_first : v.1 = H + 1
    · exact pair_le 1 (m + 1) (by omega)
        (mem_of_dir _ (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inl ⟨le_rfl, hm⟩), by omega⟩))
        (mem_of_dir _ (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩)))
    · have hi3 := mem_of_dir (v.1 - H - 1)
        (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)))
      by_cases hj_mid : v.1 ≤ 2 * H - m
      · exact pair_le (v.1 - H - 1) (v.1 - (n + n * m)) (by omega) hi3
          (mem_of_dir _
            (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)))
      · exact pair_le (v.1 - H - 1) (v.1 - H) (by omega) hi3
          (mem_of_dir _ (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), by omega⟩))

/-- Every vertex of $H_{1 \times m \times n}$ has degree at most $3$. -/
theorem degree_hexGridGraph_le_three {m n : ℕ} (v : HexVertex m n) :
    (hexGridGraph m n).degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  let H := m + n + m * n
  have card_triple_le : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card ≤ 3 := fun a b c ↦
    (Finset.card_insert_le a {b, c}).trans (Nat.add_le_add_right Finset.card_le_two 1)
  rcases mem_hexV1_or_mem_hexV2 v with hv1 | hv2
  · rw [image_val_neighborFinset_of_mem_hexV1 hv1]
    by_cases hp4 : v.1 ∈ hexE4Indices m n
    · have hb4 := bounds_of_mem_hexE4Indices hp4
      have hnp1 : v.1 ∉ hexE1Indices m n := not_mem_hexE1Indices_of_between hb4.2.2.1 (by omega)
      have hsub : (Finset.Icc 1 (hexVertexCount m n)).filter (hexDirAdj m n v.1) ⊆
          {v.1 + (n + n * m), v.1 + (H + 1), v.1 + (H + 2)} := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨he1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact False.elim (hnp1 he1)
        · simp
        · simp [H]
        · simp [H]
      exact (Finset.card_le_card hsub).trans (card_triple_le _ _ _)
    · have hsub : (Finset.Icc 1 (hexVertexCount m n)).filter (hexDirAdj m n v.1) ⊆
          {v.1 + H, v.1 + (n + n * m), v.1 + (H + 1)} := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨he4, _⟩
        · simp [H]
        · simp
        · simp [H]
        · exact False.elim (hp4 he4)
      exact (Finset.card_le_card hsub).trans (card_triple_le _ _ _)
  · rw [image_val_neighborFinset_of_mem_hexV2 hv2]
    by_cases hq4 : H + 2 ≤ v.1 ∧ v.1 - (H + 2) ∈ hexE4Indices m n
    · have hb4 := bounds_of_mem_hexE4Indices hq4.2
      have hnq1 : v.1 - H ∉ hexE1Indices m n :=
        not_mem_hexE1Indices_of_between (by omega) (by omega)
      have hsub : (Finset.Icc 1 (hexVertexCount m n)).filter (fun i ↦ hexDirAdj m n i v.1) ⊆
          {v.1 - (n + n * m), v.1 - (H + 1), v.1 - (H + 2)} := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨he1, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩
        · exact False.elim (hnq1 ((show i = v.1 - H by omega) ▸ he1))
        · simp [show i = v.1 - (n + n * m) by omega]
        · simp [show i = v.1 - (H + 1) by omega]
        · simp [show i = v.1 - (H + 2) by omega]
      exact (Finset.card_le_card hsub).trans (card_triple_le _ _ _)
    · have hsub : (Finset.Icc 1 (hexVertexCount m n)).filter (fun i ↦ hexDirAdj m n i v.1) ⊆
          {v.1 - H, v.1 - (n + n * m), v.1 - (H + 1)} := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨he4, hj⟩
        · simp [show i = v.1 - H by omega]
        · simp [show i = v.1 - (n + n * m) by omega]
        · simp [show i = v.1 - (H + 1) by omega]
        · exact False.elim (hq4 ⟨by omega, (show i = v.1 - (H + 2) by omega) ▸ he4⟩)
      exact (Finset.card_le_card hsub).trans (card_triple_le _ _ _)

/-- Every vertex of $H_{1 \times m \times n}$ ($m, n \ge 1$) has degree $2$ or $3$. -/
theorem degree_hexGridGraph_eq_two_or_three {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v : HexVertex m n) :
    (hexGridGraph m n).degree v = 2 ∨ (hexGridGraph m n).degree v = 3 := by
  have := two_le_degree_hexGridGraph hm hn v
  have := degree_hexGridGraph_le_three v
  omega

/-- Explicit characterization of interior (degree-$3$) vertices in $V_1$ for $n \ge 1$. -/
theorem degree_eq_three_iff_of_mem_hexV1 {m n : ℕ} (hn : 1 ≤ n)
    {u : HexVertex m n} (hu : u ∈ hexV1 m n) :
    (hexGridGraph m n).degree u = 3 ↔
      u.1 ∈ hexE4Indices m n ∨ (1 + n + n * m ≤ u.1 ∧ u.1 ≤ m + n + n * m - 1) := by
  have hhi3 := degree_hexGridGraph_le_three u
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective,
    image_val_neighborFinset_of_mem_hexV1 hu] at hhi3 ⊢
  let H := m + n + m * n
  have hnm : n * m = m * n := Nat.mul_comm n m
  have hi_lo : 1 ≤ u.1 := one_le_val u
  have hi_hi : u.1 ≤ H := mem_hexV1_iff.mp hu
  set N := (Finset.Icc 1 (hexVertexCount m n)).filter (hexDirAdj m n u.1)
  have mem_of_dir : ∀ j, hexDirAdj m n u.1 j → j ∈ N := fun j hj ↦ by
    have hb := bounds_of_hexDirAdj hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb.2.2.2⟩, hj⟩
  constructor
  · intro hcard3
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne4, hnot_tail⟩
    have hle2 : N.card ≤ 2 := by
      by_cases h_le_m : u.1 ≤ m
      · refine (Finset.card_le_card (s := N) (t := {u.1 + H, u.1 + (H + 1)}) ?_).trans
          Finset.card_le_two
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, rfl⟩ | ⟨he2, _⟩ | ⟨_, rfl⟩ | ⟨he4, _⟩
        · simp [H]
        · rw [mem_hexE2Indices_iff] at he2; omega
        · simp [H]
        · exact False.elim (hne4 he4)
      · by_cases h_eq_H : u.1 = H
        · refine (Finset.card_le_card (s := N) (t := {u.1 + H, u.1 + (n + n * m)}) ?_).trans
            Finset.card_le_two
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨he3, _⟩ | ⟨he4, _⟩
          · simp [H]
          · simp
          · rw [mem_hexE3Indices_iff] at he3; omega
          · exact False.elim (hne4 he4)
        · have hne1 : u.1 ∉ hexE1Indices m n :=
            not_mem_hexE1Indices_of_between (by omega) (by omega)
          refine (Finset.card_le_card (s := N) (t := {u.1 + (n + n * m), u.1 + (H + 1)}) ?_).trans
            Finset.card_le_two
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨he1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨he4, _⟩
          · exact False.elim (hne1 he1)
          · simp
          · simp [H]
          · exact False.elim (hne4 he4)
    omega
  · intro hor
    have triple_le : ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c → a ∈ N → b ∈ N → c ∈ N → 3 ≤ N.card := by
      intro a b c hab hac hbc ha hb hc
      have hsub : ({a, b, c} : Finset ℕ) ⊆ N := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩) ▸ Finset.card_le_card hsub
    rcases hor with he4 | ⟨ht_lo, ht_hi⟩
    · have hb4 := bounds_of_mem_hexE4Indices he4
      have hlo3 := triple_le (u.1 + (n + n * m)) (u.1 + (H + 1)) (u.1 + (H + 2))
        (by omega) (by omega) (by omega)
        (mem_of_dir _ (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨hb4.2.2.1, by omega⟩, rfl⟩)))
        (mem_of_dir _ (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨hi_lo, by omega⟩, rfl⟩))))
        (mem_of_dir _ (Or.inr (Or.inr (Or.inr ⟨he4, rfl⟩))))
      omega
    · have := Nat.le_mul_of_pos_left m hn
      have hlo3 := triple_le (u.1 + H) (u.1 + (n + n * m)) (u.1 + (H + 1))
        (by omega) (by omega) (by omega)
        (mem_of_dir _ (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨ht_lo, by omega⟩), rfl⟩))
        (mem_of_dir _ (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)))
        (mem_of_dir _ (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨hi_lo, by omega⟩, rfl⟩))))
      omega

private lemma degree_partition_counts {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 2)).card =
      2 * m + 2 * n + 2 ∧
    (Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 3)).card =
      2 * m * n - 2 := by
  let D₂ := Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 2)
  let D₃ := Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 3)
  have hdisj : Disjoint D₂ D₃ := by
    rw [Finset.disjoint_left]; intro v hv2 hv3
    simp only [D₂, D₃, Finset.mem_filter] at hv2 hv3; omega
  have hunion : D₂ ∪ D₃ = Finset.univ := by
    ext v; simp [D₂, D₃, degree_hexGridGraph_eq_two_or_three hm hn v]
  have hsum_v : D₂.card + D₃.card = 2 * m + 2 * n + 2 * (m * n) := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, card_hexVertex,
      hexVertexCount_def, Nat.mul_assoc 2 m n] at h
    exact h
  have hsum_deg : 2 * D₂.card + 3 * D₃.card = 2 * (3 * (m * n) + 2 * m + 2 * n - 1) := by
    have hshake := (hexGridGraph m n).sum_degrees_eq_twice_card_edges
    rw [card_edgeFinset_hexGridGraph hm hn, ← hunion, Finset.sum_union hdisj,
      Nat.mul_assoc 3 m n] at hshake
    have hs2 : ∑ v ∈ D₂, (hexGridGraph m n).degree v = 2 * D₂.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
        smul_eq_mul, Nat.mul_comm]
    have hs3 : ∑ v ∈ D₃, (hexGridGraph m n).degree v = 3 * D₃.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
        smul_eq_mul, Nat.mul_comm]
    rwa [hs2, hs3] at hshake
  have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
  change D₂.card = 2 * m + 2 * n + 2 ∧ D₃.card = 2 * m * n - 2
  rw [Nat.mul_assoc 2 m n]
  omega

/-- For $m, n \ge 1$, $H_{1 \times m \times n}$ has $2mn - 2$ interior vertices of degree $3$. -/
theorem card_degree_eq_three_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 3)).card =
      2 * m * n - 2 :=
  (degree_partition_counts hm hn).2

/-- For $m, n \ge 1$, $H_{1 \times m \times n}$ has $2m + 2n + 2$ boundary vertices of degree $2$.
-/
theorem card_degree_eq_two_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 2)).card =
      2 * m + 2 * n + 2 :=
  (degree_partition_counts hm hn).1

/-- For all $m, n \ge 1$, the number of degree-$2$ vertices in $H_{1 \times m \times n}$ is never
equal to $2m + 2n$. -/
theorem card_degree_eq_two_hexGridGraph_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 2)).card ≠
      2 * m + 2 * n := by
  rw [card_degree_eq_two_hexGridGraph hm hn]
  omega

/-- Concrete evaluation at $(m, n) = (1, 1)$ showing that $H_{1 \times 1 \times 1}$ has $6$
vertices of degree $2$ rather than $2(1) + 2(1) = 4$. -/
theorem card_degree_eq_two_hexGridGraph_1_1_ne_four :
    (Finset.univ.filter (fun v : HexVertex 1 1 ↦ (hexGridGraph 1 1).degree v = 2)).card = 6 ∧
      2 * 1 + 2 * 1 = 4 ∧
      (Finset.univ.filter (fun v : HexVertex 1 1 ↦ (hexGridGraph 1 1).degree v = 2)).card ≠
        2 * 1 + 2 * 1 := by
  rw [card_degree_eq_two_hexGridGraph le_rfl le_rfl]
  decide

/-- Number $\delta_{m,n} = 6mn + 2m + 2n - 4$ of induced $P_3$ subgraphs in
$H_{1 \times m \times n}$ for $m, n \ge 1$. -/
def hexDelta (m n : ℕ) : ℕ :=
  6 * m * n + 2 * m + 2 * n - 4

/-- Explicit formula for `hexDelta`. -/
theorem hexDelta_def (m n : ℕ) :
    hexDelta m n = 6 * m * n + 2 * m + 2 * n - 4 :=
  rfl

/-- Exact enumeration of induced $P_3$ subgraphs in $H_{1 \times m \times n}$ ($m, n \ge 1$):
there are $\delta_{m,n} = 6mn + 2m + 2n - 4$ size-$3$ subsets of vertices inducing $P_3$. -/
theorem card_inducedP3_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Finset.univ.powersetCard 3).filter (IsHexInducedP3 m n)).card = hexDelta m n := by
  have hconv : ((Finset.univ.powersetCard 3).filter (IsHexInducedP3 m n)).card =
      ((Finset.univ.powersetCard 3).filter (fun S : Finset (HexVertex m n) ↦
        S.card = 3 ∧ ((hexGridGraph m n).induce (S : Set (HexVertex m n))).Connected)).card := by
    congr 1
  rw [hconv, card_inducedP3_eq_sum_choose_two_degree (cliqueFree_three_hexGridGraph m n)]
  let D₂ := Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 2)
  let D₃ := Finset.univ.filter (fun v : HexVertex m n ↦ (hexGridGraph m n).degree v = 3)
  have hdisj : Disjoint D₂ D₃ := by
    rw [Finset.disjoint_left]; intro v hv2 hv3
    simp only [D₂, D₃, Finset.mem_filter] at hv2 hv3; omega
  have hunion : D₂ ∪ D₃ = Finset.univ := by
    ext v; simp [D₂, D₃, degree_hexGridGraph_eq_two_or_three hm hn v]
  rw [← hunion, Finset.sum_union hdisj]
  have hs2 : ∑ v ∈ D₂, ((hexGridGraph m n).degree v).choose 2 = D₂.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, smul_eq_mul, show Nat.choose 2 2 = 1 by decide, mul_one]
  have hs3 : ∑ v ∈ D₃, ((hexGridGraph m n).degree v).choose 2 = 3 * D₃.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, smul_eq_mul, show Nat.choose 3 2 = 3 by decide, Nat.mul_comm]
  have ⟨hc2, hc3⟩ := degree_partition_counts hm hn
  have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
  change (∑ v ∈ D₂, ((hexGridGraph m n).degree v).choose 2) +
    (∑ v ∈ D₃, ((hexGridGraph m n).degree v).choose 2) = hexDelta m n
  rw [hs2, hs3, hc2, hc3, hexDelta_def, Nat.mul_assoc 2 m n, Nat.mul_assoc 6 m n]
  omega

/-- Number $\eta_{m,n} = \binom{2m + 2n + 2mn}{3} - \delta_{m,n}$ of size-$3$ vertex subsets of
$H_{1 \times m \times n}$ ($m, n \ge 1$) that do not induce $P_3$. -/
theorem card_not_inducedP3_hexGridGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Finset.univ.powersetCard 3).filter (fun S ↦ ¬ IsHexInducedP3 m n S)).card =
      (hexVertexCount m n).choose 3 - hexDelta m n := by
  have htot := Finset.card_filter_add_card_filter_not (IsHexInducedP3 m n)
    (s := (Finset.univ : Finset (HexVertex m n)).powersetCard 3)
  have hp3 := card_inducedP3_hexGridGraph hm hn
  have hpow : ((Finset.univ : Finset (HexVertex m n)).powersetCard 3).card =
      (hexVertexCount m n).choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, card_hexVertex]
  omega

/-! ### Section 3: Counterexample for the Un-Punctured $\mathcal{E}_4$ Interval -/

/-- Literal un-punctured index interval $[m + 1, n + nm - 2]$ printed for $\mathcal{E}_4$. -/
def hexE4IndicesUnpunctured (m n : ℕ) : Finset ℕ :=
  Finset.Icc (m + 1) (n + n * m - 2)

/-- Explicit definition of `hexE4IndicesUnpunctured`. -/
theorem hexE4IndicesUnpunctured_def (m n : ℕ) :
    hexE4IndicesUnpunctured m n = Finset.Icc (m + 1) (n + n * m - 2) :=
  rfl

/-- Membership characterization for `hexE4IndicesUnpunctured`. -/
@[simp, grind =]
theorem mem_hexE4IndicesUnpunctured_iff {m n i : ℕ} :
    i ∈ hexE4IndicesUnpunctured m n ↔ m + 1 ≤ i ∧ i ≤ n + n * m - 2 := by
  simp [hexE4IndicesUnpunctured]

/-- Directed adjacency relation using the literal un-punctured $\mathcal{E}_4$ interval. -/
def hexDirAdjUnpuncturedE4 (m n i j : ℕ) : Prop :=
  hexDirAdj1 m n i j ∨ hexDirAdj2 m n i j ∨ hexDirAdj3 m n i j ∨
    (i ∈ hexE4IndicesUnpunctured m n ∧ j = i + (m + n + m * n + 2))

/-- Decidability of the un-punctured directed adjacency relation `hexDirAdjUnpuncturedE4`. -/
instance instDecidableHexDirAdjUnpuncturedE4 (m n i j : ℕ) :
    Decidable (hexDirAdjUnpuncturedE4 m n i j) :=
  decidable_of_iff
    (hexDirAdj1 m n i j ∨ hexDirAdj2 m n i j ∨ hexDirAdj3 m n i j ∨
      (i ∈ hexE4IndicesUnpunctured m n ∧ j = i + (m + n + m * n + 2))) Iff.rfl

private lemma bounds_of_hexDirAdjUnpuncturedE4 {m n i j : ℕ}
    (h : hexDirAdjUnpuncturedE4 m n i j) :
    1 ≤ i ∧ i ≤ hexHalfCount m n ∧ hexHalfCount m n + 1 ≤ j ∧ j ≤ hexVertexCount m n := by
  rcases h with h1 | h2 | h3 | ⟨hi, rfl⟩
  · exact bounds_of_hexDirAdj1 h1
  · exact bounds_of_hexDirAdj2 h2
  · exact bounds_of_hexDirAdj3 h3
  · rw [mem_hexE4IndicesUnpunctured_iff] at hi; rw [hexHalfCount_def, hexVertexCount_def]
    have hnm : n * m = m * n := Nat.mul_comm n m
    have h2mul : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
    have hm_pos : m ≤ m * n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hi; omega
      · exact Nat.le_mul_of_pos_right m hn
    have hle : 2 ≤ n + n * m := by omega
    omega

/-- Graph on `HexVertex m n` obtained by taking the literal un-punctured interval
$[m + 1, n + nm - 2]$ for $\mathcal{E}_4$. -/
def hexGridGraphUnpuncturedE4 (m n : ℕ) : SimpleGraph (HexVertex m n) where
  Adj u v := hexDirAdjUnpuncturedE4 m n u.1 v.1 ∨ hexDirAdjUnpuncturedE4 m n v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with hd | hd <;> have := bounds_of_hexDirAdjUnpuncturedE4 hd <;> omega⟩

/-- Decidable adjacency instance for `hexGridGraphUnpuncturedE4 m n`. -/
instance instDecidableRelHexGridGraphUnpuncturedE4Adj (m n : ℕ) :
    DecidableRel (hexGridGraphUnpuncturedE4 m n).Adj :=
  fun u v ↦ decidable_of_iff
    (hexDirAdjUnpuncturedE4 m n u.1 v.1 ∨ hexDirAdjUnpuncturedE4 m n v.1 u.1) Iff.rfl

/-- Induced-$P_3$ predicate for `hexGridGraphUnpuncturedE4 m n`. -/
def IsHexInducedP3UnpuncturedE4 (m n : ℕ) (S : Finset (HexVertex m n)) : Prop :=
  S.card = 3 ∧ ((hexGridGraphUnpuncturedE4 m n).induce (S : Set (HexVertex m n))).Connected

/-- Decidable instance for `IsHexInducedP3UnpuncturedE4 m n S`. -/
instance instDecidableIsHexInducedP3UnpuncturedE4 (m n : ℕ) (S : Finset (HexVertex m n)) :
    Decidable (IsHexInducedP3UnpuncturedE4 m n S) :=
  decidable_of_iff
    (S.card = 3 ∧ ((hexGridGraphUnpuncturedE4 m n).induce (S : Set (HexVertex m n))).Connected)
    Iff.rfl

/-- Even with un-punctured $\mathcal{E}_4$, every edge still connects $V_1$ to $V_2$, so
`hexGridGraphUnpuncturedE4 m n` remains triangle-free. -/
theorem cliqueFree_three_hexGridGraphUnpuncturedE4 (m n : ℕ) :
    (hexGridGraphUnpuncturedE4 m n).CliqueFree 3 := by
  intro t ⟨hclique, hcard⟩
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have bip : ∀ x y : HexVertex m n, (hexGridGraphUnpuncturedE4 m n).Adj x y →
      (x ∈ hexV1 m n ∧ y ∈ hexV2 m n) ∨ (x ∈ hexV2 m n ∧ y ∈ hexV1 m n) := by
    intro x y hxy
    rcases hxy with hd | hd <;> have hb := bounds_of_hexDirAdjUnpuncturedE4 hd
    · exact Or.inl ⟨mem_hexV1_iff.mpr hb.2.1, mem_hexV2_iff.mpr hb.2.2.1⟩
    · exact Or.inr ⟨mem_hexV2_iff.mpr hb.2.2.1, mem_hexV1_iff.mpr hb.2.1⟩
  have hab_adj : (hexGridGraphUnpuncturedE4 m n).Adj a b := hclique (by simp) (by simp) hab
  have hbc_adj : (hexGridGraphUnpuncturedE4 m n).Adj b c := hclique (by simp) (by simp) hbc
  have hac_adj : (hexGridGraphUnpuncturedE4 m n).Adj a c := hclique (by simp) (by simp) hac
  have disj := Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
  rcases bip a b hab_adj with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ <;>
    rcases bip b c hbc_adj with ⟨hb1', hc2⟩ | ⟨hb2', hc1⟩ <;>
    rcases bip a c hac_adj with ⟨ha1', hc2'⟩ | ⟨ha2', hc1'⟩
  · exact disj hb1' hb2
  · exact disj hb1' hb2
  · exact disj hc1 hc2'
  · exact disj ha1 ha2'
  · exact disj ha1' ha2
  · exact disj hc1' hc2
  · exact disj hb1 hb2'
  · exact disj hb1 hb2'

/-- At $m = 1, n = 3$, the un-punctured $\mathcal{E}_4$ graph contains the spurious edge
$\{3, 12\}$, whereas the repaired graph `hexGridGraph 1 3` does not. -/
theorem unpuncturedE4_extra_edge_3_12 :
    (hexGridGraphUnpuncturedE4 1 3).Adj
      (mkHexVertex 3 (by decide) (by decide)) (mkHexVertex 12 (by decide) (by decide)) ∧
    ¬ (hexGridGraph 1 3).Adj
      (mkHexVertex 3 (by decide) (by decide)) (mkHexVertex 12 (by decide) (by decide)) := by
  constructor
  · left; right; right; right
    exact ⟨mem_hexE4IndicesUnpunctured_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · rintro (hd | hd)
    · rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hi, _⟩
      · simp at h
      · simp at h
      · simp at h
      · rw [mem_hexE4Indices_iff] at hi
        exact hi.2 2 (by decide) (by decide) rfl
    · exact absurd (bounds_of_hexDirAdj hd).2.1 (by simp [hexHalfCount_def])

/-- At $m = 1, n = 3$, `hexGridGraphUnpuncturedE4 1 3` has $26$ induced $P_3$ subsets. -/
theorem card_inducedP3_hexGridGraphUnpuncturedE4_1_3 :
    ((Finset.univ.powersetCard 3).filter (IsHexInducedP3UnpuncturedE4 1 3)).card = 26 := by
  have hconv :
      ((Finset.univ.powersetCard 3).filter (IsHexInducedP3UnpuncturedE4 1 3)).card =
      ((Finset.univ.powersetCard 3).filter (fun S : Finset (HexVertex 1 3) ↦
        S.card = 3 ∧
          ((hexGridGraphUnpuncturedE4 1 3).induce (S : Set (HexVertex 1 3))).Connected)).card := by
    congr 1
  rw [hconv, card_inducedP3_eq_sum_choose_two_degree
    (cliqueFree_three_hexGridGraphUnpuncturedE4 1 3)]
  decide

/-- At $m = 1, n = 3$, $\delta_{1,3} = 22$. -/
theorem hexDelta_1_3 : hexDelta 1 3 = 22 := by
  rw [hexDelta_def]

/-- Counterexample showing that at $m = 1, n = 3$ ($m, n \ge 1$), the literal un-punctured
$\mathcal{E}_4$ graph does not have $\delta_{1,3} = 22$ induced $P_3$ subsets ($26 \neq 22$). -/
theorem unpuncturedE4_inducedP3_count_ne_hexDelta :
    ((Finset.univ.powersetCard 3).filter (IsHexInducedP3UnpuncturedE4 1 3)).card ≠
      hexDelta 1 3 := by
  rw [card_inducedP3_hexGridGraphUnpuncturedE4_1_3, hexDelta_1_3]
  decide

end Papers.arxiv_2512_21755
