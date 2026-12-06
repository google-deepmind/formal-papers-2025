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
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2501_16960.Defs
import Mathlib.Tactic.FinCases

/-!
# Auxiliary Triangle Graph `T(G)`, Convex 2-Partition Characterization, and Linear-Time Reduction

This module formalizes the structural characterization of graphs admitting a $\Delta$-convex
$2$-partition via the auxiliary triangle graph $T(G)$ (`partition.tex`, `arXiv:2501.16960v2`,
Section 2, lines 251–375):

- **Lemma 3** (`isDeltaConvexPartition_two_iff_forall_triangle`,
  `isDeltaConvexPartition_pair_iff_forall_triangle`): a $2$-partition $\{S_1, S_2\}$ of $V(G)$ is a
  $\Delta$-convex $2$-partition iff every triangle $T$ of $G$ lies entirely in one part and is
  disjoint from the other.
- **Auxiliary graph $T(G)$** (`TriangleGraphVertex`, `triangleGraph`): vertices are triangles
  ($3$-cliques) of $G$ together with $\Delta$-extreme vertices of $G$ (vertices belonging to no
  triangle); two triangle vertices are adjacent iff they are distinct triangles sharing at least
  one vertex of $G$.
- **Theorem 4** (`exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph`,
  `deltaPartitionNum_eq_two_iff_not_connected_triangleGraph`): a nonempty graph $G$ admits a
  $\Delta$-convex $2$-partition iff $T(G)$ is disconnected.
- **Parametric Algorithm 1 & Theorems 5–6** (`ValidTriangleList`,
  `convexTwoPartitionFromTriangles`, `convexTwoPartitionFromTriangles_correct`,
  `convexTwoPartitionFromTriangles_asymptotic_equiv`): given the enumerated triangle list of a
  graph $G$ on `Fin n` ($n \ge 2$), the per-vertex triangle-list construction, $\Delta$-extreme
  check, and boolean-vector queue BFS decide and construct a $\Delta$-convex $2$-partition in
  $O(n + |\mathcal{T}|)$ post-enumeration time and $O(n + |\mathcal{T}|)$ working memory, proving
  asymptotic equivalence of time and memory complexities to triangle enumeration.

All declarations in this module rely strictly on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_16960.isDeltaConvexPartition_two_iff_forall_triangle`: Lemma 3.
- `Papers.arxiv_2501_16960.isDeltaConvexPartition_pair_iff_forall_triangle`: two-set form of
  Lemma 3.
- `Papers.arxiv_2501_16960.TriangleGraphVertex`, `Papers.arxiv_2501_16960.triangleGraph`:
  auxiliary graph $T(G)$.
- `Papers.arxiv_2501_16960.exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph`:
  Theorem 4.
- `Papers.arxiv_2501_16960.deltaPartitionNum_eq_two_iff_not_connected_triangleGraph`: finite
  parameter form of Theorem 4 ($\Theta_c(G) = 2 \iff \neg T(G).\mathrm{Connected}$).
- `Papers.arxiv_2501_16960.convexTwoPartitionFromTriangles`: faithful queue-and-boolean-vector
  implementation of Algorithm 1 parameterized by a triangle enumerator.
- `Papers.arxiv_2501_16960.convexTwoPartitionFromTriangles_correct`: Theorem 5 (correctness).
- `Papers.arxiv_2501_16960.convexTwoPartitionFromTriangles_steps_le`,
  `Papers.arxiv_2501_16960.convexTwoPartitionFromTriangles_memory_eq`,
  `Papers.arxiv_2501_16960.convexTwoPartitionFromTriangles_asymptotic_equiv`: Theorem 6 (time and
  memory complexity equivalence to triangle enumeration).

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Section 2, lines 251–375):
  - Lemma 3 (lines 251–263): `isDeltaConvexPartition_two_iff_forall_triangle`,
    `isDeltaConvexPartition_pair_iff_forall_triangle`.
  - Construction of $T(G)$ (lines 265–271): `TriangleGraphVertex`, `triangleGraph`.
  - Theorem 4 (lines 275–305): `exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph`,
    `deltaPartitionNum_eq_two_iff_not_connected_triangleGraph`.
  - Algorithm 1, Theorem 5, and Theorem 6 (lines 310–375): `ValidTriangleList`,
    `convexTwoPartitionFromTriangles`, `convexTwoPartitionFromTriangles_correct`,
    `convexTwoPartitionFromTriangles_asymptotic_equiv`.
-/

public section

namespace Papers.arxiv_2501_16960

open Function

section Lemma3AndTriangleGraph

variable {V : Type*}

/-! ### Helper lemmas for triangles and Delta-extreme vertices -/

/-- Three pairwise adjacent vertices in `G` form a `3`-clique `{u, v, w}`. -/
theorem isNClique_three_of_adj {G : SimpleGraph V} [DecidableEq V] {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.IsNClique 3 ({u, v, w} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact huv
    · exact huw
    · exact huv.symm
    · exact False.elim (hxy rfl)
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact False.elim (hxy rfl)
  · have hne1 : u ≠ v := huv.ne
    have hne2 : u ≠ w := huw.ne
    have hne3 : v ≠ w := hvw.ne
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]

/-- A vertex is $\Delta$-extreme iff no `3`-clique (`IsNClique 3`) of `G` contains it. -/
theorem isDeltaExtreme_iff_not_exists_isNClique_three {G : SimpleGraph V} {v : V} :
    IsDeltaExtreme G v ↔ ¬ ∃ T : Finset V, G.IsNClique 3 T ∧ v ∈ T := by
  classical
  rw [isDeltaExtreme_iff_not_mem_triangle]
  constructor
  · rintro h ⟨T, hT, hvT⟩
    rcases Finset.card_eq_three.mp hT.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : a ∈ ({a, b, c} : Finset V) := by simp
    have hb : b ∈ ({a, b, c} : Finset V) := by simp
    have hc : c ∈ ({a, b, c} : Finset V) := by simp
    have h1 := hT.1 ha hb hab
    have h2 := hT.1 ha hc hac
    have h3 := hT.1 hb hc hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | rfl | rfl
    · exact h h1 h2 h3
    · exact h h1.symm h3 h2
    · exact h h2.symm h3.symm h1
  · intro h u w hvu hvw huw
    exact h ⟨{v, u, w}, isNClique_three_of_adj hvu hvw huw, by simp⟩

/-! ### Lemma 3: Triangle characterization of Delta-convex 2-partitions -/

/-- **Lemma 3** (`partition.tex`, lines 251–263): for a `2`-partition `V_fam : Fin 2 → Set V` of
`V`, `V_fam` is a $\Delta$-convex `2`-partition of `G` if and only if every triangle `T` of `G`
satisfies `T ⊆ V_fam i` and `Disjoint T (V_fam j)` for some `i : Fin 2` and every `j ≠ i`. -/
theorem isDeltaConvexPartition_two_iff_forall_triangle {G : SimpleGraph V}
    {V_fam : Fin 2 → Set V}
    (hne : ∀ i, (V_fam i).Nonempty)
    (hdisj : Pairwise (Disjoint on V_fam))
    (huniv : (⋃ i, V_fam i) = Set.univ) :
    IsDeltaConvexPartition G 2 V_fam ↔
      ∀ T : Finset V, G.IsNClique 3 T →
        ∃ i : Fin 2, (T : Set V) ⊆ V_fam i ∧
          ∀ j : Fin 2, j ≠ i → Disjoint (T : Set V) (V_fam j) := by
  classical
  have hmem : ∀ x : V, x ∈ V_fam 0 ∨ x ∈ V_fam 1 := by
    intro x
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x) with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  constructor
  · intro hpart T hT
    have hconv : ∀ i : Fin 2, IsDeltaConvex G (V_fam i) := (isDeltaConvexPartition_iff.mp hpart).1
    rcases Finset.card_eq_three.mp hT.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : G.Adj a b := hT.1 (by simp) (by simp) hab
    have h2 : G.Adj a c := hT.1 (by simp) (by simp) hac
    have h3 : G.Adj b c := hT.1 (by simp) (by simp) hbc
    have hsub_of_all : ∀ i : Fin 2, a ∈ V_fam i → b ∈ V_fam i → c ∈ V_fam i →
        ∃ k : Fin 2, (({a, b, c} : Finset V) : Set V) ⊆ V_fam k ∧
          ∀ j : Fin 2, j ≠ k → Disjoint (({a, b, c} : Finset V) : Set V) (V_fam j) := by
      intro i ha hb hc
      refine ⟨i, ?_, fun j hji ↦ ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · exact (hdisj hji.symm).mono_left fun x hx ↦ by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
    rcases hmem a with ha0 | ha1 <;> rcases hmem b with hb0 | hb1 <;> rcases hmem c with hc0 | hc1
    · exact hsub_of_all 0 ha0 hb0 hc0
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        (isDeltaConvex_iff_forall_triangle.mp (hconv 0) ha0 hb0 h1 h2 h3) hc1)
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        (isDeltaConvex_iff_forall_triangle.mp (hconv 0) ha0 hc0 h2 h1 h3.symm) hb1)
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        ha0 (isDeltaConvex_iff_forall_triangle.mp (hconv 1) hb1 hc1 h3 h1.symm h2.symm))
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        (isDeltaConvex_iff_forall_triangle.mp (hconv 0) hb0 hc0 h3 h1.symm h2.symm) ha1)
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        hb0 (isDeltaConvex_iff_forall_triangle.mp (hconv 1) ha1 hc1 h2 h1 h3.symm))
    · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        hc0 (isDeltaConvex_iff_forall_triangle.mp (hconv 1) ha1 hb1 h1 h2 h3))
    · exact hsub_of_all 1 ha1 hb1 hc1
  · intro htri
    refine isDeltaConvexPartition_iff.mpr ⟨fun i ↦ ?_, hne, hdisj, huniv⟩
    rw [isDeltaConvex_iff_forall_triangle]
    intro u v w hu hv huv huw hvw
    rcases htri {u, v, w} (isNClique_three_of_adj huv huw hvw) with ⟨k, hksub, hkdisj⟩
    by_cases hki : k = i
    · subst hki
      exact hksub (by simp)
    · exact False.elim (Set.disjoint_left.mp (hkdisj i (Ne.symm hki)) (by simp) hu)

/-- Two-set formulation of **Lemma 3** (`partition.tex`, lines 251–263). -/
theorem isDeltaConvexPartition_pair_iff_forall_triangle {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty) (hdisj : Disjoint S₁ S₂)
    (huniv : S₁ ∪ S₂ = Set.univ) :
    (IsDeltaConvex G S₁ ∧ IsDeltaConvex G S₂) ↔
      ∀ T : Finset V, G.IsNClique 3 T →
        ((T : Set V) ⊆ S₁ ∧ Disjoint (T : Set V) S₂) ∨
          ((T : Set V) ⊆ S₂ ∧ Disjoint (T : Set V) S₁) := by
  let V_fam : Fin 2 → Set V := fun i ↦ if i = 0 then S₁ else S₂
  have hne : ∀ i, (V_fam i).Nonempty := fun i ↦ by fin_cases i <;> simpa [V_fam]
  have hd : Pairwise (Disjoint on V_fam) := by
    intro i j hij
    rw [Function.onFun]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa [V_fam] using hdisj
    · simpa [V_fam] using hdisj.symm
    · exact False.elim (hij rfl)
  have hu : (⋃ i, V_fam i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ S₁ ∪ S₂ := huniv.symm ▸ Set.mem_univ x
    rcases hx with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
  have hiff := isDeltaConvexPartition_two_iff_forall_triangle (G := G) hne hd hu
  constructor
  · rintro ⟨h1, h2⟩ T hT
    have hpart : IsDeltaConvexPartition G 2 V_fam :=
      isDeltaConvexPartition_iff.mpr ⟨fun i ↦ by fin_cases i <;> [exact h1; exact h2], hne, hd, hu⟩
    rcases hiff.mp hpart T hT with ⟨i, hsub, hdj⟩
    fin_cases i
    · exact Or.inl ⟨by simpa [V_fam] using hsub, by simpa [V_fam] using hdj 1 (by decide)⟩
    · exact Or.inr ⟨by simpa [V_fam] using hsub, by simpa [V_fam] using hdj 0 (by decide)⟩
  · intro htri
    have hpart : IsDeltaConvexPartition G 2 V_fam := by
      apply hiff.mpr
      intro T hT
      rcases htri T hT with ⟨hsub, hdj⟩ | ⟨hsub, hdj⟩
      · refine ⟨0, by simpa [V_fam] using hsub, fun j hj ↦ ?_⟩
        fin_cases j
        · exact False.elim (hj rfl)
        · simpa [V_fam] using hdj
      · refine ⟨1, by simpa [V_fam] using hsub, fun j hj ↦ ?_⟩
        fin_cases j
        · simpa [V_fam] using hdj
        · exact False.elim (hj rfl)
    have hconv := (isDeltaConvexPartition_iff.mp hpart).1
    exact ⟨by simpa [V_fam] using hconv 0, by simpa [V_fam] using hconv 1⟩

/-! ### Auxiliary triangle graph `T(G)` and Theorem 4 -/

/-- Vertex type of the auxiliary graph `T(G)` (`partition.tex`, lines 265–271):
- `.inl T` for each triangle (`3`-clique) `T` of `G`, and
- `.inr v` for each $\Delta$-extreme vertex `v` of `G` (equivalently, each vertex not belonging to
  any triangle of `G`). -/
abbrev TriangleGraphVertex (G : SimpleGraph V) : Type _ :=
  {T : Finset V // G.IsNClique 3 T} ⊕ {v : V // IsDeltaExtreme G v}

/-- The auxiliary triangle graph `T(G)` (`partition.tex`, lines 265–271): two vertices are adjacent
iff both correspond to distinct triangles of `G` sharing at least one vertex of `G`. -/
def triangleGraph (G : SimpleGraph V) : SimpleGraph (TriangleGraphVertex G) where
  Adj
    | .inl T₁, .inl T₂ => T₁ ≠ T₂ ∧ ∃ v : V, v ∈ T₁.1 ∧ v ∈ T₂.1
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · rcases h with ⟨hne, v, hv₁, hv₂⟩
      exact ⟨hne.symm, v, hv₂, hv₁⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h.1 rfl
    · exact h⟩

/-- Adjacency characterization for `triangleGraph G`. -/
@[simp]
theorem triangleGraph_adj_inl_inl {G : SimpleGraph V}
    {T₁ T₂ : {T : Finset V // G.IsNClique 3 T}} :
    (triangleGraph G).Adj (.inl T₁) (.inl T₂) ↔ T₁ ≠ T₂ ∧ ∃ v : V, v ∈ T₁.1 ∧ v ∈ T₂.1 := by
  rfl

/-- No $\Delta$-extreme vertex of `T(G)` has any incident edge. -/
@[simp]
theorem not_triangleGraph_adj_inr_left {G : SimpleGraph V}
    {v : {v : V // IsDeltaExtreme G v}} {b : TriangleGraphVertex G} :
    ¬ (triangleGraph G).Adj (.inr v) b := by
  cases b <;> simp [triangleGraph]

/-- No $\Delta$-extreme vertex of `T(G)` has any incident edge. -/
@[simp]
theorem not_triangleGraph_adj_inr_right {G : SimpleGraph V}
    {a : TriangleGraphVertex G} {v : {v : V // IsDeltaExtreme G v}} :
    ¬ (triangleGraph G).Adj a (.inr v) := by
  cases a <;> simp [triangleGraph]

/-- Whenever `V` is nonempty, the auxiliary graph `triangleGraph G` has at least one vertex. -/
theorem nonempty_triangleGraphVertex (G : SimpleGraph V) [Nonempty V] :
    Nonempty (TriangleGraphVertex G) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  by_cases hv : IsDeltaExtreme G v
  · exact ⟨.inr ⟨v, hv⟩⟩
  · rw [isDeltaExtreme_iff_not_exists_isNClique_three] at hv
    push Not at hv
    rcases hv with ⟨T, hT, -⟩
    exact ⟨.inl ⟨T, hT⟩⟩

private lemma walk_triangleGraph_same_part {G : SimpleGraph V} {V_fam : Fin 2 → Set V}
    (hpart : IsDeltaConvexPartition G 2 V_fam)
    {a b : TriangleGraphVertex G} (p : (triangleGraph G).Walk a b)
    {T₁ T₂ : {T : Finset V // G.IsNClique 3 T}} (ha : a = .inl T₁) (hb : b = .inl T₂)
    {i : Fin 2} (hsub₁ : (T₁.1 : Set V) ⊆ V_fam i) :
    (T₂.1 : Set V) ⊆ V_fam i := by
  rcases isDeltaConvexPartition_iff.mp hpart with ⟨_, hne, hdisj, huniv⟩
  induction p generalizing T₁ with
  | nil =>
    cases ha.symm.trans hb
    exact hsub₁
  | @cons x y z hxy q ih =>
    subst ha
    cases y with
    | inr v => exact False.elim (not_triangleGraph_adj_inr_right hxy)
    | inl Ty =>
      rcases hxy with ⟨-, v, hv₁, hvy⟩
      have hvy_mem : v ∈ V_fam i := hsub₁ hv₁
      have htri := (isDeltaConvexPartition_two_iff_forall_triangle hne hdisj huniv).mp
        hpart Ty.1 Ty.2
      rcases htri with ⟨k, hksub, hkdisj⟩
      have hki : k = i := by
        by_contra hne_ki
        exact Set.disjoint_left.mp (hkdisj i (Ne.symm hne_ki)) hvy hvy_mem
      subst hki
      exact ih rfl hb hksub

/-- **Theorem 4** (`partition.tex`, lines 275–305): a nonempty graph `G` admits a $\Delta$-convex
`2`-partition if and only if its auxiliary triangle graph `triangleGraph G` is disconnected. -/
theorem exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph
    (G : SimpleGraph V) [Nonempty V] :
    (∃ V_fam : Fin 2 → Set V, IsDeltaConvexPartition G 2 V_fam) ↔
      ¬ (triangleGraph G).Connected := by
  classical
  have hneTG : Nonempty (TriangleGraphVertex G) := nonempty_triangleGraphVertex G
  constructor
  · rintro ⟨V_fam, hpart⟩ hconn
    rcases isDeltaConvexPartition_iff.mp hpart with ⟨_, hne, hdisj, huniv⟩
    by_cases hex : ∃ v : V, IsDeltaExtreme G v
    · rcases hex with ⟨v, hv⟩
      have hnt : Nontrivial V := by
        rcases hne 0 with ⟨x₀, hx₀⟩
        rcases hne 1 with ⟨x₁, hx₁⟩
        exact ⟨⟨x₀, x₁, fun h ↦ Set.disjoint_left.mp
          (hdisj (by decide : (0 : Fin 2) ≠ 1)) hx₀ (h ▸ hx₁)⟩⟩
      rcases exists_ne v with ⟨w, hwv⟩
      have hother : ∃ b : TriangleGraphVertex G, b ≠ .inr ⟨v, hv⟩ := by
        by_cases hw : IsDeltaExtreme G w
        · exact ⟨.inr ⟨w, hw⟩, fun h ↦ hwv (congrArg Subtype.val (Sum.inr.inj h))⟩
        · rw [isDeltaExtreme_iff_not_exists_isNClique_three] at hw
          push Not at hw
          rcases hw with ⟨T, hT, -⟩
          exact ⟨.inl ⟨T, hT⟩, by simp⟩
      rcases hother with ⟨b, hbne⟩
      rcases hconn.preconnected (.inr ⟨v, hv⟩) b with ⟨p⟩
      cases p with
      | nil => exact hbne rfl
      | cons hstep _ => exact not_triangleGraph_adj_inr_left hstep
    · push Not at hex
      rcases hne 0 with ⟨v₀, hv₀⟩
      rcases hne 1 with ⟨v₁, hv₁⟩
      have hT₀ : ∃ T : Finset V, G.IsNClique 3 T ∧ v₀ ∈ T := by
        have := hex v₀
        rwa [isDeltaExtreme_iff_not_exists_isNClique_three, not_not] at this
      have hT₁ : ∃ T : Finset V, G.IsNClique 3 T ∧ v₁ ∈ T := by
        have := hex v₁
        rwa [isDeltaExtreme_iff_not_exists_isNClique_three, not_not] at this
      rcases hT₀ with ⟨T₀, hcl₀, hv₀T₀⟩
      rcases hT₁ with ⟨T₁, hcl₁, hv₁T₁⟩
      have hlem := (isDeltaConvexPartition_two_iff_forall_triangle hne hdisj huniv).mp hpart
      rcases hlem T₀ hcl₀ with ⟨i₀, hi₀sub, hi₀disj⟩
      have hi₀0 : i₀ = 0 := by
        by_contra hne_i0
        exact Set.disjoint_left.mp (hi₀disj 0 (Ne.symm hne_i0)) hv₀T₀ hv₀
      subst hi₀0
      rcases hconn.preconnected (.inl ⟨T₀, hcl₀⟩) (.inl ⟨T₁, hcl₁⟩) with ⟨p⟩
      have hT₁sub0 : (T₁ : Set V) ⊆ V_fam 0 :=
        walk_triangleGraph_same_part hpart p rfl rfl hi₀sub
      exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) (hT₁sub0 hv₁T₁) hv₁
  · intro hnotconn
    have hnotpre : ¬ (triangleGraph G).Preconnected := fun hpre ↦ hnotconn ⟨hpre⟩
    rw [SimpleGraph.Preconnected] at hnotpre
    push Not at hnotpre
    rcases hnotpre with ⟨a, b, hnotreach⟩
    have hab : a ≠ b := fun h ↦ hnotreach (h ▸ SimpleGraph.Reachable.refl a)
    by_cases hex : ∃ v : V, IsDeltaExtreme G v
    · rcases hex with ⟨v, hv⟩
      have hnt : Nontrivial V := by
        by_contra hnotnt
        rw [not_nontrivial_iff_subsingleton] at hnotnt
        have hsubTG : Subsingleton (TriangleGraphVertex G) := by
          refine ⟨fun x y ↦ ?_⟩
          cases x with
          | inl Tx =>
            rcases Finset.card_eq_three.mp Tx.2.2 with ⟨u₁, u₂, _, h12, _, _, _⟩
            exact False.elim (h12 (Subsingleton.elim u₁ u₂))
          | inr vx =>
            cases y with
            | inl Ty =>
              rcases Finset.card_eq_three.mp Ty.2.2 with ⟨u₁, u₂, _, h12, _, _, _⟩
              exact False.elim (h12 (Subsingleton.elim u₁ u₂))
            | inr vy =>
              exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim vx.1 vy.1))
        exact hab (Subsingleton.elim a b)
      rcases exists_ne v with ⟨w, hwv⟩
      refine ⟨fun i ↦ if i = 0 then {v} else {v}ᶜ, isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro i
        fin_cases i
        · simp
        · simpa using hv
      · intro i
        fin_cases i
        · exact ⟨v, by simp⟩
        · exact ⟨w, by simpa using hwv⟩
      · intro i j hij
        rw [Function.onFun]
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simp
        · simp [disjoint_compl_left]
        · exact False.elim (hij rfl)
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact ⟨0, by simp [hxv]⟩
        · exact ⟨1, by simp [hxv]⟩
    · push Not at hex
      cases a with
      | inr va => exact False.elim (hex va.1 va.2)
      | inl Ta =>
        cases b with
        | inr vb => exact False.elim (hex vb.1 vb.2)
        | inl Tb =>
          let S₁ : Set V :=
            {x : V | ∃ T : {T : Finset V // G.IsNClique 3 T},
              (triangleGraph G).Reachable (.inl Ta) (.inl T) ∧ x ∈ T.1}
          have hS₁_ne : S₁.Nonempty := by
            rcases Finset.card_eq_three.mp Ta.2.2 with ⟨x, _, _, _, _, _, hx⟩
            refine ⟨x, Ta, SimpleGraph.Reachable.refl _, ?_⟩
            rw [hx]; simp
          have hS₂_ne : S₁ᶜ.Nonempty := by
            rcases Finset.card_eq_three.mp Tb.2.2 with ⟨y, _, _, _, _, _, hy⟩
            have hyTb : y ∈ Tb.1 := by rw [hy]; simp
            refine ⟨y, ?_⟩
            rintro ⟨T', hreach', hyT'⟩
            by_cases heq : T' = Tb
            · exact hnotreach (heq ▸ hreach')
            · exact hnotreach (hreach'.trans
                (SimpleGraph.Adj.reachable ⟨heq, y, hyT', hyTb⟩))
          have htri_mem : ∀ T : {T : Finset V // G.IsNClique 3 T},
              ((T.1 : Set V) ⊆ S₁ ∧ Disjoint (T.1 : Set V) S₁ᶜ) ∨
                ((T.1 : Set V) ⊆ S₁ᶜ ∧ Disjoint (T.1 : Set V) S₁) := by
            intro T
            by_cases hreach : (triangleGraph G).Reachable (.inl Ta) (.inl T)
            · left
              have hsub : (T.1 : Set V) ⊆ S₁ := fun x hx ↦ ⟨T, hreach, hx⟩
              exact ⟨hsub, disjoint_compl_right.mono_left hsub⟩
            · right
              have hsub : (T.1 : Set V) ⊆ S₁ᶜ := by
                intro x hxT ⟨T', hreach', hxT'⟩
                by_cases heq : T' = T
                · exact hreach (heq ▸ hreach')
                · exact hreach (hreach'.trans
                    (SimpleGraph.Adj.reachable ⟨heq, x, hxT', hxT⟩))
              exact ⟨hsub, disjoint_compl_left.mono_left hsub⟩
          have hconv : IsDeltaConvex G S₁ ∧ IsDeltaConvex G S₁ᶜ :=
            (isDeltaConvexPartition_pair_iff_forall_triangle hS₁_ne hS₂_ne
              disjoint_compl_right (Set.union_compl_self S₁)).mpr
              (fun T hT ↦ htri_mem ⟨T, hT⟩)
          refine ⟨fun i ↦ if i = 0 then S₁ else S₁ᶜ,
            isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
          · intro i
            fin_cases i
            · simpa using hconv.1
            · simpa using hconv.2
          · intro i
            fin_cases i
            · simpa using hS₁_ne
            · simpa using hS₂_ne
          · intro i j hij
            rw [Function.onFun]
            fin_cases i <;> fin_cases j
            · exact False.elim (hij rfl)
            · simp [disjoint_compl_right]
            · simp [disjoint_compl_left]
            · exact False.elim (hij rfl)
          · ext x
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            by_cases hx : x ∈ S₁
            · exact ⟨0, by simp [hx]⟩
            · exact ⟨1, by simp [hx]⟩

/-- Finite parameter form of **Theorem 4** (`partition.tex`, lines 275–305): for a finite graph `G`
of order at least `2`, `deltaPartitionNum G = 2` if and only if `triangleGraph G` is
disconnected. -/
theorem deltaPartitionNum_eq_two_iff_not_connected_triangleGraph
    (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    deltaPartitionNum G = 2 ↔ ¬ (triangleGraph G).Connected := by
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
    omega
  rw [← exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph G]
  constructor
  · intro h2
    have hex := exists_isDeltaConvexPartition_deltaPartitionNum G hcard
    rw [h2] at hex
    exact hex.2
  · rintro ⟨V_fam, hpart⟩
    exact le_antisymm (hpart.deltaPartitionNum_le le_rfl) (two_le_deltaPartitionNum G hcard)

end Lemma3AndTriangleGraph

section AlgorithmAndComplexity

/-! ### Parametric Algorithm 1 and Theorem 6 (time and memory equivalence) -/

/-- The three vertices of a triangle triple as a list. -/
def triVerts {n : ℕ} (t : Fin n × Fin n × Fin n) : List (Fin n) :=
  [t.1, t.2.1, t.2.2]

/-- Definitional expansion of `triVerts`. -/
theorem triVerts_def {n : ℕ} (t : Fin n × Fin n × Fin n) :
    triVerts t = [t.1, t.2.1, t.2.2] := by rfl

/-- Specification of a valid triangle enumeration `tris` for a simple graph `G` on `Fin n`:
every triple in `tris` forms a triangle of `G`, and every triangle of `G` is represented by at
least one triple in `tris`. -/
def ValidTriangleList {n : ℕ} (G : SimpleGraph (Fin n))
    (tris : List (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ tris, G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2) ∧
    (∀ a b c : Fin n, G.Adj a b → G.Adj a c → G.Adj b c →
      ∃ t ∈ tris, a ∈ triVerts t ∧ b ∈ triVerts t ∧ c ∈ triVerts t)

/-- Definitional expansion of `ValidTriangleList`. -/
theorem validTriangleList_def {n : ℕ} (G : SimpleGraph (Fin n))
    (tris : List (Fin n × Fin n × Fin n)) :
    ValidTriangleList G tris =
      ((∀ t ∈ tris, G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2) ∧
        (∀ a b c : Fin n, G.Adj a b → G.Adj a c → G.Adj b c →
          ∃ t ∈ tris, a ∈ triVerts t ∧ b ∈ triVerts t ∧ c ∈ triVerts t)) := by rfl

/-- Result of running Algorithm 1 (`partition.tex`, lines 310–342) on an enumerated triangle
list. -/
structure TriangleAlgResult (n : ℕ) where
  /-- Indicator `f : Fin n → Bool` of `S₁` (with `S₂ = V \ S₁`), or `none` if none exists. -/
  partition : Option (Fin n → Bool)
  /-- Exact count of primitive operations performed after triangle enumeration. -/
  postSteps : ℕ
  /-- Total auxiliary words allocated (per-vertex lists + boolean vector + queue). -/
  workingMemory : ℕ

/-- Safe lookup into a boolean `n`-vector. -/
def getVis {n : ℕ} (vis : Array Bool) (v : Fin n) : Bool :=
  if h : v.1 < vis.size then vis[v.1]'h else false

/-- Safe lookup into the per-vertex triangle-incidence table. -/
def getInc {n : ℕ} (inc : Array (List (Fin n × Fin n × Fin n))) (v : Fin n) :
    List (Fin n × Fin n × Fin n) :=
  if h : v.1 < inc.size then inc[v.1]'h else []

/-- Insert a triangle triple `t` into the incident-triangle list of each of its three vertices
(`partition.tex`, lines 317–319 and 366). -/
def buildTriangleIncidence (n : ℕ) :
    List (Fin n × Fin n × Fin n) → Array (List (Fin n × Fin n × Fin n))
  | [] => Array.replicate n []
  | t :: rest =>
    let arr := buildTriangleIncidence n rest
    let arr₁ := arr.modify t.1.1 (t :: ·)
    let arr₂ := arr₁.modify t.2.1.1 (t :: ·)
    arr₂.modify t.2.2.1 (t :: ·)

private lemma buildTriangleIncidence_size (n : ℕ) (tris : List (Fin n × Fin n × Fin n)) :
    (buildTriangleIncidence n tris).size = n := by
  induction tris with
  | nil => simp [buildTriangleIncidence]
  | cons t rest ih => simp [buildTriangleIncidence, Array.size_modify, ih]

private lemma getInc_modify {n : ℕ} (a : Array (List (Fin n × Fin n × Fin n))) (ha : a.size = n)
    (k v : Fin n) (x : Fin n × Fin n × Fin n) :
    getInc (a.modify k.1 (x :: ·)) v = if k = v then x :: getInc a v else getInc a v := by
  have hv1 : v.1 < a.size := by rw [ha]; exact v.2
  have hv2 : v.1 < (a.modify k.1 (x :: ·)).size := by rw [Array.size_modify, ha]; exact v.2
  simp only [getInc, hv1, hv2, ↓reduceDIte]
  rw [Array.getElem_modify]
  by_cases hkv : k.1 = v.1
  · have hkeq : k = v := Fin.ext hkv
    simp [hkeq]
  · have hkne : k ≠ v := fun h ↦ hkv (congrArg Fin.val h)
    simp [hkv, hkne]

private lemma mem_getInc_buildTriangleIncidence_iff (n : ℕ) (tris : List (Fin n × Fin n × Fin n))
    (v : Fin n) (t : Fin n × Fin n × Fin n) :
    t ∈ getInc (buildTriangleIncidence n tris) v ↔ t ∈ tris ∧ v ∈ triVerts t := by
  induction tris with
  | nil =>
    simp [buildTriangleIncidence, getInc]
  | cons t₀ rest ih =>
    have hsz : (buildTriangleIncidence n rest).size = n := buildTriangleIncidence_size n rest
    have hsz1 : ((buildTriangleIncidence n rest).modify t₀.1.1 (t₀ :: ·)).size = n := by
      simp [Array.size_modify, hsz]
    have hsz2 : (((buildTriangleIncidence n rest).modify t₀.1.1 (t₀ :: ·)).modify
        t₀.2.1.1 (t₀ :: ·)).size = n := by
      simp [Array.size_modify, hsz1]
    simp only [buildTriangleIncidence]
    rw [getInc_modify _ hsz2 t₀.2.2 v t₀, getInc_modify _ hsz1 t₀.2.1 v t₀,
      getInc_modify _ hsz t₀.1 v t₀]
    have hmem_step : ∀ (P : Prop) [Decidable P] (L : List (Fin n × Fin n × Fin n)),
        t ∈ (if P then t₀ :: L else L) ↔ (P ∧ t = t₀) ∨ t ∈ L := by
      intro P _ L
      split_ifs with hP <;> simp [hP]
    rw [hmem_step, hmem_step, hmem_step, ih]
    simp only [List.mem_cons, triVerts, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ht, hv⟩)
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr ht, hv⟩
    · rintro ⟨rfl | ht, hv⟩
      · rcases hv with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, rfl⟩))
        · exact Or.inr (Or.inl ⟨h2.symm, rfl⟩)
        · exact Or.inl ⟨h3.symm, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨ht, hv⟩))

private lemma sum_length_getInc_buildTriangleIncidence (n : ℕ)
    (tris : List (Fin n × Fin n × Fin n)) :
    ∑ v : Fin n, (getInc (buildTriangleIncidence n tris) v).length = 3 * tris.length := by
  induction tris with
  | nil =>
    simp [buildTriangleIncidence, getInc]
  | cons t₀ rest ih =>
    have step : ∀ (a : Array (List (Fin n × Fin n × Fin n))) (ha : a.size = n)
        (k : Fin n) (x : Fin n × Fin n × Fin n),
        (∑ v : Fin n, (getInc (a.modify k.1 (x :: ·)) v).length) =
          (∑ v : Fin n, (getInc a v).length) + 1 := by
      intro a ha k x
      have hterm : ∀ v : Fin n,
          (getInc (a.modify k.1 (x :: ·)) v).length =
            (getInc a v).length + (if v = k then 1 else 0) := by
        intro v
        rw [getInc_modify a ha k v x]
        by_cases hvk : v = k
        · subst hvk; simp
        · have hkv : k ≠ v := Ne.symm hvk
          simp [hvk, hkv]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hsz : (buildTriangleIncidence n rest).size = n := buildTriangleIncidence_size n rest
    have hsz1 : ((buildTriangleIncidence n rest).modify t₀.1.1 (t₀ :: ·)).size = n := by
      simp [Array.size_modify, hsz]
    have hsz2 : (((buildTriangleIncidence n rest).modify t₀.1.1 (t₀ :: ·)).modify
        t₀.2.1.1 (t₀ :: ·)).size = n := by
      simp [Array.size_modify, hsz1]
    simp only [buildTriangleIncidence]
    rw [step _ hsz2 t₀.2.2 t₀, step _ hsz1 t₀.2.1 t₀, step _ hsz t₀.1 t₀, ih]
    simp only [List.length_cons]
    omega

/-- Mark a single vertex `u` as visited in the boolean `n`-vector `vis` and enqueue it if it was
not previously visited (`partition.tex`, line 372). -/
def enqueueIfUnvisited {n : ℕ} (vis : Array Bool) (q : List (Fin n)) (u : Fin n) :
    Array Bool × List (Fin n) :=
  if h : u.1 < vis.size then
    if vis[u.1]'h then (vis, q)
    else (vis.set u.1 true h, u :: q)
  else (vis, q)

/-- Enqueue all unvisited vertices of a triangle triple `t`, advancing the step counter by `3`. -/
def visitTriangle {n : ℕ} (vis : Array Bool) (q : List (Fin n)) (steps : ℕ)
    (t : Fin n × Fin n × Fin n) : Array Bool × List (Fin n) × ℕ :=
  let (vis₁, q₁) := enqueueIfUnvisited vis q t.1
  let (vis₂, q₂) := enqueueIfUnvisited vis₁ q₁ t.2.1
  let (vis₃, q₃) := enqueueIfUnvisited vis₂ q₂ t.2.2
  (vis₃, q₃, steps + 3)

/-- Process all triangles incident to a popped vertex `v`. -/
def visitTriangleList {n : ℕ} :
    List (Fin n × Fin n × Fin n) → Array Bool → List (Fin n) → ℕ →
      Array Bool × List (Fin n) × ℕ
  | [], vis, q, steps => (vis, q, steps)
  | t :: rest, vis, q, steps =>
    let (vis₁, q₁, steps₁) := visitTriangle vis q steps t
    visitTriangleList rest vis₁ q₁ steps₁

/-- Bounded-fuel queue BFS over the per-vertex triangle lists `inc` (`partition.tex`, lines
331–334 and 372). With `fuel = n`, every vertex is popped at most once so the queue is guaranteed
to drain completely. -/
def bfsTriangles {n : ℕ} (inc : Array (List (Fin n × Fin n × Fin n))) :
    ℕ → Array Bool → List (Fin n) → ℕ → Array Bool × List (Fin n) × ℕ
  | 0, vis, q, steps => (vis, q, steps)
  | _ + 1, vis, [], steps => (vis, [], steps)
  | fuel + 1, vis, v :: q, steps =>
    let ts := getInc inc v
    let (vis', q', steps') := visitTriangleList ts vis q (steps + 1)
    bfsTriangles inc fuel vis' q' steps'

/-- Find the first vertex `v : Fin n` satisfying predicate `p`. -/
def findFin (n : ℕ) (p : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? p

private lemma findFin_eq_some_iff {n : ℕ} {p : Fin n → Bool} {v : Fin n} :
    findFin n p = some v → p v = true :=
  fun h ↦ (List.find?_eq_some_iff_append.mp h).1

private lemma findFin_eq_none_iff {n : ℕ} {p : Fin n → Bool} :
    findFin n p = none ↔ ∀ v : Fin n, p v = false := by
  simp [findFin, List.find?_eq_none]

/-- Faithful implementation of **Algorithm 1** (`partition.tex`, lines 310–342 and 365–375)
parameterized by the enumerated triangle list `tris` of a graph on `Fin n`. -/
def convexTwoPartitionFromTriangles (n : ℕ) (tris : List (Fin n × Fin n × Fin n)) :
    TriangleAlgResult n :=
  let inc := buildTriangleIncidence n tris
  let buildSteps := n + 3 * tris.length
  let workMem := (n + 3 * tris.length) + n + n
  match findFin n (fun v ↦ (getInc inc v).isEmpty) with
  | some v =>
    { partition := some (fun u ↦ u == v)
      postSteps := buildSteps + n
      workingMemory := workMem }
  | none =>
    match tris with
    | [] =>
      { partition := none
        postSteps := buildSteps + n
        workingMemory := workMem }
    | t₀ :: _ =>
      let vis₀ := Array.replicate n false
      let (vis₁, q₁, seedSteps) := visitTriangle vis₀ [] (buildSteps + n) t₀
      let (visF, _, bfsSteps) := bfsTriangles inc n vis₁ q₁ seedSteps
      let checkSteps := bfsSteps + n
      match findFin n (fun v ↦ !(getVis visF v)) with
      | some _ =>
        { partition := some (fun v ↦ getVis visF v)
          postSteps := checkSteps
          workingMemory := workMem }
      | none =>
        { partition := none
          postSteps := checkSteps
          workingMemory := workMem }

/-! ### Invariant proofs for `bfsTriangles` -/

private lemma enqueueIfUnvisited_spec {n : ℕ} (vis : Array Bool) (hsz : vis.size = n)
    (q : List (Fin n)) (u : Fin n) (popped : List (Fin n))
    (hq : q.Nodup) (hdisj : ∀ x, x ∈ popped → x ∉ q)
    (hvis : ∀ x : Fin n, getVis vis x = true ↔ x ∈ popped ∨ x ∈ q) :
    let res := enqueueIfUnvisited vis q u
    res.1.size = n ∧
      res.2.Nodup ∧
      (∀ x, x ∈ popped → x ∉ res.2) ∧
      (∀ x : Fin n, getVis res.1 x = true ↔ x ∈ popped ∨ x ∈ res.2) ∧
      getVis res.1 u = true ∧
      (∀ x : Fin n, getVis res.1 x = true ↔ getVis vis x = true ∨ x = u) := by
  have hu : u.1 < vis.size := hsz ▸ u.2
  simp only [enqueueIfUnvisited, hu, ↓reduceDIte]
  have hgu : getVis vis u = vis[u.1]'hu := by simp [getVis, hu]
  by_cases hvu : vis[u.1]'hu = true
  · simp only [hvu, ↓reduceIte]
    refine ⟨hsz, hq, hdisj, hvis, hgu ▸ hvu, fun x ↦ ?_⟩
    constructor
    · exact Or.inl
    · rintro (hx | rfl)
      · exact hx
      · exact hgu ▸ hvu
  · have hvu_false : vis[u.1]'hu = false := Bool.eq_false_iff.mpr hvu
    simp only [hvu_false, Bool.false_eq_true, ↓reduceIte]
    have hsz' : (vis.set u.1 true hu).size = n := by simp [Array.size_set, hsz]
    have hget_set : ∀ x : Fin n,
        getVis (vis.set u.1 true hu) x = if x = u then true else getVis vis x := by
      intro x
      have hx1 : x.1 < vis.size := hsz ▸ x.2
      have hx2 : x.1 < (vis.set u.1 true hu).size := by rw [hsz']; exact x.2
      simp only [getVis, hx1, hx2, ↓reduceDIte]
      rw [Array.getElem_set]
      by_cases hux : u.1 = x.1
      · have hxe : x = u := Fin.ext hux.symm
        simp [hux, hxe]
      · have hne : x ≠ u := fun h ↦ hux (congrArg Fin.val h.symm)
        simp [hux, hne]
    have hunot : u ∉ popped ∧ u ∉ q := by
      have := (hvis u).not.mp (hgu ▸ hvu)
      tauto
    refine ⟨hsz', List.nodup_cons.mpr ⟨hunot.2, hq⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, not_or]
      exact ⟨fun hxu ↦ hunot.1 (hxu ▸ hx), hdisj x hx⟩
    · intro x
      rw [hget_set x]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu, hvis x]
    · simp [hget_set u]
    · intro x
      rw [hget_set x]
      by_cases hxu : x = u <;> simp [hxu]

private lemma visitTriangle_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (vis : Array Bool) (hsz : vis.size = n) (q : List (Fin n)) (steps : ℕ)
    (t : Fin n × Fin n × Fin n) (popped : List (Fin n))
    (hq : q.Nodup) (hdisj : ∀ x, x ∈ popped → x ∉ q)
    (hvis : ∀ x : Fin n, getVis vis x = true ↔ x ∈ popped ∨ x ∈ q)
    (T₀ : {T : Finset (Fin n) // G.IsNClique 3 T})
    (hreach : ∀ x : Fin n, getVis vis x = true →
      ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
        (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1)
    (ht_reach : ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
      (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ ∀ u ∈ triVerts t, u ∈ T.1) :
    let res := visitTriangle vis q steps t
    res.1.size = n ∧
      res.2.1.Nodup ∧
      (∀ x, x ∈ popped → x ∉ res.2.1) ∧
      (∀ x : Fin n, getVis res.1 x = true ↔ x ∈ popped ∨ x ∈ res.2.1) ∧
      (∀ x : Fin n, getVis vis x = true → getVis res.1 x = true) ∧
      (∀ u ∈ triVerts t, getVis res.1 u = true) ∧
      (∀ x : Fin n, getVis res.1 x = true →
        ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
          (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1) ∧
      res.2.2 = steps + 3 := by
  dsimp only [visitTriangle]
  obtain ⟨hsz1, hq1, hd1, hv1, hu1, hiff1⟩ :=
    enqueueIfUnvisited_spec vis hsz q t.1 popped hq hdisj hvis
  set r1 := enqueueIfUnvisited vis q t.1
  obtain ⟨hsz2, hq2, hd2, hv2, hu2, hiff2⟩ :=
    enqueueIfUnvisited_spec r1.1 hsz1 r1.2 t.2.1 popped hq1 hd1 hv1
  set r2 := enqueueIfUnvisited r1.1 r1.2 t.2.1
  obtain ⟨hsz3, hq3, hd3, hv3, hu3, hiff3⟩ :=
    enqueueIfUnvisited_spec r2.1 hsz2 r2.2 t.2.2 popped hq2 hd2 hv2
  refine ⟨hsz3, hq3, hd3, hv3, ?_, ?_, ?_, rfl⟩
  · intro x hx
    exact (hiff3 x).mpr (Or.inl ((hiff2 x).mpr (Or.inl ((hiff1 x).mpr (Or.inl hx)))))
  · intro u hu
    simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact (hiff3 t.1).mpr (Or.inl ((hiff2 t.1).mpr (Or.inl hu1)))
    · exact (hiff3 t.2.1).mpr (Or.inl hu2)
    · exact hu3
  · intro x hx
    rcases (hiff3 x).mp hx with hx2 | rfl
    · rcases (hiff2 x).mp hx2 with hx1 | rfl
      · rcases (hiff1 x).mp hx1 with hx0 | rfl
        · exact hreach x hx0
        · rcases ht_reach with ⟨T, hTr, hTu⟩
          exact ⟨T, hTr, hTu t.1 (by simp [triVerts])⟩
      · rcases ht_reach with ⟨T, hTr, hTu⟩
        exact ⟨T, hTr, hTu t.2.1 (by simp [triVerts])⟩
    · rcases ht_reach with ⟨T, hTr, hTu⟩
      exact ⟨T, hTr, hTu t.2.2 (by simp [triVerts])⟩

private lemma visitTriangleList_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (ts : List (Fin n × Fin n × Fin n))
    (vis : Array Bool) (hsz : vis.size = n) (q : List (Fin n)) (steps : ℕ)
    (popped : List (Fin n))
    (hq : q.Nodup) (hdisj : ∀ x, x ∈ popped → x ∉ q)
    (hvis : ∀ x : Fin n, getVis vis x = true ↔ x ∈ popped ∨ x ∈ q)
    (T₀ : {T : Finset (Fin n) // G.IsNClique 3 T})
    (hreach : ∀ x : Fin n, getVis vis x = true →
      ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
        (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1)
    (hts : ∀ t ∈ ts, ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
      (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ ∀ u ∈ triVerts t, u ∈ T.1) :
    let res := visitTriangleList ts vis q steps
    res.1.size = n ∧
      res.2.1.Nodup ∧
      (∀ x, x ∈ popped → x ∉ res.2.1) ∧
      (∀ x : Fin n, getVis res.1 x = true ↔ x ∈ popped ∨ x ∈ res.2.1) ∧
      (∀ x : Fin n, getVis vis x = true → getVis res.1 x = true) ∧
      (∀ t ∈ ts, ∀ u ∈ triVerts t, getVis res.1 u = true) ∧
      (∀ x : Fin n, getVis res.1 x = true →
        ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
          (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1) ∧
      res.2.2 = steps + 3 * ts.length := by
  induction ts generalizing vis q steps with
  | nil =>
    exact ⟨hsz, hq, hdisj, hvis, fun _ hx ↦ hx, fun _ ht ↦ by simp at ht, hreach,
      by simp [visitTriangleList]⟩
  | cons t rest ih =>
    dsimp only [visitTriangleList]
    have ht0 := hts t (by simp)
    obtain ⟨hsz1, hq1, hd1, hv1, hmono1, htvis1, hreach1, hst1⟩ :=
      visitTriangle_spec vis hsz q steps t popped hq hdisj hvis T₀ hreach ht0
    set r1 := visitTriangle vis q steps t
    obtain ⟨hsz2, hq2, hd2, hv2, hmono2, htvis2, hreach2, hst2⟩ :=
      ih r1.1 hsz1 r1.2.1 r1.2.2 hq1 hd1 hv1 hreach1 (fun t' ht' ↦ hts t' (by simp [ht']))
    refine ⟨hsz2, hq2, hd2, hv2, fun x hx ↦ hmono2 x (hmono1 x hx), ?_, hreach2, ?_⟩
    · intro t' ht' u hu
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact hmono2 u (htvis1 u hu)
      · exact htvis2 t' ht' u hu
    · rw [hst2, hst1]
      simp only [List.length_cons]
      omega

private lemma bfsTriangles_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {tris : List (Fin n × Fin n × Fin n)} (hvalid : ValidTriangleList G tris)
    (T₀ : {T : Finset (Fin n) // G.IsNClique 3 T})
    (fuel : ℕ) (vis : Array Bool) (hsz : vis.size = n) (q : List (Fin n)) (steps : ℕ)
    (popped : List (Fin n))
    (hpop : popped.Nodup) (hq : q.Nodup) (hdisj : ∀ x, x ∈ popped → x ∉ q)
    (hvis : ∀ x : Fin n, getVis vis x = true ↔ x ∈ popped ∨ x ∈ q)
    (hclosed : ∀ v ∈ popped, ∀ t ∈ tris, v ∈ triVerts t → ∀ u ∈ triVerts t,
      getVis vis u = true)
    (hreach : ∀ x : Fin n, getVis vis x = true →
      ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
        (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1)
    (hfuel : popped.length + fuel ≥ n) :
    let inc := buildTriangleIncidence n tris
    let res := bfsTriangles inc fuel vis q steps
    ∃ popped' : List (Fin n),
      res.1.size = n ∧
      res.2.1 = [] ∧
      popped'.Nodup ∧
      popped ⊆ popped' ∧
      (∀ x : Fin n, getVis res.1 x = true ↔ x ∈ popped') ∧
      (∀ x : Fin n, getVis vis x = true → getVis res.1 x = true) ∧
      (∀ v ∈ popped', ∀ t ∈ tris, v ∈ triVerts t → ∀ u ∈ triVerts t, getVis res.1 u = true) ∧
      (∀ x : Fin n, getVis res.1 x = true →
        ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
          (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1) ∧
      res.2.2 ≤ steps + (popped'.length - popped.length) +
        3 * ∑ v ∈ popped'.toFinset \ popped.toFinset, (getInc inc v).length := by
  induction fuel generalizing vis q steps popped with
  | zero =>
    have hq_nil : q = [] := by
      by_contra hne
      rcases List.exists_cons_of_ne_nil hne with ⟨v, q', rfl⟩
      have hcard : (popped.toFinset ∪ (v :: q').toFinset).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (popped.toFinset ∪ (v :: q').toFinset)
      have hdj : Disjoint popped.toFinset (v :: q').toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hdisj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
      rw [Finset.card_union_of_disjoint hdj, List.toFinset_card_of_nodup hpop,
        List.toFinset_card_of_nodup hq] at hcard
      simp only [List.length_cons] at hcard
      omega
    subst hq_nil
    refine ⟨popped, hsz, rfl, hpop, fun _ hx ↦ hx, ?_, fun _ hx ↦ hx, hclosed, hreach,
      by simp [bfsTriangles]⟩
    intro x; change getVis vis x = true ↔ _; simpa using hvis x
  | succ k ih =>
    cases q with
    | nil =>
      refine ⟨popped, hsz, rfl, hpop, fun _ hx ↦ hx, ?_, fun _ hx ↦ hx, hclosed, hreach,
        by simp [bfsTriangles]⟩
      intro x; change getVis vis x = true ↔ _; simpa using hvis x
    | cons v q' =>
      set inc := buildTriangleIncidence n tris
      simp only [bfsTriangles]
      have hq'_nodup : q'.Nodup := (List.nodup_cons.mp hq).2
      have hv_not_q' : v ∉ q' := (List.nodup_cons.mp hq).1
      have hv_not_pop : v ∉ popped := fun h ↦ hdisj v h (by simp)
      have hpop1_nodup : (v :: popped).Nodup := List.nodup_cons.mpr ⟨hv_not_pop, hpop⟩
      have hdisj1 : ∀ x, x ∈ v :: popped → x ∉ q' := by
        intro x hx hxq'
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hv_not_q' hxq'
        · exact hdisj x hx (by simp [hxq'])
      have hvis1 : ∀ x : Fin n, getVis vis x = true ↔ x ∈ v :: popped ∨ x ∈ q' := by
        intro x
        rw [hvis x]
        simp only [List.mem_cons]
        tauto
      have hts_reach : ∀ t ∈ getInc inc v,
          ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
            (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ ∀ u ∈ triVerts t, u ∈ T.1 := by
        intro t ht
        have ⟨ht_in, hv_in⟩ := (mem_getInc_buildTriangleIncidence_iff n tris v t).mp ht
        have ⟨h12, h13, h23⟩ := hvalid.1 t ht_in
        let Tt : {T : Finset (Fin n) // G.IsNClique 3 T} :=
          ⟨{t.1, t.2.1, t.2.2}, isNClique_three_of_adj h12 h13 h23⟩
        have hv_vis : getVis vis v = true := (hvis v).mpr (Or.inr (by simp))
        rcases hreach v hv_vis with ⟨Tv, hTv_reach, hvTv⟩
        have hvTt : v ∈ Tt.1 := by
          simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hv_in
          simp [Tt, hv_in]
        have hTt_reach : (triangleGraph G).Reachable (.inl T₀) (.inl Tt) := by
          by_cases heq : Tv = Tt
          · exact heq ▸ hTv_reach
          · exact hTv_reach.trans (SimpleGraph.Adj.reachable ⟨heq, v, hvTv, hvTt⟩)
        refine ⟨Tt, hTt_reach, fun u hu ↦ ?_⟩
        simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
        simp [Tt, hu]
      obtain ⟨hsz1, hq1, hd1, hv1, hmono1, htvis1, hreach1, hst1⟩ :=
        visitTriangleList_spec (getInc inc v) vis hsz q' (steps + 1) (v :: popped)
          hq'_nodup hdisj1 hvis1 T₀ hreach hts_reach
      set r1 := visitTriangleList (getInc inc v) vis q' (steps + 1)
      have hclosed1 : ∀ w ∈ v :: popped, ∀ t ∈ tris, w ∈ triVerts t → ∀ u ∈ triVerts t,
          getVis r1.1 u = true := by
        intro w hw t ht hwt u hu
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact htvis1 t ((mem_getInc_buildTriangleIncidence_iff n tris w t).mpr ⟨ht, hwt⟩) u hu
        · exact hmono1 u (hclosed w hw t ht hwt u hu)
      have hfuel1 : (v :: popped).length + k ≥ n := by
        simp only [List.length_cons]
        omega
      obtain ⟨poppedF, hszF, hqF, hpopF, hsubF, hvisF, hmonoF, hclosedF, hreachF, hstF⟩ :=
        ih r1.1 hsz1 r1.2.1 r1.2.2 (v :: popped) hpop1_nodup hq1 hd1 hv1 hclosed1 hreach1 hfuel1
      refine ⟨poppedF, hszF, hqF, hpopF, fun x hx ↦ hsubF (by simp [hx]), hvisF,
        fun x hx ↦ hmonoF x (hmono1 x hx), hclosedF, hreachF, ?_⟩
      have hv_memF : v ∈ poppedF := hsubF (by simp)
      have hlen_le : popped.length + 1 ≤ poppedF.length := by
        have h1 : (v :: popped).toFinset.card ≤ poppedF.toFinset.card :=
          Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsubF (List.mem_toFinset.mp hx))
        rw [List.toFinset_card_of_nodup hpop1_nodup, List.toFinset_card_of_nodup hpopF] at h1
        simpa using h1
      have hsdiff :
          poppedF.toFinset \ popped.toFinset =
            insert v (poppedF.toFinset \ (v :: popped).toFinset) := by
        ext x
        simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hxF, hxnot⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxF, by tauto⟩
        · rintro (rfl | ⟨hxF, hxnot⟩)
          · exact ⟨hv_memF, hv_not_pop⟩
          · exact ⟨hxF, fun h ↦ hxnot (Or.inr h)⟩
      have hv_not_sdiff : v ∉ poppedF.toFinset \ (v :: popped).toFinset := by simp
      have hsum_eq :
          ∑ w ∈ poppedF.toFinset \ popped.toFinset, (getInc inc w).length =
          (getInc inc v).length +
            ∑ w ∈ poppedF.toFinset \ (v :: popped).toFinset, (getInc inc w).length := by
        rw [hsdiff, Finset.sum_insert hv_not_sdiff]
      have hlen_eq : (v :: popped).length = popped.length + 1 := List.length_cons
      change (bfsTriangles inc k r1.1 r1.2.1 r1.2.2).2.2 ≤ _
      omega

/-- **Theorem 5** (`partition.tex`, lines 345–359): correctness of
`convexTwoPartitionFromTriangles` for any finite graph `G` on `Fin n` (`2 ≤ n`) and any valid
triangle enumeration `tris` of `G`. -/
theorem convexTwoPartitionFromTriangles_correct {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} {tris : List (Fin n × Fin n × Fin n)}
    (hvalid : ValidTriangleList G tris) :
    let res := convexTwoPartitionFromTriangles n tris
    (∀ f : Fin n → Bool, res.partition = some f →
      IsDeltaConvexPartition G 2 (fun i ↦ if i = 0 then {v | f v = true} else {v | f v = false})) ∧
    (res.partition.isSome ↔ ∃ V_fam : Fin 2 → Set (Fin n), IsDeltaConvexPartition G 2 V_fam) := by
  dsimp only [convexTwoPartitionFromTriangles]
  set inc := buildTriangleIncidence n tris
  have hExtreme_iff : ∀ v : Fin n, (getInc inc v).isEmpty = true ↔ IsDeltaExtreme G v := by
    intro v
    rw [List.isEmpty_iff, isDeltaExtreme_iff_not_mem_triangle]
    constructor
    · intro hempty u w hvu hvw huw
      rcases hvalid.2 v u w hvu hvw huw with ⟨t, ht, hv_in, -, -⟩
      have hmem : t ∈ getInc inc v :=
        (mem_getInc_buildTriangleIncidence_iff n tris v t).mpr ⟨ht, hv_in⟩
      rw [hempty] at hmem
      simp at hmem
    · intro hno
      cases hlist : getInc inc v with
      | nil => rfl
      | cons t rest =>
        have hmem : t ∈ getInc inc v := by rw [hlist]; simp
        have ⟨ht, hv_in⟩ := (mem_getInc_buildTriangleIncidence_iff n tris v t).mp hmem
        have ⟨h12, h13, h23⟩ := hvalid.1 t ht
        simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact False.elim (hno h12 h13 h23)
        · exact False.elim (hno h12.symm h23 h13)
        · exact False.elim (hno h13.symm h23.symm h12)
  cases hfind : findFin n (fun v ↦ (getInc inc v).isEmpty) with
  | some v =>
    have hv_ext : IsDeltaExtreme G v := (hExtreme_iff v).mp (findFin_eq_some_iff hfind)
    have hnt : Nontrivial (Fin n) := by
      refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩⟩
      intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    rcases exists_ne v with ⟨w, hwv⟩
    have hpart : IsDeltaConvexPartition G 2
        (fun i ↦ if i = 0 then {u : Fin n | (u == v) = true}
          else {u : Fin n | (u == v) = false}) := by
      refine isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · have heq : {u : Fin n | (u == v) = true} = {v} := by ext u; simp
          change IsDeltaConvex G {u : Fin n | (u == v) = true}
          rw [heq]; exact isDeltaConvex_singleton G v
        · have heq : {u : Fin n | (u == v) = false} = {v}ᶜ := by ext u; simp
          change IsDeltaConvex G {u : Fin n | (u == v) = false}
          rw [heq]; exact isDeltaExtreme_iff.mp hv_ext
      · intro i
        fin_cases i
        · exact ⟨v, by simp⟩
        · exact ⟨w, by simpa using hwv⟩
      · intro i j hij
        rw [Function.onFun]
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by simp_all
        · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by simp_all
        · exact False.elim (hij rfl)
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact ⟨0, by simp [hxv]⟩
        · exact ⟨1, by simp [hxv]⟩
    refine ⟨?_, ?_⟩
    · intro f hf
      cases Option.some.inj hf
      exact hpart
    · simp only [Option.isSome_some, true_iff]
      exact ⟨_, hpart⟩
  | none =>
    have hno_ext : ∀ v : Fin n, ¬ IsDeltaExtreme G v := by
      intro v hv
      have hfalse := (findFin_eq_none_iff.mp hfind) v
      have htrue := (hExtreme_iff v).mpr hv
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    cases htris : tris with
    | nil =>
      exfalso
      have h0 := hno_ext ⟨0, by omega⟩
      rw [isDeltaExtreme_iff_not_mem_triangle] at h0
      push Not at h0
      rcases h0 with ⟨u, w, h0u, h0w, huw⟩
      rcases hvalid.2 ⟨0, by omega⟩ u w h0u h0w huw with ⟨t, ht, -⟩
      rw [htris] at ht
      simp at ht
    | cons t₀ rest =>
      have ht₀_adj : G.Adj t₀.1 t₀.2.1 ∧ G.Adj t₀.1 t₀.2.2 ∧ G.Adj t₀.2.1 t₀.2.2 :=
        hvalid.1 t₀ (by simp [htris])
      let T₀ : {T : Finset (Fin n) // G.IsNClique 3 T} :=
        ⟨{t₀.1, t₀.2.1, t₀.2.2}, isNClique_three_of_adj ht₀_adj.1 ht₀_adj.2.1 ht₀_adj.2.2⟩
      have hsz0 : (Array.replicate n false).size = n := by simp
      have hvis0 : ∀ x : Fin n, getVis (Array.replicate n false) x = true ↔
          x ∈ ([] : List (Fin n)) ∨ x ∈ ([] : List (Fin n)) := by
        intro x; simp [getVis]
      have hreach0 : ∀ x : Fin n, getVis (Array.replicate n false) x = true →
          ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
            (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1 := by
        intro x hx; simp [getVis] at hx
      have ht₀_reach : ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
          (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ ∀ u ∈ triVerts t₀, u ∈ T.1 := by
        refine ⟨T₀, SimpleGraph.Reachable.refl _, fun u hu ↦ ?_⟩
        simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
        simp [T₀, hu]
      obtain ⟨hsz1, hq1, hd1, hv1, -, htvis1, hreach1, -⟩ :=
        visitTriangle_spec (Array.replicate n false) hsz0 [] (n + 3 * (t₀ :: rest).length + n)
          t₀ [] List.nodup_nil (fun _ h ↦ by simp at h) hvis0 T₀ hreach0 ht₀_reach
      set r1 := visitTriangle (Array.replicate n false) [] (n + 3 * (t₀ :: rest).length + n) t₀
      have hvalid' : ValidTriangleList G (t₀ :: rest) := htris ▸ hvalid
      obtain ⟨poppedF, -, -, -, -, hvisF, hmonoF, hclosedF, hreachF, -⟩ :=
        bfsTriangles_spec hvalid' T₀ n r1.1 hsz1 r1.2.1 r1.2.2 [] List.nodup_nil hq1 hd1 hv1
          (fun _ h ↦ by simp at h) hreach1 (by simp)
      set rF := bfsTriangles (buildTriangleIncidence n (t₀ :: rest)) n r1.1 r1.2.1 r1.2.2
      have hinc_eq : inc = buildTriangleIncidence n (t₀ :: rest) := by rw [← htris]
      simp only [hinc_eq]
      cases hcheck : findFin n (fun v ↦ !(getVis rF.1 v)) with
      | some w =>
        have hw_false : getVis rF.1 w = false := by
          have h1 := findFin_eq_some_iff hcheck
          simpa using h1
        let f : Fin n → Bool := fun v ↦ getVis rF.1 v
        have hS₁_ne : {v : Fin n | f v = true}.Nonempty :=
          ⟨t₀.1, hmonoF t₀.1 (htvis1 t₀.1 (by simp [triVerts]))⟩
        have hS₂_ne : {v : Fin n | f v = false}.Nonempty := ⟨w, hw_false⟩
        have hdisj : Disjoint {v : Fin n | f v = true} {v : Fin n | f v = false} :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by simp_all
        have huniv : {v : Fin n | f v = true} ∪ {v : Fin n | f v = false} = Set.univ := by
          ext x; cases hfx : f x <;> simp [hfx]
        have hconv : IsDeltaConvex G {v : Fin n | f v = true} ∧
            IsDeltaConvex G {v : Fin n | f v = false} := by
          apply (isDeltaConvexPartition_pair_iff_forall_triangle hS₁_ne hS₂_ne hdisj huniv).mpr
          intro T hT
          rcases Finset.card_eq_three.mp hT.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
          have h1 : G.Adj a b := hT.1 (by simp) (by simp) hab
          have h2 : G.Adj a c := hT.1 (by simp) (by simp) hac
          have h3 : G.Adj b c := hT.1 (by simp) (by simp) hbc
          rcases hvalid'.2 a b c h1 h2 h3 with ⟨t, ht, ha_t, hb_t, hc_t⟩
          by_cases hfa : f a = true
          · left
            have hapop : a ∈ poppedF := (hvisF a).mp hfa
            have hfb : f b = true := hclosedF a hapop t ht ha_t b hb_t
            have hfc : f c = true := hclosedF a hapop t ht ha_t c hc_t
            have hsub : (({a, b, c} : Finset (Fin n)) : Set (Fin n)) ⊆ {v | f v = true} := by
              intro x hx
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            exact ⟨hsub, hdisj.mono_left hsub⟩
          · right
            have hfa_f : f a = false := Bool.eq_false_iff.mpr hfa
            have hfb_f : f b = false := by
              by_contra hnb
              have hfb : f b = true := Bool.eq_true_of_not_eq_false hnb
              have hbpop : b ∈ poppedF := (hvisF b).mp hfb
              exact hfa (hclosedF b hbpop t ht hb_t a ha_t)
            have hfc_f : f c = false := by
              by_contra hnc
              have hfc : f c = true := Bool.eq_true_of_not_eq_false hnc
              have hcpop : c ∈ poppedF := (hvisF c).mp hfc
              exact hfa (hclosedF c hcpop t ht hc_t a ha_t)
            have hsub : (({a, b, c} : Finset (Fin n)) : Set (Fin n)) ⊆ {v | f v = false} := by
              intro x hx
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            exact ⟨hsub, hdisj.symm.mono_left hsub⟩
        have hpart : IsDeltaConvexPartition G 2
            (fun i ↦ if i = 0 then {v | f v = true} else {v | f v = false}) := by
          refine isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
          · intro i
            fin_cases i
            · simpa using hconv.1
            · simpa using hconv.2
          · intro i
            fin_cases i
            · simpa using hS₁_ne
            · simpa using hS₂_ne
          · intro i j hij
            rw [Function.onFun]
            fin_cases i <;> fin_cases j
            · exact False.elim (hij rfl)
            · simpa using hdisj
            · simpa using hdisj.symm
            · exact False.elim (hij rfl)
          · ext x
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            cases hfx : f x
            · exact ⟨1, by simp [hfx]⟩
            · exact ⟨0, by simp [hfx]⟩
        dsimp only
        refine ⟨?_, ?_⟩
        · intro g hg
          cases Option.some.inj hg
          exact hpart
        · simp only [Option.isSome_some, true_iff]
          exact ⟨_, hpart⟩
      | none =>
        have hall_true : ∀ v : Fin n, getVis rF.1 v = true := by
          intro v
          have h1 := (findFin_eq_none_iff.mp hcheck) v
          simpa using h1
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have hconn : (triangleGraph G).Connected := by
          have : Nonempty (TriangleGraphVertex G) := nonempty_triangleGraphVertex G
          refine ⟨fun a b ↦ ?_⟩
          have hreach_all : ∀ x : TriangleGraphVertex G,
              (triangleGraph G).Reachable (.inl T₀) x := by
            intro x
            cases x with
            | inr v => exact False.elim (hno_ext v.1 v.2)
            | inl Tx =>
              rcases Finset.card_eq_three.mp Tx.2.2 with ⟨u, _, _, _, _, _, hu⟩
              have huTx : u ∈ Tx.1 := by rw [hu]; simp
              rcases hreachF u (hall_true u) with ⟨Tu, hTu, huTu⟩
              by_cases heq : Tu = Tx
              · exact heq ▸ hTu
              · exact hTu.trans (SimpleGraph.Adj.reachable ⟨heq, u, huTu, huTx⟩)
          exact (hreach_all a).symm.trans (hreach_all b)
        dsimp only
        refine ⟨fun _ h ↦ by simp at h, ?_⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        exact (exists_isDeltaConvexPartition_two_iff_not_connected_triangleGraph G).not.mpr
          (not_not.mpr hconn)

/-- Exact linear upper bound on the post-enumeration step count of
`convexTwoPartitionFromTriangles`: `postSteps ≤ 4 * n + 12 * tris.length + 3`. -/
theorem convexTwoPartitionFromTriangles_steps_le {n : ℕ}
    {G : SimpleGraph (Fin n)} {tris : List (Fin n × Fin n × Fin n)}
    (hvalid : ValidTriangleList G tris) :
    (convexTwoPartitionFromTriangles n tris).postSteps ≤ 4 * n + 12 * tris.length + 3 := by
  unfold convexTwoPartitionFromTriangles
  dsimp only
  set inc := buildTriangleIncidence n tris
  cases findFin n (fun v ↦ (getInc inc v).isEmpty) with
  | some _ => dsimp; omega
  | none =>
    cases htris : tris with
    | nil => dsimp; omega
    | cons t₀ rest =>
      have ht₀_adj : G.Adj t₀.1 t₀.2.1 ∧ G.Adj t₀.1 t₀.2.2 ∧ G.Adj t₀.2.1 t₀.2.2 :=
        hvalid.1 t₀ (by simp [htris])
      let T₀ : {T : Finset (Fin n) // G.IsNClique 3 T} :=
        ⟨{t₀.1, t₀.2.1, t₀.2.2}, isNClique_three_of_adj ht₀_adj.1 ht₀_adj.2.1 ht₀_adj.2.2⟩
      have hsz0 : (Array.replicate n false).size = n := by simp
      have hvis0 : ∀ x : Fin n, getVis (Array.replicate n false) x = true ↔
          x ∈ ([] : List (Fin n)) ∨ x ∈ ([] : List (Fin n)) := fun x ↦ by simp [getVis]
      have hreach0 : ∀ x : Fin n, getVis (Array.replicate n false) x = true →
          ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
            (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ x ∈ T.1 :=
        fun x hx ↦ by simp [getVis] at hx
      have ht₀_reach : ∃ T : {T : Finset (Fin n) // G.IsNClique 3 T},
          (triangleGraph G).Reachable (.inl T₀) (.inl T) ∧ ∀ u ∈ triVerts t₀, u ∈ T.1 := by
        refine ⟨T₀, SimpleGraph.Reachable.refl _, fun u hu ↦ ?_⟩
        simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
        simp [T₀, hu]
      obtain ⟨hsz1, hq1, hd1, hv1, -, -, hreach1, hst1⟩ :=
        visitTriangle_spec (Array.replicate n false) hsz0 [] (n + 3 * (t₀ :: rest).length + n)
          t₀ [] List.nodup_nil (fun _ h ↦ by simp at h) hvis0 T₀ hreach0 ht₀_reach
      set r1 := visitTriangle (Array.replicate n false) [] (n + 3 * (t₀ :: rest).length + n) t₀
      have hvalid' : ValidTriangleList G (t₀ :: rest) := htris ▸ hvalid
      obtain ⟨poppedF, _, _, hpopF, _, _, _, _, _, hstF⟩ :=
        bfsTriangles_spec hvalid' T₀ n r1.1 hsz1 r1.2.1 r1.2.2 [] List.nodup_nil hq1 hd1 hv1
          (fun _ h ↦ by simp at h) hreach1 (by simp)
      set rF := bfsTriangles (buildTriangleIncidence n (t₀ :: rest)) n r1.1 r1.2.1 r1.2.2
      have hpop_le : poppedF.length ≤ n := by
        have h1 : poppedF.toFinset.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ poppedF.toFinset
        rwa [List.toFinset_card_of_nodup hpopF] at h1
      have hsum_le :
          ∑ v ∈ poppedF.toFinset \ ([] : List (Fin n)).toFinset,
            (getInc (buildTriangleIncidence n (t₀ :: rest)) v).length ≤
          3 * (t₀ :: rest).length := by
        calc
          ∑ v ∈ poppedF.toFinset \ ([] : List (Fin n)).toFinset,
              (getInc (buildTriangleIncidence n (t₀ :: rest)) v).length
            ≤ ∑ v : Fin n, (getInc (buildTriangleIncidence n (t₀ :: rest)) v).length := by
            rw [← Finset.sum_sdiff
              (Finset.subset_univ (poppedF.toFinset \ ([] : List (Fin n)).toFinset))]
            exact Nat.le_add_left _ _
          _ = 3 * (t₀ :: rest).length :=
            sum_length_getInc_buildTriangleIncidence n (t₀ :: rest)
      have hinc_eq : inc = buildTriangleIncidence n (t₀ :: rest) := by rw [← htris]
      have hrF_bound : rF.2.2 + n ≤ 4 * n + 12 * (t₀ :: rest).length + 3 := by
        simp only [List.length_nil, Nat.sub_zero] at hstF
        omega
      dsimp only
      rw [hinc_eq]
      split <;> exact hrF_bound

/-- Exact linear auxiliary working memory of `convexTwoPartitionFromTriangles`:
`workingMemory = 3 * n + 3 * tris.length`. -/
theorem convexTwoPartitionFromTriangles_memory_eq (n : ℕ) (tris : List (Fin n × Fin n × Fin n)) :
    (convexTwoPartitionFromTriangles n tris).workingMemory = 3 * n + 3 * tris.length := by
  unfold convexTwoPartitionFromTriangles
  dsimp only
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · split <;> (dsimp; omega)

/-- **Theorem 6** (`partition.tex`, lines 361–375): for any triangle-enumeration algorithm on a
graph `G` on `Fin n` (`2 ≤ n`) whose time `T_enum` and memory `M_enum` satisfy the natural lower
bounds `n + tris.length ≤ T_enum` and `n + tris.length ≤ M_enum` (reading the `n` vertices and
enumerating/storing the triangle list `tris`), the combined time `T_total = T_enum + postSteps` and
memory `M_total = M_enum + workingMemory` of Algorithm 1 are within universal constant factors of
`(T_enum, M_enum)`:
`T_enum ≤ T_total ≤ 15 * T_enum` and `M_enum ≤ M_total ≤ 4 * M_enum`. -/
theorem convexTwoPartitionFromTriangles_asymptotic_equiv {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} {tris : List (Fin n × Fin n × Fin n)}
    (hvalid : ValidTriangleList G tris)
    {T_enum M_enum : ℕ}
    (hT : n + tris.length ≤ T_enum) (hM : n + tris.length ≤ M_enum) :
    let res := convexTwoPartitionFromTriangles n tris
    T_enum ≤ T_enum + res.postSteps ∧ T_enum + res.postSteps ≤ 15 * T_enum ∧
    M_enum ≤ M_enum + res.workingMemory ∧ M_enum + res.workingMemory ≤ 4 * M_enum := by
  have hsteps := convexTwoPartitionFromTriangles_steps_le hvalid
  have hmem := convexTwoPartitionFromTriangles_memory_eq n tris
  refine ⟨Nat.le_add_right _ _, ?_, Nat.le_add_right _ _, ?_⟩
  · omega
  · omega

end AlgorithmAndComplexity

end Papers.arxiv_2501_16960
