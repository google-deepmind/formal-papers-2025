module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919v2, https://arxiv.org/abs/2509.03919v2, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.GroupTheory.PowerGraph.Intersection
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Nat.PrimeFin

/-!
# Difference Graphs of Groups and Cyclic-Subgroup Base Graphs

This module formalizes the foundational definitions and quotient API of Section 1 of S. Bera and
P. J. Cameron, *"On the difference of the intersection power graph and the power graph of a finite
group"* (`arXiv:2509.03919v2`), under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers:

1. **Prime divisor sets and canonical power-type graphs**:
   - `groupPrimeDivisors G` ($\pi(G)$) and `elemPrimeDivisors a` ($\pi(a)$), together with
     bridges to `Group.intersectionPowerGraph G`, `Group.powerGraph G`, and
     `Group.enhancedPowerGraph G`.
2. **Undeleted difference graph and difference graph**:
   - `undeletedDiffGraph G` ($\mathbb{D}(G) = \mathcal{G}_I(G) \setminus \mathcal{P}(G)$),
     `isolatedVertices G` ($\mathcal{I}(\mathbb{D}(G))$), `diffGraphVertex G` ($V(\mathcal{D}(G))$),
     and `diffGraph G` ($\mathcal{D}(G)$), together with isomorphism functoriality
     (`undeletedDiffGraphIso`, `diffGraphIso`).
3. **Cyclic-subgroup base graph and generator equivalence classes**:
   - `cyclicSubgroups G` ($L(G)$), `baseGraph1 G` ($\mathcal{B}_1(G)$), `baseGraphVertex G`,
     `baseGraph G` ($\mathcal{B}(G)$), generator equivalence classes `genSet a` ($\mathcal{G}_a$)
     and `cyclicGenSet G` ($\mathcal{G}(G)$), and the surjective quotient map
     `diffGraphToBaseGraph` relating adjacency and emptiness of $\mathcal{D}(G)$ and
     $\mathcal{B}(G)$.

## Main declarations

- `Papers.arxiv_2509_03919.groupPrimeDivisors`, `Papers.arxiv_2509_03919.elemPrimeDivisors`
- `Papers.arxiv_2509_03919.undeletedDiffGraph`, `Papers.arxiv_2509_03919.isolatedVertices`,
  `Papers.arxiv_2509_03919.diffGraphVertex`, `Papers.arxiv_2509_03919.diffGraph`,
  `Papers.arxiv_2509_03919.undeletedDiffGraphIso`, `Papers.arxiv_2509_03919.diffGraphIso`
- `Papers.arxiv_2509_03919.cyclicSubgroups`, `Papers.arxiv_2509_03919.baseGraph1`,
  `Papers.arxiv_2509_03919.baseGraphVertex`, `Papers.arxiv_2509_03919.baseGraph`,
  `Papers.arxiv_2509_03919.genSet`, `Papers.arxiv_2509_03919.cyclicGenSet`,
  `Papers.arxiv_2509_03919.diffGraphToBaseGraph`

## Source correspondence

- `Diff-R2_DM_-Unmarked.tex` (`arXiv:2509.03919v2`):
  - Lines 105–133 (Definition 1.1 and Remark 1.1): `groupPrimeDivisors`, `elemPrimeDivisors`,
    `powerGraph_le_intersectionPowerGraph_and_enhancedPowerGraph`.
  - Lines 141–171 (Definition 1.2 and base graph $\mathcal{B}_1(G), \mathcal{B}(G)$):
    `undeletedDiffGraph`, `isolatedVertices`, `diffGraphVertex`, `diffGraph`,
    `isEmpty_diffGraphVertex_iff_intersectionPowerGraph_eq_powerGraph`, `cyclicSubgroups`,
    `baseGraph1`, `baseGraphVertex`, `baseGraph`, `diffGraphToBaseGraph`,
    `diffGraph_adj_iff_baseGraph_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Prime Divisor Sets and Spanning-Subgraph Bridges -/

section PrimeDivisors

/-- The finite set $\pi(G)$ of prime divisors of `Nat.card G` for a type `G`. -/
noncomputable def groupPrimeDivisors (G : Type*) : Finset ℕ :=
  (Nat.card G).primeFactors

/-- Definitional expansion of `groupPrimeDivisors`. -/
theorem groupPrimeDivisors_def (G : Type*) :
    groupPrimeDivisors G = (Nat.card G).primeFactors := by
  rfl

@[simp, grind =]
theorem mem_groupPrimeDivisors_iff {G : Type*} {p : ℕ} :
    p ∈ groupPrimeDivisors G ↔ p.Prime ∧ p ∣ Nat.card G ∧ Nat.card G ≠ 0 := by
  rw [groupPrimeDivisors_def, Nat.mem_primeFactors]

/-- Group isomorphisms preserve the prime-divisor set $\pi(G)$. -/
theorem groupPrimeDivisors_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    groupPrimeDivisors G = groupPrimeDivisors H := by
  rw [groupPrimeDivisors_def, groupPrimeDivisors_def, Nat.card_congr e.toEquiv]

/-- The finite set $\pi(a)$ of prime divisors of `orderOf a` for a group element `a : G`. -/
noncomputable def elemPrimeDivisors {G : Type*} [Group G] (a : G) : Finset ℕ :=
  (orderOf a).primeFactors

/-- Definitional expansion of `elemPrimeDivisors`. -/
theorem elemPrimeDivisors_def {G : Type*} [Group G] (a : G) :
    elemPrimeDivisors a = (orderOf a).primeFactors := by
  rfl

@[simp, grind =]
theorem mem_elemPrimeDivisors_iff {G : Type*} [Group G] {a : G} {p : ℕ} :
    p ∈ elemPrimeDivisors a ↔ p.Prime ∧ p ∣ orderOf a ∧ orderOf a ≠ 0 := by
  rw [elemPrimeDivisors_def, Nat.mem_primeFactors]

/-- Group isomorphisms preserve element prime-divisor sets $\pi(a)$. -/
theorem elemPrimeDivisors_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a : G) :
    elemPrimeDivisors (e a) = elemPrimeDivisors a := by
  rw [elemPrimeDivisors_def, elemPrimeDivisors_def, MulEquiv.orderOf_eq e a]

/-- The power graph $\mathcal{P}(G)$ is a spanning subgraph of both the intersection power graph
$\mathcal{G}_I(G)$ and the enhanced power graph $\mathcal{P}_e(G)$. -/
theorem powerGraph_le_intersectionPowerGraph_and_enhancedPowerGraph (G : Type*) [Group G] :
    Group.powerGraph G ≤ Group.intersectionPowerGraph G ∧
      Group.powerGraph G ≤ Group.enhancedPowerGraph G :=
  ⟨Group.powerGraph_le_intersectionPowerGraph G, Group.powerGraph_le_enhancedPowerGraph G⟩

end PrimeDivisors

/-! ### 2. Undeleted Difference Graph and Difference Graph -/

section DifferenceGraph

/-- The undeleted difference graph $\mathbb{D}(G) = \mathcal{G}_I(G) \setminus \mathcal{P}(G)$ of
a group `G`, whose edges are the edges of the intersection power graph of `G` that are not edges
of the power graph of `G`. -/
def undeletedDiffGraph (G : Type*) [Group G] : SimpleGraph G :=
  Group.intersectionPowerGraph G \ Group.powerGraph G

/-- Definitional expansion of `undeletedDiffGraph`. -/
theorem undeletedDiffGraph_def (G : Type*) [Group G] :
    undeletedDiffGraph G = Group.intersectionPowerGraph G \ Group.powerGraph G := by
  rfl

/-- The set $\mathcal{I}(\mathbb{D}(G))$ of isolated vertices of `undeletedDiffGraph G`. -/
def isolatedVertices (G : Type*) [Group G] : Set G :=
  {g : G | (undeletedDiffGraph G).IsIsolated g}

/-- Definitional expansion of `isolatedVertices`. -/
theorem isolatedVertices_def (G : Type*) [Group G] :
    isolatedVertices G = {g : G | (undeletedDiffGraph G).IsIsolated g} := by
  rfl

/-- The vertex set $V(\mathcal{D}(G))$ of non-isolated vertices of `undeletedDiffGraph G`. -/
def diffGraphVertex (G : Type*) [Group G] : Set G :=
  {g : G | ¬ (undeletedDiffGraph G).IsIsolated g}

/-- Definitional expansion of `diffGraphVertex`. -/
theorem diffGraphVertex_def (G : Type*) [Group G] :
    diffGraphVertex G = {g : G | ¬ (undeletedDiffGraph G).IsIsolated g} := by
  rfl

/-- The difference graph $\mathcal{D}(G)$ of a group `G`, obtained from `undeletedDiffGraph G` by
deleting all isolated vertices. -/
def diffGraph (G : Type*) [Group G] : SimpleGraph (diffGraphVertex G) :=
  (undeletedDiffGraph G).induce (diffGraphVertex G)

/-- Definitional expansion of `diffGraph`. -/
theorem diffGraph_def (G : Type*) [Group G] :
    diffGraph G = (undeletedDiffGraph G).induce (diffGraphVertex G) := by
  rfl

variable {G H : Type*} [Group G] [Group H]

/-- Edge-difference characterization of adjacency in `undeletedDiffGraph G`. -/
theorem undeletedDiffGraph_adj_iff_sdiff {x y : G} :
    (undeletedDiffGraph G).Adj x y ↔
      (Group.intersectionPowerGraph G).Adj x y ∧ ¬ (Group.powerGraph G).Adj x y := by
  rw [undeletedDiffGraph_def, SimpleGraph.sdiff_adj]

@[simp, grind =]
theorem undeletedDiffGraph_adj {x y : G} :
    (undeletedDiffGraph G).Adj x y ↔
      Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ ∧
        x ∉ Subgroup.zpowers y ∧ y ∉ Subgroup.zpowers x := by
  rw [undeletedDiffGraph_adj_iff_sdiff, Group.intersectionPowerGraph_adj, Group.powerGraph_adj]
  constructor
  · rintro ⟨⟨hne, hx1 | hy1 | hinf⟩, hnp⟩
    · exfalso; exact hnp ⟨hne, Or.inl (hx1 ▸ one_mem _)⟩
    · exfalso; exact hnp ⟨hne, Or.inr (hy1 ▸ one_mem _)⟩
    · exact ⟨hinf, fun hxy ↦ hnp ⟨hne, Or.inl hxy⟩, fun hyx ↦ hnp ⟨hne, Or.inr hyx⟩⟩
  · rintro ⟨hinf, hxny, hynx⟩
    have hne : x ≠ y := fun h ↦ hxny (h ▸ Subgroup.mem_zpowers y)
    refine ⟨⟨hne, Or.inr (Or.inr hinf)⟩, ?_⟩
    rintro ⟨-, hxy | hyx⟩
    · exact hxny hxy
    · exact hynx hyx

/-- Subgroup-incomparability form of adjacency in `undeletedDiffGraph G`. -/
theorem undeletedDiffGraph_adj_iff_zpowers {x y : G} :
    (undeletedDiffGraph G).Adj x y ↔
      Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ ∧
        ¬ Subgroup.zpowers x ≤ Subgroup.zpowers y ∧
        ¬ Subgroup.zpowers y ≤ Subgroup.zpowers x := by
  rw [undeletedDiffGraph_adj, Subgroup.zpowers_le, Subgroup.zpowers_le]

/-- Every endpoint of an edge in `undeletedDiffGraph G` is distinct from `1`. -/
theorem ne_one_of_undeletedDiffGraph_adj {x y : G} (h : (undeletedDiffGraph G).Adj x y) :
    x ≠ 1 ∧ y ≠ 1 := by
  rw [undeletedDiffGraph_adj] at h
  exact ⟨fun hx ↦ h.2.1 (hx ▸ one_mem _), fun hy ↦ h.2.2 (hy ▸ one_mem _)⟩

/-- The identity element `1 : G` is isolated in `undeletedDiffGraph G`. -/
@[simp]
theorem isIsolated_undeletedDiffGraph_one : (undeletedDiffGraph G).IsIsolated (1 : G) := by
  intro y hy
  exact (ne_one_of_undeletedDiffGraph_adj hy).1 rfl

@[simp, grind =]
theorem mem_isolatedVertices_iff {g : G} :
    g ∈ isolatedVertices G ↔ (undeletedDiffGraph G).IsIsolated g := by
  rw [isolatedVertices_def]; rfl

/-- The identity element `1 : G` belongs to `isolatedVertices G`. -/
theorem one_mem_isolatedVertices : (1 : G) ∈ isolatedVertices G :=
  isIsolated_undeletedDiffGraph_one

@[simp, grind =]
theorem mem_diffGraphVertex_iff {g : G} :
    g ∈ diffGraphVertex G ↔ ¬ (undeletedDiffGraph G).IsIsolated g := by
  rw [diffGraphVertex_def]; rfl

/-- Explicit existential characterization of membership in `diffGraphVertex G`. -/
theorem mem_diffGraphVertex_iff_exists_adj {g : G} :
    g ∈ diffGraphVertex G ↔ ∃ h : G, (undeletedDiffGraph G).Adj g h := by
  rw [mem_diffGraphVertex_iff, SimpleGraph.IsIsolated]
  push Not
  rfl

/-- The identity element `1 : G` does not belong to `diffGraphVertex G`. -/
theorem one_notMem_diffGraphVertex : (1 : G) ∉ diffGraphVertex G := by
  rw [mem_diffGraphVertex_iff, not_not]
  exact isIsolated_undeletedDiffGraph_one

/-- Complement relation between `diffGraphVertex G` and `isolatedVertices G`. -/
theorem compl_isolatedVertices_eq_diffGraphVertex :
    (isolatedVertices G)ᶜ = diffGraphVertex G := by
  ext g; simp

@[simp, grind =]
theorem diffGraph_adj {u v : diffGraphVertex G} :
    (diffGraph G).Adj u v ↔ (undeletedDiffGraph G).Adj u.1 v.1 := by
  rw [diffGraph_def, SimpleGraph.induce_adj]

/-- Every vertex of `diffGraph G` has at least one neighbor in `diffGraph G`. -/
theorem not_isIsolated_diffGraph (u : diffGraphVertex G) : ¬ (diffGraph G).IsIsolated u := by
  obtain ⟨h, hadj⟩ := mem_diffGraphVertex_iff_exists_adj.mp u.2
  have hh : h ∈ diffGraphVertex G :=
    mem_diffGraphVertex_iff_exists_adj.mpr ⟨u.1, (undeletedDiffGraph G).adj_symm hadj⟩
  have hadj' : (diffGraph G).Adj u ⟨h, hh⟩ := diffGraph_adj.mpr hadj
  intro hiso
  exact hiso ⟨h, hh⟩ hadj'

/-- The difference graph $\mathcal{D}(G)$ has empty vertex set if and only if the undeleted
difference graph $\mathbb{D}(G)$ has no edges. -/
theorem isEmpty_diffGraphVertex_iff :
    IsEmpty (diffGraphVertex G) ↔ undeletedDiffGraph G = ⊥ := by
  rw [SimpleGraph.eq_bot_iff_isIsolated]
  constructor
  · intro hemp x
    by_contra hx
    exact hemp.false ⟨x, mem_diffGraphVertex_iff.mpr hx⟩
  · intro hbot
    exact ⟨fun ⟨x, hx⟩ ↦ mem_diffGraphVertex_iff.mp hx (hbot x)⟩

@[simp]
theorem diffGraphVertex_eq_empty_iff :
    diffGraphVertex G = ∅ ↔ undeletedDiffGraph G = ⊥ := by
  rw [← Set.isEmpty_coe_sort, isEmpty_diffGraphVertex_iff]

/-- The undeleted difference graph $\mathbb{D}(G)$ has no edges if and only if the intersection
power graph and power graph of `G` coincide. -/
theorem undeletedDiffGraph_eq_bot_iff_intersectionPowerGraph_eq_powerGraph :
    undeletedDiffGraph G = ⊥ ↔ Group.intersectionPowerGraph G = Group.powerGraph G := by
  rw [undeletedDiffGraph_def, sdiff_eq_bot_iff]
  exact ⟨fun h ↦ le_antisymm h (Group.powerGraph_le_intersectionPowerGraph G), fun h ↦ h.le⟩

/-- The difference graph $\mathcal{D}(G)$ is empty if and only if
`Group.intersectionPowerGraph G = Group.powerGraph G`. -/
theorem isEmpty_diffGraphVertex_iff_intersectionPowerGraph_eq_powerGraph :
    IsEmpty (diffGraphVertex G) ↔ Group.intersectionPowerGraph G = Group.powerGraph G :=
  isEmpty_diffGraphVertex_iff.trans
    undeletedDiffGraph_eq_bot_iff_intersectionPowerGraph_eq_powerGraph

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism
`undeletedDiffGraph G ≃g undeletedDiffGraph H`. -/
def undeletedDiffGraphIso (e : G ≃* H) : undeletedDiffGraph G ≃g undeletedDiffGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    rw [undeletedDiffGraph_adj_iff_sdiff, undeletedDiffGraph_adj_iff_sdiff]
    exact and_congr e.intersectionPowerGraphIso.map_rel_iff
      (not_congr e.powerGraphIso.map_rel_iff)

@[simp]
theorem undeletedDiffGraphIso_apply (e : G ≃* H) (x : G) :
    undeletedDiffGraphIso e x = e x := by
  rfl

/-- Group isomorphisms preserve membership in `diffGraphVertex`. -/
theorem mem_diffGraphVertex_map_iff (e : G ≃* H) {x : G} :
    e x ∈ diffGraphVertex H ↔ x ∈ diffGraphVertex G := by
  rw [mem_diffGraphVertex_iff_exists_adj, mem_diffGraphVertex_iff_exists_adj]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    have hy' : (undeletedDiffGraph H).Adj (undeletedDiffGraphIso e x)
        (undeletedDiffGraphIso e (e.symm y)) := by
      simpa using hy
    exact (undeletedDiffGraphIso e).map_rel_iff.mp hy'
  · rintro ⟨y, hy⟩
    exact ⟨e y, (undeletedDiffGraphIso e).map_rel_iff.mpr hy⟩

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism `diffGraph G ≃g diffGraph H`. -/
def diffGraphIso (e : G ≃* H) : diffGraph G ≃g diffGraph H where
  toEquiv :=
    { toFun := fun u ↦ ⟨e u.1, (mem_diffGraphVertex_map_iff e).mpr u.2⟩
      invFun := fun v ↦ ⟨e.symm v.1, (mem_diffGraphVertex_map_iff e.symm).mpr
        (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, diffGraph_adj]
    exact (undeletedDiffGraphIso e).map_rel_iff

@[simp]
theorem diffGraphIso_coe_apply (e : G ≃* H) (u : diffGraphVertex G) :
    (diffGraphIso e u : H) = e u.1 := by
  rfl

/-- Group isomorphisms preserve emptiness of `diffGraphVertex`. -/
theorem isEmpty_diffGraphVertex_congr (e : G ≃* H) :
    IsEmpty (diffGraphVertex G) ↔ IsEmpty (diffGraphVertex H) :=
  (diffGraphIso e).toEquiv.isEmpty_congr

end DifferenceGraph

/-! ### 3. Cyclic-Subgroup Semilattice Base Graph and Generator Classes -/

section BaseGraph

/-- The set $L(G)$ of cyclic subgroups of a group `G`. -/
def cyclicSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {S : Subgroup G | IsCyclic S}

/-- Definitional expansion of `cyclicSubgroups`. -/
theorem cyclicSubgroups_def (G : Type*) [Group G] :
    cyclicSubgroups G = {S : Subgroup G | IsCyclic S} := by
  rfl

@[simp, grind =]
theorem mem_cyclicSubgroups_iff {G : Type*} [Group G] {S : Subgroup G} :
    S ∈ cyclicSubgroups G ↔ IsCyclic S := by
  rw [cyclicSubgroups_def]; rfl

/-- The undeleted cyclic-subgroup base graph $\mathcal{B}_1(G)$ on `cyclicSubgroups G`: two cyclic
subgroups `S` and `T` are adjacent iff neither contains the other and `S ⊓ T ≠ ⊥`. -/
def baseGraph1 (G : Type*) [Group G] : SimpleGraph (cyclicSubgroups G) where
  Adj S T := S.1 ⊓ T.1 ≠ ⊥ ∧ ¬ S.1 ≤ T.1 ∧ ¬ T.1 ≤ S.1
  symm := ⟨fun S T h ↦ ⟨by rw [inf_comm]; exact h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.2.1 le_rfl⟩

/-- Definitional expansion of adjacency in `baseGraph1 G`. -/
@[simp, grind =]
theorem baseGraph1_adj {G : Type*} [Group G] {S T : cyclicSubgroups G} :
    (baseGraph1 G).Adj S T ↔ S.1 ⊓ T.1 ≠ ⊥ ∧ ¬ S.1 ≤ T.1 ∧ ¬ T.1 ≤ S.1 := by
  rfl

/-- The set of non-isolated vertices of `baseGraph1 G`. -/
def baseGraphVertex (G : Type*) [Group G] : Set (cyclicSubgroups G) :=
  {S : cyclicSubgroups G | ¬ (baseGraph1 G).IsIsolated S}

@[simp, grind =]
theorem mem_baseGraphVertex_iff {G : Type*} [Group G] {S : cyclicSubgroups G} :
    S ∈ baseGraphVertex G ↔ ¬ (baseGraph1 G).IsIsolated S := by
  rfl

/-- The cyclic-subgroup base graph $\mathcal{B}(G)$ obtained from `baseGraph1 G` by removing
isolated vertices. -/
def baseGraph (G : Type*) [Group G] : SimpleGraph (baseGraphVertex G) :=
  (baseGraph1 G).induce (baseGraphVertex G)

@[simp, grind =]
theorem baseGraph_adj {G : Type*} [Group G] {S T : baseGraphVertex G} :
    (baseGraph G).Adj S T ↔ (baseGraph1 G).Adj S.1 T.1 := by
  rfl

/-- The set $\mathcal{G}_a$ of all generators of the cyclic subgroup $\langle a \rangle$ generated
by `a : G`. -/
def genSet {G : Type*} [Group G] (a : G) : Set G :=
  {x : G | Subgroup.zpowers x = Subgroup.zpowers a}

/-- Definitional expansion of `genSet`. -/
theorem genSet_def {G : Type*} [Group G] (a : G) :
    genSet a = {x : G | Subgroup.zpowers x = Subgroup.zpowers a} := by
  rfl

@[simp, grind =]
theorem mem_genSet_iff {G : Type*} [Group G] {a x : G} :
    x ∈ genSet a ↔ Subgroup.zpowers x = Subgroup.zpowers a := by
  rw [genSet_def]; rfl

/-- Every element `a : G` generates its own cyclic subgroup `⟨a⟩`. -/
theorem self_mem_genSet {G : Type*} [Group G] (a : G) : a ∈ genSet a := by
  simp

/-- The set $\mathcal{G}(G)$ of single-element generators of `G`. -/
def cyclicGenSet (G : Type*) [Group G] : Set G :=
  {x : G | Subgroup.zpowers x = ⊤}

/-- Definitional expansion of `cyclicGenSet`. -/
theorem cyclicGenSet_def (G : Type*) [Group G] :
    cyclicGenSet G = {x : G | Subgroup.zpowers x = ⊤} := by
  rfl

@[simp, grind =]
theorem mem_cyclicGenSet_iff {G : Type*} [Group G] {x : G} :
    x ∈ cyclicGenSet G ↔ Subgroup.zpowers x = ⊤ := by
  rw [cyclicGenSet_def]; rfl

/-- An element `x : G` is non-isolated in `undeletedDiffGraph G` if and only if
`⟨x⟩` is non-isolated in `baseGraph1 G`. -/
theorem mem_diffGraphVertex_iff_zpowers_mem_baseGraphVertex {G : Type*} [Group G] {x : G} :
    x ∈ diffGraphVertex G ↔
      (⟨Subgroup.zpowers x, mem_cyclicSubgroups_iff.mpr (Subgroup.isCyclic_zpowers x)⟩ :
          cyclicSubgroups G) ∈
        baseGraphVertex G := by
  rw [mem_diffGraphVertex_iff_exists_adj, mem_baseGraphVertex_iff, SimpleGraph.IsIsolated]
  push Not
  constructor
  · rintro ⟨y, hy⟩
    rw [undeletedDiffGraph_adj_iff_zpowers] at hy
    exact ⟨⟨Subgroup.zpowers y, mem_cyclicSubgroups_iff.mpr (Subgroup.isCyclic_zpowers y)⟩, hy⟩
  · rintro ⟨⟨T, hT⟩, hinf, h1, h2⟩
    obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (mem_cyclicSubgroups_iff.mp hT)
    have hT_eq : T = Subgroup.zpowers (y : G) := by
      ext g
      constructor
      · intro hg
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hy ▸ Subgroup.mem_top (⟨g, hg⟩ : T))
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
      · intro hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact zpow_mem y.2 k
    refine ⟨(y : G), ?_⟩
    rw [undeletedDiffGraph_adj_iff_zpowers]
    simpa [← hT_eq] using And.intro hinf (And.intro h1 h2)

/-- The canonical quotient map sending a vertex `u` of `diffGraph G` to its generated cyclic
subgroup `⟨u⟩` in `baseGraph G`. -/
def diffGraphToBaseGraph {G : Type*} [Group G] (u : diffGraphVertex G) : baseGraphVertex G :=
  ⟨⟨Subgroup.zpowers u.1, mem_cyclicSubgroups_iff.mpr (Subgroup.isCyclic_zpowers u.1)⟩,
    mem_diffGraphVertex_iff_zpowers_mem_baseGraphVertex.mp u.2⟩

@[simp]
theorem coe_diffGraphToBaseGraph {G : Type*} [Group G] (u : diffGraphVertex G) :
    ((diffGraphToBaseGraph u : cyclicSubgroups G) : Subgroup G) = Subgroup.zpowers u.1 := by
  rfl

/-- Two vertices of `diffGraph G` are adjacent if and only if their cyclic subgroups are adjacent
in `baseGraph G`. -/
theorem diffGraph_adj_iff_baseGraph_adj {G : Type*} [Group G] {u v : diffGraphVertex G} :
    (diffGraph G).Adj u v ↔
      (baseGraph G).Adj (diffGraphToBaseGraph u) (diffGraphToBaseGraph v) := by
  rw [diffGraph_adj, undeletedDiffGraph_adj_iff_zpowers, baseGraph_adj, baseGraph1_adj]
  rfl

/-- Surjectivity of `diffGraphToBaseGraph : diffGraphVertex G → baseGraphVertex G`. -/
theorem surjective_diffGraphToBaseGraph {G : Type*} [Group G] :
    Function.Surjective (diffGraphToBaseGraph (G := G)) := by
  rintro ⟨⟨S, hS⟩, hmem⟩
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (mem_cyclicSubgroups_iff.mp hS)
  have hS_eq : S = Subgroup.zpowers (x : G) := by
    ext g
    constructor
    · intro hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx ▸ Subgroup.mem_top (⟨g, hg⟩ : S))
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    · intro hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact zpow_mem x.2 k
  have hx_mem : (x : G) ∈ diffGraphVertex G := by
    rw [mem_diffGraphVertex_iff_zpowers_mem_baseGraphVertex]
    simpa [hS_eq] using hmem
  refine ⟨⟨(x : G), hx_mem⟩, ?_⟩
  ext g
  simp [hS_eq]

/-- Emptiness of `diffGraphVertex G` is equivalent to emptiness of `baseGraphVertex G`. -/
theorem isEmpty_diffGraphVertex_iff_isEmpty_baseGraphVertex {G : Type*} [Group G] :
    IsEmpty (diffGraphVertex G) ↔ IsEmpty (baseGraphVertex G) := by
  constructor
  · intro h
    refine ⟨fun b ↦ ?_⟩
    obtain ⟨u, -⟩ := surjective_diffGraphToBaseGraph b
    exact h.false u
  · exact fun h ↦ ⟨fun u ↦ h.false (diffGraphToBaseGraph u)⟩

end BaseGraph

end Papers.arxiv_2509_03919
