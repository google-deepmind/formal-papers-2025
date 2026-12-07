module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.MatchingBnB

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Induced Linear Forests and Path/Cycle Segments

Develops the shared segment-decomposition theory used by both the cycle (`sssec:bnb-cycles`,
`main.tex:433-452`) and path (`sssec:bnb-paths`, `main.tex:454-460`) Branch-and-Bound solvers in
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `IsInducedLinearForest`: finite vertex subset inducing an acyclic graph of max degree at most `2`
  (a disjoint union of induced path segments, `main.tex:436,455`).
- `segmentEnds`, `segmentInternals`, `segmentCount`, `endDomCount`: segment endpoints, internal
  vertices, segment count `ℓ`, and endpoint-domination count `D_end` (`main.tex:436-445`).

## Main results

- `card_edgeFinset_add_card_connectedComponent_of_isAcyclic`: forest Euler formula
  `|E(F)| + |ConnectedComponent F| = |V|`.
- `card_edgeFinset_induce_insert`, `segmentCount_insert_add_deg`: exact edge and segment-count
  transitions under vertex insertion.
- `isAcyclic_induce_insert_iff`: exact cycle-free extension criterion for vertex insertion.
- `connected_linearForest_iso_pathPattern`: every connected nonempty induced linear forest on `m`
  vertices is isomorphic to `P_m`.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph

section LinearForests

variable {V : Type*}

/-- A finite vertex set `A` induces a **linear forest** (a set of vertex-disjoint induced path
segments) if every vertex in `A` has induced degree at most `2` and `G[A]` is acyclic
(`main.tex:436,455`). -/
def IsInducedLinearForest (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  (∀ u ∈ A, inducedDeg G A u ≤ 2) ∧ (G.induce (A : Set V)).IsAcyclic

/-- Characterization of `IsInducedLinearForest`. -/
theorem isInducedLinearForest_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} :
    IsInducedLinearForest G A ↔
      (∀ u ∈ A, inducedDeg G A u ≤ 2) ∧ (G.induce (A : Set V)).IsAcyclic := by
  rfl

/-- Segment endpoints in `A`: vertices of induced degree at most `1` in `G[A]` (`main.tex:436`). -/
def segmentEnds (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun u ↦ inducedDeg G A u ≤ 1

/-- Membership in `segmentEnds G A`. -/
@[simp]
theorem mem_segmentEnds_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {u : V} :
    u ∈ segmentEnds G A ↔ u ∈ A ∧ inducedDeg G A u ≤ 1 := by
  simp [segmentEnds]

/-- Internal segment vertices in `A`: vertices of induced degree `2` in `G[A]`. -/
def segmentInternals (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun u ↦ inducedDeg G A u = 2

/-- Membership in `segmentInternals G A`. -/
@[simp]
theorem mem_segmentInternals_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {u : V} :
    u ∈ segmentInternals G A ↔ u ∈ A ∧ inducedDeg G A u = 2 := by
  simp [segmentInternals]

/-- Number `ℓ` of cycle/path segments in `A`, i.e., connected components of `G[A]`
(`main.tex:438,440`). -/
noncomputable def segmentCount (G : SimpleGraph V) (A : Finset V) : ℕ :=
  Nat.card (G.induce (A : Set V)).ConnectedComponent

/-- Unfolding identity for `segmentCount`. -/
theorem segmentCount_eq (G : SimpleGraph V) (A : Finset V) :
    segmentCount G A = Nat.card (G.induce (A : Set V)).ConnectedComponent := by
  rfl

/-- A singleton vertex set induces a linear forest with `1` segment. -/
theorem segmentCount_singleton (G : SimpleGraph V) (u : V) :
    segmentCount G ({u} : Finset V) = 1 := by
  classical
  have hsub : Subsingleton ↑(({u} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.1 a.2).trans
      (Finset.mem_singleton.1 b.2).symm)⟩
  have hne : Nonempty ↑(({u} : Finset V) : Set V) := ⟨⟨u, Finset.mem_singleton_self u⟩⟩
  have hsubC : Subsingleton (G.induce (({u} : Finset V) : Set V)).ConnectedComponent :=
    ⟨fun c₁ c₂ ↦ by
      obtain ⟨x₁, rfl⟩ := c₁.exists_rep
      obtain ⟨x₂, rfl⟩ := c₂.exists_rep
      rw [Subsingleton.elim x₁ x₂]⟩
  have hneC : Nonempty (G.induce (({u} : Finset V) : Set V)).ConnectedComponent :=
    ⟨(G.induce (({u} : Finset V) : Set V)).connectedComponentMk ⟨u, Finset.mem_singleton_self u⟩⟩
  rw [segmentCount_eq, Nat.card_eq_one_iff_unique]
  exact ⟨hsubC, hneC⟩

/-- A singleton vertex set is always an induced linear forest. -/
theorem isInducedLinearForest_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    IsInducedLinearForest G ({u} : Finset V) := by
  have hsub : Subsingleton ↑(({u} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.1 a.2).trans
      (Finset.mem_singleton.1 b.2).symm)⟩
  refine isInducedLinearForest_iff.2 ⟨fun x hx ↦ ?_, SimpleGraph.IsAcyclic.of_subsingleton⟩
  rw [Finset.mem_singleton.1 hx, inducedDeg_eq_card_filter]
  have hemp : ({u} : Finset V).filter (G.Adj u) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hy
    subst hy
    exact G.loopless.irrefl _
  rw [hemp]
  simp

/-- Number `D_end` of segment endpoints in `A` adjacent to a vertex `v` (`main.tex:440`). -/
def endDomCount (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ :=
  ((segmentEnds G A).filter (G.Adj v)).card

/-- Unfolding identity for `endDomCount`. -/
theorem endDomCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    endDomCount G A v = ((segmentEnds G A).filter (G.Adj v)).card := by
  rfl

/-- Equality between `G.induce A` vertex degree and `inducedDeg G A u`. -/
theorem inducedDeg_eq_degree_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {u : V} (hu : u ∈ A) :
    (G.induce (A : Set V)).degree ⟨u, hu⟩ = inducedDeg G A u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, inducedDeg_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    exact Finset.mem_filter.2 ⟨x.2, hx⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hyA, huy⟩ := Finset.mem_filter.1 hy
    exact ⟨⟨y, hyA⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 huy, rfl⟩

/-- Induced degree update on vertex insertion. -/
theorem inducedDeg_insert_of_notMem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {v : V} (hv : v ∉ A) {u : V} :
    inducedDeg G (insert v A) u = inducedDeg G A u + if G.Adj u v then 1 else 0 := by
  rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter, Finset.filter_insert]
  split_ifs with hadj
  · have hnot : v ∉ A.filter (G.Adj u) := fun h ↦ hv (Finset.mem_filter.1 h).1
    rw [Finset.card_insert_of_notMem hnot]
  · simp

/-- **Forest Euler Formula**: in any finite acyclic simple graph `F`,
`|E(F)| + |ConnectedComponent F| = |V|`. -/
theorem card_edgeFinset_add_card_connectedComponent_of_isAcyclic {α : Type*} [Fintype α]
    {F : SimpleGraph α} [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card α := by
  classical
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hcomp : ∀ c : F.ConnectedComponent,
      c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card c.supp := fun c ↦
    (hF.isTree_connectedComponent c).card_edgeFinset
  have hverts : ∑ c : F.ConnectedComponent, Fintype.card c.supp = Fintype.card α := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p ↦ p.2.1
        invFun := fun v ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
          have hc : F.connectedComponentMk v = c := hv
          subst hc; rfl
        right_inv := fun _ ↦ rfl }
  let compEdges (c : F.ConnectedComponent) : Finset (Sym2 α) :=
    c.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)
  have hcard_ce : ∀ c : F.ConnectedComponent, (compEdges c).card =
      c.toSimpleGraph.edgeFinset.card := fun c ↦
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hdisj :
      ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent).PairwiseDisjoint
        compEdges := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.1 he₂
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s(a₂.1, b₂.1) = s(a₁.1, b₁.1) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · have hc₁ : F.connectedComponentMk a₁.1 = c₁ := a₁.2
          have hc₂ : F.connectedComponentMk a₂.1 = c₂ := a₂.2
          exact hne (hc₁.symm.trans (ha ▸ hc₂))
        · have hc₁ : F.connectedComponentMk b₁.1 = c₁ := b₁.2
          have hc₂ : F.connectedComponentMk a₂.1 = c₂ := a₂.2
          exact hne (hc₁.symm.trans (ha ▸ hc₂))
  have hunion : Finset.univ.biUnion compEdges = F.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compEdges, Finset.mem_image,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨c, e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : F.Adj a b := he
        let c := F.connectedComponentMk a
        have hb : b ∈ c.supp := (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
        exact ⟨c, s(⟨a, rfl⟩, ⟨b, hb⟩), hadj, rfl⟩
  have hedges : ∑ c : F.ConnectedComponent, c.toSimpleGraph.edgeFinset.card =
      F.edgeFinset.card := by
    rw [← hunion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun c _ ↦ (hcard_ce c).symm
  have hsum : ∑ c : F.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card + 1) =
      ∑ c : F.ConnectedComponent, Fintype.card c.supp :=
    Finset.sum_congr rfl fun c _ ↦ hcomp c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hedges, hverts] at hsum
  rw [Nat.card_eq_fintype_card]
  exact hsum

/-- Adding a new vertex `v ∉ A` increases the induced edge count by exactly `inducedDeg G A v`. -/
theorem card_edgeFinset_induce_insert [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {v : V} (hv : v ∉ A) :
    (G.induce ((insert v A : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + inducedDeg G A v := by
  classical
  let E_all : Finset (Sym2 V) :=
    (G.induce ((insert v A : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let E_old : Finset (Sym2 V) :=
    (G.induce (A : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let E_new : Finset (Sym2 V) := (A.filter (G.Adj v)).image (fun u ↦ s(v, u))
  have hc_all : E_all.card = (G.induce ((insert v A : Finset V) : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hc_old : E_old.card = (G.induce (A : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hc_new : E_new.card = inducedDeg G A v := by
    rw [inducedDeg_eq_card_filter]
    refine Finset.card_image_of_injOn fun u₁ _ u₂ _ heq ↦ ?_
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hdisj : Disjoint E_old E_new := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨u, _, heq⟩ := Finset.mem_image.1 he2
    induction e' using Sym2.ind with
    | _ a b =>
      change s(v, u) = s(a.1, b.1) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hva, _⟩ | ⟨hvb, _⟩
      · exact hv (hva ▸ a.2)
      · exact hv (hvb ▸ b.2)
  have hunion : E_all = E_old ∪ E_new := by
    ext e
    simp only [E_all, E_old, E_new, Finset.mem_union, Finset.mem_image,
      SimpleGraph.mem_edgeFinset, Finset.mem_filter]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rcases a with ⟨a, ha_mem⟩
        rcases b with ⟨b, hb_mem⟩
        have hadj : G.Adj a b := he'
        rcases Finset.mem_insert.1 ha_mem with rfl | ha <;>
          rcases Finset.mem_insert.1 hb_mem with rfl | hb
        · exact False.elim (G.loopless.irrefl _ hadj)
        · right
          exact ⟨b, ⟨hb, hadj⟩, rfl⟩
        · right
          refine ⟨a, ⟨ha, hadj.symm⟩, ?_⟩
          change s(b, a) = s(a, b)
          exact Sym2.eq_swap
        · left
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, rfl⟩
    · rintro (⟨e', he', rfl⟩ | ⟨u, ⟨huA, hvu⟩, rfl⟩)
      · induction e' using Sym2.ind with
        | _ a b =>
          exact ⟨s(⟨a.1, Finset.mem_insert_of_mem a.2⟩, ⟨b.1, Finset.mem_insert_of_mem b.2⟩),
            he', rfl⟩
      · exact ⟨s(⟨v, Finset.mem_insert_self v A⟩, ⟨u, Finset.mem_insert_of_mem huA⟩), hvu, rfl⟩
  rw [← hc_all, hunion, Finset.card_union_of_disjoint hdisj, hc_old, hc_new]

/-- **Segment-Count Transition Identity**: whenever both `G[A]` and `G[insert v A]` are acyclic
with `v ∉ A`, `segmentCount G (insert v A) + inducedDeg G A v = segmentCount G A + 1`. -/
theorem segmentCount_insert_add_deg [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {v : V} (hv : v ∉ A)
    (hA : (G.induce (A : Set V)).IsAcyclic)
    (hA' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic) :
    segmentCount G (insert v A) + inducedDeg G A v = segmentCount G A + 1 := by
  classical
  have h1 := card_edgeFinset_add_card_connectedComponent_of_isAcyclic hA
  have h2 := card_edgeFinset_add_card_connectedComponent_of_isAcyclic hA'
  have he := card_edgeFinset_induce_insert (G := G) hv
  have hc1 : Fintype.card ↑(A : Set V) = A.card := by simp
  have hc2 : Fintype.card ↑((insert v A : Finset V) : Set V) = (insert v A).card := by simp
  rw [hc1] at h1
  rw [hc2, Finset.card_insert_of_notMem hv] at h2
  change (G.induce (A : Set V)).edgeFinset.card + segmentCount G A = A.card at h1
  change (G.induce ((insert v A : Finset V) : Set V)).edgeFinset.card +
    segmentCount G (insert v A) = A.card + 1 at h2
  have he' : (G.induce ((insert v A : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + inducedDeg G A v := by
    convert he using 2
  omega

/-- Exact acyclicity criterion for vertex insertion (`main.tex:442-444,455`): adding `v ∉ A` to an
acyclic induced subgraph `G[A]` preserves acyclicity iff no two distinct neighbors of `v` in `A`
belong to the same connected component of `G[A]`. -/
theorem isAcyclic_induce_insert_iff [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {v : V} (hv : v ∉ A) (hA : (G.induce (A : Set V)).IsAcyclic) :
    (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic ↔
      ∀ (u₁ : V) (h₁ : u₁ ∈ A) (u₂ : V) (h₂ : u₂ ∈ A),
        G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ u₂ →
        ¬ (G.induce (A : Set V)).Reachable ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ := by
  let incl : G.induce (A : Set V) ↪g G.induce ((insert v A : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  constructor
  · intro hA' u₁ h₁ u₂ h₂ hv₁ hv₂ hne hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let q : (G.induce ((insert v A : Finset V) : Set V)).Walk
        ⟨u₁, Finset.mem_insert_of_mem h₁⟩ ⟨u₂, Finset.mem_insert_of_mem h₂⟩ :=
      p.map incl.toHom
    have hq_path : q.IsPath := hp.map incl.injective
    have hv_not_q : (⟨v, Finset.mem_insert_self v A⟩ : ↑((insert v A : Finset V) : Set V)) ∉
        q.support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨x, _, hx⟩ := List.mem_map.1 hmem
      have : x.1 = v := congrArg Subtype.val hx
      exact hv (this ▸ x.2)
    have hpath_concat : (q.concat (show (G.induce ((insert v A : Finset V) : Set V)).Adj
        ⟨u₂, Finset.mem_insert_of_mem h₂⟩ ⟨v, Finset.mem_insert_self v A⟩ from hv₂.symm)).IsPath :=
      hq_path.concat hv_not_q _
    let c := Walk.cons (show (G.induce ((insert v A : Finset V) : Set V)).Adj
        ⟨v, Finset.mem_insert_self v A⟩ ⟨u₁, Finset.mem_insert_of_mem h₁⟩ from hv₁)
      (q.concat (show (G.induce ((insert v A : Finset V) : Set V)).Adj
        ⟨u₂, Finset.mem_insert_of_mem h₂⟩ ⟨v, Finset.mem_insert_self v A⟩ from hv₂.symm))
    have hc_cycle : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hpath_concat, ?_⟩
      intro hmem
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmq | heq
      · exact hv_not_q (Walk.fst_mem_support_of_mem_edges _ hmq)
      · simp only [Sym2.eq_iff, Subtype.mk.injEq] at heq
        rcases heq with ⟨hu2v, _⟩ | ⟨_, hu1u2⟩
        · exact hv (hu2v ▸ h₂)
        · exact hne hu1u2
    exact hA' c hc_cycle
  · intro hno x c hc
    let v' : ↑((insert v A : Finset V) : Set V) := ⟨v, Finset.mem_insert_self v A⟩
    by_cases hvmem : v' ∈ c.support
    · let c' := c.rotate v' hvmem
      have hc' : c'.IsCycle := (Walk.isCycle_rotate hvmem).2 hc
      have hlen : 3 ≤ c'.length := hc'.three_le_length
      cases hc'_eq : c' with
      | nil =>
        rw [hc'_eq] at hlen; simp at hlen
      | @cons _ w₁ _ hvw₁ rest =>
        have hrest_path : rest.IsPath := by
          rw [hc'_eq] at hc'
          exact Walk.IsPath.mk' (by simpa [Walk.support_cons] using hc'.support_nodup)
        cases hrev_eq : rest.reverse with
        | nil =>
          have hlen_r : rest.length = 0 := by
            have := congrArg Walk.length hrev_eq
            simpa using this
          rw [hc'_eq, Walk.length_cons, hlen_r] at hlen
          omega
        | @cons _ w₂ _ hvw₂ midRev =>
          have hmid_supp : ∀ z ∈ midRev.support, z ≠ v' := by
            intro z hz rfl
            have hnodup : rest.reverse.support.Nodup := by
              rw [Walk.support_reverse]
              exact List.nodup_reverse.2 hrest_path.support_nodup
            rw [hrev_eq, Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 hz
          have hw₁A : w₁.1 ∈ A := by
            rcases Finset.mem_insert.1 w₁.2 with h | h
            · have hadj : G.Adj v w₁.1 := hvw₁
              rw [h] at hadj
              exact False.elim (G.loopless.irrefl _ hadj)
            · exact h
          have hw₂A : w₂.1 ∈ A := by
            rcases Finset.mem_insert.1 w₂.2 with h | h
            · have hadj : G.Adj v w₂.1 := hvw₂
              rw [h] at hadj
              exact False.elim (G.loopless.irrefl _ hadj)
            · exact h
          have hw₁₂_ne : w₁.1 ≠ w₂.1 := by
            intro heq
            have hsub : w₁ = w₂ := Subtype.ext heq
            have hmid_path : midRev.IsPath := by
              have hrev_path : rest.reverse.IsPath := hrest_path.reverse
              rw [hrev_eq] at hrev_path
              exact hrev_path.of_cons
            have hlen_mid : midRev.length = 0 := by
              have hrev_start : w₂ = w₁ := hsub.symm
              subst hrev_start
              exact Walk.length_eq_zero_iff.2 (by
                cases midRev with
                | nil => exact Walk.Nil.nil
                | cons _ _ =>
                  have := hmid_path.support_nodup
                  simp at this)
            have hrest_len : rest.length = 1 := by
              have := congrArg Walk.length hrev_eq
              simp only [Walk.length_reverse, Walk.length_cons, hlen_mid] at this
              omega
            rw [hc'_eq, Walk.length_cons, hrest_len] at hlen
            omega
          have hreachA : (G.induce (A : Set V)).Reachable ⟨w₂.1, hw₂A⟩ ⟨w₁.1, hw₁A⟩ := by
            have hlift : ∀ {a b : ↑((insert v A : Finset V) : Set V)}
                (w : (G.induce ((insert v A : Finset V) : Set V)).Walk a b),
                (∀ z ∈ w.support, z ≠ v') →
                ∀ (ha : a.1 ∈ A) (hb : b.1 ∈ A),
                  (G.induce (A : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              intro a b w
              induction w with
              | nil =>
                intro _ ha hb
                exact SimpleGraph.Reachable.refl _
              | @cons a m b ham tail ih =>
                intro havoid ha hb
                have hmA : m.1 ∈ A := by
                  rcases Finset.mem_insert.1 m.2 with h | h
                  · exact False.elim (havoid m (by simp) (Subtype.ext h))
                  · exact h
                have htail := ih (fun z hz ↦ havoid z (by simp [hz])) hmA hb
                exact SimpleGraph.Reachable.trans
                  (SimpleGraph.Adj.reachable (show (G.induce (A : Set V)).Adj ⟨a.1, ha⟩ ⟨m.1, hmA⟩
                    from ham)) htail
            exact hlift midRev hmid_supp hw₂A hw₁A
          exact hno w₂.1 hw₂A w₁.1 hw₁A hvw₂ hvw₁ hw₁₂_ne.symm hreachA
    · have hlift_cyc : ∀ {a b : ↑((insert v A : Finset V) : Set V)}
          (w : (G.induce ((insert v A : Finset V) : Set V)).Walk a b)
          (havoid : ∀ z ∈ w.support, z ≠ v') (ha : a.1 ∈ A) (hb : b.1 ∈ A),
          ∃ wA : (G.induce (A : Set V)).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
            wA.map incl.toHom = w := by
        intro a b w
        induction w with
        | nil =>
          intro _ ha hb
          exact ⟨Walk.nil, rfl⟩
        | @cons a m b ham tail ih =>
          intro havoid ha hb
          have hmA : m.1 ∈ A := by
            rcases Finset.mem_insert.1 m.2 with h | h
            · exact False.elim (havoid m (by simp) (Subtype.ext h))
            · exact h
          obtain ⟨tA, htA⟩ := ih (fun z hz ↦ havoid z (by simp [hz])) hmA hb
          exact ⟨Walk.cons (show (G.induce (A : Set V)).Adj ⟨a.1, ha⟩ ⟨m.1, hmA⟩ from ham) tA,
            by simp [htA]⟩
      have hxA : x.1 ∈ A := by
        rcases Finset.mem_insert.1 x.2 with h | h
        · have hxv : x = v' := Subtype.ext h
          exact False.elim (hvmem (hxv ▸ Walk.start_mem_support c))
        · exact h
      obtain ⟨cA, hcA⟩ := hlift_cyc c (fun z hz hzv ↦ hvmem (hzv ▸ hz)) hxA hxA
      have hcA_cyc : cA.IsCycle := Walk.IsCycle.of_map (hcA.symm ▸ hc)
      exact hA cA hcA_cyc

/-- Every interior vertex `0 < i < m - 1` of `P_m` has degree `2`. -/
theorem pathPattern_degree_eq_two_of_interior {m : ℕ} {i : Fin m}
    (h0 : 0 < i.val) (hlast : i.val + 1 < m) :
    (pathPattern m).degree i = 2 := by
  classical
  let a : Fin m := ⟨i.val - 1, by omega⟩
  let b : Fin m := ⟨i.val + 1, by omega⟩
  have hne : a ≠ b := fun h ↦ by
    have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hfilt : (pathPattern m).neighborFinset i = {a, b} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfilt, Finset.card_pair hne]

/-- Every nonempty induced linear forest has at least one segment endpoint. -/
theorem segmentEnds_nonempty_of_nonempty_linearForest {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} (hA : IsInducedLinearForest G A) (hne : A.Nonempty) :
    (segmentEnds G A).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hge2 : ∀ x : ↑(A : Set V), 2 ≤ (G.induce (A : Set V)).degree x := by
    intro x
    rw [inducedDeg_eq_degree_induce x.2]
    by_contra hlt
    have hmem : x.1 ∈ segmentEnds G A := mem_segmentEnds_iff.2 ⟨x.2, by omega⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hsum : 2 * A.card ≤ 2 * (G.induce (A : Set V)).edgeFinset.card := by
    rw [← (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges]
    calc
      2 * A.card = ∑ _x : ↑(A : Set V), 2 := by simp [mul_comm]
      _ ≤ ∑ x : ↑(A : Set V), (G.induce (A : Set V)).degree x :=
        Finset.sum_le_sum fun x _ ↦ hge2 x
  have heuler := card_edgeFinset_add_card_connectedComponent_of_isAcyclic hA.2
  have hcardA : Fintype.card ↑(A : Set V) = A.card := Fintype.card_coe A
  rw [hcardA] at heuler
  have hpos : 0 < Nat.card (G.induce (A : Set V)).ConnectedComponent := by
    rw [Nat.card_pos_iff]
    obtain ⟨u, huA⟩ := hne
    exact ⟨⟨(G.induce (A : Set V)).connectedComponentMk ⟨u, huA⟩⟩, inferInstance⟩
  omega

/-- Every connected nonempty induced linear forest on `m` vertices is isomorphic to `P_m`
(`main.tex:436,455`). -/
theorem connected_linearForest_iso_pathPattern {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (m : ℕ), 1 ≤ m → ∀ (A : Finset V),
      IsInducedLinearForest G A → segmentCount G A = 1 → A.card = m →
      Nonempty (G.induce (A : Set V) ≃g pathPattern m) := by
  classical
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ A hlf hsc hcard
    by_cases hm : m = 0
    · subst hm
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hcard
      refine ⟨{ toFun := fun _ ↦ 0
                invFun := fun _ ↦ ⟨u, Finset.mem_singleton_self u⟩
                left_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.1 x.2).symm
                right_inv := fun i ↦ Fin.ext (by omega)
                map_rel_iff' := fun {a b} ↦ by
                  have ha := Finset.mem_singleton.1 a.2
                  have hb := Finset.mem_singleton.1 b.2
                  change (SimpleGraph.pathGraph 1).Adj 0 0 ↔ G.Adj a.1 b.1
                  simp [ha, hb] }⟩
    · have hm1 : 1 ≤ m := by omega
      have hne : Nonempty ↑(A : Set V) := by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
        exact ⟨⟨x, hx⟩⟩
      have hconn : (G.induce (A : Set V)).Connected := by
        have hsub : Subsingleton (G.induce (A : Set V)).ConnectedComponent :=
          (Nat.card_eq_one_iff_exists.1 hsc) |> fun ⟨c, hc⟩ ↦
            ⟨fun a b ↦ (hc a).trans (hc b).symm⟩
        exact ⟨fun x y ↦ SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩
      have htree : (G.induce (A : Set V)).IsTree := ⟨hconn, hlf.2⟩
      have hedges : (G.induce (A : Set V)).edgeFinset.card + 1 = m + 1 := by
        have hce := htree.card_edgeFinset
        have hcv : Fintype.card ↑(A : Set V) = m + 1 := by simp [hcard]
        rw [hcv] at hce
        convert hce using 2
      have hsum : ∑ x : ↑(A : Set V), (G.induce (A : Set V)).degree x = 2 * m := by
        have hs := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
        have heq : (G.induce (A : Set V)).edgeFinset.card = m := by omega
        rw [hs]
        convert congrArg (2 * ·) heq using 2
      have hex_le1 : ∃ x : ↑(A : Set V), (G.induce (A : Set V)).degree x ≤ 1 := by
        by_contra hall
        push Not at hall
        have hge : 2 * (m + 1) ≤ ∑ x : ↑(A : Set V), (G.induce (A : Set V)).degree x := by
          calc
            2 * (m + 1) = ∑ _x : ↑(A : Set V), 2 := by simp [hcard, mul_comm]
            _ ≤ ∑ x : ↑(A : Set V), (G.induce (A : Set V)).degree x :=
              Finset.sum_le_sum fun x _ ↦ hall x
        omega
      obtain ⟨u, hudeg⟩ := hex_le1
      have hudeg_pos : 0 < (G.induce (A : Set V)).degree u := by
        obtain ⟨y, hyA, hyu⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) u.1
        obtain ⟨p⟩ := hconn.preconnected u ⟨y, hyA⟩
        cases p with
        | nil => exact False.elim (hyu rfl)
        | @cons _ z _ huz _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.2 ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).2 huz⟩
      have hdu1 : (G.induce (A : Set V)).degree u = 1 := by omega
      have hudeg1 : inducedDeg G A u.1 = 1 := by
        rw [← inducedDeg_eq_degree_induce u.2]
        convert hdu1
      have hudeg1' : (A.filter (G.Adj u.1)).card = 1 := by
        rwa [← inducedDeg_eq_card_filter]
      obtain ⟨w, hwpair⟩ := Finset.card_eq_one.1 hudeg1'
      have hwmem : w ∈ A.filter (G.Adj u.1) := by rw [hwpair]; simp
      obtain ⟨hwA, huw⟩ := Finset.mem_filter.1 hwmem
      have huw_ne : u.1 ≠ w := huw.ne
      let A' : Finset V := A.erase u.1
      have hu_notA' : u.1 ∉ A' := Finset.notMem_erase u.1 A
      have hcard' : A'.card = m := by
        rw [Finset.card_erase_of_mem u.2, hcard]
        omega
      have hins : insert u.1 A' = A := Finset.insert_erase u.2
      have hlf' : IsInducedLinearForest G A' := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · have hxA : x ∈ A := Finset.mem_of_mem_erase hx
          calc
            inducedDeg G A' x = (A'.filter (G.Adj x)).card := inducedDeg_eq_card_filter _ _ _
            _ ≤ (A.filter (G.Adj x)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
            _ = inducedDeg G A x := (inducedDeg_eq_card_filter _ _ _).symm
            _ ≤ 2 := hlf.1 x hxA
        · let emb : G.induce (A' : Set V) ↪g G.induce (A : Set V) :=
            { toFun := fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
              inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
              map_rel_iff' := Iff.rfl }
          exact hlf.2.embedding emb
      have hudeg_A' : inducedDeg G A' u.1 = 1 := by
        have hfilt : A'.filter (G.Adj u.1) = A.filter (G.Adj u.1) := by
          ext x
          simp only [Finset.mem_filter, A', Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hxA⟩, h⟩ ↦ ⟨hxA, h⟩, fun ⟨hxA, h⟩ ↦ ⟨⟨h.ne.symm, hxA⟩, h⟩⟩
        rw [inducedDeg_eq_card_filter, hfilt, ← inducedDeg_eq_card_filter]
        exact hudeg1
      have hacyc_ins : (G.induce ((insert u.1 A' : Finset V) : Set V)).IsAcyclic := by
        rw [hins]; exact hlf.2
      have hsc' : segmentCount G A' = 1 := by
        have htr := segmentCount_insert_add_deg hu_notA' hlf'.2 hacyc_ins
        rw [hins, hsc, hudeg_A'] at htr
        omega
      obtain ⟨e0⟩ := ih hm1 A' hlf' hsc' hcard'
      have hwA' : w ∈ A' := Finset.mem_erase.2 ⟨huw_ne.symm, hwA⟩
      have hwdeg' : inducedDeg G A' w ≤ 1 := by
        have hfilt : A.filter (G.Adj w) = insert u.1 (A'.filter (G.Adj w)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, A', Finset.mem_erase]
          constructor
          · rintro ⟨hxA, hwx⟩
            by_cases hxu : x = u.1
            · exact Or.inl hxu
            · exact Or.inr ⟨⟨hxu, hxA⟩, hwx⟩
          · rintro (rfl | ⟨⟨_, hxA⟩, hwx⟩)
            · exact ⟨u.2, huw.symm⟩
            · exact ⟨hxA, hwx⟩
        have hnot : u.1 ∉ A'.filter (G.Adj w) := fun h ↦ hu_notA' (Finset.mem_filter.1 h).1
        have hle2 := hlf.1 w hwA
        rw [inducedDeg_eq_card_filter, hfilt, Finset.card_insert_of_notMem hnot,
          ← inducedDeg_eq_card_filter] at hle2
        exact Nat.le_of_succ_le_succ hle2
      have he0w_end : (e0 ⟨w, hwA'⟩).val = 0 ∨ (e0 ⟨w, hwA'⟩).val + 1 = m := by
        by_contra hneither
        push Not at hneither
        have hdeg2 : (pathPattern m).degree (e0 ⟨w, hwA'⟩) = 2 :=
          pathPattern_degree_eq_two_of_interior (by omega) (by omega)
        have heq_deg : (pathPattern m).degree (e0 ⟨w, hwA'⟩) =
            (G.induce (A' : Set V)).degree ⟨w, hwA'⟩ := e0.degree_eq ⟨w, hwA'⟩
        rw [inducedDeg_eq_degree_induce hwA'] at heq_deg
        omega
      let e' : G.induce (A' : Set V) ≃g pathPattern m :=
        if (e0 ⟨w, hwA'⟩).val = 0 then e0 else e0.trans (pathPatternRevIso m)
      have he'w : (e' ⟨w, hwA'⟩).val = 0 := by
        dsimp only [e']
        split_ifs with h0
        · exact h0
        · rcases he0w_end with h0' | hlast
          · exact False.elim (h0 h0')
          · simp only [RelIso.trans_apply, pathPatternRevIso_apply]
            omega
      have hno_other : ∀ x ∈ A', x ≠ w → ¬ G.Adj u.1 x := by
        intro x hxA' hxw hadj
        have hxmem : x ∈ A.filter (G.Adj u.1) :=
          Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hxA', hadj⟩
        rw [hwpair] at hxmem
        exact hxw (Finset.mem_singleton.1 hxmem)
      let toF : ↑(A : Set V) → Fin (m + 1) := fun x ↦
        if hxu : x.1 = u.1 then ⟨0, by omega⟩
        else
          have hx' : x.1 ∈ A' := Finset.mem_erase.2 ⟨hxu, x.2⟩
          ⟨(e' ⟨x.1, hx'⟩).val + 1, by omega⟩
      let invF : Fin (m + 1) → ↑(A : Set V) := fun i ↦
        if hi : i.val = 0 then u
        else
          let y := e'.symm ⟨i.val - 1, by omega⟩
          ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      have hleft : Function.LeftInverse invF toF := by
        intro x
        apply Subtype.ext
        dsimp only [toF, invF]
        by_cases hxu : x.1 = u.1
        · simp only [hxu, ↓reduceDIte]
        · simp only [hxu, ↓reduceDIte]
          have hne0 : (e' ⟨x.1, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel]
          have hfin : (⟨(e' ⟨x.1, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩).val,
              (e' _).isLt⟩ : Fin m) = e' ⟨x.1, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩ := Fin.ext rfl
          rw [hfin, RelIso.symm_apply_apply]
      have hright : Function.RightInverse invF toF := by
        intro i
        apply Fin.ext
        dsimp only [toF, invF]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte]
          set y := e'.symm ⟨i.val - 1, by omega⟩
          have hyu : y.1 ≠ u.1 := (Finset.mem_erase.1 y.2).1
          change (if hxu : y.1 = u.1 then (⟨0, by omega⟩ : Fin (m + 1))
            else ⟨(e' ⟨y.1, Finset.mem_erase.2 ⟨hxu, Finset.mem_of_mem_erase y.2⟩⟩).val + 1,
              by omega⟩).val = i.val
          simp only [hyu, ↓reduceDIte]
          have heq : (⟨y.1, Finset.mem_erase.2 ⟨hyu, Finset.mem_of_mem_erase y.2⟩⟩ :
              ↑(A' : Set V)) = y := Subtype.ext rfl
          rw [heq, RelIso.apply_symm_apply]
          dsimp
          omega
      refine ⟨{ toFun := toF
                invFun := invF
                left_inv := hleft
                right_inv := hright
                map_rel_iff' := fun {a b} ↦ ?_ }⟩
      change (SimpleGraph.pathGraph (m + 1)).Adj (toF a) (toF b) ↔ G.Adj a.1 b.1
      simp only [SimpleGraph.pathGraph_adj, toF]
      by_cases hau : a.1 = u.1 <;> by_cases hbu : b.1 = u.1
      · simp [hau, hbu]
      · simp only [hau, hbu, ↓reduceDIte]
        have hb' : b.1 ∈ A' := Finset.mem_erase.2 ⟨hbu, b.2⟩
        constructor
        · intro h
          have hb0 : (e' ⟨b.1, hb'⟩).val = 0 := by omega
          have hbe : e' ⟨b.1, hb'⟩ = e' ⟨w, hwA'⟩ := Fin.ext (hb0.trans he'w.symm)
          have hbw : b.1 = w := congrArg Subtype.val (e'.injective hbe)
          rw [hbw]; exact huw
        · intro hadj
          by_cases hbw : b.1 = w
          · have hsub : (⟨b.1, hb'⟩ : ↑(A' : Set V)) = ⟨w, hwA'⟩ := Subtype.ext hbw
            rw [hsub, he'w]; omega
          · exact False.elim (hno_other b.1 hb' hbw hadj)
      · simp only [hau, hbu, ↓reduceDIte]
        have ha' : a.1 ∈ A' := Finset.mem_erase.2 ⟨hau, a.2⟩
        constructor
        · intro h
          have ha0 : (e' ⟨a.1, ha'⟩).val = 0 := by omega
          have hae : e' ⟨a.1, ha'⟩ = e' ⟨w, hwA'⟩ := Fin.ext (ha0.trans he'w.symm)
          have haw : a.1 = w := congrArg Subtype.val (e'.injective hae)
          rw [haw]; exact huw.symm
        · intro hadj
          by_cases haw : a.1 = w
          · have hsub : (⟨a.1, ha'⟩ : ↑(A' : Set V)) = ⟨w, hwA'⟩ := Subtype.ext haw
            rw [hsub, he'w]; omega
          · exact False.elim (hno_other a.1 ha' haw hadj.symm)
      · simp only [hau, hbu, ↓reduceDIte]
        have ha' : a.1 ∈ A' := Finset.mem_erase.2 ⟨hau, a.2⟩
        have hb' : b.1 ∈ A' := Finset.mem_erase.2 ⟨hbu, b.2⟩
        have hiff := e'.map_rel_iff (a := ⟨a.1, ha'⟩) (b := ⟨b.1, hb'⟩)
        change (SimpleGraph.pathGraph m).Adj (e' ⟨a.1, ha'⟩) (e' ⟨b.1, hb'⟩) ↔ G.Adj a.1 b.1 at hiff
        rw [SimpleGraph.pathGraph_adj] at hiff
        rw [← hiff]
        omega

end LinearForests

end Papers.arxiv_2510_12232
