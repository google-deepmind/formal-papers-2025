module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GirthNoCycle
public import Papers.arxiv_2506_21281.OddBipartite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Tactic.Linarith

/-!
# Cut vertices, head graphs, and winning strategy for connectivity 1 (Section 5 & Appendix D)

This module formalizes the foundational definitions and winning-strategy results of Section 5
and Appendix D of Graafsma, Manthey, and Skopalik, *Playing Snake on a Graph* (`arXiv:2506.21281`):

- Definition 5.1 (cut vertex and vertex-connectivity 1): reuses TauCeti's
  `SimpleGraph.IsCutVertex` and `SimpleGraph.vertexConnectivity`, characterized via
  `vertexConnectivity_eq_one_iff_exists_isCutVertex` and
  `isCutVertex_iff_two_le_card_components`.
- Observation 5.2 (`obs:too_many_comp`): `not_snakeWinnable_of_three_le_components`.
- Definition 5.9 (head graph): `headGraphVerts` and `headGraph`.
- Observation 5.10 (`appendix: obs: complete is win`): `snakeWinsFrom_of_headGraph_eq_top`.
- Lemma 5.3 (`lemma: 1c win`): `snakeWinnable_of_two_complete_components`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Cut vertices, components of `G - v`, and vertex-connectivity 1 (Definition 5.1) -/

/-- The vertex set in `V` of a connected component `C` of `G - v := G.induce ({v}ᶜ : Set V)`. -/
@[expose] def compVerts {V : Type*} (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) : Set V :=
  {x : V | ∃ hx : x ∈ ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ = C}

/-- On a finite vertex type, the `Finset` of vertices belonging to a connected component `C`
of `G - v`. -/
noncomputable def compFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) : Finset V :=
  (Set.toFinite (compVerts G v C)).toFinset

theorem mem_compVerts_iff {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {x : V} :
    x ∈ compVerts G v C ↔
      ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ = C :=
  Iff.rfl

theorem mem_compFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {x : V} :
    x ∈ compFinset G v C ↔ x ∈ compVerts G v C :=
  Set.Finite.mem_toFinset _

theorem ne_of_mem_compVerts {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {x : V} (hx : x ∈ compVerts G v C) :
    x ≠ v :=
  hx.1

theorem compVerts_disjoint {V : Type*} {G : SimpleGraph V} {v : V}
    {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂) {x : V}
    (hx₁ : x ∈ compVerts G v C₁) (hx₂ : x ∈ compVerts G v C₂) : False := by
  obtain ⟨hx1, h1⟩ := hx₁
  obtain ⟨hx2, h2⟩ := hx₂
  exact hC (h1.symm.trans h2)

theorem not_adj_of_mem_diff_compVerts {V : Type*} {G : SimpleGraph V} {v : V}
    {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂) {x y : V}
    (hx : x ∈ compVerts G v C₁) (hy : y ∈ compVerts G v C₂) : ¬ G.Adj x y := by
  intro hadj
  obtain ⟨hx', h1⟩ := hx
  obtain ⟨hy', h2⟩ := hy
  have hreach : (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ :=
    Adj.reachable hadj
  have hEq : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx'⟩ =
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨y, hy'⟩ :=
    ConnectedComponent.eq.mpr hreach
  exact hC (h1.symm.trans (hEq.trans h2))

theorem mem_compVerts_of_adj {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {x y : V}
    (hx : x ∈ compVerts G v C) (hadj : G.Adj x y) (hyv : y ≠ v) :
    y ∈ compVerts G v C := by
  obtain ⟨hx', h1⟩ := hx
  refine ⟨hyv, ?_⟩
  have hreach : (G.induce ({v}ᶜ : Set V)).Reachable ⟨y, hyv⟩ ⟨x, hx'⟩ :=
    Adj.reachable hadj.symm
  exact (ConnectedComponent.eq.mpr hreach).trans h1

theorem compVerts_nonempty {V : Type*} {G : SimpleGraph V} {v : V}
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) : (compVerts G v C).Nonempty := by
  obtain ⟨⟨x, hx⟩, hEq⟩ := C.exists_rep
  exact ⟨x, hx, hEq⟩

theorem compFinset_card_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) : 0 < (compFinset G v C).card := by
  obtain ⟨x, hx⟩ := compVerts_nonempty C
  exact Finset.card_pos.mpr ⟨x, mem_compFinset_iff.mpr hx⟩

/-- Every walk avoiding `v` stays inside a single connected component of `G - v`. -/
theorem mem_compVerts_of_walk_notMem {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {x y : V} (p : G.Walk x y)
    (hx : x ∈ compVerts G v C) (hv : v ∉ p.support) : y ∈ compVerts G v C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab p' ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hv
    have hbv : b ≠ v := fun h ↦ hv.2 (h ▸ p'.start_mem_support)
    exact ih (mem_compVerts_of_adj hx hab hbv) hv.2

/-- A chain of adjacent vertices avoiding `v` and starting in component `C` stays inside `C`. -/
theorem mem_compVerts_of_chain_notMem {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} :
    ∀ (l : List V) (hne : l ≠ []),
      l.IsChain G.Adj → l.head hne ∈ compVerts G v C → v ∉ l → ∀ w ∈ l, w ∈ compVerts G v C
  | [x], _, _, hx, _, w, hw => by
    rw [List.mem_singleton] at hw; subst hw; exact hx
  | x :: y :: t, _, hch, hx, hv, w, hw => by
    rw [List.isChain_cons_cons] at hch
    simp only [List.mem_cons, not_or] at hv
    have hy : y ∈ compVerts G v C := mem_compVerts_of_adj hx hch.1 (Ne.symm hv.2.1)
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hx
    · exact mem_compVerts_of_chain_notMem (y :: t) (List.cons_ne_nil _ _) hch.2 hy
        (by simp [hv.2.1, hv.2.2]) w hw

/-- If `S.head ∈ compVerts G v C` and some vertex of `S` lies outside `C`, then `v ∈ S.verts`. -/
theorem mem_verts_cutVertex_of_leaves_comp {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {S : SnakePos G}
    (hh : S.head ∈ compVerts G v C) {w : V} (hw : w ∈ S.verts) (hwC : w ∉ compVerts G v C) :
    v ∈ S.verts := by
  by_contra hv
  exact hwC (mem_compVerts_of_chain_notMem S.verts S.nonempty S.isChain hh hv w hw)

/-- If `S.head ∈ compVerts G v C` and `S.tail = v`, then every vertex of `S.verts.dropLast`
lies in `C`. -/
theorem mem_compVerts_dropLast_of_tail_eq {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} {S : SnakePos G}
    (h2 : 2 ≤ S.length) (hh : S.head ∈ compVerts G v C) (ht : S.tail = v) :
    ∀ w ∈ S.verts.dropLast, w ∈ compVerts G v C := by
  have hdl_ne : S.verts.dropLast ≠ [] := by
    intro h
    have hlen : S.verts.dropLast.length = S.length - 1 := by
      rw [List.length_dropLast]; rfl
    rw [h] at hlen; simp at hlen; omega
  have hdl_ch : S.verts.dropLast.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_dropLast, List.getElem_dropLast]
    exact (List.isChain_iff_getElem.mp S.isChain) i (by rw [List.length_dropLast] at hi; omega)
  have hdl_head : S.verts.dropLast.head hdl_ne = S.head := by
    rw [List.head_eq_getElem_zero, List.getElem_dropLast, SnakePos.head_eq_getElem_zero]
  have hv_not : v ∉ S.verts.dropLast := by
    rw [← ht]
    intro hmem
    have hEq := List.dropLast_append_getLast S.nonempty
    have hnd := S.nodup
    rw [← hEq, List.nodup_append] at hnd
    exact hnd.2.2 S.tail hmem S.tail (List.mem_singleton.mpr rfl) rfl
  exact mem_compVerts_of_chain_notMem S.verts.dropLast hdl_ne hdl_ch (hdl_head ▸ hh) hv_not

/-- Characterization of vertex-connectivity 1 for finite graphs on `≥ 3` vertices (Definition 5.1):
`κ(G) = 1` if and only if `G` is connected and has a cut vertex. -/
theorem vertexConnectivity_eq_one_iff_exists_isCutVertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    G.vertexConnectivity = 1 ↔ G.Connected ∧ ∃ v : V, G.IsCutVertex v := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h3enat : (3 : ℕ∞) ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard
  constructor
  · intro hκ
    have h1 : G.IsVertexConnected 1 :=
      (G.isVertexConnected_iff_le_vertexConnectivity 1).mpr (by rw [hκ]; exact le_refl _)
    have hconn : G.Connected := (G.isVertexConnected_one.mp h1).1
    have hnot2 : ¬ G.IsVertexConnected 2 := by
      intro h2
      have hle := (G.isVertexConnected_iff_le_vertexConnectivity 2).mp h2
      rw [hκ] at hle
      exact absurd (show (2 : ℕ) ≤ 1 by exact_mod_cast hle) (by omega)
    rw [G.isVertexConnected_two_iff] at hnot2
    push Not at hnot2
    exact ⟨hconn, hnot2 h3enat hconn⟩
  · rintro ⟨hconn, v, hv⟩
    have h1 : (1 : ℕ∞) ≤ G.vertexConnectivity :=
      (G.isVertexConnected_iff_le_vertexConnectivity 1).mp
        (G.isVertexConnected_one.mpr ⟨hconn, hnt⟩)
    have hnot2 : ¬ (2 : ℕ∞) ≤ G.vertexConnectivity := by
      intro hle
      have h2 := (G.isVertexConnected_iff_le_vertexConnectivity 2).mpr hle
      exact (G.isVertexConnected_two_iff.mp h2).2.2 v hv
    have hlt2 : G.vertexConnectivity < 2 := lt_of_not_ge hnot2
    have hne_top : G.vertexConnectivity ≠ ⊤ := G.vertexConnectivity_ne_top
    lift G.vertexConnectivity to ℕ using hne_top with k hk
    have hk1 : 1 ≤ k := by exact_mod_cast h1
    have hk2 : k < 2 := by exact_mod_cast hlt2
    have : k = 1 := by omega
    subst this; rfl

/-- For a connected finite graph `G`, `v` is a cut vertex if and only if `G - v` has at least
two connected components. -/
theorem isCutVertex_iff_two_le_card_components {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} :
    G.IsCutVertex v ↔ 2 ≤ Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent := by
  classical
  let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, huv, hwv, _, hwalk⟩
    have huv' : u ∈ ({v}ᶜ : Set V) := huv
    have hwv' : w ∈ ({v}ᶜ : Set V) := hwv
    have hne : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv'⟩ ≠
        (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨w, hwv'⟩ := by
      intro hEq
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hEq
      have hnot : ∀ {a b : ({v}ᶜ : Set V)} (q : (G.induce ({v}ᶜ : Set V)).Walk a b),
          v ∉ (q.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support := by
        intro a b q
        induction q with
        | @nil x =>
          simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton]
          exact fun h ↦ x.2 h.symm
        | @cons x y z _ _ ih =>
          simp only [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ x.2 h.symm, ih⟩
      exact hnot p (hwalk (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom))
    have hnt : Nontrivial (G.induce ({v}ᶜ : Set V)).ConnectedComponent :=
      ⟨⟨_, _, hne⟩⟩
    exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
  · intro h2
    have hnt : Nontrivial (G.induce ({v}ᶜ : Set V)).ConnectedComponent :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C₁, C₂, hne⟩ := hnt
    obtain ⟨u, hu⟩ := compVerts_nonempty C₁
    obtain ⟨w, hw⟩ := compVerts_nonempty C₂
    refine ⟨u, w, hu.1, hw.1, hconn u w, fun p ↦ ?_⟩
    by_contra hv_not
    exact compVerts_disjoint hne (mem_compVerts_of_walk_notMem p hu hv_not) hw

/-- If `G.vertexConnectivity = 1`, then `G` is connected. -/
theorem connected_of_vertexConnectivity_eq_one {V : Type*} {G : SimpleGraph V}
    (hκ : G.vertexConnectivity = 1) : G.Connected := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [G.vertexConnectivity_of_isEmpty] at hκ
    exact absurd hκ (by decide)
  exact (G.isVertexConnected_one.mp
    ((G.isVertexConnected_iff_le_vertexConnectivity 1).mpr (by rw [hκ]; exact le_refl _))).1

/-! ### Observation 5.2 (`obs:too_many_comp`) -/

/-- **Observation 5.2 (`obs:too_many_comp`)**: if `G - v` has at least 3 connected components,
then `G` is not snake-winnable. -/
theorem not_snakeWinnable_of_three_le_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (h3 : 3 ≤ Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    ¬ SnakeWinnable G := by
  classical
  let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h3
  -- First pick three distinct components `C₁, C₂, C₃` and representatives `x₁, x₂, x₃`.
  have hcardV : 4 ≤ Fintype.card V := by
    let rep : (G.induce ({v}ᶜ : Set V)).ConnectedComponent → V :=
      fun C ↦ (compVerts_nonempty C).choose
    have hrep_mem : ∀ C, rep C ∈ compVerts G v C := fun C ↦ (compVerts_nonempty C).choose_spec
    have hrep_inj : Function.Injective rep := by
      intro C₁ C₂ hEq
      by_contra hne
      exact compVerts_disjoint hne (hrep_mem C₁) (hEq ▸ hrep_mem C₂)
    have hsub : insert v (Finset.univ.image rep) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    have hv_not : v ∉ Finset.univ.image rep := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro C hEq
      exact (hrep_mem C).1 hEq
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hrep_inj,
      Finset.card_univ, Finset.card_univ] at hle
    omega
  -- Show `G` has no Hamiltonian path (removing `v` splits any path into at most 2 subpaths!).
  refine not_snakeWinnable_of_no_hamPath (by omega) ?_
  intro u w p hp
  have hv_mem : v ∈ p.support := hp.mem_support v
  have hp_path : p.IsPath := hp.isPath
  let p₁ := p.takeUntil v hv_mem
  let p₂ := p.dropUntil v hv_mem
  have happ : p₁.append p₂ = p := Walk.take_spec p hv_mem
  have hp1_nd : p₁.support.Nodup := (hp_path.takeUntil hv_mem).support_nodup
  have hp2_nd : p₂.support.Nodup := (hp_path.dropUntil hv_mem).support_nodup
  -- All vertices in `p₁.support.dropLast` lie in at most one component of `G - v`,
  -- and all vertices in `p₂.support.tail` lie in at most one component of `G - v`!
  have hsub_sup : ∀ x : V, x ≠ v → x ∈ p₁.support.dropLast ∨ x ∈ p₂.support.tail := by
    intro x hxv
    have hx_p : x ∈ p.support := hp.mem_support x
    rw [← happ, Walk.support_append, List.mem_append] at hx_p
    rcases hx_p with hx1 | hx2
    · left
      have hEq1 := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
      rw [← hEq1, List.mem_append, List.mem_singleton] at hx1
      have hlast1 : p₁.support.getLast (Walk.support_ne_nil p₁) = v := p₁.getLast_support
      exact hx1.resolve_right (by rw [hlast1]; exact hxv)
    · exact Or.inr hx2
  -- Show `∀ x y ∈ p₁.support.dropLast`, they share the same component of `G - v` (likewise
  -- `p₂.tail`).
  have hcomp_chain : ∀ (l : List V), l.IsChain G.Adj → v ∉ l →
      ∃ S : Finset (G.induce ({v}ᶜ : Set V)).ConnectedComponent, S.card ≤ 1 ∧
        ∀ (x : V) (hx : x ≠ v), x ∈ l →
          (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ ∈ S := by
    intro l hch hv_not
    cases l with
    | nil => exact ⟨∅, by simp, fun _ _ h ↦ by simp at h⟩
    | cons a t =>
      have hav : a ≠ v := fun h ↦ hv_not (by simp [h])
      let C₀ := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨a, hav⟩
      refine ⟨{C₀}, by simp, fun x hx hxm ↦ ?_⟩
      rw [Finset.mem_singleton]
      have hxC : x ∈ compVerts G v C₀ :=
        mem_compVerts_of_chain_notMem (a :: t) (List.cons_ne_nil _ _) hch ⟨hav, rfl⟩ hv_not x hxm
      exact hxC.2
  have hp1_ch : p₁.support.dropLast.IsChain G.Adj := by
    have hch := p₁.isChain_adj_support
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_dropLast, List.getElem_dropLast]
    exact (List.isChain_iff_getElem.mp hch) i (by rw [List.length_dropLast] at hi; omega)
  have hp1_notv : v ∉ p₁.support.dropLast := by
    intro hmem
    have hEq1 := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
    rw [← hEq1, List.nodup_append] at hp1_nd
    exact hp1_nd.2.2 v hmem v (by rw [p₁.getLast_support]; simp) rfl
  have hp2_ch : p₂.support.tail.IsChain G.Adj := by
    have hch := p₂.isChain_adj_support
    cases h : p₂.support with
    | nil => simp
    | cons a t => rw [h] at hch; exact hch.tail
  have hp2_notv : v ∉ p₂.support.tail := by
    cases h : p₂.support with
    | nil => simp
    | cons a t =>
      have ha : a = v := by
        have := Walk.getVert_eq_support_getElem p₂ (Nat.zero_le _)
        simp [h] at this; exact this.symm
      rw [h, ha, List.nodup_cons] at hp2_nd
      exact hp2_nd.1
  obtain ⟨S₁, hS1, hcov1⟩ := hcomp_chain p₁.support.dropLast hp1_ch hp1_notv
  obtain ⟨S₂, hS2, hcov2⟩ := hcomp_chain p₂.support.tail hp2_ch hp2_notv
  have huniv : (Finset.univ : Finset (G.induce ({v}ᶜ : Set V)).ConnectedComponent) ⊆ S₁ ∪ S₂ := by
    intro C _
    obtain ⟨x, hx, hEq⟩ := compVerts_nonempty C
    rw [← hEq, Finset.mem_union]
    rcases hsub_sup x hx with h1 | h2
    · exact Or.inl (hcov1 x hx h1)
    · exact Or.inr (hcov2 x hx h2)
  have hle := Finset.card_le_card huniv
  have hunion := Finset.card_union_le S₁ S₂
  rw [Finset.card_univ] at hle
  omega

/-! ### Head graph (Definition 5.9) and Observation 5.10 -/

/-- The vertex set of the head graph `H^t` of a snake position `S`: all unoccupied vertices
together with `S.head` (Definition 5.9). -/
@[expose] def headGraphVerts {V : Type*} {G : SimpleGraph V} (S : SnakePos G) : Set V :=
  {x : V | x ∉ S.verts ∨ x = S.head}

/-- **Definition 5.9**: the head graph `H^t` of snake position `S` is the subgraph of `G`
induced by `Sᶜ ∪ {S.head}`. -/
abbrev headGraph {V : Type*} (G : SimpleGraph V) (S : SnakePos G) :
    SimpleGraph (headGraphVerts S) :=
  G.induce (headGraphVerts S)

theorem headGraph_eq_top_iff {V : Type*} {G : SimpleGraph V} {S : SnakePos G} :
    headGraph G S = ⊤ ↔
      ∀ x ∈ headGraphVerts S, ∀ y ∈ headGraphVerts S, x ≠ y → G.Adj x y := by
  constructor
  · intro h x hx y hy hne
    have hadj : (headGraph G S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [h]; exact fun hEq ↦ hne (congrArg Subtype.val hEq)
    exact hadj
  · intro h
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [headGraph, comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq,
      Subtype.mk.injEq]
    exact ⟨fun hadj ↦ G.ne_of_adj hadj, fun hne ↦ h x hx y hy hne⟩

/-- **Observation 5.10 (`appendix: obs: complete is win`)**: if the head graph `headGraph G S`
is complete, then the snake wins from `S` for every unoccupied apple `a ∉ S.verts`. -/
theorem snakeWinsFrom_of_headGraph_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ∀ {S : SnakePos G}, headGraph G S = ⊤ → ∀ {a : V}, a ∉ S.verts → SnakeWinsFrom G S a := by
  have hmain : ∀ (rem : ℕ) (S : SnakePos G),
      Fintype.card V - S.length = rem →
      headGraph G S = ⊤ →
      ∀ a : V, a ∉ S.verts → SnakeWinsFrom G S a := by
    intro rem
    induction rem with
    | zero =>
      intro S hrem _ a ha
      have := S.length_le_card
      exact absurd (S.mem_verts_of_length_eq_card (by omega) a) ha
    | succ r ih =>
      intro S hrem hcomp a ha
      have hcomp' := headGraph_eq_top_iff.mp hcomp
      have hadj : G.Adj S.head a :=
        hcomp' S.head (Or.inr rfl) a (Or.inl ha) (fun h ↦ ha (h ▸ S.head_mem))
      refine SnakeWinsFrom.eat ha hadj fun a' ha' ↦ ?_
      have hlen_lt : S.length < Fintype.card V := by
        have := S.length_le_card; omega
      by_cases hwin : (S.eatStep a hadj ha).length = Fintype.card V
      · exact SnakeWinsFrom.win hwin
      · refine ih (S.eatStep a hadj ha) (by simp; omega) ?_ a' ha'
        rw [headGraph_eq_top_iff]
        intro x hx y hy hne
        have hsub : ∀ z ∈ headGraphVerts (S.eatStep a hadj ha), z ∈ headGraphVerts S := by
          intro z hz
          rcases hz with hz | hz
          · exact Or.inl (fun hm ↦ hz (by simp [SnakePos.eatStep_verts, hm]))
          · simp only [SnakePos.eatStep_head] at hz; exact Or.inl (hz ▸ ha)
        exact hcomp' x (hsub x hx) y (hsub y hy) hne
  intro S hcomp a ha
  exact hmain (Fintype.card V - S.length) S rfl hcomp a ha

/-! ### Lemma 5.3 (`lemma: 1c win`): two equal complete components are snake-winnable -/

private theorem adj_of_induce_insert_eq_top {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent}
    (hcomp : G.induce (insert v (compVerts G v C)) = ⊤) {x y : V}
    (hx : x = v ∨ x ∈ compVerts G v C) (hy : y = v ∨ y ∈ compVerts G v C) (hne : x ≠ y) :
    G.Adj x y := by
  have h : (G.induce (insert v (compVerts G v C))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    rw [hcomp]; exact fun hEq ↦ hne (congrArg Subtype.val hEq)
  exact h

/-- Helper for Lemma 5.3: if `S` has length `m`, `S.head ∈ C₁`, `a ∈ C₁ \ S.verts`, and
`C₁ + v`, `C₂ + v` are complete of size `m ≥ 2`, then `SnakeWinsFrom G S a`. -/
private theorem snakeWinsFrom_1c_head_in_target {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    {v : V} {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent}
    (hC : C₁ ≠ C₂) (htwo : ∀ C, C = C₁ ∨ C = C₂)
    {m : ℕ} (hm : 2 ≤ m)
    (hcard₁ : (compFinset G v C₁).card = m)
    (hcomp₁ : G.induce (insert v (compVerts G v C₁)) = ⊤)
    (hcomp₂ : G.induce (insert v (compVerts G v C₂)) = ⊤) :
    ∀ (k : ℕ) (S : SnakePos G) (a : V),
      S.length = m → S.head ∈ compVerts G v C₁ → a ∈ compVerts G v C₁ → a ∉ S.verts →
      (S.verts.toFinset \ compFinset G v C₁).card = k →
      SnakeWinsFrom G S a := by
  classical
  have hadj₁ : ∀ x y, (x = v ∨ x ∈ compVerts G v C₁) → (y = v ∨ y ∈ compVerts G v C₁) →
      x ≠ y → G.Adj x y := fun _ _ hx hy hne ↦ adj_of_induce_insert_eq_top hcomp₁ hx hy hne
  have hadj₂ : ∀ x y, (x = v ∨ x ∈ compVerts G v C₂) → (y = v ∨ y ∈ compVerts G v C₂) →
      x ≠ y → G.Adj x y := fun _ _ hx hy hne ↦ adj_of_induce_insert_eq_top hcomp₂ hx hy hne
  intro k
  induction k with
  | zero =>
    intro S a hSlen _ haC ha hk0
    exfalso
    have hsub : S.verts.toFinset ⊆ (compFinset G v C₁).erase a := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨fun h ↦ ha (h ▸ List.mem_toFinset.mp hx), ?_⟩
      by_contra hnot
      have hmem : x ∈ S.verts.toFinset \ compFinset G v C₁ := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
      have hpos : 0 < (S.verts.toFinset \ compFinset G v C₁).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup S.nodup, Finset.card_erase_of_mem (mem_compFinset_iff.mpr haC),
      hcard₁] at hle
    change S.length ≤ m - 1 at hle; omega
  | succ k' ih =>
    intro S a hSlen hh haC ha hk
    -- Every `S` with `S.head ∈ C₁` and `≥ 1` vertex outside `C₁` contains `v`.
    have hv_mem : v ∈ S.verts := by
      obtain ⟨w, hw⟩ :=
        Finset.card_pos.mp (by omega : 0 < (S.verts.toFinset \ compFinset G v C₁).card)
      rw [Finset.mem_sdiff, List.mem_toFinset, mem_compFinset_iff] at hw
      exact mem_verts_cutVertex_of_leaves_comp hh hw.1 hw.2
    by_cases hk1 : k' = 0
    · -- Exactly 1 vertex of `S` lies outside `C₁`, so that vertex MUST be `v`!
      -- Moreover `S` occupies `(C₁ \ {a}) ∪ {v}`!
      have hout_eq : S.verts.toFinset \ compFinset G v C₁ = {v} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [Finset.mem_singleton]
          by_contra hxv
          have hsub : ({v, x} : Finset V) ⊆ S.verts.toFinset \ compFinset G v C₁ := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv_mem,
                fun h ↦ (mem_compFinset_iff.mp h).1 rfl⟩
            · exact hx
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hxv), hk, hk1] at hle; omega
        · rw [Finset.card_singleton, hk, hk1]
      have hS_verts_eq : S.verts.toFinset = insert v ((compFinset G v C₁).erase a) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          by_cases hx1 : x ∈ compFinset G v C₁
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h ↦ ha (h ▸ List.mem_toFinset.mp hx), hx1⟩)
          · have : x ∈ ({v} : Finset V) := hout_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hx1⟩
            rw [Finset.mem_singleton.mp this]
            exact Finset.mem_insert_self v _
        · rw [Finset.card_insert_of_notMem (fun h ↦
              (mem_compFinset_iff.mp (Finset.mem_erase.mp h).2).1 rfl),
            Finset.card_erase_of_mem (mem_compFinset_iff.mpr haC), hcard₁,
            List.toFinset_card_of_nodup S.nodup]
          change m - 1 + 1 ≤ S.length; omega
      -- Eat `a`! Now `S₁ = S.eatStep a` has `S₁.verts = C₁ ∪ {v}` (length `m + 1 ≥ 3`)!
      have hadj_a : G.Adj S.head a :=
        hadj₁ _ _ (Or.inr hh) (Or.inr haC) (fun h ↦ ha (h ▸ S.head_mem))
      refine SnakeWinsFrom.eat ha hadj_a fun a' ha' ↦ ?_
      let S₁ := S.eatStep a hadj_a ha
      have hS1_eq : S₁.verts.toFinset = insert v (compFinset G v C₁) := by
        ext x
        simp only [S₁, SnakePos.eatStep_verts, List.toFinset_cons, Finset.mem_insert, hS_verts_eq,
          Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, h⟩)
          · exact Or.inr (mem_compFinset_iff.mpr haC)
          · exact Or.inl rfl
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr (Or.inr ⟨hxa, h⟩)
      -- Every vertex of `S₁` is in `C₁ ∪ {v}` (a clique!), so any `type-γ` loop moves `S₁.head` to
      -- `v`!
      have hwin_loop : ∀ (d : ℕ) (T : SnakePos G),
          T.verts.toFinset = insert v (compFinset G v C₁) →
          a' ∉ T.verts →
          (∃ idx : ℕ, ∃ hidx : idx < T.verts.length, T.verts[idx]'hidx = v ∧
            (T.verts.length - idx) % T.verts.length = d) →
          SnakeWinsFrom G T a' := by
        intro d
        induction d with
        | zero =>
          intro T hTeq ha'T ⟨idx, hidx, hTv, hd0⟩
          have hTlen : T.length = m + 1 := by
            have hc := congrArg Finset.card hTeq
            rw [List.toFinset_card_of_nodup T.nodup,
              Finset.card_insert_of_notMem (fun h ↦ (mem_compFinset_iff.mp h).1 rfl), hcard₁] at hc
            exact hc
          have hidx0 : idx = 0 := by
            by_cases h0 : idx = 0
            · exact h0
            · have hlt : T.verts.length - idx < T.verts.length := by omega
              rw [Nat.mod_eq_of_lt hlt] at hd0; omega
          have hThead : T.head = v := by
            rw [SnakePos.head_eq_getElem_zero, ← hTv]; congr 1; exact hidx0.symm
          refine snakeWinsFrom_of_headGraph_eq_top ?_ ha'T
          rw [headGraph_eq_top_iff]
          intro x hx y hy hne
          have hmem2 : ∀ z ∈ headGraphVerts T, z = v ∨ z ∈ compVerts G v C₂ := by
            intro z hz
            rcases hz with hz | hz
            · by_cases hzv : z = v
              · exact Or.inl hzv
              · right
                let Cz := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨z, hzv⟩
                rcases htwo Cz with h1 | h2
                · exfalso
                  have hz_in : z ∈ T.verts.toFinset := by
                    rw [hTeq]; exact Finset.mem_insert_of_mem (mem_compFinset_iff.mpr ⟨hzv, h1⟩)
                  exact hz (List.mem_toFinset.mp hz_in)
                · exact ⟨hzv, h2⟩
            · exact Or.inl (hz.trans hThead)
          exact hadj₂ x y (hmem2 x hx) (hmem2 y hy) hne
        | succ d' ihd =>
          intro T hTeq ha'T ⟨idx, hidx, hTv, hd⟩
          have hTlen : T.length = m + 1 := by
            have hc := congrArg Finset.card hTeq
            rw [List.toFinset_card_of_nodup T.nodup,
              Finset.card_insert_of_notMem (fun h ↦ (mem_compFinset_iff.mp h).1 rfl), hcard₁] at hc
            exact hc
          have hT3 : 3 ≤ T.length := by omega
          have hhead_in : T.head = v ∨ T.head ∈ compVerts G v C₁ := by
            have : T.head ∈ insert v (compFinset G v C₁) := hTeq ▸ List.mem_toFinset.mpr T.head_mem
            rw [Finset.mem_insert, mem_compFinset_iff] at this; exact this
          have htail_in : T.tail = v ∨ T.tail ∈ compVerts G v C₁ := by
            have : T.tail ∈ insert v (compFinset G v C₁) := hTeq ▸ List.mem_toFinset.mpr T.tail_mem
            rw [Finset.mem_insert, mem_compFinset_iff] at this; exact this
          have hht : T.head ≠ T.tail := fun h ↦ by have := T.head_eq_tail_iff.mp h; omega
          have hleg : T.LegalMove T.tail := ⟨hadj₁ _ _ hhead_in htail_in hht, Or.inr ⟨hT3, rfl⟩⟩
          have hne_a' : T.tail ≠ a' := fun h ↦ ha'T (h ▸ T.tail_mem)
          refine SnakeWinsFrom.move hne_a' hleg ?_
          let T' := T.moveStep T.tail hleg
          have hT'eq : T'.verts.toFinset = T.verts.toFinset := by
            ext z
            simp only [T', SnakePos.moveStep_verts, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset]
            have hEq := List.dropLast_append_getLast T.nonempty
            constructor
            · rintro (rfl | hz)
              · exact T.tail_mem
              · exact (List.dropLast_sublist _).subset hz
            · intro hz
              rw [← hEq, List.mem_append, List.mem_singleton] at hz
              exact hz.symm
          have hidx_pos : 0 < idx := by
            by_contra h0
            have hi0 : idx = 0 := by omega
            rw [hi0, Nat.sub_zero, Nat.mod_self] at hd; omega
          have hT'len : T'.verts.length = T.verts.length := T.moveStep_length T.tail hleg
          refine ihd T' (hT'eq.trans hTeq) (by
            intro hm; exact ha'T (List.mem_toFinset.mp (hT'eq ▸ List.mem_toFinset.mpr hm))) ?_
          by_cases hlast : idx = T.verts.length - 1
          · refine ⟨0, by rw [hT'len]; omega, ?_, ?_⟩
            · simp only [T', SnakePos.moveStep_verts, List.getElem_cons_zero]
              rw [SnakePos.tail_eq_getElem, ← hTv]; congr 1; exact hlast.symm
            · rw [Nat.sub_zero, Nat.mod_self]
              have : T.verts.length - idx = 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by rw [← SnakePos.verts_length] at hT3; omega)] at hd
              omega
          · refine ⟨idx + 1, by rw [hT'len]; omega, ?_, ?_⟩
            · simp only [T', SnakePos.moveStep_verts, List.getElem_cons_succ, List.getElem_dropLast]
              exact hTv
            · rw [hT'len]
              have hlt1 : T.verts.length - idx < T.verts.length := by omega
              have hlt2 : T.verts.length - (idx + 1) < T.verts.length := by omega
              rw [Nat.mod_eq_of_lt hlt1] at hd
              rw [Nat.mod_eq_of_lt hlt2]; omega
      have hv_S1 : v ∈ S₁.verts := by simp [S₁, SnakePos.eatStep_verts, hv_mem]
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hv_S1
      exact hwin_loop ((S₁.verts.length -
        idx) % S₁.verts.length) S₁ hS1_eq ha' ⟨idx, hidx, hEq, rfl⟩
    · -- `k' ≥ 1` (so `≥ 2` vertices of `S` lie outside `C₁`): `S.tail` lies outside `C₁`,
      -- and there is an unoccupied `w ∈ C₁ \ {a}`! Move to `w`, decreasing `k` by 1!
      have hcard_in : (S.verts.toFinset ∩ compFinset G v C₁).card ≤ m - 2 := by
        have hsum := Finset.card_sdiff_add_card_inter S.verts.toFinset (compFinset G v C₁)
        rw [List.toFinset_card_of_nodup S.nodup, hk] at hsum
        change k' + 1 + (S.verts.toFinset ∩ compFinset G v C₁).card = S.length at hsum
        omega
      have hex_w : ∃ w : V, w ∈ compVerts G v C₁ ∧ w ≠ a ∧ w ∉ S.verts := by
        have hlt : (S.verts.toFinset ∩ compFinset G v C₁).card <
            ((compFinset G v C₁).erase a).card := by
          rw [Finset.card_erase_of_mem (mem_compFinset_iff.mpr haC), hcard₁]; omega
        obtain ⟨w, hw_er, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [Finset.mem_erase, mem_compFinset_iff] at hw_er
        refine ⟨w, hw_er.2, hw_er.1, fun hm ↦ hw_not ?_⟩
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, mem_compFinset_iff.mpr hw_er.2⟩
      obtain ⟨w, hwC, hwa, hwS⟩ := hex_w
      have hleg : S.LegalMove w :=
        ⟨hadj₁ _ _ (Or.inr hh) (Or.inr hwC) (fun h ↦ hwS (h ▸ S.head_mem)), Or.inl hwS⟩
      -- Show `S.tail ∉ C₁`! (If `S.tail ∈ C₁`, then `S` would visit `C₁ → v → C₁`... wait:
      -- COULD `S` go `C₁ → v → C₁`?! YES, if `S` went into `C₂`? NO! If `k' ≥ 1`, `S` has
      -- a vertex `z ∈ C₂` AND `v`! Wait: `S` is a simple path so it crosses `v` AT MOST ONCE!
      -- Since `S` starts in `C₁` and contains a vertex `z ∈ C₂`, everything AFTER `v` in `S`
      -- lies in `C₂`, so `S.tail ∈ C₂`, hence `S.tail ∉ C₁`!!)
      have htail_not_C1 : S.tail ∉ compVerts G v C₁ := by
        -- Find the unique index `iv` of `v` in `S.verts`!
        obtain ⟨iv, hiv, hSv⟩ := List.getElem_of_mem hv_mem
        have hiv_pos : 0 < iv := by
          by_contra h0
          have hi0 : iv = 0 := by omega
          have : S.head = v := by
            rw [SnakePos.head_eq_getElem_zero, ← hSv]; congr 1; exact hi0.symm
          exact hh.1 this
        -- Every vertex at index `< iv` lies in `C₁` (since `S.verts.take iv` avoids `v`!).
        have hpref_C1 : ∀ (j : ℕ) (hj : j < iv), S.verts[j]'(by omega) ∈ compVerts G v C₁ := by
          intro j hj
          let pref := S.verts.take iv
          have hpref_ne : pref ≠ [] := by
            intro h
            have hlen_p : pref.length = iv := by simp [pref]; omega
            rw [h] at hlen_p; simp at hlen_p; omega
          have hpref_ch : pref.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]
            intro t ht
            rw [List.getElem_take, List.getElem_take]
            exact (List.isChain_iff_getElem.mp S.isChain) t (by simp [pref] at ht; omega)
          have hpref_head : pref.head hpref_ne = S.head := by
            rw [List.head_eq_getElem_zero, List.getElem_take, SnakePos.head_eq_getElem_zero]
          have hv_not_pref : v ∉ pref := by
            intro hm
            obtain ⟨t, ht, htEq⟩ := List.getElem_of_mem hm
            rw [List.getElem_take] at htEq
            have := (List.Nodup.getElem_inj_iff S.nodup).mp (htEq.trans hSv.symm)
            simp [pref] at ht; omega
          have hj_mem : S.verts[j]'(by omega) ∈ pref := by
            have hj_len : j < pref.length := by simp [pref]; omega
            have hm := List.getElem_mem hj_len
            rwa [List.getElem_take] at hm
          exact mem_compVerts_of_chain_notMem pref hpref_ne hpref_ch (hpref_head ▸ hh) hv_not_pref _
            hj_mem
        -- Since `k' + 1 ≥ 2`, there is a vertex `z ∈ S.verts` with `z ≠ v` and `z ∉ C₁`!
        have hex_z : ∃ z ∈ S.verts, z ≠ v ∧ z ∉ compVerts G v C₁ := by
          have hlt : ({v} : Finset V).card < (S.verts.toFinset \ compFinset G v C₁).card := by
            rw [Finset.card_singleton, hk]; omega
          obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          rw [Finset.mem_sdiff, List.mem_toFinset, mem_compFinset_iff] at hz
          exact ⟨z, hz.1, Finset.notMem_singleton.mp hzv, hz.2⟩
        obtain ⟨z, hzS, hzv, hzC1⟩ := hex_z
        obtain ⟨iz, hiz, hSz⟩ := List.getElem_of_mem hzS
        have hiz_gt : iv < iz := by
          by_contra hle
          by_cases hEq : iz = iv
          · subst hEq; exact hzv (hSz.symm.trans hSv)
          · exact hzC1 (hSz ▸ hpref_C1 iz (by omega))
        -- Now `S.verts.drop (iv + 1)` is a chain avoiding `v` containing both `z` and `S.tail`!
        let suf := S.verts.drop (iv + 1)
        have hsuf_ne : suf ≠ [] := by
          intro h; have := congrArg List.length h; simp [suf] at this; omega
        have hsuf_ch : suf.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro t ht
          rw [List.getElem_drop, List.getElem_drop]
          have := (List.isChain_iff_getElem.mp S.isChain) (iv + 1 + t)
            (by simp [suf] at ht; omega)
          simpa [Nat.add_assoc] using this
        have hv_not_suf : v ∉ suf := by
          intro hm
          obtain ⟨t, ht, htEq⟩ := List.getElem_of_mem hm
          rw [List.getElem_drop] at htEq
          have := (List.Nodup.getElem_inj_iff S.nodup).mp (htEq.trans hSv.symm)
          omega
        have hhead_suf_ne : suf.head hsuf_ne ≠ v := fun h ↦ hv_not_suf (h ▸ List.head_mem hsuf_ne)
        let Csuf := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨suf.head hsuf_ne, hhead_suf_ne⟩
        have hz_suf : z ∈ suf := by
          have hlt : iz - (iv + 1) < suf.length := by simp [suf]; omega
          have hm := List.getElem_mem hlt
          rw [List.getElem_drop] at hm
          have hidx : iv + 1 + (iz - (iv + 1)) = iz := by omega
          simpa [hidx, hSz] using hm
        have htail_suf : S.tail ∈ suf := by
          have hlt : S.verts.length - 1 - (iv + 1) < suf.length := by simp [suf]; omega
          have hm := List.getElem_mem hlt
          rw [List.getElem_drop] at hm
          have hidx : iv + 1 + (S.verts.length - 1 - (iv + 1)) = S.verts.length - 1 := by omega
          rw [SnakePos.tail_eq_getElem]
          simpa [hidx] using hm
        have hz_Csuf := mem_compVerts_of_chain_notMem suf hsuf_ne hsuf_ch ⟨hhead_suf_ne, rfl⟩
          hv_not_suf z hz_suf
        have htail_Csuf := mem_compVerts_of_chain_notMem suf hsuf_ne hsuf_ch ⟨hhead_suf_ne, rfl⟩
          hv_not_suf S.tail htail_suf
        have hCsuf_ne : Csuf ≠ C₁ := fun hEq ↦ hzC1 (hEq ▸ hz_Csuf)
        exact fun ht1 ↦ compVerts_disjoint hCsuf_ne htail_Csuf ht1
      -- Move to `w`: `(S.moveStep w hleg).verts.toFinset \ C₁` drops `S.tail` and adds nothing
      -- outside `C₁`!
      refine SnakeWinsFrom.move hwa hleg ?_
      refine ih (S.moveStep w hleg) a (by simp [hSlen]) (by simp [hwC]) haC
        (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
            exact ⟨hwa.symm, fun hm ↦ ha ((List.dropLast_sublist _).subset hm)⟩) ?_
      have hsdiff_eq : (S.moveStep w hleg).verts.toFinset \ compFinset G v C₁ =
          (S.verts.toFinset \ compFinset G v C₁).erase S.tail := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, mem_compFinset_iff,
          SnakePos.moveStep_verts, List.mem_cons]
        constructor
        · rintro ⟨rfl | hz, hz1⟩
          · exact absurd hwC hz1
          · refine ⟨fun hEq ↦ ?_, (List.dropLast_sublist _).subset hz, hz1⟩
            subst hEq
            have hEq' := List.dropLast_append_getLast S.nonempty
            have hnd := S.nodup
            rw [← hEq', List.nodup_append] at hnd
            exact hnd.2.2 S.tail hz S.tail (List.mem_singleton.mpr rfl) rfl
        · rintro ⟨hzne, hzS, hz1⟩
          refine ⟨Or.inr ?_, hz1⟩
          have hEq' := List.dropLast_append_getLast S.nonempty
          rw [← hEq', List.mem_append, List.mem_singleton] at hzS
          exact hzS.resolve_right hzne
      rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr S.tail_mem, fun h ↦ htail_not_C1 (mem_compFinset_iff.mp h)⟩), hk]
      omega

/-- Helper for Lemma 5.3: if `S` has length `L ≤ m` and `S.head ∈ C₂`, we can move inside `C₂`
until `v ∉ S.verts` (keeping exact length `L`). -/
private theorem snakeWinsFrom_1c_clear_cutVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent}
    {m L : ℕ} (hLm : L ≤ m) (hcard₂ : (compFinset G v C₂).card = m)
    (hcomp₂ : G.induce (insert v (compVerts G v C₂)) = ⊤)
    {a : V} (ha2 : a ∉ compVerts G v C₂)
    (hgoal : ∀ T : SnakePos G, T.length = L → T.head ∈ compVerts G v C₂ → v ∉ T.verts →
      a ∉ T.verts → SnakeWinsFrom G T a) :
    ∀ (S : SnakePos G), S.length = L → S.head ∈ compVerts G v C₂ → a ∉ S.verts →
      SnakeWinsFrom G S a := by
  classical
  have hadj₂ : ∀ x y, (x = v ∨ x ∈ compVerts G v C₂) → (y = v ∨ y ∈ compVerts G v C₂) →
      x ≠ y → G.Adj x y := fun _ _ hx hy hne ↦ adj_of_induce_insert_eq_top hcomp₂ hx hy hne
  have hidx_ind : ∀ (rem : ℕ) (T : SnakePos G),
      T.length = L → T.head ∈ compVerts G v C₂ → a ∉ T.verts →
      (v ∉ T.verts ∨ ∃ iv : ℕ, ∃ hiv : iv < T.verts.length, T.verts[iv]'hiv = v ∧
        T.verts.length - iv = rem) →
      SnakeWinsFrom G T a := by
    intro rem
    induction rem with
    | zero =>
      intro T hTlen hTh haT hcase
      rcases hcase with hv_not | ⟨iv, hiv, _, h0⟩
      · exact hgoal T hTlen hTh hv_not haT
      · omega
    | succ r ihr =>
      intro T hTlen hTh haT hcase
      rcases hcase with hv_not | ⟨iv, hiv, hTv, hr⟩
      · exact hgoal T hTlen hTh hv_not haT
      · have hv_in : v ∈ T.verts := hTv ▸ List.getElem_mem hiv
        have hcard_lt : (T.verts.toFinset ∩ compFinset G v C₂).card <
            (compFinset G v C₂).card := by
          have h1 : 1 ≤ (T.verts.toFinset \ compFinset G v C₂).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr
              ⟨List.mem_toFinset.mpr hv_in, fun h ↦ (mem_compFinset_iff.mp h).1 rfl⟩⟩
          have hsum := Finset.card_sdiff_add_card_inter T.verts.toFinset (compFinset G v C₂)
          rw [List.toFinset_card_of_nodup T.nodup] at hsum
          rw [hcard₂]
          change (T.verts.toFinset \ compFinset G v C₂).card +
            (T.verts.toFinset ∩ compFinset G v C₂).card = T.length at hsum
          omega
        obtain ⟨w, hw2, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        have hwC : w ∈ compVerts G v C₂ := mem_compFinset_iff.mp hw2
        have hwT : w ∉ T.verts := fun hm ↦
          hw_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hw2⟩)
        have hwa : w ≠ a := fun h ↦ ha2 (h ▸ hwC)
        have hleg : T.LegalMove w :=
          ⟨hadj₂ _ _ (Or.inr hTh) (Or.inr hwC) (fun h ↦ hwT (h ▸ T.head_mem)), Or.inl hwT⟩
        refine SnakeWinsFrom.move hwa hleg ?_
        let T' := T.moveStep w hleg
        refine ihr T' (by simp [T', hTlen]) (by simp [T', hwC])
          (by simp only [T', SnakePos.moveStep_verts, List.mem_cons, not_or]
              exact ⟨hwa.symm, fun hm ↦ haT ((List.dropLast_sublist _).subset hm)⟩) ?_
        by_cases hlast : iv = T.verts.length - 1
        · left
          have hvt : v = T.tail := by
            rw [SnakePos.tail_eq_getElem, ← hTv]; congr 1
          rw [hvt]
          exact T.tail_notMem_moveStep hleg (fun h ↦ hwT (h ▸ T.tail_mem))
        · right
          refine ⟨iv + 1, by simp [T']; omega, ?_, ?_⟩
          · simp only [T', SnakePos.moveStep_verts, List.getElem_cons_succ, List.getElem_dropLast]
            exact hTv
          · simp only [T', SnakePos.moveStep_verts, List.length_cons, List.length_dropLast]; omega
  intro S hSlen hh ha
  by_cases hvS : v ∈ S.verts
  · obtain ⟨iv, hiv, hSv⟩ := List.getElem_of_mem hvS
    exact hidx_ind (S.verts.length - iv) S hSlen hh ha (Or.inr ⟨iv, hiv, hSv, rfl⟩)
  · exact hgoal S hSlen hh hvS ha

/-- **Lemma 5.3 (`lemma: 1c win`)**: let `G` have cut vertex `v` whose removal yields exactly two
connected components `C₁, C₂` of equal size `m ≥ 2` such that `G₁ + v` and `G₂ + v` are complete.
Then `G` is snake-winnable. -/
theorem snakeWinnable_of_two_complete_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent}
    (hC : C₁ ≠ C₂) (htwo : ∀ C, C = C₁ ∨ C = C₂)
    {m : ℕ} (hm : 2 ≤ m)
    (hcard₁ : (compFinset G v C₁).card = m) (hcard₂ : (compFinset G v C₂).card = m)
    (hcomp₁ : G.induce (insert v (compVerts G v C₁)) = ⊤)
    (hcomp₂ : G.induce (insert v (compVerts G v C₂)) = ⊤) :
    SnakeWinnable G := by
  classical
  have hadj₁ : ∀ x y, (x = v ∨ x ∈ compVerts G v C₁) → (y = v ∨ y ∈ compVerts G v C₁) →
      x ≠ y → G.Adj x y := fun _ _ hx hy hne ↦ adj_of_induce_insert_eq_top hcomp₁ hx hy hne
  have hadj₂ : ∀ x y, (x = v ∨ x ∈ compVerts G v C₂) → (y = v ∨ y ∈ compVerts G v C₂) →
      x ≠ y → G.Adj x y := fun _ _ hx hy hne ↦ adj_of_induce_insert_eq_top hcomp₂ hx hy hne
  have hpart : ∀ x : V, x = v ∨ x ∈ compVerts G v C₁ ∨ x ∈ compVerts G v C₂ := by
    intro x
    by_cases hxv : x = v
    · exact Or.inl hxv
    · rcases htwo ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩) with h1 | h2
      · exact Or.inr (Or.inl ⟨hxv, h1⟩)
      · exact Or.inr (Or.inr ⟨hxv, h2⟩)
  -- Case `S.length = m` and `a ∈ D₁` (symmetric in `(D₁, D₂)`).
  have hwin_m_comp : ∀ (D₁ D₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent),
      D₁ ≠ D₂ → (∀ C, C = D₁ ∨ C = D₂) →
      (compFinset G v D₁).card = m → (compFinset G v D₂).card = m →
      G.induce (insert v (compVerts G v D₁)) = ⊤ →
      G.induce (insert v (compVerts G v D₂)) = ⊤ →
      ∀ (S : SnakePos G) (a : V), S.length = m → a ∈ compVerts G v D₁ → a ∉ S.verts →
      SnakeWinsFrom G S a := by
    intro D₁ D₂ hD htwoD hc1 hc2 hcp1 hcp2 S a hSlen haD ha
    have hadjD1 : ∀ x y, (x = v ∨ x ∈ compVerts G v D₁) → (y = v ∨ y ∈ compVerts G v D₁) →
        x ≠ y → G.Adj x y := by
      intro x y hx hy hne
      have h : (G.induce (insert v (compVerts G v D₁))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [hcp1]; exact fun hEq ↦ hne (congrArg Subtype.val hEq)
      exact h
    have hadjD2 : ∀ x y, (x = v ∨ x ∈ compVerts G v D₂) → (y = v ∨ y ∈ compVerts G v D₂) →
        x ≠ y → G.Adj x y := by
      intro x y hx hy hne
      have h : (G.induce (insert v (compVerts G v D₂))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [hcp2]; exact fun hEq ↦ hne (congrArg Subtype.val hEq)
      exact h
    have hfrom_v_clean : ∀ T : SnakePos G, T.length = m → T.head = v →
        (∀ x ∈ T.verts.tail, x ∈ compVerts G v D₂) → a ∉ T.verts → SnakeWinsFrom G T a := by
      intro T hTlen hTh hTtail haT
      have hex_w : ∃ w ∈ compFinset G v D₁, w ≠ a := by
        have hpos : 0 < ((compFinset G v D₁).erase a).card := by
          rw [Finset.card_erase_of_mem (mem_compFinset_iff.mpr haD)]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
      obtain ⟨w, hw1, hwa⟩ := hex_w
      have hwC : w ∈ compVerts G v D₁ := mem_compFinset_iff.mp hw1
      have hwT : w ∉ T.verts := by
        cases h : T.verts with
        | nil => exact absurd h T.nonempty
        | cons x t =>
          have hx : x = v := (SnakePos.head_eq_of_verts_cons h).symm.trans hTh
          simp only [List.mem_cons, not_or]
          exact ⟨fun hEq ↦ hwC.1 (hEq.trans hx), fun hm ↦
            compVerts_disjoint hD hwC (hTtail w (by simp [h, hm]))⟩
      have hleg : T.LegalMove w :=
        ⟨hadjD1 _ _ (Or.inl hTh) (Or.inr hwC) (fun h ↦ hwC.1 (h.symm.trans hTh)), Or.inl hwT⟩
      refine SnakeWinsFrom.move hwa hleg ?_
      exact snakeWinsFrom_1c_head_in_target hD htwoD hm hc1 hcp1 hcp2 _
        (T.moveStep w hleg) a (by simp [hTlen]) (by simp [hwC]) haD
        (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
            exact ⟨hwa.symm, fun hm ↦ haT ((List.dropLast_sublist _).subset hm)⟩) rfl
    have hfrom_D2 : ∀ T : SnakePos G, T.length = m → T.head ∈ compVerts G v D₂ → a ∉ T.verts →
        SnakeWinsFrom G T a := by
      intro T hTlen hTh haT
      refine snakeWinsFrom_1c_clear_cutVertex (le_refl m) hc2 hcp2
        (fun h ↦ compVerts_disjoint hD haD h) ?_ T hTlen hTh haT
      intro U hUlen hUh hvU haU
      have hleg_v : U.LegalMove v :=
        ⟨hadjD2 _ _ (Or.inr hUh) (Or.inl rfl) hUh.1, Or.inl hvU⟩
      refine SnakeWinsFrom.move (Ne.symm haD.1) hleg_v ?_
      refine hfrom_v_clean (U.moveStep v hleg_v) (by simp [hUlen]) (by simp) ?_
        (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
            exact ⟨haD.1, fun hm ↦ haU ((List.dropLast_sublist _).subset hm)⟩)
      intro x hx
      simp only [SnakePos.moveStep_verts, List.tail_cons] at hx
      exact mem_compVerts_of_chain_notMem U.verts U.nonempty U.isChain hUh hvU x
        ((List.dropLast_sublist _).subset hx)
    have hpartD : ∀ x : V, x = v ∨ x ∈ compVerts G v D₁ ∨ x ∈ compVerts G v D₂ := by
      intro x
      by_cases hxv : x = v
      · exact Or.inl hxv
      · rcases htwoD ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩) with h1 | h2
        · exact Or.inr (Or.inl ⟨hxv, h1⟩)
        · exact Or.inr (Or.inr ⟨hxv, h2⟩)
    rcases hpartD S.head with hh | hh | hh
    · -- `S.head = v`: `S.verts.tail` is a nonempty chain avoiding `v`, so it lies in `D₁` or `D₂`!
      have ht_ne : S.verts.tail ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_tail, List.length_nil] at this
        change S.length - 1 = 0 at this; omega
      have ht_ch : S.verts.tail.IsChain G.Adj := by
        cases h : S.verts with
        | nil => exact absurd h S.nonempty
        | cons x t =>
          have hch := S.isChain
          rw [h] at hch
          exact hch.tail
      have hv_not_t : v ∉ S.verts.tail := by
        cases h : S.verts with
        | nil => exact absurd h S.nonempty
        | cons x t =>
          have hx : x = v := (SnakePos.head_eq_of_verts_cons h).symm.trans hh
          have hnd := S.nodup; rw [h, hx, List.nodup_cons] at hnd
          exact hnd.1
      have hhead_t_ne : S.verts.tail.head ht_ne ≠ v := fun h ↦ hv_not_t (h ▸ List.head_mem ht_ne)
      rcases htwoD ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨_, hhead_t_ne⟩) with h1 | h2
      · -- `S.verts.tail ⊆ D₁`: step into any `w ∈ D₂` (all of `D₂` is unoccupied)!
        obtain ⟨w, hw2⟩ := compVerts_nonempty D₂
        have hwS : w ∉ S.verts := by
          cases h : S.verts with
          | nil => exact absurd h S.nonempty
          | cons x t =>
            have hx : x = v := (SnakePos.head_eq_of_verts_cons h).symm.trans hh
            simp only [List.mem_cons, not_or]
            refine ⟨fun hEq ↦ hw2.1 (hEq.trans hx), fun hm ↦ ?_⟩
            have := mem_compVerts_of_chain_notMem S.verts.tail ht_ne ht_ch
              ⟨hhead_t_ne, h1⟩ hv_not_t w (by simp [h, hm])
            exact compVerts_disjoint hD this hw2
        have hwa : w ≠ a := fun h ↦ compVerts_disjoint hD haD (h ▸ hw2)
        have hleg : S.LegalMove w :=
          ⟨hadjD2 _ _ (Or.inl hh) (Or.inr hw2) (fun h ↦ hw2.1 (h.symm.trans hh)), Or.inl hwS⟩
        refine SnakeWinsFrom.move hwa hleg ?_
        exact hfrom_D2 (S.moveStep w hleg) (by simp [hSlen]) (by simp [hw2])
          (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
              exact ⟨hwa.symm, fun hm ↦ ha ((List.dropLast_sublist _).subset hm)⟩)
      · exact hfrom_v_clean S hSlen hh
          (mem_compVerts_of_chain_notMem S.verts.tail ht_ne ht_ch ⟨hhead_t_ne, h2⟩ hv_not_t) ha
    · exact snakeWinsFrom_1c_head_in_target hD htwoD hm hc1 hcp1 hcp2 _ S a hSlen hh haD ha rfl
    · exact hfrom_D2 S hSlen hh ha
  -- Complete length-`m` case (including `a = v`).
  have hwin_m : ∀ (S : SnakePos G) (a : V), S.length = m → a ∉ S.verts → SnakeWinsFrom G S a := by
    intro S a hSlen ha
    rcases hpart a with ha_v | ha1 | ha2
    · -- `a = v`: `v ∉ S.verts`, so `S` occupies all `m` vertices of either `C₁` or `C₂`!
      subst a
      have hhv : S.head ≠ v := fun h ↦ ha (h ▸ S.head_mem)
      rcases htwo ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨S.head, hhv⟩) with h1 | h2
      · have hS_sub : S.verts.toFinset = compFinset G v C₁ := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            exact mem_compFinset_iff.mpr (mem_compVerts_of_chain_notMem S.verts S.nonempty
              S.isChain ⟨hhv, h1⟩ ha x (List.mem_toFinset.mp hx))
          · rw [hcard₁, List.toFinset_card_of_nodup S.nodup]; exact le_of_eq hSlen.symm
        have hadj_v : G.Adj S.head v := hadj₁ _ _ (Or.inr ⟨hhv, h1⟩) (Or.inl rfl) hhv
        refine SnakeWinsFrom.eat ha hadj_v fun a' ha' ↦ ?_
        refine snakeWinsFrom_of_headGraph_eq_top ?_ ha'
        rw [headGraph_eq_top_iff]
        intro x hx y hy hne
        have hmem2 : ∀ z ∈ headGraphVerts (S.eatStep v hadj_v ha), z = v ∨
          z ∈ compVerts G v C₂ := by
          intro z hz
          rcases hz with hz | hz
          · rcases hpart z with hz_v | hz1 | hz2
            · exact Or.inl hz_v
            · exfalso
              have : z ∈ S.verts := List.mem_toFinset.mp (hS_sub.symm ▸ mem_compFinset_iff.mpr hz1)
              exact hz (by simp [SnakePos.eatStep_verts, this])
            · exact Or.inr hz2
          · exact Or.inl (by simpa using hz)
        exact hadj₂ x y (hmem2 x hx) (hmem2 y hy) hne
      · have hS_sub : S.verts.toFinset = compFinset G v C₂ := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            exact mem_compFinset_iff.mpr (mem_compVerts_of_chain_notMem S.verts S.nonempty
              S.isChain ⟨hhv, h2⟩ ha x (List.mem_toFinset.mp hx))
          · rw [hcard₂, List.toFinset_card_of_nodup S.nodup]; exact le_of_eq hSlen.symm
        have hadj_v : G.Adj S.head v := hadj₂ _ _ (Or.inr ⟨hhv, h2⟩) (Or.inl rfl) hhv
        refine SnakeWinsFrom.eat ha hadj_v fun a' ha' ↦ ?_
        refine snakeWinsFrom_of_headGraph_eq_top ?_ ha'
        rw [headGraph_eq_top_iff]
        intro x hx y hy hne
        have hmem1 : ∀ z ∈ headGraphVerts (S.eatStep v hadj_v ha), z = v ∨
          z ∈ compVerts G v C₁ := by
          intro z hz
          rcases hz with hz | hz
          · rcases hpart z with hz_v | hz1 | hz2
            · exact Or.inl hz_v
            · exact Or.inr hz1
            · exfalso
              have : z ∈ S.verts := List.mem_toFinset.mp (hS_sub.symm ▸ mem_compFinset_iff.mpr hz2)
              exact hz (by simp [SnakePos.eatStep_verts, this])
          · exact Or.inl (by simpa using hz)
        exact hadj₁ x y (hmem1 x hx) (hmem1 y hy) hne
    · exact hwin_m_comp C₁ C₂ hC htwo hcard₁ hcard₂ hcomp₁ hcomp₂ S a hSlen ha1 ha
    · exact hwin_m_comp C₂ C₁ hC.symm (fun C ↦ (htwo C).symm) hcard₂ hcard₁ hcomp₂ hcomp₁
        S a hSlen ha2 ha
  -- Induction downward from `m` to `1`: for `S.length < m`, we can always reach and eat `a`!
  have hwin_le : ∀ (rem : ℕ) (S : SnakePos G) (a : V),
      S.length ≤ m → m - S.length = rem → a ∉ S.verts → SnakeWinsFrom G S a := by
    intro rem
    induction rem with
    | zero =>
      intro S a hle hrem ha
      exact hwin_m S a (by omega) ha
    | succ r ih =>
      intro S a hle hrem ha
      have hlt : S.length < m := by omega
      have heat_step : ∀ (T : SnakePos G), T.length = S.length → a ∉ T.verts → G.Adj T.head a →
          SnakeWinsFrom G T a := fun T hTlen haT hadj ↦
        SnakeWinsFrom.eat haT hadj fun a' ha' ↦
          ih (T.eatStep a hadj haT) a' (by simp [hTlen]; omega) (by simp [hTlen]; omega) ha'
      rcases hpart a with ha_v | ha1 | ha2
      · -- `a = v`: `S.head ≠ v`, so `S.head ∈ C₁ ∨ C₂`, hence `G.Adj S.head v`!
        subst a
        rcases hpart S.head with hh | hh | hh
        · exact absurd (hh ▸ S.head_mem) ha
        · exact heat_step S rfl ha (hadj₁ _ _ (Or.inr hh) (Or.inl rfl) hh.1)
        · exact heat_step S rfl ha (hadj₂ _ _ (Or.inr hh) (Or.inl rfl) hh.1)
      · rcases hpart S.head with hh | hh | hh
        · exact heat_step S rfl ha
            (hadj₁ _ _ (Or.inl hh) (Or.inr ha1) (fun h ↦ ha (h ▸ S.head_mem)))
        · exact heat_step S rfl ha
            (hadj₁ _ _ (Or.inr hh) (Or.inr ha1) (fun h ↦ ha (h ▸ S.head_mem)))
        · refine snakeWinsFrom_1c_clear_cutVertex hle hcard₂ hcomp₂
            (fun h ↦ compVerts_disjoint hC ha1 h) ?_ S rfl hh ha
          intro U hUlen hUh hvU haU
          have hleg_v : U.LegalMove v :=
            ⟨hadj₂ _ _ (Or.inr hUh) (Or.inl rfl) hUh.1, Or.inl hvU⟩
          refine SnakeWinsFrom.move (Ne.symm (ne_of_mem_compVerts ha1)) hleg_v ?_
          exact heat_step (U.moveStep v hleg_v) (by simp [hUlen])
            (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
                exact ⟨ne_of_mem_compVerts ha1, fun hm ↦ haU ((List.dropLast_sublist _).subset hm)⟩)
            (by rw [SnakePos.moveStep_head]
                exact hadj₁ _ _ (Or.inl rfl) (Or.inr ha1) (Ne.symm (ne_of_mem_compVerts ha1)))
      · rcases hpart S.head with hh | hh | hh
        · exact heat_step S rfl ha
            (hadj₂ _ _ (Or.inl hh) (Or.inr ha2) (fun h ↦ ha (h ▸ S.head_mem)))
        · refine snakeWinsFrom_1c_clear_cutVertex hle hcard₁ hcomp₁
            (fun h ↦ compVerts_disjoint hC h ha2) ?_ S rfl hh ha
          intro U hUlen hUh hvU haU
          have hleg_v : U.LegalMove v :=
            ⟨hadj₁ _ _ (Or.inr hUh) (Or.inl rfl) hUh.1, Or.inl hvU⟩
          refine SnakeWinsFrom.move (Ne.symm (ne_of_mem_compVerts ha2)) hleg_v ?_
          exact heat_step (U.moveStep v hleg_v) (by simp [hUlen])
            (by simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
                exact ⟨ne_of_mem_compVerts ha2, fun hm ↦ haU ((List.dropLast_sublist _).subset hm)⟩)
            (by rw [SnakePos.moveStep_head]
                exact hadj₂ _ _ (Or.inl rfl) (Or.inr ha2) (Ne.symm (ne_of_mem_compVerts ha2)))
        · exact heat_step S rfl ha
            (hadj₂ _ _ (Or.inr hh) (Or.inr ha2) (fun h ↦ ha (h ▸ S.head_mem)))
  -- Start from any initial vertex `a₀` and first apple `a₁ ≠ a₀`!
  rw [snakeWinnable_iff_snakeWinsFrom]
  intro a₀ a₁ ha
  have ha' : a₁ ∉ (SnakePos.singleton G a₀).verts := by simpa using ha
  exact hwin_le (m - 1) (SnakePos.singleton G a₀) a₁ (by simp; omega) (by simp) ha'

end Papers.arxiv_2506_21281
