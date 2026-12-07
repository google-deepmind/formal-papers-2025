module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2), https://arxiv.org/abs/2507.11909v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.UndirectedTheorems

/-!
# Unweighted Undirected Edge Coverage (§4.1)

Formalization of Subsection 4.1 (`Splitting.tex` line 1005) of V. A. Buslov, *Splitting a graph by
a given partition of the set of vertices based on the minimum weight of the induced trees*
(`Splitting.tex`, `arXiv:2507.11909v2`):

* `lightweightUndirectedGraph` (`Phi^*`): the subgraph of `Phi` retaining only those edges that
  belong to at least one `P`-divisible spanning `k`-forest `F in F^{*k}(Phi, P)`.
* `lightweightUndirectedGraph_eq_self`: whenever `F^{*k}(Phi, P)` is nonempty and `k < |P|`,
  every edge of `Phi` appears in some `P`-divisible spanning `k`-forest, so `Phi^* = Phi`
  (removing inessential edges has no effect on an unweighted undirected graph).
* `lightweightUndirectedGraph_boundary_finTwo`: explicit counterexample on `K_2` (`Fin 2`) with the
  discrete 2-part partition at `k = |P| = 2`, showing that the strict inequality `k < |P|` is
  necessary (`Splitting.tex` line 1005 states `k <= |aleph|`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_11909

section UnweightedCoverage

variable {V : Type*}

/-- The unweighted lightweight subgraph `Φ^* ≤ Φ` retaining only those edges of `Φ` that appear
in at least one `P`-divisible spanning `k`-forest `F ∈ F^{*k}(Φ, P)` (§4.1 line 1005). -/
@[expose] def lightweightUndirectedGraph [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) : SimpleGraph V where
  Adj u v := ∃ F ∈ divisibleKSimpleForests Φ P k, F.Adj u v
  symm := ⟨by
    rintro u v ⟨F, hF, huv⟩
    exact ⟨F, hF, huv.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨F, _, huu⟩
    exact (F.adj_sub huu).ne rfl⟩

lemma lightweightUndirectedGraph_adj_iff [Fintype V] [DecidableEq V] {Φ : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ} {u v : V} :
    (lightweightUndirectedGraph Φ P k).Adj u v ↔
      ∃ F ∈ divisibleKSimpleForests Φ P k, F.Adj u v := .rfl

/-- Every edge of `Φ^*` is an edge of `Φ`. -/
theorem lightweightUndirectedGraph_le [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) :
    lightweightUndirectedGraph Φ P k ≤ Φ := by
  rintro u v ⟨F, _, huv⟩
  exact F.adj_sub huv

/-! ### Edge-Exchange Lemmas on Acyclic Simple Graphs -/

private lemma deleteEdges_single_not_reachable_of_adj {W : Type*}
    {H : SimpleGraph W} (hH : H.IsAcyclic) {x y z : W} (hxz : H.Adj x z)
    (hzy : (H.deleteEdges {s(x, z)}).Reachable z y) :
    ¬ (H.deleteEdges {s(x, z)}).Reachable x y := by
  classical
  rintro ⟨w⟩
  let f : H.deleteEdges {s(x, z)} →g H :=
    SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(x, z)})
  let w' : H.Walk x y := w.map f
  let p₁ : H.Path x y := w'.toPath
  have hp₁_not : s(x, z) ∉ p₁.1.edges := by
    intro hmem
    have hmem' := SimpleGraph.Walk.edges_toPath_subset_edges w' hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem'
    obtain ⟨e, he_w, he_eq⟩ := hmem'
    induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) = s(x, z) at he_eq
      have hadj := w.adj_of_mem_edges he_w
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
      exact hadj.2 he_eq
  obtain ⟨wzy⟩ := hzy
  let wzy' : H.Walk z y := wzy.map f
  let pzy : H.Path z y := wzy'.toPath
  have hpzy_not : s(x, z) ∉ pzy.1.edges := by
    intro hmem
    have hmem' := SimpleGraph.Walk.edges_toPath_subset_edges wzy' hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem'
    obtain ⟨e, he_w, he_eq⟩ := hmem'
    induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) = s(x, z) at he_eq
      have hadj := wzy.adj_of_mem_edges he_w
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
      exact hadj.2 he_eq
  by_cases hx : x ∈ pzy.1.support
  · let q : H.Walk x z := (pzy.1.takeUntil x hx).reverse
    have hq_path : q.IsPath := (pzy.2.takeUntil hx).reverse
    let p_xz : H.Path x z :=
      ⟨.cons hxz .nil, SimpleGraph.Walk.IsPath.cons .nil (by simp [hxz.ne])⟩
    have heq_xz : p_xz = ⟨q, hq_path⟩ := (hH.subsingleton_path x z).elim _ _
    have hmem_xz : s(x, z) ∈ q.edges := by
      have : s(x, z) ∈ p_xz.1.edges := by simp [p_xz]
      rwa [heq_xz] at this
    simp only [q, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_xz
    exact hpzy_not (SimpleGraph.Walk.edges_takeUntil_subset_edges pzy.1 hx hmem_xz)
  · let p₂ : H.Path x y := ⟨.cons hxz pzy.1, SimpleGraph.Walk.IsPath.cons pzy.2 hx⟩
    have heq_xy : p₁ = p₂ := (hH.subsingleton_path x y).elim _ _
    have hmem_xy : s(x, z) ∈ p₁.1.edges := by
      rw [heq_xy]; simp [p₂]
    exact hp₁_not hmem_xy

private lemma exists_deleteEdges_not_reachable_of_reachable {W : Type*}
    {H : SimpleGraph W} (hH : H.IsAcyclic) {x y : W} (hxy_ne : x ≠ y)
    (hreach : H.Reachable x y) :
    ∃ z : W, H.Adj x z ∧ ¬ (H.deleteEdges {s(x, z)}).Reachable x y := by
  classical
  obtain ⟨w⟩ := hreach
  rcases w.toPath with ⟨val, hval⟩
  cases val with
  | nil => exact (hxy_ne rfl).elim
  | @cons _ z _ hxz rest =>
    have hrest_not : s(x, z) ∉ rest.edges := by
      have hnd := hval.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hzy : (H.deleteEdges {s(x, z)}).Reachable z y := by
      refine ⟨rest.transfer (H.deleteEdges {s(x, z)}) fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨rest.adj_of_mem_edges he, fun heq ↦ hrest_not (heq ▸ he)⟩
    exact ⟨z, hxz, deleteEdges_single_not_reachable_of_adj hH hxz hzy⟩

private lemma isAcyclic_sup_fromEdgeSet_single {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) {x y : W} (hnot_reach : ¬ H.Reachable x y) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).IsAcyclic := by
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  by_cases hmem : s(x, y) ∈ c.edges
  · have hreach' : (H'.deleteEdges {s(x, y)}).Reachable x y :=
      (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨v, c, hc, hmem⟩).2
    have hle : H'.deleteEdges {s(x, y)} ≤ H := by
      intro a b hab
      simp only [H', SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
      rcases hab with ⟨h1 | ⟨h2, _⟩, h3⟩
      · exact h1
      · exact (h3 h2).elim
    exact hnot_reach (hreach'.mono hle)
  · have hc_H : (c.transfer H fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          have hadj := c.adj_of_mem_edges he
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff] at hadj
          rcases hadj with h1 | ⟨h2, _⟩
          · exact h1
          · rw [h2] at he; exact (hmem he).elim).IsCycle := by
      rwa [SimpleGraph.Walk.isCycle_transfer]
    exact SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp hH _ hc_H

private lemma ncard_edgeSet_delete_insert {W : Type*} [Finite W]
    {H : SimpleGraph W} {a b x y : W} (hab : H.Adj a b) (hxy_ne : x ≠ y)
    (hxy_not : s(x, y) ∉ (H.deleteEdges {s(a, b)}).edgeSet) :
    ((H.deleteEdges {s(a, b)}) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).edgeSet.ncard =
      H.edgeSet.ncard := by
  have heq_set :
      ((H.deleteEdges {s(a, b)}) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).edgeSet =
        insert s(x, y) (H.edgeSet \ {s(a, b)}) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_sdiff, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · right
          refine ⟨h1, ?_⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hxy_ne, hxy_ne.symm]
        · exact Or.inl ⟨h1, h2⟩
  have hnot_diff : s(x, y) ∉ H.edgeSet \ {s(a, b)} := by
    simpa [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] using hxy_not
  have hab_mem : s(a, b) ∈ H.edgeSet := hab
  rw [heq_set, Set.ncard_insert_of_notMem hnot_diff,
    Set.ncard_sdiff_singleton_of_mem hab_mem,
    Nat.sub_add_cancel ((Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨_, hab_mem⟩)]

/-! ### Edge-Swap Modification of a `P`-Divisible Spanning `k`-Forest -/

private def swapSubgraphEdge {Φ : SimpleGraph V} (F₀ : Φ.Subgraph)
    (hF₀_verts : F₀.verts = Set.univ) {p q u v : V} (huv : Φ.Adj u v) : Φ.Subgraph where
  verts := F₀.verts
  Adj a b := (F₀.Adj a b ∧ s(a, b) ≠ s(p, q)) ∨ s(a, b) = s(u, v)
  adj_sub := by
    rintro a b (⟨h1, _⟩ | h2)
    · exact F₀.adj_sub h1
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huv, huv.symm]
  edge_vert _ := hF₀_verts ▸ Set.mem_univ _
  symm := ⟨by
    rintro a b (⟨h1, h2⟩ | h2)
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (by rwa [Sym2.eq_swap])⟩

private lemma swapSubgraphEdge_coe_eq {Φ : SimpleGraph V} {F₀ : Φ.Subgraph}
    (hF₀_verts : F₀.verts = Set.univ) {p q u v : V} (huv : Φ.Adj u v) (huv_ne : u ≠ v) :
    (swapSubgraphEdge F₀ hF₀_verts (p := p) (q := q) huv).coe =
      (F₀.coe.deleteEdges {s(⟨p, hF₀_verts ▸ Set.mem_univ p⟩,
        ⟨q, hF₀_verts ▸ Set.mem_univ q⟩)}) ⊔
        SimpleGraph.fromEdgeSet
          {s(⟨u, hF₀_verts ▸ Set.mem_univ u⟩, ⟨v, hF₀_verts ▸ Set.mem_univ v⟩)} := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  change ((F₀.Adj a b ∧ s(a, b) ≠ s(p, q)) ∨ s(a, b) = s(u, v)) ↔
    (F₀.coe.deleteEdges {s(⟨p, hF₀_verts ▸ Set.mem_univ p⟩,
        ⟨q, hF₀_verts ▸ Set.mem_univ q⟩)} ⊔
      SimpleGraph.fromEdgeSet
        {s(⟨u, hF₀_verts ▸ Set.mem_univ u⟩, ⟨v, hF₀_verts ▸ Set.mem_univ v⟩)}).Adj
      ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.Subgraph.coe_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, ne_eq]
  constructor
  · rintro (⟨h1, h2⟩ | h2)
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨h2, ?_⟩
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huv_ne, huv_ne.symm]
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1

/-- **Main Theorem of §4.1** (`Splitting.tex` line 1005, with the sharp condition `k < |P|`):
Let `Φ` be an undirected graph on a finite vertex set `V` and `P` a partition of `V` such that
`F^{*k}(Φ, P)` is nonempty and `k < |P|`. Then every edge of `Φ` appears in at least one
`P`-divisible spanning `k`-forest of `Φ`, so `Φ^* = Φ`. -/
theorem lightweightUndirectedGraph_eq_self [Fintype V] [DecidableEq V] {Φ : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hne : (divisibleKSimpleForests Φ P k).Nonempty) (hk : k < P.parts.card) :
    lightweightUndirectedGraph Φ P k = Φ := by
  refine le_antisymm (lightweightUndirectedGraph_le Φ P k) fun u v huv ↦ ?_
  obtain ⟨F₀, hF₀_k, hF₀_div⟩ := hne
  have huv_ne : u ≠ v := Φ.ne_of_adj huv
  let X : P.parts := ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u)⟩
  let Y : P.parts := ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
  have huX : u ∈ (X.1 : Set V) := P.mem_part (Finset.mem_univ u)
  have hvY : v ∈ (Y.1 : Set V) := P.mem_part (Finset.mem_univ v)
  by_cases hXY_eq : X = Y
  · have hvX : v ∈ (X.1 : Set V) := hXY_eq ▸ hvY
    let uX : (F₀.induce (X.1 : Set V)).verts := ⟨u, huX⟩
    let vX : (F₀.induce (X.1 : Set V)).verts := ⟨v, hvX⟩
    have hTX_tree : (F₀.induce (X.1 : Set V)).coe.IsTree := (hF₀_div.2.2 X.1 X.2).2
    obtain ⟨w, hF₀_uw_ind, hnot_reach_X⟩ :=
      exists_deleteEdges_not_reachable_of_reachable hTX_tree.isAcyclic
        (fun h ↦ huv_ne (congrArg Subtype.val h))
        (hTX_tree.connected uX vX)
    have huw_ne : u ≠ w.1 := fun h ↦ hF₀_uw_ind.ne (Subtype.ext h)
    have hF₀_uw : F₀.Adj u w.1 := hF₀_uw_ind.2.2
    have hnot_reach_F₀ :
        ¬ (F₀.coe.deleteEdges {s(⟨u, hF₀_k.1 ▸ Set.mem_univ u⟩,
          ⟨w.1, hF₀_k.1 ▸ Set.mem_univ w.1⟩)}).Reachable
          ⟨u, hF₀_k.1 ▸ Set.mem_univ u⟩ ⟨v, hF₀_k.1 ▸ Set.mem_univ v⟩ := by
      rintro ⟨walk_uv⟩
      let p_uv := (walk_uv.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toPath
      have hp_not : s(⟨u, hF₀_k.1 ▸ Set.mem_univ u⟩, ⟨w.1, hF₀_k.1 ▸ Set.mem_univ w.1⟩) ∉
          p_uv.1.edges := by
        intro hmem
        have hmem' := SimpleGraph.Walk.edges_toPath_subset_edges _ hmem
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem'
        obtain ⟨e, he_w, he_eq⟩ := hmem'
        induction e using Sym2.ind with
        | _ a b =>
          change s(a, b) = _ at he_eq
          have hadj := walk_uv.adj_of_mem_edges he_w
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          exact hadj.2 he_eq
      let fX : (F₀.induce (X.1 : Set V)).coe →g F₀.coe :=
        ⟨fun z ↦ ⟨z.1, hF₀_k.1 ▸ Set.mem_univ z.1⟩, fun h ↦ h.2.2⟩
      obtain ⟨walkX⟩ := hTX_tree.connected uX vX
      have hsub_pX : ((walkX.toPath.1).map fX).IsPath :=
        walkX.toPath.2.map (fun _ _ h ↦ Subtype.ext (congrArg (fun z : F₀.verts ↦ z.1) h))
      have heq_pX : p_uv = ⟨(walkX.toPath.1).map fX, hsub_pX⟩ :=
        (hF₀_k.2.1.subsingleton_path _ _).elim _ _
      have walk_del : ((F₀.induce (X.1 : Set V)).coe.deleteEdges {s(uX, w)}).Walk uX vX := by
        refine (walkX.toPath.1).transfer _ fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨walkX.toPath.1.adj_of_mem_edges he, fun heq ↦ hp_not ?_⟩
          have hmap_mem : s(a, b).map fX ∈ ((walkX.toPath.1).map fX).edges := by
            rw [SimpleGraph.Walk.edges_map]
            exact List.mem_map.mpr ⟨s(a, b), he, rfl⟩
          have hmem_p : s(a, b).map fX ∈ p_uv.1.edges := by
            rw [heq_pX]
            exact hmap_mem
          have heq_map :
              s(a, b).map fX =
                s(⟨u, hF₀_k.1 ▸ Set.mem_univ u⟩, ⟨w.1, hF₀_k.1 ▸ Set.mem_univ w.1⟩) := by
            rw [heq]; rfl
          rwa [heq_map] at hmem_p
      exact hnot_reach_X ⟨walk_del⟩
    let F₁ := swapSubgraphEdge F₀ hF₀_k.1 (p := u) (q := w.1) huv
    have hF₁_coe := swapSubgraphEdge_coe_eq hF₀_k.1 (p := u) (q := w.1) huv huv_ne
    have hF₁_acyc : F₁.coe.IsAcyclic := by
      rw [hF₁_coe]
      exact isAcyclic_sup_fromEdgeSet_single (hF₀_k.2.1.anti (SimpleGraph.deleteEdges_le _))
        hnot_reach_F₀
    have hF₁_div : IsDivisibleSimpleForest Φ F₁ P := by
      refine ⟨hF₀_k.1, hF₁_acyc, fun Z hZ ↦ ?_⟩
      by_cases hZX : Z = X.1
      · subst hZX
        have hiso : (F₁.induce (X.1 : Set V)).coe ≃g
            ((F₀.induce (X.1 : Set V)).coe.deleteEdges {s(uX, w)}) ⊔
              SimpleGraph.fromEdgeSet {s(uX, vX)} :=
          { toFun := fun z ↦ ⟨z.1, z.2⟩
            invFun := fun z ↦ ⟨z.1, z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := by
              intro a b
              change (((F₀.induce (X.1 : Set V)).coe.deleteEdges {s(uX, w)}) ⊔
                SimpleGraph.fromEdgeSet {s(uX, vX)}).Adj ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ↔
                (a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧ F₁.Adj a.1 b.1)
              dsimp only [F₁, swapSubgraphEdge, uX, vX]
              simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
                SimpleGraph.Subgraph.coe_adj, SimpleGraph.fromEdgeSet_adj,
                Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, ne_eq]
              constructor
              · rintro (⟨⟨ha, hb, h1⟩, h2⟩ | ⟨h1, _⟩)
                · exact ⟨ha, hb, Or.inl ⟨h1, h2⟩⟩
                · exact ⟨a.2, b.2, Or.inr h1⟩
              · rintro ⟨ha, hb, (⟨h1, h2⟩ | h2)⟩
                · exact Or.inl ⟨⟨ha, hb, h1⟩, h2⟩
                · refine Or.inr ⟨h2, ?_⟩
                  rcases h2 with ⟨ha_u, hb_v⟩ | ⟨ha_v, hb_u⟩
                  · intro h; exact huv_ne (ha_u.symm.trans (h.trans hb_v))
                  · intro h; exact huv_ne (hb_u.symm.trans (h.symm.trans ha_v)) }
        have hTX₁_acyc : ((F₁.induce (X.1 : Set V)).coe).IsAcyclic :=
          hiso.isAcyclic_iff.mpr
            (isAcyclic_sup_fromEdgeSet_single
              (hTX_tree.isAcyclic.anti (SimpleGraph.deleteEdges_le _)) hnot_reach_X)
        have hTX₁_edges : (F₁.induce (X.1 : Set V)).coe.edgeSet.ncard =
            (F₀.induce (X.1 : Set V)).coe.edgeSet.ncard := by
          have h_congr : (F₁.induce (X.1 : Set V)).coe.edgeSet.ncard =
              (((F₀.induce (X.1 : Set V)).coe.deleteEdges {s(uX, w)}) ⊔
                SimpleGraph.fromEdgeSet {s(uX, vX)}).edgeSet.ncard := by
            refine Set.ncard_congr (fun e _ ↦ e.map hiso) ?_ ?_ ?_
            · intro e he
              induction e using Sym2.ind with
              | _ a b => exact hiso.map_rel_iff.mpr he
            · intro e₁ _ e₂ _ h
              exact Sym2.map.injective hiso.injective h
            · intro e he
              induction e using Sym2.ind with
              | _ a b =>
                refine ⟨s(hiso.symm a, hiso.symm b), ?_, ?_⟩
                · rw [SimpleGraph.mem_edgeSet, ← hiso.map_rel_iff]
                  simpa using he
                · rw [Sym2.map_mk, hiso.apply_symm_apply, hiso.apply_symm_apply]
          rw [h_congr]
          exact ncard_edgeSet_delete_insert hF₀_uw_ind
            (fun h ↦ huv_ne (congrArg Subtype.val h))
            (fun hmem ↦ hnot_reach_X (SimpleGraph.Adj.reachable hmem))
        have hcount₁ := hTX₁_acyc.ncard_edgeSet_add_card_connectedComponent
        have hcount₀ := hTX_tree.isAcyclic.ncard_edgeSet_add_card_connectedComponent
        have hconn₀ : Nat.card (F₀.induce (X.1 : Set V)).coe.ConnectedComponent = 1 := by
          have : Nonempty (F₀.induce (X.1 : Set V)).coe.ConnectedComponent :=
            ⟨(F₀.induce (X.1 : Set V)).coe.connectedComponentMk uX⟩
          have : Subsingleton (F₀.induce (X.1 : Set V)).coe.ConnectedComponent :=
            ⟨fun c₁ c₂ ↦ by
              obtain ⟨a, rfl⟩ := c₁.exists_rep; obtain ⟨b, rfl⟩ := c₂.exists_rep
              exact SimpleGraph.ConnectedComponent.sound (hTX_tree.connected a b)⟩
          exact Nat.card_unique
        have hverts_eq : Nat.card (F₁.induce (X.1 : Set V)).verts =
            Nat.card (F₀.induce (X.1 : Set V)).verts :=
          Nat.card_congr ⟨fun z ↦ ⟨z.1, z.2⟩, fun z ↦ ⟨z.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [hTX₁_edges, hverts_eq, ← hcount₀, hconn₀] at hcount₁
        have hconn₁_card : Nat.card (F₁.induce (X.1 : Set V)).coe.ConnectedComponent = 1 := by
          omega
        have : Nonempty (F₁.induce (X.1 : Set V)).verts := ⟨⟨u, huX⟩⟩
        have : Nonempty (F₁.induce (X.1 : Set V)).coe.ConnectedComponent :=
          ⟨(F₁.induce (X.1 : Set V)).coe.connectedComponentMk ⟨u, huX⟩⟩
        have hsub_cc : Subsingleton (F₁.induce (X.1 : Set V)).coe.ConnectedComponent :=
          (Nat.card_eq_one_iff_unique.mp hconn₁_card).1
        refine ⟨rfl, ⟨fun a b ↦ SimpleGraph.ConnectedComponent.exact
          (hsub_cc.elim _ _)⟩, hTX₁_acyc⟩
      · have hiso : (F₁.induce (Z : Set V)).coe ≃g (F₀.induce (Z : Set V)).coe :=
          { toFun := fun z ↦ ⟨z.1, z.2⟩
            invFun := fun z ↦ ⟨z.1, z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := by
              intro a b
              have hdisj : Disjoint Z X.1 := P.disjoint hZ X.2 hZX
              have ha_not : a.1 ∉ X.1 := Finset.disjoint_left.mp hdisj a.2
              have hb_not : b.1 ∉ X.1 := Finset.disjoint_left.mp hdisj b.2
              change _ ↔ (a.1 ∈ (Z : Set V) ∧ b.1 ∈ (Z : Set V) ∧ F₁.Adj a.1 b.1)
              dsimp only [F₁, swapSubgraphEdge]
              simp only [Sym2.eq_iff, ne_eq]
              constructor
              · rintro ⟨ha, hb, h1⟩
                refine ⟨ha, hb, Or.inl ⟨h1, ?_⟩⟩
                rintro (⟨ha_u, _⟩ | ⟨_, hb_u⟩)
                · exact ha_not (ha_u ▸ huX)
                · exact hb_not (hb_u ▸ huX)
              · rintro ⟨ha, hb, (⟨h1, _⟩ | ⟨ha_u, _⟩ | ⟨_, hb_u⟩)⟩
                · exact ⟨ha, hb, h1⟩
                · exact (ha_not (ha_u ▸ huX)).elim
                · exact (hb_not (hb_u ▸ huX)).elim }
        exact ⟨rfl, hiso.isTree_iff.mpr (hF₀_div.2.2 Z hZ).2⟩
    have hsplit_eq : simpleForestSplitting F₁ P = simpleForestSplitting F₀ P := by
      ext C D
      simp only [simpleForestSplitting_adj, F₁, swapSubgraphEdge, Sym2.eq_iff, ne_eq]
      constructor
      · rintro ⟨hCD, x, hxC, y, hyD, (⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact ⟨hCD, x, hxC, y, hyD, h1⟩
        · exact (hCD (Subtype.ext
            ((P.part_eq_of_mem C.2 hxC).symm.trans
              ((P.part_eq_of_mem X.2 huX).trans
                ((P.part_eq_of_mem X.2 hvX).symm.trans (P.part_eq_of_mem D.2 hyD)))))).elim
        · exact (hCD (Subtype.ext
            ((P.part_eq_of_mem C.2 hxC).symm.trans
              ((P.part_eq_of_mem X.2 hvX).trans
                ((P.part_eq_of_mem X.2 huX).symm.trans (P.part_eq_of_mem D.2 hyD)))))).elim
      · rintro ⟨hCD, x, hxC, y, hyD, h1⟩
        refine ⟨hCD, x, hxC, y, hyD, Or.inl ⟨h1, ?_⟩⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hCD (Subtype.ext
            ((P.part_eq_of_mem C.2 hxC).symm.trans
              ((P.part_eq_of_mem X.2 huX).trans
                ((P.part_eq_of_mem X.2 w.2).symm.trans (P.part_eq_of_mem D.2 hyD)))))
        · exact hCD (Subtype.ext
            ((P.part_eq_of_mem C.2 hxC).symm.trans
              ((P.part_eq_of_mem X.2 w.2).trans
                ((P.part_eq_of_mem X.2 huX).symm.trans (P.part_eq_of_mem D.2 hyD)))))
    refine ⟨F₁, ⟨⟨hF₀_k.1, hF₁_acyc, ?_⟩, hF₁_div⟩, Or.inr rfl⟩
    rw [hF₁_div.card_connectedComponent_eq, hsplit_eq, ← hF₀_div.card_connectedComponent_eq]
    exact hF₀_k.2.2
  · let F'₀ := simpleForestSplitting F₀ P
    have hF'₀_acyc : F'₀.IsAcyclic := hF₀_div.splitting_isAcyclic
    have hF'₀_card : Nat.card F'₀.ConnectedComponent = k := by
      rw [← hF₀_div.card_connectedComponent_eq]
      exact hF₀_k.2.2
    have hex_edge : ∃ A B : P.parts, ∃ a ∈ A.1, ∃ b ∈ B.1,
        A ≠ B ∧ F₀.Adj a b ∧ ¬ (F'₀.deleteEdges {s(A, B)}).Reachable X Y := by
      by_cases hreach : F'₀.Reachable X Y
      · obtain ⟨B, hXB, hnot_XY⟩ :=
          exists_deleteEdges_not_reachable_of_reachable hF'₀_acyc hXY_eq hreach
        obtain ⟨hXB_ne, a, haX, b, hbB, hF₀ab⟩ := hXB
        exact ⟨X, B, a, haX, b, hbB, hXB_ne, hF₀ab, hnot_XY⟩
      · have hcount := hF'₀_acyc.ncard_edgeSet_add_card_connectedComponent
        rw [hF'₀_card, Nat.card_eq_fintype_card, Fintype.card_coe] at hcount
        have hpos : 0 < F'₀.edgeSet.ncard := by omega
        obtain ⟨e, he⟩ := (Set.ncard_pos (hs := Set.toFinite _)).mp hpos
        induction e using Sym2.ind with
        | _ A B =>
          have hAB : F'₀.Adj A B := he
          obtain ⟨hAB_ne, a, haA, b, hbB, hF₀ab⟩ := hAB
          refine ⟨A, B, a, haA, b, hbB, hAB_ne, hF₀ab, fun hr ↦ hreach ?_⟩
          exact hr.mono (SimpleGraph.deleteEdges_le _)
    obtain ⟨A, B, a, haA, b, hbB, hAB_ne, hF₀ab, hnot_XY⟩ := hex_edge
    have hab_ne : a ≠ b := (F₀.adj_sub hF₀ab).ne
    have hnot_reach_F₀ :
        ¬ (F₀.coe.deleteEdges {s(⟨a, hF₀_k.1 ▸ Set.mem_univ a⟩,
          ⟨b, hF₀_k.1 ▸ Set.mem_univ b⟩)}).Reachable
          ⟨u, hF₀_k.1 ▸ Set.mem_univ u⟩ ⟨v, hF₀_k.1 ▸ Set.mem_univ v⟩ := by
      rintro ⟨walk_uv⟩
      let proj : V → P.parts := fun z ↦ ⟨P.part z, P.part_mem.mpr (Finset.mem_univ z)⟩
      have hproj_u : proj u = X := rfl
      have hproj_v : proj v = Y := rfl
      have hex_walk : ∀ {p₁ p₂ : F₀.verts},
          (F₀.coe.deleteEdges {s(⟨a, hF₀_k.1 ▸ Set.mem_univ a⟩,
            ⟨b, hF₀_k.1 ▸ Set.mem_univ b⟩)}).Walk p₁ p₂ →
          (F'₀.deleteEdges {s(A, B)}).Reachable (proj p₁.1) (proj p₂.1) := by
        intro p₁ p₂ w
        induction w with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons x y z hxy rest ih =>
          by_cases hpart : proj x.1 = proj y.1
          · exact hpart ▸ ih
          · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy ⊢
            refine ⟨⟨hpart, x.1, P.mem_part (Finset.mem_univ x.1),
              y.1, P.mem_part (Finset.mem_univ y.1), hxy.1⟩, ?_⟩
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hxA : x.1 ∈ A.1 := h1 ▸ P.mem_part (Finset.mem_univ x.1)
              have hyB : y.1 ∈ B.1 := h2 ▸ P.mem_part (Finset.mem_univ y.1)
              obtain ⟨rfl, rfl⟩ := hF₀_div.unique_cross_edge hAB_ne hxA hyB hxy.1 haA hbB hF₀ab
              exact hxy.2 (Or.inl ⟨rfl, rfl⟩)
            · have hxB : x.1 ∈ B.1 := h1 ▸ P.mem_part (Finset.mem_univ x.1)
              have hyA : y.1 ∈ A.1 := h2 ▸ P.mem_part (Finset.mem_univ y.1)
              obtain ⟨rfl, rfl⟩ :=
                hF₀_div.unique_cross_edge hAB_ne.symm hxB hyA hxy.1 hbB haA hF₀ab.symm
              exact hxy.2 (Or.inr ⟨rfl, rfl⟩)
      exact hnot_XY (hproj_u ▸ hproj_v ▸ hex_walk walk_uv)
    let F₁ := swapSubgraphEdge F₀ hF₀_k.1 (p := a) (q := b) huv
    have hF₁_coe := swapSubgraphEdge_coe_eq hF₀_k.1 (p := a) (q := b) huv huv_ne
    have hF₁_acyc : F₁.coe.IsAcyclic := by
      rw [hF₁_coe]
      exact isAcyclic_sup_fromEdgeSet_single (hF₀_k.2.1.anti (SimpleGraph.deleteEdges_le _))
        hnot_reach_F₀
    have hF₁_div : IsDivisibleSimpleForest Φ F₁ P := by
      refine ⟨hF₀_k.1, hF₁_acyc, fun Z hZ ↦ ?_⟩
      have hiso : (F₁.induce (Z : Set V)).coe ≃g (F₀.induce (Z : Set V)).coe :=
        { toFun := fun z ↦ ⟨z.1, z.2⟩
          invFun := fun z ↦ ⟨z.1, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro p₁ p₂
            change _ ↔ (p₁.1 ∈ (Z : Set V) ∧ p₂.1 ∈ (Z : Set V) ∧ F₁.Adj p₁.1 p₂.1)
            dsimp only [F₁, swapSubgraphEdge]
            simp only [Sym2.eq_iff, ne_eq]
            constructor
            · rintro ⟨hp₁, hp₂, h1⟩
              refine ⟨hp₁, hp₂, Or.inl ⟨h1, ?_⟩⟩
              rintro (⟨hp₁_a, hp₂_b⟩ | ⟨hp₁_b, hp₂_a⟩)
              · have hp₁A : p₁.1 ∈ A.1 := by rw [hp₁_a]; exact haA
                have hp₂B : p₂.1 ∈ B.1 := by rw [hp₂_b]; exact hbB
                exact hAB_ne (Subtype.ext
                  (((P.part_eq_of_mem A.2 hp₁A).symm.trans (P.part_eq_of_mem hZ hp₁)).trans
                    ((P.part_eq_of_mem hZ hp₂).symm.trans (P.part_eq_of_mem B.2 hp₂B))))
              · have hp₂A : p₂.1 ∈ A.1 := by rw [hp₂_a]; exact haA
                have hp₁B : p₁.1 ∈ B.1 := by rw [hp₁_b]; exact hbB
                exact hAB_ne (Subtype.ext
                  (((P.part_eq_of_mem A.2 hp₂A).symm.trans (P.part_eq_of_mem hZ hp₂)).trans
                    ((P.part_eq_of_mem hZ hp₁).symm.trans (P.part_eq_of_mem B.2 hp₁B))))
            · rintro ⟨hp₁, hp₂, (⟨h1, _⟩ | ⟨hp₁_u, hp₂_v⟩ | ⟨hp₁_v, hp₂_u⟩)⟩
              · exact ⟨hp₁, hp₂, h1⟩
              · have hp₁X : p₁.1 ∈ X.1 := by rw [hp₁_u]; exact huX
                have hp₂Y : p₂.1 ∈ Y.1 := by rw [hp₂_v]; exact hvY
                exact (hXY_eq (Subtype.ext
                  (((P.part_eq_of_mem X.2 hp₁X).symm.trans (P.part_eq_of_mem hZ hp₁)).trans
                    ((P.part_eq_of_mem hZ hp₂).symm.trans (P.part_eq_of_mem Y.2 hp₂Y))))).elim
              · have hp₂X : p₂.1 ∈ X.1 := by rw [hp₂_u]; exact huX
                have hp₁Y : p₁.1 ∈ Y.1 := by rw [hp₁_v]; exact hvY
                exact (hXY_eq (Subtype.ext
                  (((P.part_eq_of_mem X.2 hp₂X).symm.trans (P.part_eq_of_mem hZ hp₂)).trans
                    ((P.part_eq_of_mem hZ hp₁).symm.trans (P.part_eq_of_mem Y.2 hp₁Y))))).elim }
      exact ⟨rfl, hiso.isTree_iff.mpr (hF₀_div.2.2 Z hZ).2⟩
    have hsplit_eq : simpleForestSplitting F₁ P =
        (F'₀.deleteEdges {s(A, B)}) ⊔ SimpleGraph.fromEdgeSet {s(X, Y)} := by
      ext C D
      simp only [simpleForestSplitting_adj, F'₀, F₁, swapSubgraphEdge, SimpleGraph.sup_adj,
        SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, ne_eq]
      constructor
      · rintro ⟨hCD, x, hxC, y, hyD, (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · refine Or.inl ⟨⟨hCD, x, hxC, y, hyD, h1⟩, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · obtain ⟨rfl, rfl⟩ := hF₀_div.unique_cross_edge hAB_ne hxC hyD h1 haA hbB hF₀ab
            exact h2 (Or.inl ⟨rfl, rfl⟩)
          · obtain ⟨rfl, rfl⟩ := hF₀_div.unique_cross_edge hAB_ne.symm hxC hyD h1 hbB haA hF₀ab.symm
            exact h2 (Or.inr ⟨rfl, rfl⟩)
        · refine Or.inr ⟨Or.inl ⟨Subtype.ext
              ((P.part_eq_of_mem C.2 hxC).symm.trans (P.part_eq_of_mem X.2 huX)),
            Subtype.ext ((P.part_eq_of_mem D.2 hyD).symm.trans (P.part_eq_of_mem Y.2 hvY))⟩, hCD⟩
        · refine Or.inr ⟨Or.inr ⟨Subtype.ext
              ((P.part_eq_of_mem C.2 hxC).symm.trans (P.part_eq_of_mem Y.2 hvY)),
            Subtype.ext ((P.part_eq_of_mem D.2 hyD).symm.trans (P.part_eq_of_mem X.2 huX))⟩, hCD⟩
      · rintro (⟨⟨hCD, x, hxC, y, hyD, h1⟩, h2⟩ | ⟨h1, hCD⟩)
        · refine ⟨hCD, x, hxC, y, hyD, Or.inl ⟨h1, ?_⟩⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h2 (Or.inl ⟨Subtype.ext
                ((P.part_eq_of_mem C.2 hxC).symm.trans (P.part_eq_of_mem A.2 haA)),
              Subtype.ext ((P.part_eq_of_mem D.2 hyD).symm.trans (P.part_eq_of_mem B.2 hbB))⟩)
          · exact h2 (Or.inr ⟨Subtype.ext
                ((P.part_eq_of_mem C.2 hxC).symm.trans (P.part_eq_of_mem B.2 hbB)),
              Subtype.ext ((P.part_eq_of_mem D.2 hyD).symm.trans (P.part_eq_of_mem A.2 haA))⟩)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hCD, u, huX, v, hvY, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨hCD, v, hvY, u, huX, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    have hF'₁_acyc : (simpleForestSplitting F₁ P).IsAcyclic := by
      rw [hsplit_eq]
      exact isAcyclic_sup_fromEdgeSet_single (hF'₀_acyc.anti (SimpleGraph.deleteEdges_le _))
        hnot_XY
    have hF'₁_edges : (simpleForestSplitting F₁ P).edgeSet.ncard = F'₀.edgeSet.ncard := by
      rw [hsplit_eq]
      exact ncard_edgeSet_delete_insert ⟨hAB_ne, a, haA, b, hbB, hF₀ab⟩ hXY_eq
        (fun h ↦ hnot_XY (SimpleGraph.Adj.reachable h))
    have hcount₁ := hF'₁_acyc.ncard_edgeSet_add_card_connectedComponent
    have hcount₀ := hF'₀_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [hF'₁_edges] at hcount₁
    refine ⟨F₁, ⟨⟨hF₀_k.1, hF₁_acyc, ?_⟩, hF₁_div⟩, Or.inr rfl⟩
    rw [hF₁_div.card_connectedComponent_eq]
    omega

/-! ### Sharpness Counterexample on `K_2` at `k = |P| = 2` -/

section BoundaryCounterexample

/-- Discrete 2-part partition `{{0}, {1}}` of `Fin 2`. -/
@[expose] def finTwoDiscretePartition : Finpartition (Finset.univ : Finset (Fin 2)) where
  parts := Finset.cons ({0} : Finset (Fin 2)) {{1}} (by decide)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_cons, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hAB rfl).elim
    · exact Finset.disjoint_singleton.mpr (by decide)
    · exact Finset.disjoint_singleton.mpr (by decide)
    · exact (hAB rfl).elim
  sup_parts := by
    ext x
    simp only [Finset.sup_cons, Finset.sup_singleton, Finset.mem_union, Finset.mem_univ, iff_true]
    fin_cases x <;> decide
  bot_notMem := by
    simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
    exact ⟨by decide, by decide⟩

/-- Spanning empty subgraph of `K_2` (`Fin 2`), witnessing `F^{*2}(K_2, {{0}, {1}}) ≠ ∅`. -/
private def finTwoEmptySubgraph : (⊤ : SimpleGraph (Fin 2)).Subgraph where
  verts := Set.univ
  Adj _ _ := False
  adj_sub := False.elim
  edge_vert := False.elim
  symm := ⟨fun _ _ ↦ False.elim⟩

/-- **Boundary Counterexample at `k = |P| = 2`** (`Splitting.tex` §4.1 line 1005):
On `K_2` (`Fin 2`) with the discrete 2-part partition `P = {{0}, {1}}` (`|P| = 2`) and `k = 2`,
the spanning empty subgraph belongs to `F^{*2}(K_2, P)` (so `F^{*2}(K_2, P)` is nonempty and
`k ≤ |P|` holds), yet `K_2^* = ⊥ ≠ K_2` because the edge `(0, 1)` cannot occur in any
2-component spanning forest of a 2-vertex graph. -/
theorem lightweightUndirectedGraph_boundary_finTwo :
    finTwoDiscretePartition.parts.card = 2 ∧
    (divisibleKSimpleForests (⊤ : SimpleGraph (Fin 2)) finTwoDiscretePartition 2).Nonempty ∧
    lightweightUndirectedGraph (⊤ : SimpleGraph (Fin 2)) finTwoDiscretePartition 2 ≠
      (⊤ : SimpleGraph (Fin 2)) := by
  have hcardP : finTwoDiscretePartition.parts.card = 2 := by
    change (Finset.cons ({0} : Finset (Fin 2)) {{1}} (by decide)).card = 2
    simp
  have hbot_mem : finTwoEmptySubgraph ∈
      divisibleKSimpleForests (⊤ : SimpleGraph (Fin 2)) finTwoDiscretePartition 2 := by
    have hbot_acyc : finTwoEmptySubgraph.coe.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
      intro v c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact h
    refine ⟨⟨rfl, hbot_acyc, ?_⟩, rfl, hbot_acyc, fun Z hZ ↦ ?_⟩
    · let e : finTwoEmptySubgraph.coe.ConnectedComponent ≃ Fin 2 :=
        { toFun := SimpleGraph.ConnectedComponent.lift (fun u ↦ u.1)
            (fun _ _ w _ ↦ by
              cases w with
              | nil => rfl
              | cons h _ => exact False.elim h)
          invFun := fun i ↦ finTwoEmptySubgraph.coe.connectedComponentMk ⟨i, trivial⟩
          left_inv := fun c ↦ by
            obtain ⟨⟨u, _⟩, rfl⟩ := c.exists_rep; rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    · change Z ∈ Finset.cons ({0} : Finset (Fin 2)) {{1}} (by decide) at hZ
      rw [Finset.mem_cons, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · have : Nonempty (finTwoEmptySubgraph.induce (({0} : Finset (Fin 2)) : Set (Fin 2))).verts :=
          ⟨⟨0, by simp⟩⟩
        rw [SimpleSubgraph.isSubsetTree_iff]
        refine ⟨rfl, ⟨⟨fun u v ↦ ?_⟩,
          hbot_acyc.comap ⟨fun z ↦ ⟨z.1, trivial⟩, fun h ↦ h.2.2⟩
            (fun _ _ h ↦ Subtype.ext (congrArg (fun z : finTwoEmptySubgraph.verts ↦ z.1) h))⟩⟩
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp at hu hv
        exact ⟨.nil⟩
      · have : Nonempty (finTwoEmptySubgraph.induce (({1} : Finset (Fin 2)) : Set (Fin 2))).verts :=
          ⟨⟨1, by simp⟩⟩
        rw [SimpleSubgraph.isSubsetTree_iff]
        refine ⟨rfl, ⟨⟨fun u v ↦ ?_⟩,
          hbot_acyc.comap ⟨fun z ↦ ⟨z.1, trivial⟩, fun h ↦ h.2.2⟩
            (fun _ _ h ↦ Subtype.ext (congrArg (fun z : finTwoEmptySubgraph.verts ↦ z.1) h))⟩⟩
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp at hu hv
        exact ⟨.nil⟩
  refine ⟨hcardP, ⟨finTwoEmptySubgraph, hbot_mem⟩, fun heq ↦ ?_⟩
  have hadj01 : (lightweightUndirectedGraph (⊤ : SimpleGraph (Fin 2))
      finTwoDiscretePartition 2).Adj 0 1 := by
    rw [heq]; decide
  obtain ⟨F, hF, hF01⟩ := hadj01
  have hF_count := hF.1.2.1.ncard_edgeSet_add_card_connectedComponent
  have hF_verts : Nat.card F.verts = 2 := by
    rw [hF.1.1, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hF.1.2.2, hF_verts] at hF_count
  have hF_edges : F.coe.edgeSet.ncard = 0 := by omega
  have hmem01 : s((⟨0, hF.1.1 ▸ Set.mem_univ 0⟩ : F.verts), ⟨1, hF.1.1 ▸ Set.mem_univ 1⟩) ∈
      F.coe.edgeSet := hF01
  have hpos : 0 < F.coe.edgeSet.ncard := (Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨_, hmem01⟩
  omega

end BoundaryCounterexample

end UnweightedCoverage

end Papers.arxiv_2507_11909
