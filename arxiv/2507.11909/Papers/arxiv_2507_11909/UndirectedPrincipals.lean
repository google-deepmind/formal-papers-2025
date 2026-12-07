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

public import Papers.arxiv_2507_11909.UndirectedSplitting

/-!
# Undirected Divisible Spanning Forests, Principals, and Minimal Principals (§3.3)

Formalization of the undirected forest-splitting and minimal-principal constructions in
Subsection 3.3 of V. A. Buslov, *Splitting a graph by a given partition of the set of vertices
based on the minimum weight of the induced trees* (`Splitting.tex`,
`arXiv:2507.11909v2`):

* `IsDivisibleSimpleForest` and `simpleForestSplitting` (`F^aleph`), including unique
  cross-edge properties (`unique_cross_edge`), component-count correspondence
  (`card_connectedComponent_simpleForestSplitting`), and splitting-weight agreement
  (`simpleForestSplitting_splittingWeight_eq`).
* `IsUndirectedPrincipal`, `IsUndirectedMinimalPrincipal`, total weight decomposition
  (`IsUndirectedPrincipal.undirectedTotalWeight_eq`), and existence of minimal principals
  (`exists_undirectedMinimalPrincipal`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_11909

section UndirectedPrincipals

variable {V : Type*}

/-- A spanning forest `F` of an undirected graph `Φ` is *tree-divisible* by partition `P` if
`F.induce X` is a tree on `X` for every `X ∈ P.parts` (§3.3). -/
@[expose] def IsDivisibleSimpleForest [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (F : Φ.Subgraph) (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  F.verts = Set.univ ∧ F.coe.IsAcyclic ∧
    ∀ X ∈ P.parts, SimpleSubgraph.IsSubsetTree (F.induce (X : Set V)) (X : Set V)

/-- Quotient/splitting graph `F^ℵ : SimpleGraph P.parts` induced by a subgraph `F : Φ.Subgraph`:
distinct parts `X ≠ Y` are adjacent iff `F` has an edge between `X` and `Y` (§3.3). -/
@[expose] def simpleForestSplitting [Fintype V] [DecidableEq V] {Φ : SimpleGraph V}
    (F : Φ.Subgraph) (P : Finpartition (Finset.univ : Finset V)) : SimpleGraph P.parts where
  Adj X Y := X ≠ Y ∧ ∃ x ∈ X.1, ∃ y ∈ Y.1, F.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨x, hx, y, hy, hxy⟩ := h.2; ⟨y, hy, x, hx, hxy.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem simpleForestSplitting_adj [Fintype V] [DecidableEq V] {Φ : SimpleGraph V}
    (F : Φ.Subgraph) (P : Finpartition (Finset.univ : Finset V)) (X Y : P.parts) :
    (simpleForestSplitting F P).Adj X Y ↔ X ≠ Y ∧ ∃ x ∈ X.1, ∃ y ∈ Y.1, F.Adj x y := .rfl

/-- `F : Φ.Subgraph` is a *principal* of `F' : (undirectedSplittingGraph Φ P).Subgraph` if `F` is a
`P`-divisible spanning forest of `Φ` whose splitting graph equals `F'.spanningCoe` (§3.3). -/
@[expose] def IsUndirectedPrincipal [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (F' : (undirectedSplittingGraph Φ P).Subgraph) (F : Φ.Subgraph) : Prop :=
  IsDivisibleSimpleForest Φ F P ∧ simpleForestSplitting F P = F'.spanningCoe

/-- `F` is a *minimal principal* of `F'` with respect to weight `φ` if `F` is a principal of `F'`
of minimum total weight `Υ^F` among all principals of `F'` (§3.3 line 965). -/
@[expose] def IsUndirectedMinimalPrincipal [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V))
    (F' : (undirectedSplittingGraph Φ P).Subgraph) (F : Φ.Subgraph) : Prop :=
  IsUndirectedPrincipal Φ P F' F ∧
    ∀ G : Φ.Subgraph, IsUndirectedPrincipal Φ P F' G →
      undirectedTotalWeight F φ ≤ undirectedTotalWeight G φ

/-- In a `P`-divisible simple forest `F`, there is at most one cross-edge between any two
distinct parts `X ≠ Y` (§3.3 line 971). -/
theorem IsDivisibleSimpleForest.unique_cross_edge [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {F : Φ.Subgraph}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleSimpleForest Φ F P)
    {X Y : P.parts} (hne : X ≠ Y) {x₁ x₂ y₁ y₂ : V}
    (hx₁ : x₁ ∈ X.1) (hy₁ : y₁ ∈ Y.1) (h₁ : F.Adj x₁ y₁)
    (hx₂ : x₂ ∈ X.1) (hy₂ : y₂ ∈ Y.1) (h₂ : F.Adj x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
    Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hne))
  have hFX := (hdiv.2.2 X.1 X.2).2.connected
  have hFY := (hdiv.2.2 Y.1 Y.2).2.connected
  have hverts : ∀ z : V, z ∈ F.verts := fun z ↦ hdiv.1 ▸ Set.mem_univ z
  have hpathX : ∀ a b : V, a ∈ X.1 → b ∈ X.1 →
      ∃ p : F.coe.Path ⟨a, hverts a⟩ ⟨b, hverts b⟩,
        ∀ z ∈ p.1.support, z.1 ∈ X.1 := by
    intro a b ha hb
    obtain ⟨w⟩ := hFX ⟨a, ha⟩ ⟨b, hb⟩
    let fX : (F.induce (X.1 : Set V)).coe →g F.coe :=
      ⟨fun u ↦ ⟨u.1, hverts u.1⟩, fun h ↦ h.2.2⟩
    let w' : F.coe.Walk ⟨a, hverts a⟩ ⟨b, hverts b⟩ := w.map fX
    refine ⟨w'.toPath, fun z hz ↦ ?_⟩
    have hz' : z ∈ w'.support := SimpleGraph.Walk.support_toPath_subset_support w' hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
    obtain ⟨u, _, rfl⟩ := hz'
    exact u.2
  have hpathY : ∀ a b : V, a ∈ Y.1 → b ∈ Y.1 →
      ∃ p : F.coe.Path ⟨a, hverts a⟩ ⟨b, hverts b⟩,
        ∀ z ∈ p.1.support, z.1 ∈ Y.1 := by
    intro a b ha hb
    obtain ⟨w⟩ := hFY ⟨a, ha⟩ ⟨b, hb⟩
    let fY : (F.induce (Y.1 : Set V)).coe →g F.coe :=
      ⟨fun u ↦ ⟨u.1, hverts u.1⟩, fun h ↦ h.2.2⟩
    let w' : F.coe.Walk ⟨a, hverts a⟩ ⟨b, hverts b⟩ := w.map fY
    refine ⟨w'.toPath, fun z hz ↦ ?_⟩
    have hz' : z ∈ w'.support := SimpleGraph.Walk.support_toPath_subset_support w' hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
    obtain ⟨u, _, rfl⟩ := hz'
    exact u.2
  obtain ⟨pX, hpX⟩ := hpathX x₁ x₂ hx₁ hx₂
  obtain ⟨pY, hpY⟩ := hpathY y₁ y₂ hy₁ hy₂
  let h₂' : F.coe.Adj ⟨x₂, hverts x₂⟩ ⟨y₂, hverts y₂⟩ := h₂
  let h₁' : F.coe.Adj ⟨x₁, hverts x₁⟩ ⟨y₁, hverts y₁⟩ := h₁
  let q₁ : F.coe.Walk ⟨x₁, hverts x₁⟩ ⟨y₂, hverts y₂⟩ :=
    pX.1.append (.cons h₂' .nil)
  let q₂ : F.coe.Walk ⟨x₁, hverts x₁⟩ ⟨y₂, hverts y₂⟩ :=
    .cons h₁' pY.1
  have hq₁_path : q₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    refine List.Nodup.append pX.2.support_nodup (List.nodup_singleton _) fun z hzX hzY ↦ ?_
    rw [List.mem_singleton] at hzY; subst hzY
    exact Set.disjoint_left.mp hdisj (hpX _ hzX) hy₂
  have hq₂_path : q₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨fun hx₁Y ↦ Set.disjoint_left.mp hdisj hx₁ (hpY _ hx₁Y), pY.2.support_nodup⟩
  have heq_path : (⟨q₁, hq₁_path⟩ : F.coe.Path _ _) = ⟨q₂, hq₂_path⟩ :=
    (hdiv.2.1.subsingleton_path _ _).elim _ _
  have heq_supp : q₁.support = q₂.support := congrArg (fun p ↦ p.1.support) heq_path
  have hy₁_mem : (⟨y₁, hverts y₁⟩ : F.verts) ∈ q₁.support := by
    rw [heq_supp]; simp [q₂]
  have hx₂_mem : (⟨x₂, hverts x₂⟩ : F.verts) ∈ q₂.support := by
    rw [← heq_supp]; simp [q₁]
  simp only [q₁, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hy₁_mem
  rcases hy₁_mem with hy₁X | hy₁eq
  · exact (Set.disjoint_left.mp hdisj (hpX _ hy₁X) hy₁).elim
  · have hy_eq : y₁ = y₂ := congrArg Subtype.val hy₁eq
    simp only [q₂, SimpleGraph.Walk.support_cons, List.mem_cons] at hx₂_mem
    rcases hx₂_mem with hx₂eq | hx₂Y
    · exact ⟨(congrArg Subtype.val hx₂eq).symm, hy_eq⟩
    · exact (Set.disjoint_left.mp hdisj hx₂ (hpY _ hx₂Y)).elim

/-- Splitting edge weight of a `P`-divisible simple forest `F` along an adjacent pair `(X, Y)`
equals `φ x y` for the unique cross-edge `(x, y)` of `F` between `X` and `Y` (§3.3 line 978). -/
theorem IsDivisibleSimpleForest.splittingWeight_eq [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {F : Φ.Subgraph} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleSimpleForest Φ F P)
    {X Y : P.parts} (hXY_ne : X ≠ Y) {x y : V} (hxX : x ∈ X.1) (hyY : y ∈ Y.1) (hxy : F.Adj x y) :
    undirectedSplittingWeight F.spanningCoe φ P X Y = φ x y := by
  have hF_div : IsUndirectedTreeDivisibleBy F.spanningCoe P := by
    intro Z hZP
    let TZ : F.spanningCoe.Subgraph :=
      { verts := (Z : Set V)
        Adj u v := u ∈ (Z : Set V) ∧ v ∈ (Z : Set V) ∧ F.Adj u v
        adj_sub := fun h ↦ h.2.2
        edge_vert := fun h ↦ h.1
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
    have hiso : TZ.coe ≃g (F.induce (Z : Set V)).coe :=
      { toFun := fun u ↦ ⟨u.1, u.2⟩
        invFun := fun u ↦ ⟨u.1, u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := .rfl }
    exact ⟨TZ, rfl, hiso.isTree_iff.mpr (hdiv.2.2 Z hZP).2⟩
  have hpart : ∃ T : F.spanningCoe.Subgraph,
      SimpleSubgraph.IsPartitionEdgeTree T (X.1 : Set V) (Y.1 : Set V) := by
    let TXY : F.spanningCoe.Subgraph :=
      { verts := insert y (X.1 : Set V)
        Adj u v :=
          (u ∈ (X.1 : Set V) ∧ v ∈ (X.1 : Set V) ∧ F.Adj u v) ∨
          (u = x ∧ v = y) ∨ (u = y ∧ v = x)
        adj_sub := by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [h.2.2, hxy, hxy.symm]
        edge_vert := by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inr h.1, Or.inr hxX, Or.inl rfl]
        symm := ⟨by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩, Or.inr (Or.inr ⟨rfl, rfl⟩),
            Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩ }
    have hyX : y ∉ (X.1 : Set V) := fun hyX ↦
      Finset.disjoint_left.mp (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY_ne)) hyX hyY
    have hiso_ind : (TXY.induce (X.1 : Set V)).coe ≃g (F.induce (X.1 : Set V)).coe :=
      { toFun := fun u ↦ ⟨u.1, u.2⟩
        invFun := fun u ↦ ⟨u.1, by
          simp only [TXY, SimpleGraph.Subgraph.induce_verts]
          exact u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          change (a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧ F.Adj a.1 b.1) ↔
            (a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧
              ((a.1 ∈ (X.1 : Set V) ∧ b.1 ∈ (X.1 : Set V) ∧ F.Adj a.1 b.1) ∨
                (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)))
          constructor
          · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, Or.inl ⟨ha, hb, h⟩⟩
          · rintro ⟨ha, hb, h | ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · exact h
            · exact (hyX (h2 ▸ hb)).elim
            · exact (hyX (h1 ▸ ha)).elim }
    have hTXY_acyc : TXY.coe.IsAcyclic := by
      let fTXY : TXY.coe →g F.coe :=
        { toFun := fun u ↦ ⟨u.1, hdiv.1 ▸ Set.mem_univ u.1⟩
          map_rel' := by
            rintro _ _ (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact h.2.2
            · exact h1 ▸ h2 ▸ hxy
            · exact (h1 ▸ h2 ▸ hxy).symm }
      exact hdiv.2.1.comap fTXY (fun _ _ h ↦ Subtype.ext (congrArg (fun z : F.verts ↦ z.1) h))
    have hTXY_conn : TXY.coe.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨x, Or.inr hxX⟩, fun u ↦ ?_⟩
      rcases u with ⟨u, hu⟩
      rcases hu with rfl | huX
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨w⟩ := (hdiv.2.2 X.1 X.2).2.connected ⟨x, hxX⟩ ⟨u, huX⟩
        let fX : (F.induce (X.1 : Set V)).coe →g TXY.coe :=
          ⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, fun h ↦ Or.inl ⟨h.1, h.2.1, h.2.2⟩⟩
        exact ⟨w.map fX⟩
    refine ⟨TXY, fun z hz ↦ Or.inr hz, ⟨by simp [SimpleGraph.Subgraph.induce_verts],
      hiso_ind.isTree_iff.mpr (hdiv.2.2 X.1 X.2).2⟩,
      Set.ncard_insert_of_notMem hyX, ⟨y, Or.inl rfl, hyY⟩, ⟨hTXY_conn, hTXY_acyc⟩⟩
  have hXY_adj : (undirectedSplittingGraph F.spanningCoe P).Adj X Y := ⟨hXY_ne, Or.inl hpart⟩
  rw [← WithTop.coe_inj, undirectedSplittingWeight_eq_inf hφ hF_div hXY_adj,
    undirectedCrossEdgeWeight_def]
  apply le_antisymm
  · refine Finset.inf_le (b := (x, y)) (f := fun p : V × V ↦ (φ p.1 p.2 : WithTop ℝ)) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxX, hyY, hxy⟩
  · rw [Finset.le_inf_iff]
    intro p hpmem
    have hp := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpmem |>.2
    obtain ⟨rfl, rfl⟩ := hdiv.unique_cross_edge hXY_ne hxX hyY hxy hp.1 hp.2.1 hp.2.2
    exact le_rfl

/-- Total edge weight decomposition for any principal `F` of `F'`: `Υ^F` equals the sum of
internal edge weights `Υ^F_X` over `X : P.parts` plus the sum of cross-edge weights `φ x y` over
ordered part pairs `idx X.1 < idx Y.1` adjacent in `F'` (§3.3). -/
private lemma IsUndirectedPrincipal.totalWeight_eq [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)}
    {F' : (undirectedSplittingGraph Φ P).Subgraph} {F : Φ.Subgraph}
    (_hprin : IsUndirectedPrincipal Φ P F' F) :
    let idx := Fintype.equivFin (Finset V)
    undirectedTotalWeight F φ =
      (∑ X : P.parts, undirectedEdgeWeight F φ (X.1 : Set V)) +
        ∑ p ∈ (@Finset.filter (V × V)
          (fun p : V × V ↦ ∃ (X Y : P.parts),
            idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ), φ p.1 p.2 := by
  classical
  intro idx
  have h_part :
      (@Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ (Set.univ : Set V))
        (Classical.decPred _) Finset.univ) =
      (Finset.univ.biUnion fun X : P.parts ↦
        @Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ (X.1 : Set V))
          (Classical.decPred _) Finset.univ) ∪
      ((@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ).image fun p ↦ s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
        and_true, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, Finset.mem_coe]
      change F.Adj u v ↔
        (∃ X : P.parts, F.Adj u v ∧ u ∈ X.1 ∧ v ∈ X.1) ∨
        ∃ p : V × V, (∃ X Y : P.parts,
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2) ∧
          s(p.1, p.2) = s(u, v)
      constructor
      · intro huv
        obtain ⟨Xu, hXuP, huXu⟩ := P.exists_mem (Finset.mem_univ u)
        obtain ⟨Xv, hXvP, hvXv⟩ := P.exists_mem (Finset.mem_univ v)
        by_cases heq : Xu = Xv
        · subst heq
          exact Or.inl ⟨⟨Xu, hXuP⟩, huv, huXu, hvXv⟩
        · have hne_idx : idx Xu ≠ idx Xv := fun h ↦ heq (idx.injective h)
          rcases lt_trichotomy (idx Xu) (idx Xv) with hlt | heq_idx | hgt
          · exact Or.inr ⟨(u, v), ⟨⟨Xu, hXuP⟩, ⟨Xv, hXvP⟩, hlt, huXu, hvXv, huv⟩, rfl⟩
          · exact (hne_idx heq_idx).elim
          · exact Or.inr ⟨(v, u), ⟨⟨Xv, hXvP⟩, ⟨Xu, hXuP⟩, hgt, hvXv, huXu, huv.symm⟩,
              Sym2.eq_swap⟩
      · rintro (⟨_, huv, _⟩ | ⟨⟨a, b⟩, ⟨_, _, _, _, _, hab⟩, heq⟩)
        · exact huv
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hab, hab.symm]
  have h_disj_union : Disjoint
      (Finset.univ.biUnion fun X : P.parts ↦
        @Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ (X.1 : Set V))
          (Classical.decPred _) Finset.univ)
      ((@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ).image fun p ↦ s(p.1, p.2)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_biUnion] at he1
    rw [Finset.mem_image] at he2
    obtain ⟨X, _, heX⟩ := he1
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he2
    have hX := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heX |>.2.2
    obtain ⟨A, B, hlt, haA, hbB, _⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hab |>.2
    have hAX : A.1 = X.1 := P.eq_of_mem_parts A.2 X.2 haA (hX a (Sym2.mem_mk_left a b))
    have hBX : B.1 = X.1 := P.eq_of_mem_parts B.2 X.2 hbB (hX b (Sym2.mem_mk_right a b))
    rw [hAX, hBX] at hlt
    exact lt_irrefl (idx X.1) hlt
  have h_pw_disj : Set.PairwiseDisjoint (Finset.univ : Finset P.parts) (fun X : P.parts ↦
      @Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ (X.1 : Set V))
        (Classical.decPred _) Finset.univ) := by
    rw [Set.PairwiseDisjoint, Set.Pairwise]
    intro X _ Y _ hXY
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e heX heY
    induction e using Sym2.ind with
    | _ u v =>
      have huX := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heX |>.2.2 u
        (Sym2.mem_mk_left u v)
      have huY := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heY |>.2.2 u
        (Sym2.mem_mk_left u v)
      exact Finset.disjoint_left.mp (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY)) huX huY
  have h_img_inj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2))
      (@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    obtain ⟨A₁, B₁, hlt₁, ha₁, hb₁, _⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₁ |>.2
    obtain ⟨A₂, B₂, hlt₂, ha₂, hb₂, _⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₂ |>.2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hA : A₁.1 = B₂.1 := P.eq_of_mem_parts A₁.2 B₂.2 ha₁ hb₂
      have hB : B₁.1 = A₂.1 := P.eq_of_mem_parts B₁.2 A₂.2 hb₁ ha₂
      rw [hA, hB] at hlt₁
      exact (lt_asymm hlt₁ hlt₂).elim
  rw [undirectedTotalWeight_def, undirectedEdgeWeight_def, h_part,
    Finset.sum_union h_disj_union, Finset.sum_biUnion h_pw_disj, Finset.sum_image h_img_inj]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ symmEdgeFun_mk_of_symm hφ p.1 p.2

/-- Total weight of `F'` in `undirectedSplittingGraph Φ P` equals the sum of splitting edge
weights `φ^ℵ_{XY}` over ordered adjacent pairs `idx X.1 < idx Y.1` in `F'`. -/
private lemma splittingForest_totalWeight_eq [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    (F' : (undirectedSplittingGraph Φ P).Subgraph) :
    let idx := Fintype.equivFin (Finset V)
    undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) =
      ∑ q ∈ (@Finset.filter (P.parts × P.parts)
        (fun q : P.parts × P.parts ↦ idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2)
        (Classical.decPred _) Finset.univ), undirectedSplittingWeight Φ φ P q.1 q.2 := by
  classical
  intro idx
  have h_bij :
      (@Finset.filter (Sym2 P.parts)
        (fun e : Sym2 P.parts ↦ e ∈ F'.edgeSet ∧ ∀ v ∈ e, v ∈ (Set.univ : Set P.parts))
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter (P.parts × P.parts)
        (fun q : P.parts × P.parts ↦ idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2)
        (Classical.decPred _) Finset.univ).image fun q ↦ s(q.1, q.2) := by
    ext e
    induction e using Sym2.ind with
    | _ X Y =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
        and_true, Finset.mem_image]
      change F'.Adj X Y ↔ ∃ q : P.parts × P.parts,
        (idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2) ∧ s(q.1, q.2) = s(X, Y)
      constructor
      · intro hXY
        have hne_idx : idx X.1 ≠ idx Y.1 := fun h ↦
          F'.loopless.irrefl X (Subtype.ext (idx.injective h) ▸ hXY)
        rcases lt_trichotomy (idx X.1) (idx Y.1) with hlt | heq | hgt
        · exact ⟨(X, Y), ⟨hlt, hXY⟩, rfl⟩
        · exact (hne_idx heq).elim
        · exact ⟨(Y, X), ⟨hgt, hXY.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨A, B⟩, ⟨_, hAB⟩, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hAB, hAB.symm]
  have h_inj : Set.InjOn (fun q : P.parts × P.parts ↦ s(q.1, q.2))
      (@Finset.filter (P.parts × P.parts)
        (fun q : P.parts × P.parts ↦ idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2)
        (Classical.decPred _) Finset.univ) := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    have hlt₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₁ |>.2.1
    have hlt₂ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h₂ |>.2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm hlt₁ hlt₂).elim
  rw [undirectedTotalWeight_def, undirectedEdgeWeight_def, h_bij, Finset.sum_image h_inj]
  exact Finset.sum_congr rfl fun q _ ↦
    symmEdgeFun_mk_of_symm (undirectedSplittingWeight_symm hφ hdivΦ) q.1 q.2

/-- For a `P`-tree-divisible undirected graph `Φ`, `ν_X ≠ ⊤` for every part `X` (§3.3). -/
theorem undirectedSubsetTreeWeight_ne_top [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} {P : Finpartition (Finset.univ : Finset V)}
    (hdivΦ : IsUndirectedTreeDivisibleBy Φ P) (X : P.parts) :
    undirectedSubsetTreeWeight Φ φ (X.1 : Set V) ≠ ⊤ := by
  intro htop
  obtain ⟨T, hT⟩ := hdivΦ X.1 X.2
  exact WithTop.coe_ne_top (top_le_iff.mp (htop ▸ undirectedSubsetTreeWeight_le_of_mem hT))

/-- Lower bound and equality characterization on `Υ^F` for any principal `F` of `F'` (§3.3). -/
theorem IsUndirectedPrincipal.totalWeight_ge_and_eq_iff [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    {F' : (undirectedSplittingGraph Φ P).Subgraph} {F : Φ.Subgraph}
    (hprin : IsUndirectedPrincipal Φ P F' F) :
    (∑ X : P.parts,
      (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
        (undirectedSubsetTreeWeight_ne_top hdivΦ X)) +
      undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) ≤
      undirectedTotalWeight F φ ∧
    (undirectedTotalWeight F φ =
      (∑ X : P.parts,
        (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
          (undirectedSubsetTreeWeight_ne_top hdivΦ X)) +
        undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) ↔
      (∀ X : P.parts,
        (undirectedEdgeWeight F φ (X.1 : Set V) : WithTop ℝ) =
          undirectedSubsetTreeWeight Φ φ (X.1 : Set V)) ∧
      (∀ (X Y : P.parts) (x y : V), F'.Adj X Y → x ∈ X.1 → y ∈ Y.1 → F.Adj x y →
        φ x y = undirectedSplittingWeight Φ φ P X Y)) := by
  classical
  let idx := Fintype.equivFin (Finset V)
  have h_part_le : ∀ X : P.parts,
      (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
        (undirectedSubsetTreeWeight_ne_top hdivΦ X) ≤
        undirectedEdgeWeight F φ (X.1 : Set V) := by
    intro X
    have hsub_le := undirectedSubsetTreeWeight_le_of_mem (φ := φ) (hprin.1.2.2 X.1 X.2)
    have hwt_eq : undirectedTotalWeight (F.induce (X.1 : Set V)) φ =
        undirectedEdgeWeight F φ (X.1 : Set V) := by
      simp only [undirectedTotalWeight_def, undirectedEdgeWeight_def]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
          and_true, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.induce_adj,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨hu, hv, huv⟩; exact ⟨huv, hu, hv⟩
        · rintro ⟨huv, hu, hv⟩; exact ⟨hu, hv, huv⟩
    rw [← WithTop.coe_le_coe, WithTop.coe_untop, ← hwt_eq]
    exact hsub_le
  let bijFn : V × V → P.parts × P.parts := fun p ↦
    (⟨P.part p.1, (P.part_mem).mpr (Finset.mem_univ _)⟩,
     ⟨P.part p.2, (P.part_mem).mpr (Finset.mem_univ _)⟩)
  have hbij_prop : Set.BijOn bijFn
      (@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ)
      (@Finset.filter (P.parts × P.parts)
        (fun q : P.parts × P.parts ↦ idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2)
        (Classical.decPred _) Finset.univ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨X, Y, hlt, hxX, hyY, hFxy⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp |>.2
      have hXeq : (bijFn p).1 = X := Subtype.ext (P.part_eq_of_mem X.2 hxX)
      have hYeq : (bijFn p).2 = Y := Subtype.ext (P.part_eq_of_mem Y.2 hyY)
      rw [Finset.mem_coe, @Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hXeq ▸ hYeq ▸ hlt, ?_⟩
      rw [hXeq, hYeq]
      have hXY_ne : X ≠ Y := fun h ↦
        lt_irrefl (idx X.1) (congrArg (fun Z : P.parts ↦ idx Z.1) h ▸ hlt)
      change (F'.spanningCoe).Adj X Y
      rw [← hprin.2]
      exact ⟨hXY_ne, p.1, hxX, p.2, hyY, hFxy⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨X₁, Y₁, hlt₁, hx₁, hy₁, hF₁⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₁ |>.2
      obtain ⟨X₂, Y₂, _, hx₂, hy₂, hF₂⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₂ |>.2
      have hX12 : X₁ = X₂ := by
        have h1 : (bijFn p₁).1 = X₁ := Subtype.ext (P.part_eq_of_mem X₁.2 hx₁)
        have h2 : (bijFn p₂).1 = X₂ := Subtype.ext (P.part_eq_of_mem X₂.2 hx₂)
        rw [← h1, ← h2, congrArg Prod.fst heq]
      have hY12 : Y₁ = Y₂ := by
        have h1 : (bijFn p₁).2 = Y₁ := Subtype.ext (P.part_eq_of_mem Y₁.2 hy₁)
        have h2 : (bijFn p₂).2 = Y₂ := Subtype.ext (P.part_eq_of_mem Y₂.2 hy₂)
        rw [← h1, ← h2, congrArg Prod.snd heq]
      subst hX12 hY12
      have hne : X₁ ≠ Y₁ := fun h ↦
        lt_irrefl (idx X₁.1) (congrArg (fun Z : P.parts ↦ idx Z.1) h ▸ hlt₁)
      obtain ⟨hx_eq, hy_eq⟩ := hprin.1.unique_cross_edge hne hx₁ hy₁ hF₁ hx₂ hy₂ hF₂
      exact Prod.ext hx_eq hy_eq
    · intro ⟨X, Y⟩ hq
      obtain ⟨hlt, hF'XY⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hq |>.2
      have hsp : (simpleForestSplitting F P).Adj X Y := by
        rw [hprin.2]; exact hF'XY
      obtain ⟨_, x, hxX, y, hyY, hFxy⟩ := hsp
      refine ⟨(x, y), ?_, Prod.ext (Subtype.ext (P.part_eq_of_mem X.2 hxX))
        (Subtype.ext (P.part_eq_of_mem Y.2 hyY))⟩
      rw [Finset.mem_coe, @Finset.mem_filter]
      exact ⟨Finset.mem_univ _, X, Y, hlt, hxX, hyY, hFxy⟩
  have h_cross_le : ∀ p ∈ (@Finset.filter (V × V)
      (fun p : V × V ↦ ∃ (X Y : P.parts),
        idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ),
      undirectedSplittingWeight Φ φ P (bijFn p).1 (bijFn p).2 ≤ φ p.1 p.2 := by
    intro p hp
    obtain ⟨X, Y, hlt, hxX, hyY, hFxy⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp |>.2
    have hXeq : (bijFn p).1 = X := Subtype.ext (P.part_eq_of_mem X.2 hxX)
    have hYeq : (bijFn p).2 = Y := Subtype.ext (P.part_eq_of_mem Y.2 hyY)
    rw [hXeq, hYeq]
    have hXY_ne : X ≠ Y := fun h ↦
      lt_irrefl (idx X.1) (congrArg (fun Z : P.parts ↦ idx Z.1) h ▸ hlt)
    have hF'XY : F'.Adj X Y := by
      change (F'.spanningCoe).Adj X Y
      rw [← hprin.2]
      exact ⟨hXY_ne, p.1, hxX, p.2, hyY, hFxy⟩
    rw [← WithTop.coe_le_coe, undirectedSplittingWeight_eq_inf hφ hdivΦ (F'.adj_sub hF'XY)]
    refine Finset.inf_le ?_
    rw [@Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hxX, hyY, F.adj_sub hFxy⟩
  have hsum_cross_eq :
      ∑ q ∈ (@Finset.filter (P.parts × P.parts)
        (fun q : P.parts × P.parts ↦ idx q.1.1 < idx q.2.1 ∧ F'.Adj q.1 q.2)
        (Classical.decPred _) Finset.univ), undirectedSplittingWeight Φ φ P q.1 q.2 =
      ∑ p ∈ (@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ),
        undirectedSplittingWeight Φ φ P (bijFn p).1 (bijFn p).2 :=
    (Finset.sum_bij (fun p _ ↦ bijFn p)
      (fun p hp ↦ hbij_prop.1 hp)
      (fun p₁ hp₁ p₂ hp₂ h ↦ hbij_prop.2.1 hp₁ hp₂ h)
      (fun q hq ↦ by
        obtain ⟨p, hp, hbp⟩ := hbij_prop.2.2 hq
        exact ⟨p, Finset.mem_coe.mp hp, hbp⟩)
      (fun _ _ ↦ rfl)).symm
  have h1 := Finset.sum_le_sum (fun X (_ : X ∈ Finset.univ) ↦ h_part_le X)
  have h2 :
      ∑ p ∈ (@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ),
        undirectedSplittingWeight Φ φ P (bijFn p).1 (bijFn p).2 ≤
      ∑ p ∈ (@Finset.filter (V × V)
        (fun p : V × V ↦ ∃ (X Y : P.parts),
          idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ), φ p.1 p.2 :=
    Finset.sum_le_sum h_cross_le
  rw [hprin.totalWeight_eq hφ, splittingForest_totalWeight_eq hφ hdivΦ, hsum_cross_eq]
  refine ⟨add_le_add h1 h2, ?_⟩
  constructor
  · intro heq
    have h1_eq :
        ∑ X : P.parts,
          (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
            (undirectedSubsetTreeWeight_ne_top hdivΦ X) =
        ∑ X : P.parts, undirectedEdgeWeight F φ (X.1 : Set V) := by linarith
    have h2_eq :
        ∑ p ∈ (@Finset.filter (V × V)
          (fun p : V × V ↦ ∃ (X Y : P.parts),
            idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ),
          undirectedSplittingWeight Φ φ P (bijFn p).1 (bijFn p).2 =
        ∑ p ∈ (@Finset.filter (V × V)
          (fun p : V × V ↦ ∃ (X Y : P.parts),
            idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ), φ p.1 p.2 := by linarith
    refine ⟨fun X ↦ ?_, fun X Y x y hF'XY hxX hyY hFxy ↦ ?_⟩
    · have hpt :=
        (Finset.sum_eq_sum_iff_of_le (fun Y _ ↦ h_part_le Y)).mp h1_eq X (Finset.mem_univ _)
      rw [← WithTop.coe_inj, WithTop.coe_untop] at hpt
      exact hpt.symm
    · have hpt_all := (Finset.sum_eq_sum_iff_of_le h_cross_le).mp h2_eq
      have hne_idx : idx X.1 ≠ idx Y.1 := fun h ↦
        F'.loopless.irrefl X (Subtype.ext (idx.injective h) ▸ hF'XY)
      rcases lt_trichotomy (idx X.1) (idx Y.1) with hlt | heqXY | hgt
      · have hpmem : (x, y) ∈ (@Finset.filter (V × V)
            (fun p : V × V ↦ ∃ (A B : P.parts),
              idx A.1 < idx B.1 ∧ p.1 ∈ A.1 ∧ p.2 ∈ B.1 ∧ F.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) := by
          rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, X, Y, hlt, hxX, hyY, hFxy⟩
        have hpt := hpt_all (x, y) hpmem
        have hXeq : (bijFn (x, y)).1 = X := Subtype.ext (P.part_eq_of_mem X.2 hxX)
        have hYeq : (bijFn (x, y)).2 = Y := Subtype.ext (P.part_eq_of_mem Y.2 hyY)
        rw [hXeq, hYeq] at hpt
        exact hpt.symm
      · exact (hne_idx heqXY).elim
      · have hpmem : (y, x) ∈ (@Finset.filter (V × V)
            (fun p : V × V ↦ ∃ (A B : P.parts),
              idx A.1 < idx B.1 ∧ p.1 ∈ A.1 ∧ p.2 ∈ B.1 ∧ F.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) := by
          rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, Y, X, hgt, hyY, hxX, hFxy.symm⟩
        have hpt := hpt_all (y, x) hpmem
        have hYeq : (bijFn (y, x)).1 = Y := Subtype.ext (P.part_eq_of_mem Y.2 hyY)
        have hXeq : (bijFn (y, x)).2 = X := Subtype.ext (P.part_eq_of_mem X.2 hxX)
        rw [hYeq, hXeq] at hpt
        rw [hφ x y, undirectedSplittingWeight_symm hφ hdivΦ X Y]
        exact hpt.symm
  · rintro ⟨hpart_eq, hcross_eq⟩
    have h1_eq :
        ∑ X : P.parts,
          (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
            (undirectedSubsetTreeWeight_ne_top hdivΦ X) =
        ∑ X : P.parts, undirectedEdgeWeight F φ (X.1 : Set V) := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← WithTop.coe_inj, WithTop.coe_untop, hpart_eq X]
    have h2_eq :
        ∑ p ∈ (@Finset.filter (V × V)
          (fun p : V × V ↦ ∃ (X Y : P.parts),
            idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ),
          undirectedSplittingWeight Φ φ P (bijFn p).1 (bijFn p).2 =
        ∑ p ∈ (@Finset.filter (V × V)
          (fun p : V × V ↦ ∃ (X Y : P.parts),
            idx X.1 < idx Y.1 ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ), φ p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨X, Y, hlt, hxX, hyY, hFxy⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp |>.2
      have hXeq : (bijFn p).1 = X := Subtype.ext (P.part_eq_of_mem X.2 hxX)
      have hYeq : (bijFn p).2 = Y := Subtype.ext (P.part_eq_of_mem Y.2 hyY)
      have hXY_ne : X ≠ Y := fun h ↦
        lt_irrefl (idx X.1) (congrArg (fun Z : P.parts ↦ idx Z.1) h ▸ hlt)
      have hF'XY : F'.Adj X Y := by
        change (F'.spanningCoe).Adj X Y
        rw [← hprin.2]
        exact ⟨hXY_ne, p.1, hxX, p.2, hyY, hFxy⟩
      rw [hXeq, hYeq, hcross_eq X Y p.1 p.2 hF'XY hxX hyY hFxy]
    linarith

/-- Connected components of a `P`-divisible spanning forest `F` are in bijection with those of
`simpleForestSplitting F P`. -/
theorem IsDivisibleSimpleForest.card_connectedComponent_eq [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {F : Φ.Subgraph} {P : Finpartition (Finset.univ : Finset V)}
    (hdiv : IsDivisibleSimpleForest Φ F P) :
    Nat.card F.coe.ConnectedComponent =
      Nat.card (simpleForestSplitting F P).ConnectedComponent := by
  let π : F.verts → P.parts := fun u ↦ ⟨P.part u.1, (P.part_mem).mpr (Finset.mem_univ _)⟩
  have hπ_adj : ∀ {u v : F.verts}, F.coe.Adj u v →
      (simpleForestSplitting F P).Reachable (π u) (π v) := by
    intro u v huv
    by_cases h : π u = π v
    · exact h ▸ .refl _
    · exact SimpleGraph.Adj.reachable ⟨h, u.1, P.mem_part (Finset.mem_univ _),
        v.1, P.mem_part (Finset.mem_univ _), huv⟩
  have hpart_reach : ∀ {u v : F.verts}, π u = π v → F.coe.Reachable u v := by
    intro u v hπ
    let X : P.parts := π u
    have huX : u.1 ∈ (X.1 : Set V) := Finset.mem_coe.mpr (P.mem_part (Finset.mem_univ _))
    have hvX : v.1 ∈ (X.1 : Set V) :=
      (congrArg Subtype.val hπ) ▸ Finset.mem_coe.mpr (P.mem_part (Finset.mem_univ _))
    obtain ⟨w⟩ := (hdiv.2.2 X.1 X.2).2.connected ⟨u.1, huX⟩ ⟨v.1, hvX⟩
    let fX : (F.induce (X.1 : Set V)).coe →g F.coe :=
      ⟨fun z ↦ ⟨z.1, hdiv.1 ▸ Set.mem_univ z.1⟩, fun h ↦ h.2.2⟩
    exact ⟨w.map fX⟩
  let toFun : F.coe.ConnectedComponent → (simpleForestSplitting F P).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun u ↦ (simpleForestSplitting F P).connectedComponentMk (π u))
      (fun _ _ w hp ↦ by
        induction w with
        | nil => rfl
        | cons hab _ ih =>
          exact (SimpleGraph.ConnectedComponent.sound (hπ_adj hab)).trans (ih hp.of_cons))
  let invFun : (simpleForestSplitting F P).ConnectedComponent → F.coe.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun X ↦
        let x := (P.nonempty_of_mem_parts X.2).choose
        F.coe.connectedComponentMk ⟨x, hdiv.1 ▸ Set.mem_univ x⟩)
      (fun _ _ w hp ↦ by
        induction w with
        | nil => rfl
        | @cons X Y Z hXY _ ih =>
          obtain ⟨_, x, hxX, y, hyY, hxy⟩ := hXY
          have hx_eq : π ⟨x, hdiv.1 ▸ Set.mem_univ x⟩ = X :=
            Subtype.ext (P.part_eq_of_mem X.2 hxX)
          have hy_eq : π ⟨y, hdiv.1 ▸ Set.mem_univ y⟩ = Y :=
            Subtype.ext (P.part_eq_of_mem Y.2 hyY)
          have hx0_eq : π ⟨(P.nonempty_of_mem_parts X.2).choose, hdiv.1 ▸ Set.mem_univ _⟩ = X :=
            Subtype.ext (P.part_eq_of_mem X.2 (P.nonempty_of_mem_parts X.2).choose_spec)
          have hy0_eq : π ⟨(P.nonempty_of_mem_parts Y.2).choose, hdiv.1 ▸ Set.mem_univ _⟩ = Y :=
            Subtype.ext (P.part_eq_of_mem Y.2 (P.nonempty_of_mem_parts Y.2).choose_spec)
          have hstep :
              F.coe.connectedComponentMk
                ⟨(P.nonempty_of_mem_parts X.2).choose, hdiv.1 ▸ Set.mem_univ _⟩ =
              F.coe.connectedComponentMk
                ⟨(P.nonempty_of_mem_parts Y.2).choose, hdiv.1 ▸ Set.mem_univ _⟩ :=
            SimpleGraph.ConnectedComponent.sound
              ((hpart_reach (hx0_eq.trans hx_eq.symm)).trans
                ((SimpleGraph.Adj.reachable hxy).trans (hpart_reach (hy_eq.trans hy0_eq.symm))))
          exact hstep.trans (ih hp.of_cons))
  refine Nat.card_congr
    { toFun := toFun
      invFun := invFun
      left_inv := fun c ↦ by
        refine SimpleGraph.ConnectedComponent.ind (fun u ↦ ?_) c
        apply SimpleGraph.ConnectedComponent.sound
        refine hpart_reach ?_
        exact Subtype.ext (P.part_eq_of_mem (π u).2 (P.nonempty_of_mem_parts (π u).2).choose_spec)
      right_inv := fun c ↦ by
        refine SimpleGraph.ConnectedComponent.ind (fun X ↦ ?_) c
        apply SimpleGraph.ConnectedComponent.sound
        have h : π ⟨(P.nonempty_of_mem_parts X.2).choose, hdiv.1 ▸ Set.mem_univ _⟩ = X :=
          Subtype.ext (P.part_eq_of_mem X.2 (P.nonempty_of_mem_parts X.2).choose_spec)
        rw [h] }

/-- Existence of a minimal principal attaining the exact lower bound
`∑_{X : P.parts} ν_X + Υ^{F'}(φ^ℵ)` for every `F' ∈ F^k(Φ|ℵ)` (§3.3). -/
theorem exists_undirectedMinimalPrincipal [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΦ : IsUndirectedTreeDivisibleBy Φ P)
    {k : ℕ} {F' : (undirectedSplittingGraph Φ P).Subgraph}
    (hF' : F' ∈ kSimpleForests (undirectedSplittingGraph Φ P) k) :
    ∃ F : Φ.Subgraph, IsUndirectedMinimalPrincipal Φ φ P F' F ∧
      undirectedTotalWeight F φ =
        (∑ X : P.parts,
          (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
            (undirectedSubsetTreeWeight_ne_top hdivΦ X)) +
          undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) := by
  classical
  have hT_ex : ∀ X : P.parts, ∃ T : Φ.Subgraph,
      SimpleSubgraph.IsSubsetTree T (X.1 : Set V) ∧
      (undirectedTotalWeight T φ : WithTop ℝ) = undirectedSubsetTreeWeight Φ φ (X.1 : Set V) := by
    intro X
    obtain ⟨T₀, hT₀⟩ := hdivΦ X.1 X.2
    have hne : (undirectedSubsetTreeFinset Φ (X.1 : Set V)).Nonempty :=
      ⟨T₀, mem_undirectedSubsetTreeFinset.mpr hT₀⟩
    obtain ⟨T, hTmem, hTwt⟩ :=
      exists_mem_finset_eq_inf_withTop _ hne (fun T ↦ undirectedTotalWeight T φ)
    exact ⟨T, mem_undirectedSubsetTreeFinset.mp hTmem, hTwt⟩
  choose T_part hT_tree hT_wt using hT_ex
  have hcross_ex : ∀ e : Sym2 P.parts,
      e ∈ F'.edgeSet →
      ∃ p : V × V, ∃ X Y : P.parts,
        e = s(X, Y) ∧ p.1 ∈ X.1 ∧ p.2 ∈ Y.1 ∧ Φ.Adj p.1 p.2 ∧
        (φ p.1 p.2 : WithTop ℝ) = undirectedCrossEdgeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) := by
    intro e he
    induction e using Sym2.ind with
    | _ X Y =>
      have hF'XY : F'.Adj X Y := he
      have hΦXY : (undirectedSplittingGraph Φ P).Adj X Y := F'.adj_sub hF'XY
      have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
        Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hΦXY.1))
      have hne_cross :
          (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ (X.1 : Set V) ∧ p.2 ∈ (Y.1 : Set V) ∧ Φ.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ).Nonempty := by
        have hpart_ex :
            ∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (X.1 : Set V) (Y.1 : Set V) := by
          rcases hΦXY.2 with h | h
          · exact h
          · exact (exists_isPartitionEdgeTree_symm hdivΦ hΦXY.1).mpr h
        obtain ⟨T, hT⟩ := hpart_ex
        have hpart_ne_top :
            undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top (undirectedPartitionEdgeTreeWeight_le_of_mem hT)
        have heq := undirectedPartitionEdgeTreeWeight_eq Φ hφ hdisj
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hcross_top : undirectedCrossEdgeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) = ⊤ := by
          rw [undirectedCrossEdgeWeight_def, hemp, Finset.inf_empty]
        rw [hcross_top, WithTop.add_top] at heq
        exact hpart_ne_top heq
      obtain ⟨p, hpmem, hpwt⟩ :=
        exists_mem_finset_eq_inf_withTop _ hne_cross (fun p ↦ φ p.1 p.2)
      have hp := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpmem |>.2
      exact ⟨p, X, Y, rfl, hp.1, hp.2.1, hp.2.2, hpwt⟩
  let crossPair : {e // e ∈ F'.edgeSet} → V × V := fun e ↦ (hcross_ex e.1 e.2).choose
  have hcross_spec : ∀ (e : Sym2 P.parts) (he : e ∈ F'.edgeSet),
      ∃ X Y : P.parts,
        e = s(X, Y) ∧ (crossPair ⟨e, he⟩).1 ∈ X.1 ∧ (crossPair ⟨e, he⟩).2 ∈ Y.1 ∧
        Φ.Adj (crossPair ⟨e, he⟩).1 (crossPair ⟨e, he⟩).2 ∧
        (φ (crossPair ⟨e, he⟩).1 (crossPair ⟨e, he⟩).2 : WithTop ℝ) =
          undirectedCrossEdgeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) :=
    fun e he ↦ (hcross_ex e he).choose_spec
  let F : Φ.Subgraph :=
    { verts := Set.univ
      Adj u v :=
        (∃ X : P.parts, (T_part X).Adj u v) ∨
        (∃ (e : Sym2 P.parts) (he : e ∈ F'.edgeSet),
          s((crossPair ⟨e, he⟩).1, (crossPair ⟨e, he⟩).2) = s(u, v))
      adj_sub := by
        rintro u v (⟨X, h⟩ | ⟨e, he, heq⟩)
        · exact (T_part X).adj_sub h
        · obtain ⟨_, _, _, _, _, hΦ, _⟩ := hcross_spec e he
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ hΦ
          · exact (h1 ▸ h2 ▸ hΦ).symm
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        rintro u v (⟨X, h⟩ | ⟨e, he, heq⟩)
        · exact Or.inl ⟨X, h.symm⟩
        · exact Or.inr ⟨e, he, heq.trans Sym2.eq_swap⟩⟩ }
  have hF_induce : ∀ X : P.parts, F.induce (X.1 : Set V) = T_part X := by
    intro X
    ext u v
    · simp [F, SimpleGraph.Subgraph.induce_verts, (hT_tree X).1]
    · simp only [F, SimpleGraph.Subgraph.induce_adj, Finset.mem_coe]
      constructor
      · rintro ⟨huX, hvX, ⟨Z, hZ⟩ | ⟨e, he, heq⟩⟩
        · have hZX : Z = X := by
            have huZ : u ∈ (Z.1 : Set V) := (hT_tree Z).1 ▸ (T_part Z).edge_vert hZ
            exact Subtype.ext (P.eq_of_mem_parts Z.2 X.2 huZ huX)
          exact hZX ▸ hZ
        · obtain ⟨A, B, heAB, haA, hbB, _, _⟩ := hcross_spec e he
          have hF'AB : F'.Adj A B := by rw [heAB] at he; exact he
          have hAB_ne : A ≠ B := (F'.adj_sub hF'AB).1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hAX : A.1 = X.1 := P.eq_of_mem_parts A.2 X.2 (h1 ▸ haA) huX
            have hBX : B.1 = X.1 := P.eq_of_mem_parts B.2 X.2 (h2 ▸ hbB) hvX
            exact (hAB_ne (Subtype.ext (hAX.trans hBX.symm))).elim
          · have hAX : A.1 = X.1 := P.eq_of_mem_parts A.2 X.2 (h1 ▸ haA) hvX
            have hBX : B.1 = X.1 := P.eq_of_mem_parts B.2 X.2 (h2 ▸ hbB) huX
            exact (hAB_ne (Subtype.ext (hAX.trans hBX.symm))).elim
      · intro hX
        have huX : u ∈ (X.1 : Set V) := (hT_tree X).1 ▸ (T_part X).edge_vert hX
        have hvX : v ∈ (X.1 : Set V) := (hT_tree X).1 ▸ (T_part X).edge_vert hX.symm
        exact ⟨huX, hvX, Or.inl ⟨X, hX⟩⟩
  have hF_split : simpleForestSplitting F P = F'.spanningCoe := by
    ext X Y
    simp only [simpleForestSplitting, SimpleGraph.Subgraph.spanningCoe_adj, F]
    constructor
    · rintro ⟨hXY, x, hxX, y, hyY, ⟨Z, hZ⟩ | ⟨e, he, heq⟩⟩
      · have hxZ : x ∈ (Z.1 : Set V) := (hT_tree Z).1 ▸ (T_part Z).edge_vert hZ
        have hyZ : y ∈ (Z.1 : Set V) := (hT_tree Z).1 ▸ (T_part Z).edge_vert hZ.symm
        have hXZ : X.1 = Z.1 := P.eq_of_mem_parts X.2 Z.2 hxX hxZ
        have hYZ : Y.1 = Z.1 := P.eq_of_mem_parts Y.2 Z.2 hyY hyZ
        exact (hXY (Subtype.ext (hXZ.trans hYZ.symm))).elim
      · obtain ⟨A, B, heAB, haA, hbB, _, _⟩ := hcross_spec e he
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hXA : X = A := Subtype.ext (P.eq_of_mem_parts X.2 A.2 hxX (h1 ▸ haA))
          have hYB : Y = B := Subtype.ext (P.eq_of_mem_parts Y.2 B.2 hyY (h2 ▸ hbB))
          subst hXA hYB
          rw [heAB] at he
          exact he
        · have hXB : X = B := Subtype.ext (P.eq_of_mem_parts X.2 B.2 hxX (h2 ▸ hbB))
          have hYA : Y = A := Subtype.ext (P.eq_of_mem_parts Y.2 A.2 hyY (h1 ▸ haA))
          subst hXB hYA
          rw [heAB] at he
          exact (he : F'.Adj Y X).symm
    · intro hF'XY
      have hXY_ne : X ≠ Y := (F'.adj_sub hF'XY).1
      obtain ⟨A, B, heAB, haA, hbB, _, _⟩ := hcross_spec s(X, Y) hF'XY
      rw [Sym2.eq_iff] at heAB
      rcases heAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hXY_ne, (crossPair ⟨s(X, Y), hF'XY⟩).1, haA, (crossPair ⟨s(X, Y), hF'XY⟩).2, hbB,
          Or.inr ⟨s(X, Y), hF'XY, rfl⟩⟩
      · exact ⟨hXY_ne, (crossPair ⟨s(X, Y), hF'XY⟩).2, hbB, (crossPair ⟨s(X, Y), hF'XY⟩).1, haA,
          Or.inr ⟨s(X, Y), hF'XY, Sym2.eq_swap⟩⟩
  have hF_cross_unique : ∀ {a₁ b₁ a₂ b₂ : V},
      F.Adj a₁ b₁ → F.Adj a₂ b₂ →
      P.part a₁ ≠ P.part b₁ →
      s(P.part a₁, P.part b₁) = s(P.part a₂, P.part b₂) →
      s(a₁, b₁) = s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne₁ heq_parts
    have hcross_of : ∀ {u v : V}, F.Adj u v → P.part u ≠ P.part v →
        ∃ (he : s(⟨P.part u, (P.part_mem).mpr (Finset.mem_univ _)⟩,
            ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ _)⟩) ∈ F'.edgeSet),
          s(u, v) = s((crossPair ⟨_, he⟩).1, (crossPair ⟨_, he⟩).2) := by
      intro u v huv hne
      rcases huv with ⟨Z, hZ⟩ | ⟨e, he, heq⟩
      · have huZ : u ∈ (Z.1 : Set V) := (hT_tree Z).1 ▸ (T_part Z).edge_vert hZ
        have hvZ : v ∈ (Z.1 : Set V) := (hT_tree Z).1 ▸ (T_part Z).edge_vert hZ.symm
        exact (hne ((P.part_eq_of_mem Z.2 huZ).trans (P.part_eq_of_mem Z.2 hvZ).symm)).elim
      · obtain ⟨A, B, heAB, haA, hbB, _, _⟩ := hcross_spec e he
        have he_eq : e = s(⟨P.part u, (P.part_mem).mpr (Finset.mem_univ _)⟩,
            ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ _)⟩) := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hA : A = ⟨P.part u, (P.part_mem).mpr (Finset.mem_univ _)⟩ :=
              Subtype.ext (P.part_eq_of_mem A.2 (h1 ▸ haA)).symm
            have hB : B = ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ _)⟩ :=
              Subtype.ext (P.part_eq_of_mem B.2 (h2 ▸ hbB)).symm
            rw [heAB, hA, hB]
          · have hA : A = ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ _)⟩ :=
              Subtype.ext (P.part_eq_of_mem A.2 (h1 ▸ haA)).symm
            have hB : B = ⟨P.part u, (P.part_mem).mpr (Finset.mem_univ _)⟩ :=
              Subtype.ext (P.part_eq_of_mem B.2 (h2 ▸ hbB)).symm
            rw [heAB, hA, hB, Sym2.eq_swap]
        have he' : s(⟨P.part u, (P.part_mem).mpr (Finset.mem_univ _)⟩,
            ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ _)⟩) ∈ F'.edgeSet := by
          rw [← he_eq]; exact he
        refine ⟨he', ?_⟩
        subst he_eq
        exact heq.symm
    have hne₂ : P.part a₂ ≠ P.part b₂ := by
      intro heq2
      rw [heq2, Sym2.eq_iff] at heq_parts
      rcases heq_parts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne₁ (h1.trans h2.symm)
    obtain ⟨he₁', hc₁⟩ := hcross_of h₁ hne₁
    obtain ⟨he₂', hc₂⟩ := hcross_of h₂ hne₂
    have hsym_parts :
        s((⟨P.part a₁, (P.part_mem).mpr (Finset.mem_univ _)⟩ : P.parts),
          ⟨P.part b₁, (P.part_mem).mpr (Finset.mem_univ _)⟩) =
        s(⟨P.part a₂, (P.part_mem).mpr (Finset.mem_univ _)⟩,
          ⟨P.part b₂, (P.part_mem).mpr (Finset.mem_univ _)⟩) := by
      rw [Sym2.eq_iff] at heq_parts ⊢
      rcases heq_parts with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hpair_eq : (⟨s(⟨P.part a₁, (P.part_mem).mpr (Finset.mem_univ _)⟩,
        ⟨P.part b₁, (P.part_mem).mpr (Finset.mem_univ _)⟩), he₁'⟩ : {e // e ∈ F'.edgeSet}) =
      ⟨s(⟨P.part a₂, (P.part_mem).mpr (Finset.mem_univ _)⟩,
        ⟨P.part b₂, (P.part_mem).mpr (Finset.mem_univ _)⟩), he₂'⟩ := Subtype.ext hsym_parts
    rw [hc₁, hc₂, hpair_eq]
  let π : F.verts → F'.verts := fun u ↦
    ⟨⟨P.part u.1, (P.part_mem).mpr (Finset.mem_univ _)⟩, hF'.1 ▸ Set.mem_univ _⟩
  have hstep_map : ∀ {u v : F.verts}, F.coe.Adj u v →
      π u = π v ∨ (π u ≠ π v ∧ F'.coe.Adj (π u) (π v)) := by
    intro u v huv
    by_cases hπ : π u = π v
    · exact Or.inl hπ
    · refine Or.inr ⟨hπ, ?_⟩
      have hne_parts : (π u).1 ≠ (π v).1 := fun h ↦ hπ (Subtype.ext h)
      have hsp : (simpleForestSplitting F P).Adj (π u).1 (π v).1 :=
        ⟨hne_parts, u.1, P.mem_part (Finset.mem_univ _), v.1, P.mem_part (Finset.mem_univ _), huv⟩
      rw [hF_split] at hsp
      exact hsp
  let edgeProj : Sym2 F.verts → Option (Sym2 F'.verts) := fun e ↦
    e.lift ⟨fun a b ↦
      if h : F.Adj a.1 b.1 ∧ π a ≠ π b then some s(π a, π b) else none,
      fun a b ↦ by
        dsimp only
        split_ifs with h1 h2 h2
        · exact congrArg some Sym2.eq_swap
        · exact (h2 ⟨h1.1.symm, h1.2.symm⟩).elim
        · exact (h1 ⟨h2.1.symm, h2.2.symm⟩).elim
        · rfl⟩
  have hex_contract : ∀ {u v : F.verts} (w : F.coe.Walk u v),
      ∃ cw : F'.coe.Walk (π u) (π v), cw.edges = w.edges.filterMap edgeProj := by
    intro u v w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons a b d hab rest ih =>
      obtain ⟨cw, hcw⟩ := ih
      by_cases hπ : π a = π b
      · refine ⟨cw.copy hπ.symm rfl, ?_⟩
        have hnone : edgeProj s(a, b) = none := by
          simp only [edgeProj, Sym2.lift_mk]
          exact dite_eq_right fun h ↦ h.2 hπ
        rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.filterMap_cons,
          hnone, hcw]
      · refine ⟨.cons ((hstep_map hab).resolve_left hπ).2 cw, ?_⟩
        have hsome : edgeProj s(a, b) = some s(π a, π b) := by
          simp only [edgeProj, Sym2.lift_mk]
          exact dite_eq_left ⟨hab, hπ⟩
        simp only [SimpleGraph.Walk.edges_cons, List.filterMap_cons, hsome, hcw]
  have hF_acyc : F.coe.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro u c hc
    obtain ⟨cw, hcw⟩ := hex_contract c
    have hctrail : cw.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, hcw]
      refine hc.isTrail.edges_nodup.filterMap ?_
      intro e₁ e₂ e' he₁ he₂
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          simp only [edgeProj, Sym2.lift_mk] at he₁ he₂
          split_ifs at he₁ he₂ with h₁ h₂
          · rw [Option.mem_def, Option.some.injEq] at he₁ he₂
            subst he₁
            have hne₁ : P.part a₁.1 ≠ P.part b₁.1 := fun h ↦
              h₁.2 (Subtype.ext (Subtype.ext h))
            have heq_parts : s(P.part a₁.1, P.part b₁.1) = s(P.part a₂.1, P.part b₂.1) := by
              rw [Sym2.eq_iff] at he₂ ⊢
              rcases he₂ with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · exact Or.inl ⟨(congrArg (fun z : F'.verts ↦ z.1.1) hA).symm,
                  (congrArg (fun z : F'.verts ↦ z.1.1) hB).symm⟩
              · exact Or.inr ⟨(congrArg (fun z : F'.verts ↦ z.1.1) hB).symm,
                  (congrArg (fun z : F'.verts ↦ z.1.1) hA).symm⟩
            have hsym := hF_cross_unique h₁.1 h₂.1 hne₁ heq_parts
            rw [Sym2.eq_iff] at hsym ⊢
            rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · exact Or.inl ⟨Subtype.ext hA, Subtype.ext hB⟩
            · exact Or.inr ⟨Subtype.ext hA, Subtype.ext hB⟩
          · simp at he₂
          · simp at he₁
          · simp at he₁
    have hcpath : cw.IsPath := (hF'.2.1.isPath_iff_isTrail _).mpr hctrail
    have hclen0 : cw.length = 0 := by
      cases cw with
      | nil => rfl
      | cons h rest_c =>
        have hnd := hcpath.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.1 (SimpleGraph.Walk.end_mem_support rest_c)).elim
    have hfilter_nil : c.edges.filterMap edgeProj = [] := by
      rw [← hcw]
      cases cw with
      | nil => rfl
      | cons _ _ => simp at hclen0
    have hsame_part : ∀ {x y : F.verts} (w : F.coe.Walk x y),
        w.edges.filterMap edgeProj = [] → ∀ z ∈ w.support, π z = π x := by
      intro x y w hnil z hz
      induction w with
      | nil =>
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ rfl
      | @cons a b d hab rest ih =>
        rw [SimpleGraph.Walk.edges_cons, List.filterMap_cons] at hnil
        by_cases hπ : π a = π b
        · have hnone : edgeProj s(a, b) = none := by
            simp only [edgeProj, Sym2.lift_mk]
            exact dite_eq_right fun h ↦ h.2 hπ
          rw [hnone] at hnil
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · rfl
          · rw [hπ]; exact ih hnil hz
        · have hsome : edgeProj s(a, b) = some s(π a, π b) := by
            simp only [edgeProj, Sym2.lift_mk]
            exact dite_eq_left ⟨hab, hπ⟩
          rw [hsome] at hnil
          simp at hnil
    let X₀ : P.parts := (π u).1
    have hsuppX : ∀ z ∈ c.support, z.1 ∈ (X₀.1 : Set V) := by
      intro z hz
      have hπz := hsame_part c hfilter_nil z hz
      have hpart_eq : P.part z.1 = X₀.1 := congrArg (fun w : F'.verts ↦ w.1.1) hπz
      exact hpart_eq ▸ Finset.mem_coe.mpr (P.mem_part (Finset.mem_univ z.1))
    have hlift_gen : ∀ {x y : F.verts} (w : F.coe.Walk x y)
        (hx : x.1 ∈ (T_part X₀).verts) (hy : y.1 ∈ (T_part X₀).verts),
        (∀ z ∈ w.support, z.1 ∈ (T_part X₀).verts) →
        ∃ wX : (T_part X₀).coe.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩,
          wX.support.map (fun z : (T_part X₀).verts ↦ z.1) = w.support.map (fun z : F.verts ↦ z.1) ∧
          wX.edges.map (Sym2.map fun z : (T_part X₀).verts ↦ z.1) =
            w.edges.map (Sym2.map fun z : F.verts ↦ z.1) := by
      intro x y w hx hy hw
      induction w with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons a b d hab rest ih =>
        have hb : b.1 ∈ (T_part X₀).verts := by
          apply hw b
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
        have haX : a.1 ∈ (X₀.1 : Set V) := (hT_tree X₀).1 ▸ hx
        have hbX : b.1 ∈ (X₀.1 : Set V) := (hT_tree X₀).1 ▸ hb
        have habX : (T_part X₀).coe.Adj ⟨a.1, hx⟩ ⟨b.1, hb⟩ := by
          have h1 : (F.induce (X₀.1 : Set V)).Adj a.1 b.1 := ⟨haX, hbX, hab⟩
          rwa [hF_induce X₀] at h1
        obtain ⟨wX, hsupp, hedges⟩ := ih hb hy fun z hz ↦ by
          apply hw z
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hz
        refine ⟨.cons habX wX, ?_, ?_⟩
        · simp [hsupp]
        · simp [hedges]
    have hu_vert : u.1 ∈ (T_part X₀).verts :=
      (hT_tree X₀).1 ▸ hsuppX u (SimpleGraph.Walk.start_mem_support c)
    obtain ⟨cX, hsupp_eq, hedges_eq⟩ := hlift_gen c hu_vert hu_vert
      (fun z hz ↦ (hT_tree X₀).1 ▸ hsuppX z hz)
    have hcX_cycle : cX.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      refine ⟨?_, ?_, ?_⟩
      · have hinj : Function.Injective (Sym2.map (fun z : (T_part X₀).verts ↦ z.1)) :=
          Sym2.map.injective (fun _ _ h ↦ Subtype.ext h)
        rw [← List.nodup_map_iff hinj, hedges_eq]
        exact hc.isTrail.edges_nodup.map (Sym2.map.injective (fun _ _ h ↦ Subtype.ext h))
      · intro hnil
        have hlen_eq : cX.edges.length = c.edges.length := by
          simpa using congrArg List.length hedges_eq
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp [hnil] at hlen_eq
      · have hinj : Function.Injective (fun z : (T_part X₀).verts ↦ z.1) :=
          fun _ _ h ↦ Subtype.ext h
        generalize hstart : (⟨u.1, hu_vert⟩ : (T_part X₀).verts) = v₁ at cX
        cases cX with
        | nil =>
          have hlen_eq : (SimpleGraph.Walk.nil : (T_part X₀).coe.Walk v₁ v₁).edges.length =
              c.edges.length := by
            simpa using congrArg List.length hedges_eq
          cases c with
          | nil => exact (hc.ne_nil rfl).elim
          | cons _ _ => simp at hlen_eq
        | @cons _ b _ h step =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          rw [← List.nodup_map_iff hinj]
          cases c with
          | nil => exact (hc.ne_nil rfl).elim
          | @cons _ b' _ h' step' =>
            have htail : step.support.map (fun z : (T_part X₀).verts ↦ z.1) =
                step'.support.map (fun z : F.verts ↦ z.1) := by
              have hcons := hsupp_eq
              simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hcons
              exact hcons.2
            rw [htail]
            exact hc.support_nodup.map (fun _ _ h ↦ Subtype.ext h)
    exact (SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp (hT_tree X₀).2.isAcyclic) _ hcX_cycle
  have hprin : IsUndirectedPrincipal Φ P F' F :=
    ⟨⟨rfl, hF_acyc, fun X hXP ↦ by rw [hF_induce ⟨X, hXP⟩]; exact hT_tree ⟨X, hXP⟩⟩, hF_split⟩
  have hwt_eq : undirectedTotalWeight F φ =
      (∑ X : P.parts,
        (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop
          (undirectedSubsetTreeWeight_ne_top hdivΦ X)) +
        undirectedTotalWeight F' (undirectedSplittingWeight Φ φ P) := by
    rw [(hprin.totalWeight_ge_and_eq_iff hφ hdivΦ).2]
    refine ⟨fun X ↦ ?_, fun X Y x y hF'XY hxX hyY hFxy ↦ ?_⟩
    · have hwt_ind : undirectedTotalWeight (F.induce (X.1 : Set V)) φ =
          undirectedEdgeWeight F φ (X.1 : Set V) := by
        simp only [undirectedTotalWeight_def, undirectedEdgeWeight_def]
        congr 1; ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, implies_true,
            and_true, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.induce_adj,
            Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          constructor
          · rintro ⟨hu, hv, huv⟩; exact ⟨huv, hu, hv⟩
          · rintro ⟨huv, hu, hv⟩; exact ⟨hu, hv, huv⟩
      rw [← hwt_ind, hF_induce X, hT_wt X]
    · have hXY_ne : X ≠ Y := (F'.adj_sub hF'XY).1
      obtain ⟨A, B, heAB, haA, hbB, _, hpwt⟩ := hcross_spec s(X, Y) hF'XY
      have hcross_in_F : F.Adj (crossPair ⟨s(X, Y), hF'XY⟩).1 (crossPair ⟨s(X, Y), hF'XY⟩).2 :=
        Or.inr ⟨s(X, Y), hF'XY, rfl⟩
      rcases Sym2.eq_iff.mp heAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · subst hA hB
        obtain ⟨rfl, rfl⟩ :=
          hprin.1.unique_cross_edge hXY_ne hxX hyY hFxy haA hbB hcross_in_F
        rw [← WithTop.coe_inj, undirectedSplittingWeight_eq_inf hφ hdivΦ (F'.adj_sub hF'XY), hpwt]
      · subst hA hB
        obtain ⟨rfl, rfl⟩ :=
          hprin.1.unique_cross_edge hXY_ne hxX hyY hFxy hbB haA hcross_in_F.symm
        rw [hφ, undirectedSplittingWeight_symm hφ hdivΦ X Y, ← WithTop.coe_inj,
          undirectedSplittingWeight_eq_inf hφ hdivΦ (F'.adj_sub hF'XY).symm, hpwt]
  refine ⟨F, ⟨hprin, fun G hGprin ↦ ?_⟩, hwt_eq⟩
  rw [hwt_eq]
  exact (hGprin.totalWeight_ge_and_eq_iff hφ hdivΦ).1

end UndirectedPrincipals

end Papers.arxiv_2507_11909
