module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2) (2025-09-21), https://arxiv.org/abs/2507.11909v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.Basic

import Mathlib.Data.Set.Card

/-!
# Trees on Subsets, Properties 1–2, and Convexity (§1.1–1.3, §4.2)

Formalization of Subsection 1.1–1.3 (trees on vertex subsets `T_D^{•q}`, `T_D^•`, `T_D^∘`,
minimum weights `λ_D^{•q}`, `λ_D^•`, `λ_D^∘`, outgoing restriction inclusion `F|_{↑D} ∈ T_D^∘`,
**Property 1**, and **Property 2**) and Section 4.2's convexity inequality (`Eq. convex`) from
V. A. Buslov, *Splitting a graph by a given partition of the set of vertices based on the minimum
weight of the induced trees* (`Splitting.tex`,
`arXiv:2507.11909v2`).

## Main declarations

* **Subset tree families & outgoing restriction**: `Subdigraph.IsRootedSubsetTree`,
  `Subdigraph.IsSubsetTree`,
  `Subdigraph.isSubsetTree_iff_exists_isRootedSubsetTree`,
  `Subdigraph.IsOutRootedSubsetTree`,
  `Subdigraph.IsOutRootedSubsetTree.existsUnique_arc_out`,
  `Subdigraph.IsEnteringForest.outRestrict_isOutRootedSubsetTree`.
* **Subset tree minima & Properties 1–2**: `rootedSubsetTreeWeight`,
  `subsetTreeWeight`, `outRootedSubsetTreeWeight`,
  `Digraph.subsetTreeWeight_eq_inf_rootedSubsetTreeWeight`,
  `Digraph.minKEnteringForest_treeWeight_eq` (**Property 1**),
  `Digraph.outRootedSubsetTreeWeight_eq` (**Property 2**).
* **Convexity inequality**: `Digraph.kEnteringForests_pair_exchange`,
  `Digraph.minForestWeight_convex` (Section 4.2, Eq. `convex`).

## Source correspondence

* `Splitting.tex` §1.1–1.2 (lines 119–158): `T_D^{•q}`, `T_D^•`, `T_D^∘`, `λ_D^{•q}`,
  `λ_D^•`, `λ_D^∘`, and outgoing restriction `F|_{↑S} ∈ T_S^∘`.
* `Splitting.tex` §1.3 (lines 160–181): **Property 1** and **Property 2**.
* `Splitting.tex` §4.2 (lines 1016–1019): convexity inequality `φ^{k-1} - φ^k ≥ φ^k - φ^{k+1}`.

## Formalization Notes

None in the sections formalized here.
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

/-! ### Trees on Subsets and Properties 1–2 (§1.1–1.3) -/

section SubsetTrees

variable {V : Type*}

namespace Subdigraph

/-- `T ∈ T_D^{•q}(Ψ)`: `T` is a subdigraph of `Ψ` with `T.verts = D`, `T` is an entering tree,
and `q ∈ D` is the unique root (sink) of `T`. -/
@[expose] def IsRootedSubsetTree {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) (q : V) : Prop :=
  T.verts = D ∧ T.IsEnteringTree ∧ q ∈ D ∧ ∀ w, ¬ T.Adj q w

lemma isRootedSubsetTree_def {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) (q : V) :
    T.IsRootedSubsetTree D q = (T.verts = D ∧ T.IsEnteringTree ∧ q ∈ D ∧ ∀ w, ¬ T.Adj q w) :=
  rfl

@[simp, grind =]
theorem isRootedSubsetTree_iff {Ψ : Digraph V} {T : Subdigraph Ψ} {D : Set V} {q : V} :
    T.IsRootedSubsetTree D q ↔ T.verts = D ∧ T.IsEnteringTree ∧ q ∈ D ∧ ∀ w, ¬ T.Adj q w := .rfl

/-- `T ∈ T_D^•(Ψ)`: `T` is a subdigraph of `Ψ` with `T.verts = D` that is an entering tree
(`T_D^• = ⋃_{q ∈ D} T_D^{•q}`). -/
@[expose] def IsSubsetTree {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) : Prop :=
  T.verts = D ∧ T.IsEnteringTree

lemma isSubsetTree_def {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) :
    T.IsSubsetTree D = (T.verts = D ∧ T.IsEnteringTree) := rfl

@[simp, grind =]
theorem isSubsetTree_iff {Ψ : Digraph V} {T : Subdigraph Ψ} {D : Set V} :
    T.IsSubsetTree D ↔ T.verts = D ∧ T.IsEnteringTree := .rfl

/-- Equivalence `T ∈ T_D^• ↔ ∃ q ∈ D, T ∈ T_D^{•q}` (`Eq. 4`, §1.1 lines 134–135). -/
theorem isSubsetTree_iff_exists_isRootedSubsetTree [Finite V] {Ψ : Digraph V} {T : Subdigraph Ψ}
    {D : Set V} : T.IsSubsetTree D ↔ ∃ q ∈ D, T.IsRootedSubsetTree D q := by
  constructor
  · rintro ⟨hverts, htree⟩
    obtain ⟨q, ⟨hq, hqsink⟩, _⟩ := htree.existsUnique_root
    exact ⟨q, hverts ▸ hq, hverts, htree, hverts ▸ hq, hqsink⟩
  · rintro ⟨q, _, hverts, htree, _⟩
    exact ⟨hverts, htree⟩

/-- `T ∈ T_D^∘(Ψ)`: `T` is an entering tree subdigraph of `Ψ` whose vertex set contains `D` with
exactly one extra vertex outside `D` (`|T.verts| = |D| + 1`), whose induced subdigraph `T|_D` lies
in `T_D^•`, and from every vertex of `D` an arc emanates in `T` (§1.1 lines 138–141). -/
@[expose] def IsOutRootedSubsetTree {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) : Prop :=
  T.IsEnteringTree ∧ D ⊆ T.verts ∧ (T.induce D).IsSubsetTree D ∧
    (T.verts \ D).ncard = 1 ∧ ∀ x ∈ D, ∃ y, T.Adj x y

lemma isOutRootedSubsetTree_def {Ψ : Digraph V} (T : Subdigraph Ψ) (D : Set V) :
    T.IsOutRootedSubsetTree D =
      (T.IsEnteringTree ∧ D ⊆ T.verts ∧ (T.induce D).IsSubsetTree D ∧
        (T.verts \ D).ncard = 1 ∧ ∀ x ∈ D, ∃ y, T.Adj x y) := rfl

@[simp, grind =]
theorem isOutRootedSubsetTree_iff {Ψ : Digraph V} {T : Subdigraph Ψ} {D : Set V} :
    T.IsOutRootedSubsetTree D ↔
      T.IsEnteringTree ∧ D ⊆ T.verts ∧ (T.induce D).IsSubsetTree D ∧
        (T.verts \ D).ncard = 1 ∧ ∀ x ∈ D, ∃ y, T.Adj x y := .rfl

private lemma reach_root_of_isEnteringTree_induce {V : Type*} {Ψ : Digraph V}
    {T : Subdigraph Ψ} (hT : T.IsEnteringTree) {q : V} (hqv : q ∈ T.verts)
    (hqsink : ∀ w, ¬ T.Adj q w) (x : V) (hx : x ∈ T.verts) :
    ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨q, hqv⟩ :=
  hT.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
    (W := T.coe.toWCC ⟨q, hqv⟩) rfl
    (fun y hqy ↦ hqsink y.1 ((coe_adj T ⟨q, hqv⟩ y).mp hqy))
    (toWCC_eq_iff_reachable.mpr (hT.connected ⟨x, hx⟩ ⟨q, hqv⟩))

private lemma reachable_of_reflTransGen_coe {V : Type*} {Ψ : Digraph V}
    {T : Subdigraph Ψ} (hTf : T.IsEnteringForest) {u v : T.verts}
    (huv : ReflTransGen T.coe.Adj u v) : T.coe.toSimpleGraphInclusive.Reachable u v := by
  induction huv with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail a b _ hbc ih =>
    have hne : a ≠ b := fun heq ↦ hTf.isLoopless a (heq ▸ hbc)
    exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hbc⟩)

/-- On finite `V`, in any `T ∈ T_D^∘`, there exists a unique `r ∉ D`, a unique `q ∈ D`, and `T` has
an arc `(q, r)` while `q` is the unique root of `T|_D` and `r` is the root of `T`. -/
theorem IsOutRootedSubsetTree.existsUnique_arc_out [Finite V] {Ψ : Digraph V}
    {T : Subdigraph Ψ} {D : Set V} (hT : T.IsOutRootedSubsetTree D) :
    ∃ r, r ∈ T.verts ∧ r ∉ D ∧ T.verts = insert r D ∧ (∀ w, ¬ T.Adj r w) ∧
      ∃! q, q ∈ D ∧ T.Adj q r ∧ (T.induce D).IsRootedSubsetTree D q := by
  obtain ⟨hTtree, hDT, hTD, hdiff1, hout⟩ := hT
  obtain ⟨r, hr_eq⟩ := Set.ncard_eq_one.mp hdiff1
  have hr_mem : r ∈ T.verts \ D := by rw [hr_eq]; exact Set.mem_singleton r
  have hrT : r ∈ T.verts := hr_mem.1
  have hrD : r ∉ D := hr_mem.2
  have hverts_eq : T.verts = insert r D := by
    ext x
    constructor
    · intro hxT
      by_cases hxD : x ∈ D
      · exact Set.mem_insert_of_mem r hxD
      · have hx_diff : x ∈ T.verts \ D := ⟨hxT, hxD⟩
        rw [hr_eq, Set.mem_singleton_iff] at hx_diff
        exact hx_diff ▸ Set.mem_insert r D
    · rintro (rfl | hxD)
      · exact hrT
      · exact hDT hxD
  obtain ⟨q₀, ⟨hq₀v, hq₀sink⟩, hq₀uniq⟩ := hTD.2.existsUnique_root
  have hq₀D : q₀ ∈ D := by rw [hTD.1] at hq₀v; exact hq₀v
  obtain ⟨r', hqr'⟩ := hout q₀ hq₀D
  have hr'_notD : r' ∉ D := fun hr'D ↦ hq₀sink r' ⟨hqr', hq₀D, hr'D⟩
  have hr'_eq : r' = r := by
    have hr'_diff : r' ∈ T.verts \ D := ⟨T.snd_mem hqr', hr'_notD⟩
    rw [hr_eq, Set.mem_singleton_iff] at hr'_diff
    exact hr'_diff
  have hq₀r : T.Adj q₀ r := hr'_eq ▸ hqr'
  have hrsink : ∀ w, ¬ T.Adj r w := by
    intro w hrw
    have hwT : w ∈ T.verts := T.snd_mem hrw
    have hwr : w ≠ r := fun heq ↦
      hTtree.isEnteringForest.isLoopless ⟨r, hrT⟩ ((coe_adj T _ _).mpr (heq ▸ hrw))
    have hwD : w ∈ D := by
      rw [hverts_eq, Set.mem_insert_iff] at hwT
      exact hwT.resolve_left hwr
    have hq₀sink_coe : (T.induce D).coe.IsSink ⟨q₀, hq₀v⟩ := fun y hqy ↦
      hq₀sink y.1 ((coe_adj _ ⟨q₀, hq₀v⟩ y).mp hqy)
    have hw_reach : ReflTransGen (T.induce D).coe.Adj ⟨w, by rw [hTD.1]; exact hwD⟩
        ⟨q₀, hq₀v⟩ :=
      hTD.2.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
        (W := (T.induce D).coe.toWCC ⟨q₀, hq₀v⟩) rfl hq₀sink_coe
        (toWCC_eq_iff_reachable.mpr (hTD.2.connected _ _))
    have hw_reach_T : ReflTransGen T.coe.Adj ⟨w, hwT⟩ ⟨q₀, hDT hq₀D⟩ := by
      clear hrw hwr
      have hsub : ∀ {a b : (T.induce D).verts}, ReflTransGen (T.induce D).coe.Adj a b →
          ∀ (haT : a.1 ∈ T.verts) (hbT : b.1 ∈ T.verts),
          ReflTransGen T.coe.Adj ⟨a.1, haT⟩ ⟨b.1, hbT⟩ := by
        intro a b hab
        induction hab with
        | refl => intro _ _; exact .refl
        | @tail c d _ hcd ih =>
          intro haT hdT
          have hadj : T.Adj c.1 d.1 := ((coe_adj _ c d).mp hcd).1
          have hcT : c.1 ∈ T.verts := T.fst_mem hadj
          exact (ih haT hcT).tail ((coe_adj T ⟨c.1, hcT⟩ ⟨d.1, hdT⟩).mpr hadj)
      exact hsub hw_reach hwT (hDT hq₀D)
    have hcycle : TransGen T.coe.Adj ⟨r, hrT⟩ ⟨r, hrT⟩ :=
      TransGen.head' ((coe_adj T _ _).mpr hrw) (hw_reach_T.tail ((coe_adj T _ _).mpr hq₀r))
    exact hTtree.isEnteringForest.isAcyclic ⟨r, hrT⟩ hcycle
  refine ⟨r, hrT, hrD, hverts_eq, hrsink, q₀, ⟨hq₀D, hq₀r, hTD.1, hTD.2, hq₀D, hq₀sink⟩, ?_⟩
  rintro q' ⟨hq'D, _, hrt'⟩
  exact hq₀uniq q' ⟨by rw [hTD.1]; exact hq'D, hrt'.2.2.2⟩

/-- In any finite entering forest `F` with `F|_D` a tree and `K_F ∩ D = ∅`, the outgoing restriction
`F|_{↑D}` belongs to `T_D^∘` (§1.2 lines 157–158). -/
theorem IsEnteringForest.outRestrict_isOutRootedSubsetTree [Finite V] {Ψ F : Digraph V}
    (hFΨ : F ≤ Ψ) (hFF : Papers.arxiv_2507_11909.IsEnteringForest F) {D : Set V}
    (hFD : ((Subdigraph.ofDigraph F hFΨ).induce D).IsSubsetTree D)
    (hnoSink : ∀ x ∈ D, ¬ F.IsSink x) :
    ((Subdigraph.ofDigraph F hFΨ).outRestrict D).IsOutRootedSubsetTree D := by
  let Fsub := Subdigraph.ofDigraph F hFΨ
  let T := Fsub.outRestrict D
  have hTD : (T.induce D).IsSubsetTree D := by
    have heq : T.induce D = Fsub.induce D := by
      ext u v
      · constructor
        · rintro ⟨_, hu⟩; exact ⟨Set.mem_univ u, hu⟩
        · rintro ⟨_, hu⟩; exact ⟨Or.inl ⟨Set.mem_univ u, hu⟩, hu⟩
      · simp only [Subdigraph.induce_adj]
        exact ⟨fun ⟨⟨h, _⟩, hu, hv⟩ ↦ ⟨h, hu, hv⟩, fun ⟨h, hu, hv⟩ ↦ ⟨⟨h, hu⟩, hu, hv⟩⟩
    rwa [heq]
  obtain ⟨q₀, ⟨hq₀v, hq₀sink⟩, hq₀uniq⟩ := hFD.2.existsUnique_root
  have hq₀D : q₀ ∈ D := by rw [hFD.1] at hq₀v; exact hq₀v
  have hnq : ¬ F.IsSink q₀ := hnoSink q₀ hq₀D
  rw [isSink_iff] at hnq; push Not at hnq
  obtain ⟨r, hq₀r⟩ := hnq
  have hrD : r ∉ D := fun hrD' ↦ hq₀sink r ⟨hq₀r, hq₀D, hrD'⟩
  have hTverts : T.verts = insert r D := by
    ext x
    simp only [Set.mem_insert_iff]
    constructor
    · rintro (⟨_, hxD⟩ | ⟨u, huD, hux⟩)
      · exact Or.inr hxD
      · by_cases hxD : x ∈ D
        · exact Or.inr hxD
        · left
          have husink : ∀ y, ¬ (Fsub.induce D).Adj u y := by
            rintro y ⟨huy, _, hyD⟩
            have huy' : F.Adj u y := huy
            have hux' : F.Adj u x := hux
            exact hxD ((hFF.eq_of_adj_left huy' hux') ▸ hyD)
          have huq₀ : u = q₀ := hq₀uniq u ⟨by rw [hFD.1]; exact huD, husink⟩
          have hux' : F.Adj u x := hux
          exact hFF.eq_of_adj_left (huq₀ ▸ hux') hq₀r
    · rintro (rfl | hxD)
      · exact Or.inr ⟨q₀, hq₀D, hq₀r⟩
      · exact Or.inl ⟨Set.mem_univ x, hxD⟩
  have hTforest : T.IsEnteringForest := by
    rw [Subdigraph.isEnteringForest_iff_toDigraph]; exact hFF.anti fun _ _ h ↦ h.1
  have hTconn : T.coe.toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hTverts ▸ Set.mem_insert r D⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hx' : x = r ∨ x ∈ D := by rwa [hTverts, Set.mem_insert_iff] at hx
    rcases hx' with rfl | hxD
    · exact SimpleGraph.Reachable.refl _
    · have hq₀sink_coe : (Fsub.induce D).coe.IsSink ⟨q₀, hq₀v⟩ := fun y hqy ↦
        hq₀sink y.1 ((Subdigraph.coe_adj _ ⟨q₀, hq₀v⟩ y).mp hqy)
      have hreachD : ReflTransGen (Fsub.induce D).coe.Adj ⟨x, by rw [hFD.1]; exact hxD⟩
          ⟨q₀, hq₀v⟩ :=
        hFD.2.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
          (W := (Fsub.induce D).coe.toWCC ⟨q₀, hq₀v⟩) rfl hq₀sink_coe
          (toWCC_eq_iff_reachable.mpr (hFD.2.connected _ _))
      have hlift : ∀ {u v : (Fsub.induce D).verts}, ReflTransGen (Fsub.induce D).coe.Adj u v →
          ∀ (huT : u.1 ∈ T.verts) (hvT : v.1 ∈ T.verts),
          ReflTransGen T.coe.Adj ⟨u.1, huT⟩ ⟨v.1, hvT⟩ := by
        intro u v huv
        induction huv with
        | refl => intro _ _; exact .refl
        | @tail a b _ hbc ih =>
          intro huT hbT
          have hbc' := (Subdigraph.coe_adj _ a b).mp hbc
          have haT : a.1 ∈ T.verts := hTverts ▸ Set.mem_insert_of_mem r hbc'.2.1
          exact (ih huT haT).tail
            ((Subdigraph.coe_adj T ⟨a.1, haT⟩ ⟨b.1, hbT⟩).mpr ⟨hbc'.1, hbc'.2.1⟩)
      have hall : ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨r, hTverts ▸ Set.mem_insert r D⟩ :=
        (hlift hreachD hx (hTverts ▸ Set.mem_insert_of_mem r hq₀D)).tail
          ((Subdigraph.coe_adj T ⟨q₀, hTverts ▸ Set.mem_insert_of_mem r hq₀D⟩
            ⟨r, hTverts ▸ Set.mem_insert r D⟩).mpr ⟨hq₀r, hq₀D⟩)
      exact (reachable_of_reflTransGen_coe hTforest hall).symm
  refine ⟨⟨hTforest, hTconn⟩, fun x hxD ↦ hTverts ▸ Set.mem_insert_of_mem r hxD, hTD, ?_, ?_⟩
  · have hdiff : T.verts \ D = {r} := by
      rw [hTverts]; ext y
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, hyD⟩ ↦ hy.resolve_right hyD, fun h ↦ by subst h; exact ⟨Or.inl rfl, hrD⟩⟩
    rw [hdiff, Set.ncard_singleton]
  · intro x hxD
    have hnx := hnoSink x hxD
    rw [isSink_iff] at hnx; push Not at hnx
    obtain ⟨y, hxy⟩ := hnx; exact ⟨y, hxy, hxD⟩

section SubsetWeights

variable [Fintype V]

/-- Outgoing weight of a subdigraph `G : Ψ.Subdigraph` on `S : Set V`. -/
@[expose] noncomputable def outWeight {Ψ : Digraph V} (G : Subdigraph Ψ) (w : V → V → ℝ)
    (S : Set V) : ℝ :=
  Papers.arxiv_2507_11909.outWeight G.toDigraph w S

/-- Total arc weight `Υ^T` of a subdigraph `T : Ψ.Subdigraph`. -/
@[expose] noncomputable def totalWeight {Ψ : Digraph V} (G : Subdigraph Ψ) (w : V → V → ℝ) : ℝ :=
  Papers.arxiv_2507_11909.totalWeight G.toDigraph w

@[simp]
theorem outWeight_eq_toDigraph {Ψ : Digraph V} (G : Subdigraph Ψ) (w : V → V → ℝ) (S : Set V) :
    G.outWeight w S = Papers.arxiv_2507_11909.outWeight G.toDigraph w S := rfl

@[simp]
theorem totalWeight_eq_toDigraph {Ψ : Digraph V} (G : Subdigraph Ψ) (w : V → V → ℝ) :
    G.totalWeight w = Papers.arxiv_2507_11909.totalWeight G.toDigraph w := rfl

end SubsetWeights

end Subdigraph

section SubsetTreeMinima

variable [Fintype V]

/-- Canonical finite representation of `Ψ.Subdigraph` as a subtype of `Finset V × Digraph V`. -/
noncomputable instance instFintypeSubdigraph (Ψ : Digraph V) : Fintype (Subdigraph Ψ) := by
  classical
  refine Fintype.ofEquiv
    {p : Finset V × Digraph V //
      (∀ u v, p.2.Adj u v → Ψ.Adj u v) ∧ (∀ u v, p.2.Adj u v → u ∈ p.1) ∧
        (∀ u v, p.2.Adj u v → v ∈ p.1)}
    { toFun := fun ⟨⟨vs, G⟩, hadj, hfst, hsnd⟩ ↦
        ⟨vs, {p | G.Adj p.1 p.2}, fun h ↦ hadj _ _ h, fun h ↦ hfst _ _ h, fun h ↦ hsnd _ _ h⟩
      invFun := fun T ↦
        ⟨⟨T.verts.toFinset, T.toDigraph⟩, fun _ _ h ↦ T.adj_sub h,
          fun _ _ h ↦ Set.mem_toFinset.mpr (T.fst_mem h),
          fun _ _ h ↦ Set.mem_toFinset.mpr (T.snd_mem h)⟩
      left_inv := by rintro ⟨⟨vs, G⟩, hadj, hfst, hsnd⟩; apply Subtype.ext; ext <;> simp
      right_inv := by
        intro T; apply Subdigraph.ext; · simp
        · intro u v; exact T.toDigraph_adj u v }

/-- Finite set of trees in `T_D^{•q}(Ψ)`. -/
noncomputable def rootedSubsetTreeFinset (Ψ : Digraph V) (D : Set V) (q : V) :
    Finset (Subdigraph Ψ) := by
  classical exact Finset.univ.filter fun T ↦ T.IsRootedSubsetTree D q

/-- Finite set of trees in `T_D^•(Ψ)`. -/
noncomputable def subsetTreeFinset (Ψ : Digraph V) (D : Set V) : Finset (Subdigraph Ψ) := by
  classical exact Finset.univ.filter fun T ↦ T.IsSubsetTree D

/-- Finite set of trees in `T_D^∘(Ψ)`. -/
noncomputable def outRootedSubsetTreeFinset (Ψ : Digraph V) (D : Set V) :
    Finset (Subdigraph Ψ) := by
  classical exact Finset.univ.filter fun T ↦ T.IsOutRootedSubsetTree D

@[simp] theorem mem_rootedSubsetTreeFinset {Ψ : Digraph V} {D : Set V} {q : V}
    {T : Subdigraph Ψ} : T ∈ rootedSubsetTreeFinset Ψ D q ↔ T.IsRootedSubsetTree D q := by
  classical simp [rootedSubsetTreeFinset]

@[simp] theorem mem_subsetTreeFinset {Ψ : Digraph V} {D : Set V} {T : Subdigraph Ψ} :
    T ∈ subsetTreeFinset Ψ D ↔ T.IsSubsetTree D := by
  classical simp [subsetTreeFinset]

@[simp] theorem mem_outRootedSubsetTreeFinset {Ψ : Digraph V} {D : Set V} {T : Subdigraph Ψ} :
    T ∈ outRootedSubsetTreeFinset Ψ D ↔ T.IsOutRootedSubsetTree D := by
  classical simp [outRootedSubsetTreeFinset]

/-- Minimum weight `λ_D^{•q}(Ψ)` of trees in `T_D^{•q}(Ψ)` (`Eq. 3`), in `WithTop ℝ`. -/
@[expose] noncomputable def rootedSubsetTreeWeight (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V)
    (q : V) : WithTop ℝ :=
  (rootedSubsetTreeFinset Ψ D q).inf fun T ↦ (T.totalWeight w : WithTop ℝ)

/-- Minimum weight `λ_D^•(Ψ)` of trees in `T_D^•(Ψ)` (`Eq. 3–4`), in `WithTop ℝ`. -/
@[expose] noncomputable def subsetTreeWeight (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) :
    WithTop ℝ :=
  (subsetTreeFinset Ψ D).inf fun T ↦ (T.totalWeight w : WithTop ℝ)

/-- Minimum weight `λ_D^∘(Ψ)` of trees in `T_D^∘(Ψ)` (`Eq. 5`), in `WithTop ℝ`. -/
@[expose] noncomputable def outRootedSubsetTreeWeight (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) :
    WithTop ℝ :=
  (outRootedSubsetTreeFinset Ψ D).inf fun T ↦ (T.totalWeight w : WithTop ℝ)

lemma rootedSubsetTreeWeight_def (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) (q : V) :
    rootedSubsetTreeWeight Ψ w D q =
      (rootedSubsetTreeFinset Ψ D q).inf fun T ↦ (T.totalWeight w : WithTop ℝ) := rfl

lemma subsetTreeWeight_def (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) :
    subsetTreeWeight Ψ w D =
      (subsetTreeFinset Ψ D).inf fun T ↦ (T.totalWeight w : WithTop ℝ) := rfl

lemma outRootedSubsetTreeWeight_def (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) :
    outRootedSubsetTreeWeight Ψ w D =
      (outRootedSubsetTreeFinset Ψ D).inf fun T ↦ (T.totalWeight w : WithTop ℝ) := rfl

@[simp]
theorem rootedSubsetTreeWeight_eq_top_iff {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V} {q : V} :
    rootedSubsetTreeWeight Ψ w D q = ⊤ ↔ ∀ T : Subdigraph Ψ, ¬ T.IsRootedSubsetTree D q := by
  rw [rootedSubsetTreeWeight_def, Finset.inf_eq_top_iff]
  simp only [mem_rootedSubsetTreeFinset, WithTop.coe_ne_top, imp_false]

@[simp]
theorem subsetTreeWeight_eq_top_iff {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V} :
    subsetTreeWeight Ψ w D = ⊤ ↔ ∀ T : Subdigraph Ψ, ¬ T.IsSubsetTree D := by
  rw [subsetTreeWeight_def, Finset.inf_eq_top_iff]
  simp only [mem_subsetTreeFinset, WithTop.coe_ne_top, imp_false]

@[simp]
theorem outRootedSubsetTreeWeight_eq_top_iff {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V} :
    outRootedSubsetTreeWeight Ψ w D = ⊤ ↔ ∀ T : Subdigraph Ψ, ¬ T.IsOutRootedSubsetTree D := by
  rw [outRootedSubsetTreeWeight_def, Finset.inf_eq_top_iff]
  simp only [mem_outRootedSubsetTreeFinset, WithTop.coe_ne_top, imp_false]

theorem rootedSubsetTreeWeight_le_of_mem {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V} {q : V}
    {T : Subdigraph Ψ} (hT : T.IsRootedSubsetTree D q) :
    rootedSubsetTreeWeight Ψ w D q ≤ (T.totalWeight w : WithTop ℝ) :=
  Finset.inf_le (mem_rootedSubsetTreeFinset.mpr hT)

theorem subsetTreeWeight_le_of_mem {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    {T : Subdigraph Ψ} (hT : T.IsSubsetTree D) :
    subsetTreeWeight Ψ w D ≤ (T.totalWeight w : WithTop ℝ) :=
  Finset.inf_le (mem_subsetTreeFinset.mpr hT)

theorem outRootedSubsetTreeWeight_le_of_mem {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    {T : Subdigraph Ψ} (hT : T.IsOutRootedSubsetTree D) :
    outRootedSubsetTreeWeight Ψ w D ≤ (T.totalWeight w : WithTop ℝ) :=
  Finset.inf_le (mem_outRootedSubsetTreeFinset.mpr hT)

theorem exists_isRootedSubsetTree_totalWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    {q : V} (hne : ∃ T : Subdigraph Ψ, T.IsRootedSubsetTree D q) :
    ∃ T : Subdigraph Ψ, T.IsRootedSubsetTree D q ∧
      (T.totalWeight w : WithTop ℝ) = rootedSubsetTreeWeight Ψ w D q := by
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨T, hT, hTeq⟩ := exists_mem_finset_eq_inf_withTop
    (rootedSubsetTreeFinset Ψ D q) ⟨T₀, mem_rootedSubsetTreeFinset.mpr hT₀⟩
    (fun T ↦ T.totalWeight w)
  exact ⟨T, mem_rootedSubsetTreeFinset.mp hT, hTeq⟩

theorem exists_isSubsetTree_totalWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    (hne : ∃ T : Subdigraph Ψ, T.IsSubsetTree D) :
    ∃ T : Subdigraph Ψ, T.IsSubsetTree D ∧
      (T.totalWeight w : WithTop ℝ) = subsetTreeWeight Ψ w D := by
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨T, hT, hTeq⟩ := exists_mem_finset_eq_inf_withTop
    (subsetTreeFinset Ψ D) ⟨T₀, mem_subsetTreeFinset.mpr hT₀⟩
    (fun T ↦ T.totalWeight w)
  exact ⟨T, mem_subsetTreeFinset.mp hT, hTeq⟩

theorem exists_isOutRootedSubsetTree_totalWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    (hne : ∃ T : Subdigraph Ψ, T.IsOutRootedSubsetTree D) :
    ∃ T : Subdigraph Ψ, T.IsOutRootedSubsetTree D ∧
      (T.totalWeight w : WithTop ℝ) = outRootedSubsetTreeWeight Ψ w D := by
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨T, hT, hTeq⟩ := exists_mem_finset_eq_inf_withTop
    (outRootedSubsetTreeFinset Ψ D) ⟨T₀, mem_outRootedSubsetTreeFinset.mpr hT₀⟩
    (fun T ↦ T.totalWeight w)
  exact ⟨T, mem_outRootedSubsetTreeFinset.mp hT, hTeq⟩

/-- Minimum rooted weight relation: `λ_D^• = inf_{q ∈ D} λ_D^{•q}` (`Eq. 3–4`). -/
theorem subsetTreeWeight_eq_inf_rootedSubsetTreeWeight (Ψ : Digraph V) (w : V → V → ℝ) (D : Set V) :
    subsetTreeWeight Ψ w D =
      (@Finset.filter V (fun q : V ↦ q ∈ D) (Classical.decPred _) Finset.univ).inf
        (rootedSubsetTreeWeight Ψ w D) := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro q _
    rw [rootedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T hT
    have hT' := mem_rootedSubsetTreeFinset.mp hT
    exact subsetTreeWeight_le_of_mem ⟨hT'.1, hT'.2.1⟩
  · rw [subsetTreeWeight_def, Finset.le_inf_iff]
    intro T hT
    have hT' := mem_subsetTreeFinset.mp hT
    obtain ⟨q, hqD, hTq⟩ := Subdigraph.isSubsetTree_iff_exists_isRootedSubsetTree.mp hT'
    exact le_trans (Finset.inf_le (by simp [hqD])) (rootedSubsetTreeWeight_le_of_mem hTq)

/-- Minimal rooted tree `T ∈ tilde T_D^{•q}(Ψ)`. -/
@[expose] def Subdigraph.IsMinRootedSubsetTree {Ψ : Digraph V} (w : V → V → ℝ) (T : Subdigraph Ψ)
    (D : Set V) (q : V) : Prop :=
  T.IsRootedSubsetTree D q ∧ (T.totalWeight w : WithTop ℝ) = rootedSubsetTreeWeight Ψ w D q

/-- Minimal rooted tree `T ∈ tilde T_D^•(Ψ)`. -/
@[expose] def Subdigraph.IsMinSubsetTree {Ψ : Digraph V} (w : V → V → ℝ) (T : Subdigraph Ψ)
    (D : Set V) : Prop :=
  T.IsSubsetTree D ∧ (T.totalWeight w : WithTop ℝ) = subsetTreeWeight Ψ w D

/-- Minimal outgoing rooted tree `T ∈ tilde T_D^∘(Ψ)`. -/
@[expose] def Subdigraph.IsMinOutRootedSubsetTree {Ψ : Digraph V} (w : V → V → ℝ)
    (T : Subdigraph Ψ) (D : Set V) : Prop :=
  T.IsOutRootedSubsetTree D ∧ (T.totalWeight w : WithTop ℝ) = outRootedSubsetTreeWeight Ψ w D

@[simp, grind =]
theorem Subdigraph.isMinRootedSubsetTree_iff {Ψ : Digraph V} {w : V → V → ℝ} {T : Subdigraph Ψ}
    {D : Set V} {q : V} :
    T.IsMinRootedSubsetTree w D q ↔
      T.IsRootedSubsetTree D q ∧ (T.totalWeight w : WithTop ℝ) = rootedSubsetTreeWeight Ψ w D q :=
  .rfl

@[simp, grind =]
theorem Subdigraph.isMinSubsetTree_iff {Ψ : Digraph V} {w : V → V → ℝ} {T : Subdigraph Ψ}
    {D : Set V} :
    T.IsMinSubsetTree w D ↔
      T.IsSubsetTree D ∧ (T.totalWeight w : WithTop ℝ) = subsetTreeWeight Ψ w D :=
  .rfl

@[simp, grind =]
theorem Subdigraph.isMinOutRootedSubsetTree_iff {Ψ : Digraph V} {w : V → V → ℝ}
    {T : Subdigraph Ψ} {D : Set V} :
    T.IsMinOutRootedSubsetTree w D ↔
      T.IsOutRootedSubsetTree D ∧
        (T.totalWeight w : WithTop ℝ) = outRootedSubsetTreeWeight Ψ w D :=
  .rfl

/-- Helper: when a `T ∈ T_D^{•q'}` on a WCC `W` of `F` (whose `F`-root is `q ∈ W.carrier`) is
replaced into `F`, `replaceOut F T.toDigraph W.carrier` belongs to `F^k(Ψ)` and changes weight
by `Υ^T - Υ^F_D`. -/
private lemma replaceOut_subsetTree_mem_kEnteringForests {Ψ F : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hF : F ∈ kEnteringForests Ψ k) {W : F.WCC} {q q' : V} (hqW : q ∈ W.carrier)
    (hq : F.IsSink q) (hq'W : q' ∈ W.carrier)
    {T : Subdigraph Ψ} (hT : T.IsRootedSubsetTree W.carrier q') :
    replaceOut F T.toDigraph W.carrier ∈ kEnteringForests Ψ k ∧
      totalWeight (replaceOut F T.toDigraph W.carrier) w - totalWeight F w =
        T.totalWeight w - outWeight F w W.carrier := by
  classical
  have hle : replaceOut F T.toDigraph W.carrier ≤ Ψ :=
    replaceOut_le_of_le W.carrier hF.1 T.toDigraph_le
  have hin : inNeighborhood F W.carrier = ∅ := by
    ext u; simp only [mem_inNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hu ⟨v, hv, huv⟩; exact hu (WCC.mem_carrier_of_adj_right hv huv)
  have hTforest : IsEnteringForest T.toDigraph :=
    Subdigraph.isEnteringForest_iff_toDigraph.mp hT.2.1.1
  have hrepF : IsEnteringForest (replaceOut F T.toDigraph W.carrier) :=
    hF.2.1.replaceOut_of_inNeighborhood_eq_empty hTforest hin
  have hTq : ∀ x ∈ W.carrier, (∀ y, ¬ T.Adj x y) ↔ x = q' := by
    intro x hx; constructor
    · intro hxsink
      obtain ⟨_, _, hruniq⟩ := hT.2.1.existsUnique_root
      exact (hruniq x ⟨hT.1.symm ▸ hx, hxsink⟩).trans
        (hruniq q' ⟨hT.1.symm ▸ hq'W, hT.2.2.2⟩).symm
    · rintro rfl; exact hT.2.2.2
  have hFq : ∀ x ∈ W.carrier, F.IsSink x ↔ x = q := by
    intro x hx; constructor
    · intro hxsink
      obtain ⟨_, _, hruniq⟩ := hF.2.1.existsUnique_root_in_wcc W
      exact (hruniq x ⟨hx, hxsink⟩).trans (hruniq q ⟨hqW, hq⟩).symm
    · rintro rfl; exact hq
  have hsinks : ∀ x : V,
      (replaceOut F T.toDigraph W.carrier).IsSink x ↔ F.IsSink (Equiv.swap q q' x) := by
    intro x
    by_cases hx : x ∈ W.carrier
    · have hswap_mem : Equiv.swap q q' x ∈ W.carrier := by
        rcases eq_or_ne x q with rfl | hxq
        · simpa using hq'W
        · rcases eq_or_ne x q' with rfl | hxq'
          · simpa using hqW
          · rwa [Equiv.swap_apply_of_ne_of_ne hxq hxq']
      rw [hFq (Equiv.swap q q' x) hswap_mem]
      simp only [isSink_iff, replaceOut_adj]
      constructor
      · intro hsink
        have hxq' : x = q' := (hTq x hx).mp (fun y hxy ↦ hsink y (Or.inl ⟨hx, hxy⟩))
        rw [hxq', Equiv.swap_apply_right]
      · intro hswap y hy
        have hxq' : x = q' := by
          apply (Equiv.swap q q').injective; rw [Equiv.swap_apply_right]; exact hswap
        rcases hy with ⟨_, hTxy⟩ | ⟨hx', _⟩
        · exact (hTq x hx).mpr hxq' y hTxy
        · exact hx' hx
    · have hxq : x ≠ q := fun h ↦ hx (h ▸ hqW)
      have hxq' : x ≠ q' := fun h ↦ hx (h ▸ hq'W)
      rw [Equiv.swap_apply_of_ne_of_ne hxq hxq']
      simp only [isSink_iff, replaceOut_adj]
      constructor
      · intro hsink y hy; exact hsink y (Or.inr ⟨hx, hy⟩)
      · rintro hsink y (⟨hxmem, _⟩ | ⟨_, hFxy⟩)
        · exact False.elim (hx hxmem)
        · exact hsink y hFxy
  have hcard : (@Finset.filter V (fun v ↦ (replaceOut F T.toDigraph W.carrier).IsSink v)
      (Classical.decPred _) Finset.univ).card = k := by
    rw [← hF.2.2]
    refine Finset.card_bij (fun x _ ↦ Equiv.swap q q' x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (hsinks x).mp hx)
      (fun _ _ _ _ hxy ↦ (Equiv.swap q q').injective hxy)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨Equiv.swap q q' y, ?_, Equiv.swap_apply_self q q' y⟩
        rw [hsinks, Equiv.swap_apply_self]; exact hy)
  refine ⟨⟨hle, hrepF, hcard⟩, ?_⟩
  rw [totalWeight_replaceOut_sub, Subdigraph.totalWeight_eq_toDigraph]
  congr 1; simp only [totalWeight_def, outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, Subdigraph.toDigraph_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT.1 ▸ T.fst_mem h, h⟩⟩

/-- Helper: `F|_D` for a WCC `W` with `D = W.carrier` and root `q` belongs to `T_D^{•q}` and has
`totalWeight = outWeight F w D`. -/
private lemma wcc_induce_isRootedSubsetTree {Ψ F : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hF : F ∈ kEnteringForests Ψ k) (W : F.WCC) {q : V} (hqW : q ∈ W.carrier) (hq : F.IsSink q) :
    ((Subdigraph.ofDigraph F hF.1).induce W.carrier).IsRootedSubsetTree W.carrier q ∧
      ((Subdigraph.ofDigraph F hF.1).induce W.carrier).totalWeight w = outWeight F w W.carrier := by
  let T : Subdigraph Ψ := (Subdigraph.ofDigraph F hF.1).induce W.carrier
  have hverts : T.verts = W.carrier := Set.univ_inter W.carrier
  have hforest : T.IsEnteringForest := by
    rw [Subdigraph.isEnteringForest_iff_toDigraph]; exact hF.2.1.anti fun _ _ h ↦ h.1
  have hconn : T.coe.toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨q, hverts ▸ hqW⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hxW : x ∈ W.carrier := hverts ▸ hx
    have hreach : ReflTransGen F.Adj x q :=
      hF.2.1.reflTransGen_of_isSink_of_mem_carrier hqW hq hxW
    have hlift : ∀ {a b : V}, ReflTransGen F.Adj a b → a ∈ W.carrier →
        ∀ (ha : a ∈ T.verts) (hb : b ∈ T.verts), ReflTransGen T.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _ _; exact .refl
      | @tail c d hca hcd ih =>
        intro haW haT hdT
        have hcW : c ∈ W.carrier := by
          rw [WCC.mem_carrier] at haW ⊢
          exact (toWCC_eq_of_reflTransGen hca).symm.trans haW
        have hcd' : T.Adj c d := ⟨hcd, hcW, WCC.mem_carrier_of_adj_left hcW hcd⟩
        exact (ih haW haT (hverts ▸ hcW)).tail
          ((Subdigraph.coe_adj T ⟨c, hverts ▸ hcW⟩ ⟨d, hdT⟩).mpr hcd')
    exact (Subdigraph.reachable_of_reflTransGen_coe hforest
      (hlift hreach hxW hx (hverts ▸ hqW))).symm
  have hqsink : ∀ y, ¬ T.Adj q y := fun y hqy ↦ hq y hqy.1
  refine ⟨⟨hverts, ⟨hforest, hconn⟩, hqW, hqsink⟩, ?_⟩
  classical
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, Subdigraph.toDigraph_adj,
    Subdigraph.induce_adj, Subdigraph.ofDigraph_adj]
  exact ⟨fun ⟨huv, huW, _⟩ ↦ ⟨huW, huv⟩,
    fun ⟨huW, huv⟩ ↦ ⟨huv, huW, WCC.mem_carrier_of_adj_left huW huv⟩⟩

/-- **Property 1** (§1.3, Prop. 2 of [V8], Eq. `mlu`, lines 164–170):
If `F ∈ tilde F^k(Ψ)` and `D = W.carrier` is the vertex set of any tree component `W : F.WCC`
with root `q ∈ D`, then `λ_D^• = λ_D^{•q} = Υ^F_D`. -/
theorem minKEnteringForest_treeWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} {F : Digraph V}
    (hF : F ∈ minKEnteringForests Ψ w k) (W : F.WCC) {q : V} (hqW : q ∈ W.carrier)
    (hq : F.IsSink q) :
    subsetTreeWeight Ψ w W.carrier = (outWeight F w W.carrier : WithTop ℝ) ∧
      rootedSubsetTreeWeight Ψ w W.carrier q = (outWeight F w W.carrier : WithTop ℝ) := by
  obtain ⟨hTF, hTW⟩ := wcc_induce_isRootedSubsetTree w hF.1 W hqW hq
  have hlamq_le : rootedSubsetTreeWeight Ψ w W.carrier q ≤ (outWeight F w W.carrier : WithTop ℝ) :=
    hTW ▸ rootedSubsetTreeWeight_le_of_mem hTF
  have hsub_le_root : subsetTreeWeight Ψ w W.carrier ≤ rootedSubsetTreeWeight Ψ w W.carrier q := by
    rw [subsetTreeWeight_eq_inf_rootedSubsetTreeWeight]
    exact Finset.inf_le (by
      classical simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hqW)
  have hF_le_lam : (outWeight F w W.carrier : WithTop ℝ) ≤ subsetTreeWeight Ψ w W.carrier := by
    rw [subsetTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_subsetTreeFinset.mp hTmem
    obtain ⟨q', hq'W, hTq'⟩ := Subdigraph.isSubsetTree_iff_exists_isRootedSubsetTree.mp hT
    obtain ⟨hrep_mem, hdiff⟩ :=
      replaceOut_subsetTree_mem_kEnteringForests w hF.1 hqW hq hq'W hTq'
    have hle_wt : totalWeight F w ≤ totalWeight (replaceOut F T.toDigraph W.carrier) w :=
      (mem_minKEnteringForests_iff_forall.mp hF).2 _ hrep_mem
    rw [WithTop.coe_le_coe]; linarith
  exact ⟨le_antisymm (hsub_le_root.trans hlamq_le) hF_le_lam,
    le_antisymm hlamq_le (hF_le_lam.trans hsub_le_root)⟩

/-- Helper: attaching a sink vertex `r ∉ D` via arc `(q, r)` to `T₀ ∈ T_D^{•q}` yields a tree in
`T_D^∘` with weight `Υ^{T₀} + w q r`. -/
private lemma attachOutArc_isOutRootedSubsetTree {Ψ : Digraph V} (w : V → V → ℝ) {D : Set V}
    {q r : V} (hrD : r ∉ D) (hqr : Ψ.Adj q r) {T₀ : Subdigraph Ψ}
    (hT₀ : T₀.IsRootedSubsetTree D q) :
    ∃ T : Subdigraph Ψ, T.IsOutRootedSubsetTree D ∧
      T.totalWeight w = T₀.totalWeight w + w q r := by
  let T : Subdigraph Ψ :=
    { verts := insert r D
      arcs := {p | T₀.Adj p.1 p.2 ∨ (p.1 = q ∧ p.2 = r)}
      adj_sub' := by rintro u v (h | ⟨rfl, rfl⟩); exacts [T₀.adj_sub h, hqr]
      fst_mem' := by
        rintro u v (h | ⟨h1, h2⟩) <;> dsimp at *
        · exact Set.mem_insert_of_mem r (hT₀.1 ▸ T₀.fst_mem h)
        · exact h1 ▸ Set.mem_insert_of_mem r hT₀.2.2.1
      snd_mem' := by
        rintro u v (h | ⟨h1, h2⟩) <;> dsimp at *
        · exact Set.mem_insert_of_mem r (hT₀.1 ▸ T₀.snd_mem h)
        · exact h2 ▸ Set.mem_insert r D }
  have hr_sink : ∀ y, ¬ T.Adj r y := by
    rintro y (h | ⟨hrq, _⟩) <;> dsimp at *
    · exact hrD (hT₀.1 ▸ T₀.fst_mem h)
    · exact hrD (hrq ▸ hT₀.2.2.1)
  have hT_forest : T.IsEnteringForest := by
    rw [Subdigraph.isEnteringForest_iff_toDigraph, isEnteringForest_iff]
    have hT₀f : Papers.arxiv_2507_11909.IsEnteringForest T₀.toDigraph :=
      Subdigraph.isEnteringForest_iff_toDigraph.mp hT₀.2.1.1
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · have hcycle_sub : ∀ {x y : V}, TransGen T.toDigraph.Adj x y → y ≠ r →
          TransGen T₀.toDigraph.Adj x y := by
        intro x y hxy hyr
        induction hxy with
        | single h =>
          rcases h with h | ⟨_, rfl⟩
          · exact .single h
          · exact (hyr rfl).elim
        | @tail b c _ hbc ih =>
          have hbr : b ≠ r := fun heq ↦ hr_sink c (heq ▸ hbc)
          rcases hbc with hbc | ⟨_, rfl⟩
          · exact (ih hbr).tail hbc
          · exact (hyr rfl).elim
      by_cases hvr : v = r
      · subst hvr
        have hstart : ∀ {z : V}, TransGen T.toDigraph.Adj v z → False := by
          intro z hvz
          induction hvz with
          | single h => exact hr_sink _ h
          | tail _ _ ih => exact ih
        exact hstart hv
      · exact hT₀f.isAcyclic v (hcycle_sub hv hvr)
    · rcases h₁ with h₁ | ⟨rfl, rfl⟩ <;> rcases h₂ with h₂ | ⟨huq, rfl⟩
      · exact hT₀f.eq_of_adj_left h₁ h₂
      · exact (hT₀.2.2.2 v₁ (huq ▸ h₁)).elim
      · exact (hT₀.2.2.2 v₂ h₂).elim
      · rfl
  have hT_conn : T.coe.toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Set.mem_insert r D⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxD
    · exact SimpleGraph.Reachable.refl _
    · have hreach₀ : ReflTransGen T₀.coe.Adj ⟨x, hT₀.1.symm ▸ hxD⟩ ⟨q, hT₀.1.symm ▸ hT₀.2.2.1⟩ :=
        Subdigraph.reach_root_of_isEnteringTree_induce hT₀.2.1 _ hT₀.2.2.2 _ _
      have hlift : ∀ {a b : T₀.verts}, ReflTransGen T₀.coe.Adj a b →
          ∀ (haT : a.1 ∈ T.verts) (hbT : b.1 ∈ T.verts),
          ReflTransGen T.coe.Adj ⟨a.1, haT⟩ ⟨b.1, hbT⟩ := by
        intro a b hab
        induction hab with
        | refl => intro _ _; exact .refl
        | @tail c d _ hcd ih =>
          intro haT hdT
          have hcT : c.1 ∈ T.verts := Set.mem_insert_of_mem r (hT₀.1 ▸ c.2)
          exact (ih haT hcT).tail
            ((Subdigraph.coe_adj T ⟨c.1, hcT⟩ ⟨d.1, hdT⟩).mpr
              (Or.inl ((Subdigraph.coe_adj T₀ c d).mp hcd)))
      have hall : ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨r, Set.mem_insert r D⟩ :=
        (hlift hreach₀ hx (Set.mem_insert_of_mem r hT₀.2.2.1)).tail
          ((Subdigraph.coe_adj T ⟨q, Set.mem_insert_of_mem r hT₀.2.2.1⟩
            ⟨r, Set.mem_insert r D⟩).mpr (Or.inr ⟨rfl, rfl⟩))
      exact (Subdigraph.reachable_of_reflTransGen_coe hT_forest hall).symm
  have hT_ind : T.induce D = T₀ := by
    ext u v
    · simp only [Subdigraph.induce_verts]
      exact ⟨fun ⟨_, hu⟩ ↦ hT₀.1.symm ▸ hu,
        fun hu ↦ ⟨Set.mem_insert_of_mem r (hT₀.1 ▸ hu), hT₀.1 ▸ hu⟩⟩
    · simp only [Subdigraph.induce_adj, T]
      constructor
      · rintro ⟨(h | ⟨_, rfl⟩), _, hv⟩
        · exact h
        · exact (hrD hv).elim
      · intro h; exact ⟨Or.inl h, hT₀.1 ▸ T₀.fst_mem h, hT₀.1 ▸ T₀.snd_mem h⟩
  have hdiff : (T.verts \ D).ncard = 1 := by
    have hdiff_eq : T.verts \ D = {r} := by
      ext y; simp only [T, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, hyD⟩ ↦ hy.resolve_right hyD, fun h ↦ by subst h; exact ⟨Or.inl rfl, hrD⟩⟩
    rw [hdiff_eq, Set.ncard_singleton]
  have hout : ∀ x ∈ D, ∃ y, T.Adj x y := by
    intro x hxD
    by_cases hxq : x = q
    · subst hxq; exact ⟨r, Or.inr ⟨rfl, rfl⟩⟩
    · have hreach₀ : ReflTransGen T₀.coe.Adj ⟨x, hT₀.1.symm ▸ hxD⟩ ⟨q, hT₀.1.symm ▸ hT₀.2.2.1⟩ :=
        Subdigraph.reach_root_of_isEnteringTree_induce hT₀.2.1 _ hT₀.2.2.2 _ _
      rcases ReflTransGen.cases_head hreach₀ with heq | ⟨y, hxy, _⟩
      · exact (hxq (congrArg Subtype.val heq)).elim
      · exact ⟨y.1, Or.inl ((Subdigraph.coe_adj T₀ _ _).mp hxy)⟩
  refine ⟨T, ⟨⟨hT_forest, hT_conn⟩, Set.subset_insert r D, hT_ind ▸ ⟨hT₀.1, hT₀.2.1⟩, hdiff, hout⟩,
    ?_⟩
  classical
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  have hdisj : Disjoint
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T₀.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ)
      {(q, r)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    rw [@Finset.mem_filter] at hmem
    exact hT₀.2.2.2 r hmem.2.2
  have hunion :
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T₀.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) ∪ {(q, r)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Set.mem_univ,
      Subdigraph.adj_mk, T]
    rfl
  rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

/-- **Property 2** (§1.3, Prop. 1 of [V11], Eq. `lo`, lines 175–180):
For any proper subset `D ⊊ Set.univ` with `T_D^∘(Ψ) ≠ ∅`,
`λ_D^∘ = inf_{q ∈ D} (λ_D^{•q} + inf_{r ∉ D} w q r)`. -/
theorem outRootedSubsetTreeWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V}
    (_hne : ∃ T : Subdigraph Ψ, T.IsOutRootedSubsetTree D) :
    outRootedSubsetTreeWeight Ψ w D =
      (@Finset.filter V (fun q : V ↦ q ∈ D) (Classical.decPred _) Finset.univ).inf fun q ↦
        rootedSubsetTreeWeight Ψ w D q +
          (@Finset.filter V (fun r : V ↦ r ∉ D ∧ Ψ.Adj q r) (Classical.decPred _) Finset.univ).inf
            fun r ↦ (w q r : WithTop ℝ) := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro q hqmem
    have hqD : q ∈ D := (Finset.mem_filter.mp hqmem).2
    by_cases hT₀ : ∃ T₀ : Subdigraph Ψ, T₀.IsRootedSubsetTree D q
    · by_cases hr_ne :
          (@Finset.filter V (fun r : V ↦ r ∉ D ∧ Ψ.Adj q r)
            (Classical.decPred _) Finset.univ).Nonempty
      · obtain ⟨T₀, hT₀_mem, hT₀_wt⟩ := exists_isRootedSubsetTree_totalWeight_eq (w := w) hT₀
        obtain ⟨r, hrmem, hr_wt⟩ := exists_mem_finset_eq_inf_withTop
          (@Finset.filter V (fun r : V ↦ r ∉ D ∧ Ψ.Adj q r) (Classical.decPred _) Finset.univ)
          hr_ne (fun r ↦ w q r)
        have hrmem' : r ∉ D ∧ Ψ.Adj q r := by
          rw [@Finset.mem_filter] at hrmem; exact hrmem.2
        obtain ⟨T, hT_mem, hT_wt⟩ :=
          attachOutArc_isOutRootedSubsetTree w hrmem'.1 hrmem'.2 hT₀_mem
        have hle := outRootedSubsetTreeWeight_le_of_mem (w := w) hT_mem
        rw [hT_wt, WithTop.coe_add, hT₀_wt, hr_wt] at hle; exact hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hr_ne
        rw [hr_ne, Finset.inf_empty, WithTop.add_top]; exact le_top
    · have htop : rootedSubsetTreeWeight Ψ w D q = ⊤ :=
        rootedSubsetTreeWeight_eq_top_iff.mpr (by push Not at hT₀; exact hT₀)
      rw [htop, WithTop.top_add]; exact le_top
  · rw [outRootedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_outRootedSubsetTreeFinset.mp hTmem
    obtain ⟨r, _, hrD, hverts, hrsink, q, ⟨hqD, hqr, hTq⟩, hquniq⟩ := hT.existsUnique_arc_out
    have hT_forest : IsEnteringForest T.toDigraph :=
      Subdigraph.isEnteringForest_iff_toDigraph.mp hT.1.1
    have hT_arcs : ∀ u v : V, T.Adj u v ↔ (T.induce D).Adj u v ∨ (u = q ∧ v = r) := by
      intro u v; constructor
      · intro huv
        have huD : u ∈ D := by
          have huT : u ∈ T.verts := T.fst_mem huv
          rw [hverts, Set.mem_insert_iff] at huT
          exact huT.resolve_left (fun hu ↦ hrsink v (hu ▸ huv))
        by_cases hvD : v ∈ D
        · exact Or.inl ⟨huv, huD, hvD⟩
        · have hvT : v ∈ T.verts := T.snd_mem huv
          rw [hverts, Set.mem_insert_iff] at hvT
          have hvr : v = r := hvT.resolve_right hvD
          subst hvr
          have hu_sink_ind : ∀ y, ¬ (T.induce D).Adj u y := fun y ⟨huy, _, hyD⟩ ↦
            hrD ((hT_forest.eq_of_adj_left huy huv) ▸ hyD)
          have huq : u = q :=
            (hquniq u ⟨huD, huv, ⟨hT.2.2.1.1, hT.2.2.1.2, huD, hu_sink_ind⟩⟩).trans
              (hquniq q ⟨hqD, hqr, hTq⟩).symm
          exact Or.inr ⟨huq, rfl⟩
      · rintro (h | ⟨rfl, rfl⟩); exacts [h.1, hqr]
    have hwt : T.totalWeight w = (T.induce D).totalWeight w + w q r := by
      simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
      have hdisj : Disjoint
          (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ Set.univ ∧ (T.induce D).toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ)
          {(q, r)} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem; rw [@Finset.mem_filter] at hmem; exact hrD hmem.2.2.2.2
      have hunion :
          (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) =
          (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ Set.univ ∧ (T.induce D).toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) ∪ {(q, r)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Set.mem_univ]
        exact hT_arcs u v
      rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hq_inf :
        (@Finset.filter V (fun q' : V ↦ q' ∈ D) (Classical.decPred _) Finset.univ).inf
            (fun q' ↦ rootedSubsetTreeWeight Ψ w D q' +
              (@Finset.filter V (fun r' : V ↦ r' ∉ D ∧ Ψ.Adj q' r')
                (Classical.decPred _) Finset.univ).inf fun r' ↦ (w q' r' : WithTop ℝ)) ≤
          rootedSubsetTreeWeight Ψ w D q +
            (@Finset.filter V (fun r' : V ↦ r' ∉ D ∧ Ψ.Adj q r')
              (Classical.decPred _) Finset.univ).inf fun r' ↦ (w q r' : WithTop ℝ) :=
      Finset.inf_le (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hqD)
    refine hq_inf.trans ?_
    rw [hwt, WithTop.coe_add]
    exact add_le_add (rootedSubsetTreeWeight_le_of_mem hTq) (Finset.inf_le (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hrD, T.adj_sub hqr⟩))

end SubsetTreeMinima

end SubsetTrees

/-! ### Convexity Inequality (§4.2, Eq. `convex`) -/

section Convexity

variable {V : Type*} [Fintype V]

/-- **Component-exchange lemma**: Given entering forests `A ∈ F^{k-1}(Ψ)` and `B ∈ F^{k+1}(Ψ)`,
there exists a weakly connected component `D` of `B` disjoint from the root set `K_A` of `A`
(so `inNeighborhood B D.carrier = ∅` and `outNeighborhood B D.carrier = ∅`), and replacing out-arcs
on `D.carrier` yields `A' = replaceOut A B D.carrier ∈ F^k(Ψ)` and
`B' = replaceOut B A D.carrier ∈ F^k(Ψ)` satisfying `Υ^{A'} + Υ^{B'} = Υ^A + Υ^B`. -/
theorem kEnteringForests_pair_exchange {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} (_hk : 1 ≤ k)
    {A B : Digraph V} (hA : A ∈ kEnteringForests Ψ (k - 1))
    (hB : B ∈ kEnteringForests Ψ (k + 1)) :
    ∃ (D : B.WCC),
      replaceOut A B D.carrier ∈ kEnteringForests Ψ k ∧
      replaceOut B A D.carrier ∈ kEnteringForests Ψ k ∧
      totalWeight (replaceOut A B D.carrier) w + totalWeight (replaceOut B A D.carrier) w =
        totalWeight A w + totalWeight B w := by
  classical
  have hex : ∃ D : B.WCC, ∀ v ∈ D.carrier, ¬ A.IsSink v := by
    by_contra hall; push Not at hall
    let f : B.WCC → V := fun W ↦ (hall W).choose
    have hf_mem : ∀ W, f W ∈ W.carrier := fun W ↦ (hall W).choose_spec.1
    have hf_sink : ∀ W, A.IsSink (f W) := fun W ↦ (hall W).choose_spec.2
    have hfinj : Function.Injective f := fun W₁ W₂ hfeq ↦
      (WCC.mem_carrier.mp (hf_mem W₁)).symm.trans (WCC.mem_carrier.mp (hfeq ▸ hf_mem W₂))
    have hle_card : Fintype.card B.WCC ≤
        (@Finset.filter V (fun v ↦ A.IsSink v) (Classical.decPred _) Finset.univ).card := by
      calc Fintype.card B.WCC = (Finset.univ : Finset B.WCC).card := (Finset.card_univ).symm
        _ ≤ (@Finset.filter V (fun v ↦ A.IsSink v)
              (Classical.decPred _) Finset.univ).card :=
          Finset.card_le_card_of_injOn f (fun W _ ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hf_sink W) (fun W₁ _ W₂ _ h ↦ hfinj h)
    rw [hB.2.1.card_wcc_eq_card_sinks, hB.2.2, hA.2.2] at hle_card; omega
  obtain ⟨D, hD_noSink⟩ := hex
  have hin : inNeighborhood B D.carrier = ∅ := by
    ext u; simp only [mem_inNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hu ⟨v, hv, huv⟩; exact hu (WCC.mem_carrier_of_adj_right hv huv)
  have hout : outNeighborhood B D.carrier = ∅ := by
    ext v; simp only [mem_outNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hv ⟨u, hu, huv⟩; exact hv (WCC.mem_carrier_of_adj_left hu huv)
  have hA'F : IsEnteringForest (replaceOut A B D.carrier) :=
    hA.2.1.replaceOut_of_outNeighborhood_eq_empty hB.2.1 hout
  have hB'F : IsEnteringForest (replaceOut B A D.carrier) :=
    hB.2.1.replaceOut_of_inNeighborhood_eq_empty hA.2.1 hin
  have hA'le : replaceOut A B D.carrier ≤ Ψ := replaceOut_le_of_le D.carrier hA.1 hB.1
  have hB'le : replaceOut B A D.carrier ≤ Ψ := replaceOut_le_of_le D.carrier hB.1 hA.1
  obtain ⟨qB, ⟨hqBD, hqBsink⟩, hqBuniq⟩ := hB.2.1.existsUnique_root_in_wcc D
  have hBsink_iff : ∀ x ∈ D.carrier, B.IsSink x ↔ x = qB := fun x hx ↦
    ⟨fun hx_sink ↦ (hqBuniq x ⟨hx, hx_sink⟩).trans (hqBuniq qB ⟨hqBD, hqBsink⟩).symm,
     fun hxq ↦ hxq ▸ hqBsink⟩
  have hA'_sinks :
      (@Finset.filter V (fun v ↦ (replaceOut A B D.carrier).IsSink v)
          (Classical.decPred _) Finset.univ) =
        insert qB (@Finset.filter V (fun v ↦ A.IsSink v) (Classical.decPred _) Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, isSink_iff,
      replaceOut_adj]
    by_cases hx : x ∈ D.carrier
    · have hnotA : ¬ A.IsSink x := hD_noSink x hx
      have hBiff : (∀ y, ¬ (x ∈ D.carrier ∧ B.Adj x y ∨ x ∉ D.carrier ∧ A.Adj x y)) ↔ x = qB := by
        simpa [hx, isSink_iff] using hBsink_iff x hx
      rw [hBiff]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun hAx ↦ (hnotA hAx).elim)⟩
    · have hxq : x ≠ qB := fun h ↦ hx (h ▸ hqBD)
      simp [hx, hxq]
  have hqB_not_mem : qB ∉
      (@Finset.filter V (fun v ↦ A.IsSink v) (Classical.decPred _) Finset.univ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hD_noSink qB hqBD
  have hA'_card : (@Finset.filter V (fun v ↦ (replaceOut A B D.carrier).IsSink v)
      (Classical.decPred _) Finset.univ).card = k := by
    rw [hA'_sinks, Finset.card_insert_of_notMem hqB_not_mem, hA.2.2]; omega
  have hB'_sinks :
      insert qB (@Finset.filter V (fun v ↦ (replaceOut B A D.carrier).IsSink v)
          (Classical.decPred _) Finset.univ) =
        (@Finset.filter V (fun v ↦ B.IsSink v) (Classical.decPred _) Finset.univ) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, isSink_iff,
      replaceOut_adj]
    by_cases hx : x ∈ D.carrier
    · have hnotA : ¬ A.IsSink x := hD_noSink x hx
      rw [isSink_iff] at hnotA
      have hBiff := hBsink_iff x hx; rw [isSink_iff] at hBiff
      rw [hBiff]; simp [hx, hnotA]
    · have hxq : x ≠ qB := fun h ↦ hx (h ▸ hqBD)
      simp [hx, hxq]
  have hqB_not_memB' : qB ∉
      (@Finset.filter V (fun v ↦ (replaceOut B A D.carrier).IsSink v)
          (Classical.decPred _) Finset.univ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSink_iff, replaceOut_adj]
    push Not
    have hnotA := hD_noSink qB hqBD; rw [isSink_iff] at hnotA; push Not at hnotA
    obtain ⟨y, hy⟩ := hnotA; exact ⟨y, Or.inl ⟨hqBD, hy⟩⟩
  have hB'_card : (@Finset.filter V (fun v ↦ (replaceOut B A D.carrier).IsSink v)
      (Classical.decPred _) Finset.univ).card = k := by
    have hsum : (@Finset.filter V (fun v ↦ (replaceOut B A D.carrier).IsSink v)
        (Classical.decPred _) Finset.univ).card + 1 = k + 1 := by
      rw [← Finset.card_insert_of_notMem hqB_not_memB', hB'_sinks, hB.2.2]
    omega
  refine ⟨D, ⟨hA'le, hA'F, hA'_card⟩, ⟨hB'le, hB'F, hB'_card⟩, ?_⟩
  have h1 := totalWeight_replaceOut_sub A B w D.carrier
  have h2 := totalWeight_replaceOut_sub B A w D.carrier
  linarith

/-- **Convexity inequality** (§4.2 Eq. `convex`, lines 1016–1019):
For `k ≥ 1`, `φ^{k-1} + φ^{k+1} ≥ 2 φ^k` (equivalently `φ^{k-1} - φ^k ≥ φ^k - φ^{k+1}` whenever
`F^{k-1}` and `F^{k+1}` are nonempty, or unconditionally in `WithTop ℝ`). -/
theorem minForestWeight_convex (Ψ : Digraph V) (w : V → V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    minForestWeight Ψ w k + minForestWeight Ψ w k ≤
      minForestWeight Ψ w (k - 1) + minForestWeight Ψ w (k + 1) := by
  by_cases hA_ne : (kEnteringForests Ψ (k - 1)).Nonempty
  · by_cases hB_ne : (kEnteringForests Ψ (k + 1)).Nonempty
    · obtain ⟨A, hA, hAwt⟩ := exists_mem_kEnteringForests_totalWeight_eq (w := w) hA_ne
      obtain ⟨B, hB, hBwt⟩ := exists_mem_kEnteringForests_totalWeight_eq (w := w) hB_ne
      obtain ⟨D, hA', hB', hsum⟩ := kEnteringForests_pair_exchange (w := w) hk hA hB
      have h1 : minForestWeight Ψ w k ≤ (totalWeight (replaceOut A B D.carrier) w : WithTop ℝ) :=
        minForestWeight_le_of_mem hA'
      have h2 : minForestWeight Ψ w k ≤ (totalWeight (replaceOut B A D.carrier) w : WithTop ℝ) :=
        minForestWeight_le_of_mem hB'
      have hadd := add_le_add h1 h2
      rw [← WithTop.coe_add, hsum, WithTop.coe_add, hAwt, hBwt] at hadd; exact hadd
    · have hB_eq : kEnteringForests Ψ (k + 1) = ∅ := Set.not_nonempty_iff_eq_empty.mp hB_ne
      rw [minForestWeight_eq_top_iff.mpr hB_eq, WithTop.add_top]; exact le_top
  · have hA_eq : kEnteringForests Ψ (k - 1) = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
    rw [minForestWeight_eq_top_iff.mpr hA_eq, WithTop.top_add]; exact le_top

end Convexity

end Papers.arxiv_2507_11909
