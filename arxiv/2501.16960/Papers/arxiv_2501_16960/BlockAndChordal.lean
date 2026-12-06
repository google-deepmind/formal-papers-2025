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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.DuallyChordal
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2501_16960.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Block Graphs, Chordal Graphs, and Dually Chordal Graphs in Delta-Convexity

Formalizes Section 3 (`partition.tex`, lines 382–416) of Anand et al. (`arXiv:2501.16960v2`):
- **Block graphs** (lines 384–403): `IsBlockGraph`, cover number `2` for non-complete block graphs,
  `minBlockOrder`, and Theorem 7 (`deltaPartitionNum_eq_minBlockOrder`).
- **Adjacent-pair $\Delta$-hull sets** (lines 407–409, Theorem 8):
  `isDeltaHullSet_pair_of_isVertexConnected_two` across chordal and dually chordal graphs.
- **Chromatic bridge and repaired Corollary 9** (lines 411–415): chromatic equality for
  $2$-connected chordal/dually chordal graphs, `pawGraph_corollary_nine_counterexample` showing
  that Corollary 9 fails without $2$-connectivity, and witnesses (`pathGraph 3`, `diamondGraph`,
  `wheelGraph 4`).
-/

public section

namespace Papers.arxiv_2501_16960

open Function SimpleGraph

variable {V : Type*}

/-- A connected simple graph `G` is a block graph if every block of `G` is a clique
(`partition.tex`, line 384 and Theorem 7). -/
def IsBlockGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃B : Set V⦄, G.IsBlock B → G.IsClique B

/-- Definitional expansion of `IsBlockGraph`. -/
theorem isBlockGraph_def (G : SimpleGraph V) :
    IsBlockGraph G = (G.Connected ∧ ∀ ⦃B : Set V⦄, G.IsBlock B → G.IsClique B) := by rfl

/-- Every block graph is connected. -/
theorem IsBlockGraph.connected {G : SimpleGraph V} (hG : IsBlockGraph G) : G.Connected := hG.1

/-- Every block of a block graph is a clique. -/
theorem IsBlockGraph.isClique_of_isBlock {G : SimpleGraph V} (hG : IsBlockGraph G)
    {B : Set V} (hB : G.IsBlock B) : G.IsClique B := hG.2 hB

private lemma nontrivial_of_two_le_natCard [Finite V] (h : 2 ≤ Nat.card V) : Nontrivial V := by
  cases nonempty_fintype V; rw [Nat.card_eq_fintype_card] at h
  exact Fintype.one_lt_card_iff_nontrivial.mp h
private lemma two_le_natCard_of_nontrivial [Finite V] [Nontrivial V] : 2 ≤ Nat.card V := by
  cases nonempty_fintype V; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

/-- Any simple graph possessing a cut vertex `v` satisfies `deltaCoverNum G = 2`. -/
theorem deltaCoverNum_eq_two_of_isCutVertex {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v) :
    deltaCoverNum G = 2 := by
  classical
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  let f : G.induce ({v}ᶜ : Set V) →g G := ⟨Subtype.val, id⟩
  have hnot : ¬ (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, huv⟩ ⟨w, hwv⟩ := fun ⟨q⟩ ↦ by
    have hv_mem := hall (q.map f); rw [Walk.support_map] at hv_mem
    rcases List.mem_map.mp hv_mem with ⟨z, -, hzv⟩; exact z.2 hzv
  let C : Set V := {x : V | ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, huv⟩ ⟨x, hx⟩}
  have huC : u ∈ C := ⟨huv, Reachable.refl _⟩
  have hwC : w ∉ C := fun ⟨_, hr⟩ ↦ hnot hr
  have hstep {x y : V} : x ∈ C → y ≠ v → G.Adj x y → y ∈ C := fun ⟨hx, hr⟩ hy hadj ↦
    ⟨hy, hr.trans (Adj.reachable (G := G.induce ({v}ᶜ : Set V)) (u := ⟨x, hx⟩) hadj)⟩
  let V_fam : Fin 2 → Set V := fun i ↦ if i = 0 then insert v C else Cᶜ
  have hconv₁ : IsDeltaConvex G (insert v C) := isDeltaConvex_iff_forall_triangle.mpr
    fun a b z ha hb hab haz hbz ↦ if hzv : z = v then hzv ▸ Set.mem_insert v C
      else if hav : a = v then Set.mem_insert_of_mem v
        (hstep (hb.resolve_left fun h ↦ hab.ne (hav.trans h.symm)) hzv hbz)
      else Set.mem_insert_of_mem v (hstep (ha.resolve_left hav) hzv haz)
  have hconv₂ : IsDeltaConvex G Cᶜ := isDeltaConvex_iff_forall_triangle.mpr
    fun a b _ ha hb hab haz hbz hzC ↦ if hav : a = v then
      hb (hstep hzC (fun h ↦ hab.ne (hav.trans h.symm)) hbz.symm)
    else ha (hstep hzC hav haz.symm)
  have hcov : IsDeltaConvexCover G 2 V_fam := isDeltaConvexCover_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> [exact hconv₁; exact hconv₂],
     by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact if hx : x ∈ C then ⟨0, Set.mem_insert_of_mem v hx⟩ else ⟨1, hx⟩,
     fun i hsub ↦ by
       fin_cases i
       · rcases Set.mem_iUnion₂.mp (hsub (Set.mem_insert_of_mem v huC)) with ⟨j, hj, huj⟩
         fin_cases j <;> [exact hj rfl; exact huj huC]
       · rcases Set.mem_iUnion₂.mp (hsub hwC) with ⟨j, hj, hwj⟩
         fin_cases j <;> [exact hwC (hwj.resolve_left hwv); exact hj rfl]⟩
  exact le_antisymm (hcov.deltaCoverNum_le le_rfl)
    (two_le_deltaCoverNum_of_exists ⟨2, le_rfl, V_fam, hcov⟩)

/-- Every non-complete block graph possesses at least one cut vertex. -/
theorem exists_isCutVertex_of_isBlockGraph_ne_top {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hne : G ≠ ⊤) : ∃ v : V, G.IsCutVertex v := by
  by_contra hno; push Not at hno
  let f : G.induce (Set.univ : Set V) →g G := ⟨Subtype.val, id⟩
  let g : G →g G.induce (Set.univ : Set V) := ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, id⟩
  have huniv_cut : ∀ v : (Set.univ : Set V), ¬ (G.induce Set.univ).IsCutVertex v := fun v hv ↦ by
    rcases isCutVertex_iff_exists_forall_walk_mem_support.mp hv with ⟨a, b, hav, hbv, hr, hall⟩
    refine hno v.1 (isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨a.1, b.1, fun h ↦ hav (Subtype.ext h), fun h ↦ hbv (Subtype.ext h), hr.map f, fun p ↦ ?_⟩)
    have hmem := hall ((p.map g).copy (Subtype.ext rfl) (Subtype.ext rfl))
    rw [Walk.support_copy, Walk.support_map] at hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyv⟩; exact (congrArg Subtype.val hyv) ▸ hy
  have hcl := hG.isClique_of_isBlock <| isBlock_iff.mpr
    ⟨hG.connected.map g (fun ⟨x, _⟩ ↦ ⟨x, rfl⟩), huniv_cut,
     fun _ _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
  exact hne (by ext x y; exact ⟨G.ne_of_adj, fun hxy ↦ hcl (Set.mem_univ x) (Set.mem_univ y) hxy⟩)

/-- Every non-complete block graph has $\Delta$-convex cover number `2`. -/
theorem deltaCoverNum_eq_two_of_isBlockGraph_ne_top {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hne : G ≠ ⊤) : deltaCoverNum G = 2 :=
  let ⟨_, hv⟩ := exists_isCutVertex_of_isBlockGraph_ne_top hG hne
  deltaCoverNum_eq_two_of_isCutVertex hv

/-- Cover-number dichotomy for a finite block graph of order at least `2`. -/
theorem deltaCoverNum_of_isBlockGraph [Finite V] {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hcard : 2 ≤ Nat.card V) :
    (G = ⊤ ∧ deltaCoverNum G = Nat.card V) ∨ (G ≠ ⊤ ∧ deltaCoverNum G = 2) := by
  if htop : G = ⊤ then
    subst htop; cases nonempty_fintype V; rw [Nat.card_eq_fintype_card] at hcard ⊢
    exact Or.inl ⟨rfl, deltaCoverNum_top hcard⟩
  else exact Or.inr ⟨htop, deltaCoverNum_eq_two_of_isBlockGraph_ne_top hG htop⟩

/-- The minimum order `B.ncard` among all blocks `B` of a simple graph `G`. -/
noncomputable def minBlockOrder (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, G.IsBlock B ∧ B.ncard = k}

/-- Definitional expansion of `minBlockOrder`. -/
theorem minBlockOrder_def (G : SimpleGraph V) :
    minBlockOrder G = sInf {k : ℕ | ∃ B : Set V, G.IsBlock B ∧ B.ncard = k} := by rfl

/-- Every block `B` of `G` has order at least `minBlockOrder G`. -/
theorem minBlockOrder_le_ncard_of_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B) :
    minBlockOrder G ≤ B.ncard := Nat.sInf_le ⟨B, hB, rfl⟩

private lemma exists_isBlock_ncard_eq_minBlockOrder [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) : ∃ B : Set V, G.IsBlock B ∧ B.ncard = minBlockOrder G := by
  obtain ⟨u, -, -⟩ := @exists_pair_ne V (nontrivial_of_two_le_natCard hcard)
  rcases exists_isBlock_mem G u with ⟨B₀, hB₀, -⟩
  exact Nat.sInf_mem (s := {k | ∃ B, G.IsBlock B ∧ B.ncard = k}) ⟨B₀.ncard, B₀, hB₀, rfl⟩
private lemma two_le_ncard_of_isBlock [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) {B : Set V} (hB : G.IsBlock B) : 2 ≤ B.ncard := by
  have := nontrivial_of_two_le_natCard hcard
  rcases hB.nonempty with ⟨x, hxB⟩; rcases exists_ne x with ⟨y, hyx⟩
  have hnot_iso : ¬ G.IsIsolated x := fun hiso ↦ by
    rcases hconn.preconnected x y with ⟨p⟩
    cases p with | nil => exact hyx rfl | cons hadj _ => exact hiso _ hadj
  exact Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
    ⟨hB.nontrivial_of_not_isIsolated hxB hnot_iso, Set.toFinite B⟩

/-- On any finite connected graph of order at least `2`, `2 ≤ minBlockOrder G`. -/
theorem two_le_minBlockOrder [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) : 2 ≤ minBlockOrder G := by
  rcases exists_isBlock_ncard_eq_minBlockOrder (G := G) hcard with ⟨B, hB, hnc⟩
  exact hnc ▸ two_le_ncard_of_isBlock hconn hcard hB

private lemma support_subset_of_isBlock_of_isPath {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {a b : V} (ha : a ∈ B) (hb : b ∈ B) {p : G.Walk a b} (hp : p.IsPath) :
    ∀ y ∈ p.support, y ∈ B := by
  classical
  let C : Set V := B ∪ {y | y ∈ p.support}
  let inc : G.induce B →g G.induce C := ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, id⟩
  have hreach_a : ∀ z : C, (G.induce C).Reachable ⟨a, Or.inl ha⟩ z := by
    rintro ⟨z, hzB | hzp⟩
    · rcases hB.connected.preconnected ⟨a, ha⟩ ⟨z, hzB⟩ with ⟨q⟩; exact (q.map inc).reachable
    · exact ((p.takeUntil z hzp).induce C
        (fun y hy ↦ Or.inr (p.support_takeUntil_subset_support hzp hy))).reachable
  have : Nonempty C := ⟨⟨a, Or.inl ha⟩⟩
  have hBC := hB.eq_of_subset ⟨fun x y ↦ (hreach_a x).symm.trans (hreach_a y)⟩
    (hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex ha hb)
    Set.subset_union_left
  exact fun y hy ↦ hBC.symm ▸ Or.inr hy
private def AvoidsBlockExcept (G : SimpleGraph V) (B : Set V) (x v : V) : Prop :=
  v ∈ B ∧ ∃ w : G.Walk x v, ∀ z ∈ w.support, z ∈ B → z = v
private lemma exists_avoidsBlockExcept {G : SimpleGraph V} {B : Set V} (hconn : G.Connected)
    (hB : G.IsBlock B) (x : V) : ∃ v : V, AvoidsBlockExcept G B x v := by
  classical
  have hwalk {a c : V} (w : G.Walk a c) : c ∈ B → ∃ v, AvoidsBlockExcept G B a v := by
    induction w with
    | nil => exact fun huB ↦ ⟨_, huB, .nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
    | @cons a _ _ hadj _ ih =>
      refine fun hcB ↦ if haB : a ∈ B then ⟨a, haB, .nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
        else let ⟨v, hvB, w', hw'⟩ := ih hcB
          ⟨v, hvB, .cons hadj w', fun z hz hzB ↦ (List.mem_cons.mp hz).elim
            (fun hza ↦ False.elim (haB (hza ▸ hzB))) (hw' z · hzB)⟩
  rcases hB.nonempty with ⟨b₀, hb₀⟩; rcases hconn.preconnected x b₀ with ⟨q⟩; exact hwalk q hb₀
private lemma dart_not_both_mem_of_avoids {G : SimpleGraph V} {B : Set V} {x v : V}
    {w : G.Walk x v} (hw : ∀ z ∈ w.support, z ∈ B → z = v) {d : G.Dart} (hd : d ∈ w.darts) :
    ¬ (d.fst ∈ B ∧ d.snd ∈ B) := fun ⟨h1, h2⟩ ↦
  d.adj.ne ((hw d.fst (w.dart_fst_mem_support_of_mem_darts hd) h1).trans
    (hw d.snd (w.dart_snd_mem_support_of_mem_darts hd) h2).symm)
private lemma exists_dart_of_avoidsBlockExcept_ne {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {x y v₁ v₂ : V} (h₁ : AvoidsBlockExcept G B x v₁)
    (h₂ : AvoidsBlockExcept G B y v₂) (hne : v₁ ≠ v₂) (m : G.Walk x y) :
    ∃ d ∈ m.darts, d.fst ∈ B ∧ d.snd ∈ B := by
  classical
  rcases h₁ with ⟨hv₁, w₁, hw₁⟩; rcases h₂ with ⟨hv₂, w₂, hw₂⟩
  let Q := w₁.reverse.append (m.append w₂)
  have hp_sub := support_subset_of_isBlock_of_isPath hB hv₁ hv₂ Q.bypass_isPath
  cases hp_eq : Q.bypass with
  | nil => exact False.elim (hne rfl)
  | @cons _ z _ hadj rest =>
    let d₀ : G.Dart := ⟨(v₁, z), hadj⟩
    have hd : d₀ ∈ Q.darts := Q.darts_bypass_subset_darts
      (by rw [hp_eq]; exact List.mem_cons_self ..)
    have hz : z ∈ B := hp_sub z
      (by rw [hp_eq]; exact List.mem_cons_of_mem v₁ rest.start_mem_support)
    rw [Walk.darts_append, List.mem_append, Walk.darts_append, List.mem_append,
      Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
    rcases hd with ⟨d', hd', hd'_eq⟩ | (hdm | hd₂)
    · have h1 : d'.fst = z := congrArg (·.snd) hd'_eq
      have h2 : d'.snd = v₁ := congrArg (·.fst) hd'_eq
      exact False.elim (dart_not_both_mem_of_avoids hw₁ hd' ⟨h1 ▸ hz, h2 ▸ hv₁⟩)
    · exact ⟨d₀, hdm, hv₁, hz⟩
    · exact False.elim (dart_not_both_mem_of_avoids hw₂ hd₂ ⟨hv₁, hz⟩)

/-- For any block `B` of a finite connected graph `G` of order at least `2`,
`deltaPartitionNum G ≤ B.ncard`. -/
theorem deltaPartitionNum_le_ncard_of_isBlock [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) {B : Set V} (hB : G.IsBlock B) :
    deltaPartitionNum G ≤ B.ncard := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype B
  have hBcard : Fintype.card B = B.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e : Fin B.ncard ≃ B := (Fintype.equivFinOfCardEq hBcard).symm
  let V_fam : Fin B.ncard → Set V := fun i ↦ {x : V | AvoidsBlockExcept G B x (e i).1}
  have huniv : (⋃ i, V_fam i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases exists_avoidsBlockExcept hconn hB x with ⟨v, hv⟩
    exact ⟨e.symm ⟨v, hv.1⟩, by simpa [V_fam] using hv⟩
  have hadj_eq {x y v₁ v₂ : V} (h₁ : AvoidsBlockExcept G B x v₁)
      (h₂ : AvoidsBlockExcept G B y v₂) (hne : v₁ ≠ v₂) (hadj : G.Adj x y) : x = v₁ := by
    rcases exists_dart_of_avoidsBlockExcept_ne hB h₁ h₂ hne (.cons hadj .nil) with ⟨_, hd, hf, -⟩
    cases List.mem_singleton.mp hd; exact h₁.2.choose_spec x h₁.2.choose.start_mem_support hf
  have hpart : IsDeltaConvexPartition G B.ncard V_fam := by
    rw [isDeltaConvexPartition_iff]
    refine ⟨fun i ↦ isDeltaConvex_iff_forall_triangle.mpr fun a b z ha hb hab haz hbz ↦ ?_,
      fun i ↦ ⟨(e i).1, (e i).2, Walk.nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩,
      fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, huniv⟩
    · by_contra hz; rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ z) with ⟨j, hzj⟩
      have hij : (e i).1 ≠ (e j).1 := fun h ↦ hz ((e.injective (Subtype.ext h)) ▸ hzj)
      exact hab.ne ((hadj_eq ha hzj hij haz).trans (hadj_eq hb hzj hij hbz).symm)
    · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      rcases exists_dart_of_avoidsBlockExcept_ne hB hxi hxj hne Walk.nil with ⟨_, hd, -⟩
      cases hd
  exact hpart.deltaPartitionNum_le (two_le_ncard_of_isBlock hconn hcard hB)

/-- In any finite block graph of order at least `2`, `minBlockOrder G ≤ deltaPartitionNum G`. -/
theorem minBlockOrder_le_deltaPartitionNum [Finite V] {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hcard : 2 ≤ Nat.card V) : minBlockOrder G ≤ deltaPartitionNum G := by
  classical
  rcases exists_isDeltaConvexPartition_deltaPartitionNum G hcard with ⟨hm2, U_fam, hpart⟩
  rcases isDeltaConvexPartition_iff.mp hpart with ⟨hconv, hne, hdisj, huniv⟩
  let m := deltaPartitionNum G
  have hsub_or_sing {B' : Set V} (hB' : G.IsBlock B') (i : Fin m) (hnot : ¬ B' ⊆ U_fam i) :
      (U_fam i ∩ B').Subsingleton := fun u hu v hv ↦ by
    by_contra huv; refine hnot fun w hwB' ↦ ?_
    if hwu : w = u then exact hwu ▸ hu.1 else if hwv : w = v then exact hwv ▸ hv.1 else
      have hcl := hG.isClique_of_isBlock hB'
      exact isDeltaConvex_iff_forall_triangle.mp (hconv i) hu.1 hv.1
        (hcl hu.2 hv.2 huv) (hcl hu.2 hwB' (Ne.symm hwu)) (hcl hv.2 hwB' (Ne.symm hwv))
  have hnot_all : ¬ ∀ B' : Set V, G.IsBlock B' → ∃ i : Fin m, B' ⊆ U_fam i := fun hall ↦ by
    have hadj_cl {i : Fin m} {x y : V} (hxi : x ∈ U_fam i) (hxy : G.Adj x y) : y ∈ U_fam i := by
      rcases hxy.exists_isBlock_superset_pair with ⟨B', hB', hpair⟩
      rcases hall B' hB' with ⟨j, hj⟩
      exact if hij : i = j then hij ▸ hj (hpair (Set.mem_insert_of_mem x rfl))
        else False.elim (Set.disjoint_left.mp (hdisj hij) hxi (hj (hpair (Set.mem_insert x {y}))))
    have hwalk_cl {i : Fin m} {x y : V} (p : G.Walk x y) : x ∈ U_fam i → y ∈ U_fam i := by
      induction p with | nil => exact id | cons hadj _ ih => exact fun hx ↦ ih (hadj_cl hx hadj)
    let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    rcases hne i₀ with ⟨x₀, hx₀⟩; rcases hne i₁ with ⟨x₁, hx₁⟩
    rcases hG.connected.preconnected x₀ x₁ with ⟨p⟩
    exact Set.disjoint_left.mp (hdisj h01) (hwalk_cl p hx₀) hx₁
  push Not at hnot_all; rcases hnot_all with ⟨B'', hB'', hB''_not⟩
  choose idx hidx using fun b : B'' ↦ Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ b.1)
  have hinj : Injective idx := fun b₁ b₂ heq ↦ Subtype.ext <|
    hsub_or_sing hB'' (idx b₁) (hB''_not (idx b₁)) ⟨hidx b₁, b₁.2⟩ ⟨heq ▸ hidx b₂, b₂.2⟩
  exact (minBlockOrder_le_ncard_of_isBlock hB'').trans
    (by rw [← Nat.card_coe_set_eq]; simpa using Nat.card_le_card_of_injective idx hinj)

/-- **Theorem 7 (Partition Number of a Connected Block Graph)**: for every finite block graph `G`
of order at least `2`, `deltaPartitionNum G = minBlockOrder G`. -/
theorem deltaPartitionNum_eq_minBlockOrder [Finite V] {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hcard : 2 ≤ Nat.card V) : deltaPartitionNum G = minBlockOrder G := by
  rcases exists_isBlock_ncard_eq_minBlockOrder (G := G) hcard with ⟨B, hB, hnc⟩
  exact le_antisymm (hnc ▸ deltaPartitionNum_le_ncard_of_isBlock hG.connected hcard hB)
    (minBlockOrder_le_deltaPartitionNum hG hcard)

/-- Explicit connectedness-binder form of `deltaPartitionNum_eq_minBlockOrder`. -/
theorem deltaPartitionNum_eq_minBlockOrder_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hblock : ∀ B : Set V, G.IsBlock B → G.IsClique B)
    (hcard : 2 ≤ Nat.card V) : deltaPartitionNum G = minBlockOrder G :=
  deltaPartitionNum_eq_minBlockOrder ⟨hconn, fun _ hB ↦ hblock _ hB⟩ hcard

/-- In a `2`-vertex-connected dually chordal graph, every adjacent pair is a $\Delta$-hull set. -/
theorem isDeltaHullSet_pair_of_isVertexConnected_two_of_isDuallyChordal {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hG : G.IsDuallyChordal) {u v : V} (hadj : G.Adj u v) :
    IsDeltaHullSet G {u, v} :=
  isDeltaHullSet_iff.mpr <| hG.eq_univ_of_isVertexConnected_two_of_triangle_closed h2
    ⟨u, subset_deltaHull G {u, v} (Set.mem_insert u {v}),
      v, subset_deltaHull G {u, v} (Set.mem_insert_of_mem u rfl), hadj⟩
    (isDeltaConvex_iff_forall_triangle.mp (isDeltaConvex_deltaHull G {u, v}))

private lemma eq_top_of_isVertexConnected_two_of_natCard_le_three [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V ≤ 3) : G = ⊤ := by
  classical
  cases nonempty_fintype V; by_contra hne
  have hnot_all : ¬ ∀ a b : V, a ≠ b → G.Adj a b := fun hall ↦
    hne (by ext a b; exact ⟨G.ne_of_adj, hall a b⟩)
  push Not at hnot_all; rcases hnot_all with ⟨a, b, hab, hnadj⟩
  have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard; let S : Set V := {a, b}ᶜ
  have hnc_S : S.ncard = 1 := by
    have hsum : ({a, b} : Set V).ncard + S.ncard = Nat.card V := Set.ncard_add_ncard_compl {a, b}
    have hpair : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab; omega
  rcases Set.ncard_eq_one.mp hnc_S with ⟨c, hSc⟩
  have hpre := (isVertexConnected_iff.mp h2).2 (by rw [hSc]; simp : S.encard < (2 : ℕ))
  rcases hpre ⟨a, fun ha ↦ ha (Set.mem_insert a {b})⟩
      ⟨b, fun hb ↦ hb (Set.mem_insert_of_mem a rfl)⟩ with ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | @cons _ z _ hadj_az _ =>
    exact (by simpa [S] using z.2 : z.1 = a ∨ z.1 = b).elim
      (fun hza ↦ (G.ne_of_adj hadj_az) hza.symm) (fun hzb ↦ hnadj (hzb ▸ hadj_az))
private lemma exists_two_neighbors_of_isVertexConnected_two {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (x : V) : ∃ p q : V, p ≠ q ∧ G.Adj x p ∧ G.Adj x q := by
  have h3 : (3 : ℕ∞) ≤ ENat.card V := h2.add_one_le_card
  have : Nontrivial V := by
    rw [← ENat.one_lt_card_iff_nontrivial]; exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 3) h3
  rcases exists_ne x with ⟨y, hyx⟩; rcases (h2.connected (by decide)).preconnected x y with ⟨w₀⟩
  obtain ⟨p, hxp⟩ : ∃ p : V, G.Adj x p := by
    cases w₀ with | nil => exact False.elim (hyx rfl) | cons hadj _ => exact ⟨_, hadj⟩
  have hnot_univ : ({x, p} : Set V) ≠ Set.univ := fun huniv ↦ by
    have henc : ({x, p} : Set V).encard = 2 := Set.encard_pair (G.ne_of_adj hxp)
    rw [huniv, Set.encard_univ] at henc; rw [henc] at h3; exact absurd h3 (by decide)
  rcases Set.not_subset.mp (fun h ↦ hnot_univ (Set.eq_univ_of_univ_subset h)) with ⟨z, -, hz_not⟩
  have hpre := (isVertexConnected_iff.mp h2).2 (by simp : ({p} : Set V).encard < (2 : ℕ))
  rcases hpre ⟨x, G.ne_of_adj hxp⟩ ⟨z, fun h ↦ hz_not (Set.mem_insert_of_mem x h)⟩ with ⟨w₁⟩
  cases w₁ with
  | nil => exact False.elim (hz_not (Set.mem_insert x {p}))
  | @cons _ q _ hadj_xq _ => exact ⟨p, q.1, Ne.symm q.2, hxp, hadj_xq⟩
private lemma bypass_simplicial_walk {G : SimpleGraph V} {x : V} (hx : G.IsSimplicial x)
    {S' : Set V} : ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length ≤ n → a ≠ x → b ≠ x →
      (∀ z ∈ p.support, z ∉ S') → ∃ q : G.Walk a b, ∀ z ∈ q.support, z ≠ x ∧ z ∉ S'
  | 0, _, _, p, hlen, hax, _, hpS => by
    cases p with
    | nil => exact ⟨.nil, fun _ hz ↦ List.mem_singleton.mp hz ▸ ⟨hax, hpS _ (by simp)⟩⟩
    | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  | n + 1, a, b, p, hlen, hax, hbx, hpS => by
    classical
    cases p with
    | nil => exact ⟨.nil, fun _ hz ↦ List.mem_singleton.mp hz ▸ ⟨hax, hpS _ (by simp)⟩⟩
    | @cons _ y _ hadj rest =>
      have haS : a ∉ S' := hpS a (Walk.start_mem_support _)
      have hrestS : ∀ z ∈ rest.support, z ∉ S' := fun z hz ↦ hpS z (List.mem_cons_of_mem a hz)
      if hyx : y = x then
        subst hyx; cases rest with
        | nil => exact False.elim (hbx rfl)
        | @cons _ w _ hadj_xw rest₂ =>
          obtain ⟨q₂, hq₂⟩ := bypass_simplicial_walk hx n rest₂
            (by simp only [Walk.length_cons] at hlen; omega) (G.ne_of_adj hadj_xw).symm hbx
            (fun z hz ↦ hrestS z (List.mem_cons_of_mem y hz))
          exact if haw : a = w then ⟨haw ▸ q₂, by subst haw; exact hq₂⟩
            else ⟨.cons (isSimplicial_iff.mp hx hadj.symm hadj_xw haw) q₂, fun z hz ↦
              (List.mem_cons.mp hz).elim (fun hza ↦ hza ▸ ⟨hax, haS⟩) (hq₂ z)⟩
      else
        obtain ⟨q₁, hq₁⟩ := bypass_simplicial_walk hx n rest
          (by simp only [Walk.length_cons] at hlen; omega) hyx hbx hrestS
        exact ⟨.cons hadj q₁, fun z hz ↦
          (List.mem_cons.mp hz).elim (fun hza ↦ hza ▸ ⟨hax, haS⟩) (hq₁ z)⟩
private lemma isVertexConnected_two_induce_compl_of_isSimplicial [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : 4 ≤ Nat.card V) {x : V} (hx : G.IsSimplicial x) :
    (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  cases nonempty_fintype V; let U : Set V := {x}ᶜ
  have hcardU : 3 ≤ Nat.card U := by
    rw [Nat.card_eq_fintype_card] at hcard ⊢
    have hc : Fintype.card U = Fintype.card V - 1 := Fintype.card_compl_set ({x} : Set V); omega
  have hU_pre := (isVertexConnected_iff.mp h2).2 (by simp : ({x} : Set V).encard < (2 : ℕ))
  have : Nonempty U := (Nat.card_pos_iff.mp (show 0 < Nat.card U by omega)).1
  rw [isVertexConnected_two_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcardU, ⟨hU_pre⟩, fun y hy_cut ↦ ?_⟩
  rcases isCutVertex_iff_exists_forall_walk_mem_support.mp hy_cut with ⟨a, b, hay, hby, -, hall⟩
  have hy_pre := (isVertexConnected_iff.mp h2).2 (by simp : ({y.1} : Set V).encard < (2 : ℕ))
  rcases hy_pre ⟨a.1, fun h ↦ hay (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
      ⟨b.1, fun h ↦ hby (Subtype.ext (Set.mem_singleton_iff.mp h))⟩ with ⟨P⟩
  let f : G.induce ({y.1}ᶜ : Set V) →g G := ⟨Subtype.val, id⟩
  have hpS : ∀ z ∈ (P.map f).support, z ∉ ({y.1} : Set V) := fun z hz ↦ by
    rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨w, -, rfl⟩; exact w.2
  obtain ⟨q, hq⟩ := bypass_simplicial_walk hx (P.map f).length (P.map f) le_rfl a.2 b.2 hpS
  have hqU : ∀ z ∈ q.support, z ∈ U := fun z hz hzx ↦ (hq z hz).1 (Set.mem_singleton_iff.mp hzx)
  have hy_mem : y ∈ (q.induce U hqU).support := hall _
  rw [q.support_induce hqU, List.mem_attachWith] at hy_mem
  exact (hq y.1 hy_mem).2 (Set.mem_singleton y.1)
private lemma image_deltaHull_induce_subset {G : SimpleGraph V} {U : Set V} (S₀ : Set U) :
    Subtype.val '' deltaHull (G.induce U) S₀ ⊆ deltaHull G (Subtype.val '' S₀) := by
  let T : Set U := Subtype.val ⁻¹' deltaHull G (Subtype.val '' S₀)
  have hS₀T : S₀ ⊆ T := fun w hw ↦ subset_deltaHull G _ (Set.mem_image_of_mem Subtype.val hw)
  have hT_conv : IsDeltaConvex (G.induce U) T :=
    isDeltaConvex_iff_forall_triangle.mpr fun _ _ _ ha hb hab hac hbc ↦
      isDeltaConvex_iff_forall_triangle.mp (isDeltaConvex_deltaHull G _) ha hb hab hac hbc
  rintro _ ⟨z, hz, rfl⟩; exact deltaHull_minimal hS₀T hT_conv hz
private lemma isDeltaHullSet_pair_chordal_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] {H : SimpleGraph W}, Nat.card W = n →
      H.IsVertexConnected 2 → H.IsChordal → ∀ {u v : W}, H.Adj u v → IsDeltaHullSet H {u, v}
  | n, W, _, H, hn, h2, hH, u, v, hadj => by
    classical
    if htop : H = ⊤ then
      subst htop; rw [isDeltaHullSet_iff]; ext w; simp only [Set.mem_univ, iff_true]
      if hwu : w = u then rw [hwu]; exact subset_deltaHull _ _ (Set.mem_insert u {v})
      else if hwv : w = v then rw [hwv]; exact subset_deltaHull _ _ (Set.mem_insert_of_mem u rfl)
      else exact deltaInterval_subset_deltaHull _ _ (mem_deltaInterval_iff.mpr (Or.inr
        ⟨u, Set.mem_insert u {v}, v, Set.mem_insert_of_mem u rfl,
          hadj, Ne.symm hwu, Ne.symm hwv⟩))
    else
      have h4 : 4 ≤ Nat.card W := by
        by_contra hlt
        exact htop (eq_top_of_isVertexConnected_two_of_natCard_le_three h2 (by omega))
      obtain ⟨s₁, s₂, hs₁₂, hnadj, hsimp₁, hsimp₂⟩ :=
        hH.exists_two_not_adj_isSimplicial_of_ne_top htop
      obtain ⟨x, hx_simp, hxu, hxv⟩ : ∃ x : W, H.IsSimplicial x ∧ x ≠ u ∧ x ≠ v := by
        if hs₁ : s₁ ≠ u ∧ s₁ ≠ v then exact ⟨s₁, hsimp₁, hs₁.1, hs₁.2⟩
        else refine ⟨s₂, hsimp₂,
          fun h2u ↦ (not_and_or.mp hs₁).elim (fun h1u ↦ hs₁₂ ((not_not.mp h1u).trans h2u.symm))
            (fun h1v ↦ hnadj ((not_not.mp h1v) ▸ h2u ▸ hadj.symm)),
          fun h2v ↦ (not_and_or.mp hs₁).elim (fun h1u ↦ hnadj ((not_not.mp h1u) ▸ h2v ▸ hadj))
            (fun h1v ↦ hs₁₂ ((not_not.mp h1v).trans h2v.symm))⟩
      cases nonempty_fintype W; let U : Set W := {x}ᶜ
      have hcardU : Nat.card U = n - 1 := by
        rw [Nat.card_eq_fintype_card] at hn ⊢
        have hc : Fintype.card U = Fintype.card W - 1 := Fintype.card_compl_set ({x} : Set W)
        omega
      let u' : U := ⟨u, hxu.symm⟩; let v' : U := ⟨v, hxv.symm⟩
      have hIH := isDeltaHullSet_pair_chordal_aux (n - 1) hcardU
        (isVertexConnected_two_induce_compl_of_isSimplicial h2 h4 hx_simp)
        (hH.induce U) (u := u') (v := v') hadj
      have hU_sub : U ⊆ deltaHull H {u, v} := fun y hy ↦ by
        have himg : Subtype.val '' ({u', v'} : Set U) = ({u, v} : Set W) := by simp [u', v']
        rw [← himg]; apply image_deltaHull_induce_subset
        rw [isDeltaHullSet_iff.mp hIH]; exact ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩
      obtain ⟨p, q, hpq, hxp, hxq⟩ := exists_two_neighbors_of_isVertexConnected_two h2 x
      have hx_mem : x ∈ deltaHull H {u, v} :=
        isDeltaConvex_iff_forall_triangle.mp (isDeltaConvex_deltaHull H {u, v})
          (hU_sub (H.ne_of_adj hxp).symm) (hU_sub (H.ne_of_adj hxq).symm)
          (isSimplicial_iff.mp hx_simp hxp hxq hpq) hxp.symm hxq.symm
      rw [isDeltaHullSet_iff]; ext z; simp only [Set.mem_univ, iff_true]
      exact if hzx : z = x then hzx ▸ hx_mem else hU_sub hzx
termination_by n => n
decreasing_by omega

/-- In a finite `2`-connected chordal graph, every adjacent pair is a $\Delta$-hull set. -/
theorem isDeltaHullSet_pair_of_isVertexConnected_two_of_isChordal [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hG : G.IsChordal) {u v : V} (hadj : G.Adj u v) :
    IsDeltaHullSet G {u, v} :=
  isDeltaHullSet_pair_chordal_aux (Nat.card V) rfl h2 hG hadj

/-- **Adjacent-Pair Hull Theorem**: in any finite `2`-vertex-connected chordal or dually chordal
graph, every pair of adjacent vertices forms a $\Delta$-hull set. -/
theorem isDeltaHullSet_pair_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcd : G.IsChordal ∨ G.IsDuallyChordal) {u v : V}
    (hadj : G.Adj u v) : IsDeltaHullSet G {u, v} :=
  hcd.elim (fun h ↦ isDeltaHullSet_pair_of_isVertexConnected_two_of_isChordal h2 h hadj)
    (fun h ↦ isDeltaHullSet_pair_of_isVertexConnected_two_of_isDuallyChordal h2 h hadj)

/-- In a graph where every pair of adjacent vertices is a $\Delta$-hull set, every proper
$\Delta$-convex subset `S ≠ Set.univ` is an independent set. -/
theorem isIndepSet_of_isDeltaConvex_of_ne_univ {G : SimpleGraph V}
    (hhull : ∀ ⦃u v : V⦄, G.Adj u v → IsDeltaHullSet G {u, v})
    {S : Set V} (hS : IsDeltaConvex G S) (hne : S ≠ Set.univ) : G.IsIndepSet S := by
  intro u hu v hv _ hadj
  have hpair : ({u, v} : Set V) ⊆ S := fun z hz ↦
    (Set.mem_insert_iff.mp hz).elim (· ▸ hu) (fun hzv ↦ Set.mem_singleton_iff.mp hzv ▸ hv)
  have huniv : Set.univ ⊆ S := by
    rw [← isDeltaHullSet_iff.mp (hhull hadj), ← hS.deltaHull_eq]; exact deltaHull_mono hpair
  exact hne (Set.eq_univ_of_univ_subset huniv)

private lemma colorable_of_isDeltaConvexCover {G : SimpleGraph V}
    (hhull : ∀ ⦃u v : V⦄, G.Adj u v → IsDeltaHullSet G {u, v}) {p : ℕ} (hp : 2 ≤ p)
    {V_fam : Fin p → Set V} (hcov : IsDeltaConvexCover G p V_fam) : G.Colorable p := by
  classical
  rcases isDeltaConvexCover_iff.mp hcov with ⟨hconv, huniv, -⟩
  choose c hc using fun x : V ↦ Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
  exact ⟨Coloring.mk c fun {x y} hadj hxy ↦ isIndepSet_of_isDeltaConvex_of_ne_univ hhull
    (hconv (c x)) (hcov.ssubset_univ hp (c x)).ne (hc x) (hxy ▸ hc y) hadj.ne hadj⟩
private lemma two_le_natCard_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ Nat.card V := by
  have hadj : ∃ u v : V, G.Adj u v := by
    by_contra h; push Not at h; exact hG (by ext u v; simp [h u v])
  rcases hadj with ⟨u, v, huv⟩; exact @two_le_natCard_of_nontrivial V _ ⟨⟨u, v, huv.ne⟩⟩

/-- Adjacent-pair $\Delta$-hull sets give `(deltaCoverNum G : ℕ∞) = G.chromaticNumber`. -/
theorem deltaCoverNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥)
    (hhull : ∀ ⦃u v : V⦄, G.Adj u v → IsDeltaHullSet G {u, v}) :
    (deltaCoverNum G : ℕ∞) = G.chromaticNumber := by
  rcases exists_isDeltaConvexCover_deltaCoverNum G (two_le_natCard_of_ne_bot hG) with ⟨hp2, _, hc⟩
  exact le_antisymm (deltaCoverNum_le_chromaticNumber hG)
    (Colorable.chromaticNumber_le (colorable_of_isDeltaConvexCover hhull hp2 hc))

/-- Adjacent-pair $\Delta$-hull sets give `(deltaPartitionNum G : ℕ∞) = G.chromaticNumber`. -/
theorem deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥)
    (hhull : ∀ ⦃u v : V⦄, G.Adj u v → IsDeltaHullSet G {u, v}) :
    (deltaPartitionNum G : ℕ∞) = G.chromaticNumber := by
  refine le_antisymm (deltaPartitionNum_le_chromaticNumber hG) ?_
  rw [← deltaCoverNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet hG hhull]
  exact Nat.cast_le.mpr (deltaCoverNum_le_deltaPartitionNum G (two_le_natCard_of_ne_bot hG))

/-- Adjacent-pair $\Delta$-hull sets give `deltaCoverNum G = deltaPartitionNum G`. -/
theorem deltaCoverNum_eq_deltaPartitionNum_of_forall_adj_isDeltaHullSet [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥)
    (hhull : ∀ ⦃u v : V⦄, G.Adj u v → IsDeltaHullSet G {u, v}) :
    deltaCoverNum G = deltaPartitionNum G := by
  apply ENat.natCast_inj.mp
  rw [deltaCoverNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet hG hhull,
    deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet hG hhull]

private lemma ne_bot_of_isVertexConnected_two {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) :
    G ≠ ⊥ := fun hbot ↦ by
  have : Nontrivial V := by
    rw [← ENat.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 3) h2.add_one_le_card
  rcases exists_pair_ne V with ⟨u, v, huv⟩
  rcases (h2.connected (by decide)).preconnected u v with ⟨p⟩
  cases p with | nil => exact huv rfl | cons hadj _ => rw [hbot] at hadj; exact hadj

/-- **Repaired Chromatic Equality**: in any finite `2`-vertex-connected chordal or dually chordal
graph `G`, `(deltaCoverNum G : ℕ∞)` and `(deltaPartitionNum G : ℕ∞)` equal `G.chromaticNumber`. -/
theorem deltaCoverNum_eq_deltaPartitionNum_eq_chromaticNumber_of_isVertexConnected_two
    [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (hcd : G.IsChordal ∨ G.IsDuallyChordal) :
    (deltaCoverNum G : ℕ∞) = G.chromaticNumber ∧
      (deltaPartitionNum G : ℕ∞) = G.chromaticNumber :=
  have hnb := ne_bot_of_isVertexConnected_two h2
  have hhull := fun _ _ hadj ↦ isDeltaHullSet_pair_of_isVertexConnected_two h2 hcd hadj
  ⟨deltaCoverNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet hnb hhull,
   deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet hnb hhull⟩

private lemma three_le_chromaticNumber_of_triangle {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : 3 ≤ G.chromaticNumber := by
  refine le_chromaticNumber_iff_colorable.mpr fun m ⟨c⟩ ↦ ?_
  let f : Fin 3 → Fin m := fun | 0 => c x | 1 => c y | 2 => c z
  have hinj : Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact False.elim (c.valid hxy hij) | exact False.elim (c.valid hxy hij.symm)
      | exact False.elim (c.valid hxz hij) | exact False.elim (c.valid hxz hij.symm)
      | exact False.elim (c.valid hyz hij) | exact False.elim (c.valid hyz hij.symm)
  simpa using Fintype.card_le_of_injective f hinj

/-- Counterexample on `SimpleGraph.pawGraph` when `2`-connectivity is omitted (Corollary 9,
`partition.tex`, lines 413–415): `pawGraph` is connected of order `4 ≥ 3`, chordal, and dually
chordal with `deltaCoverNum = deltaPartitionNum = 2 < 3 = χ`. -/
theorem pawGraph_corollary_nine_counterexample :
    pawGraph.Connected ∧ pawGraph.IsChordal ∧ pawGraph.IsDuallyChordal ∧
      deltaCoverNum pawGraph = 2 ∧ deltaPartitionNum pawGraph = 2 ∧
      pawGraph.chromaticNumber = 3 ∧
      (deltaCoverNum pawGraph : ℕ∞) ≠ pawGraph.chromaticNumber ∧
      (deltaPartitionNum pawGraph : ℕ∞) ≠ pawGraph.chromaticNumber := by
  have hchord : pawGraph.IsChordal := isChordal_iff_exists_isPerfectElimination.mpr
    ⟨(finCongr (Fintype.card_fin 4)).trans (Equiv.swap (0 : Fin 4) 3), by
      rw [isPerfectElimination_iff]; intro i j k hij hik hjk h1 h2
      revert i j k hij hik hjk h1 h2; decide⟩
  have huniv : pawGraph.IsUniversal (2 : Fin 4) := by intro w hw; revert w hw; decide
  have hext : IsDeltaExtreme pawGraph 3 := isDeltaExtreme_iff_not_mem_triangle.mpr (by decide)
  have hcov := deltaCoverNum_eq_two_of_isDeltaExtreme hext
  have hpart := deltaPartitionNum_eq_two_of_isDeltaExtreme hext
  have hchi : pawGraph.chromaticNumber = 3 := le_antisymm
    (Colorable.chromaticNumber_le ⟨Coloring.mk ![0, 1, 2, 0] (by decide)⟩)
    (three_le_chromaticNumber_of_triangle (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide))
  exact ⟨isTree_pawSpanningTree.connected.mono pawSpanningTree_le_pawGraph, hchord,
    huniv.isDuallyChordal, hcov, hpart, hchi, by rw [hcov, hchi]; decide,
    by rw [hpart, hchi]; decide⟩

/-- `pathGraph 3` is a connected block graph. -/
theorem isBlockGraph_pathGraph_three : IsBlockGraph (pathGraph 3) := by
  refine ⟨connected_pathGraph.mpr (by decide), fun B hB u hu v hv huv ↦ ?_⟩
  by_contra hnadj
  have h02 : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  have ⟨h0B, h2B⟩ : (0 : Fin 3) ∈ B ∧ (2 : Fin 3) ∈ B := by
    rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  rcases hB.connected.preconnected ⟨0, h0B⟩ ⟨2, h2B⟩ with ⟨p⟩
  have h1B : (1 : Fin 3) ∈ B := by
    cases p with
    | @cons _ y _ hadj _ =>
      have hy : y.1 = 1 := by
        rcases y with ⟨y, hyB⟩
        fin_cases y <;> simp_all [pathGraph_adj]
      exact hy ▸ y.2
  refine hB.not_isCutVertex ⟨1, h1B⟩ (isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨⟨0, h0B⟩, ⟨2, h2B⟩, by simp, by simp, hB.connected.preconnected _ _, fun q ↦ ?_⟩)
  cases q with
  | @cons _ y _ hadj rest =>
    have hy : y = ⟨1, h1B⟩ := Subtype.ext <| by
      rcases y with ⟨y, _⟩; fin_cases y <;> simp_all [pathGraph_adj]
    exact hy ▸ List.mem_cons_of_mem _ rest.start_mem_support

/-- Non-complete block-graph witness on `pathGraph 3`. -/
theorem pathGraph_three_witness :
    IsBlockGraph (pathGraph 3) ∧ pathGraph 3 ≠ ⊤ ∧ deltaCoverNum (pathGraph 3) = 2 ∧
      deltaPartitionNum (pathGraph 3) = 2 ∧ minBlockOrder (pathGraph 3) = 2 := by
  have hne : pathGraph 3 ≠ ⊤ := fun h ↦ absurd (by rw [h]; decide : (pathGraph 3).Adj 0 2)
    (by decide)
  have hpart := deltaPartitionNum_eq_two_of_isDeltaExtreme (G := pathGraph 3) (v := 0)
    (isDeltaExtreme_iff_not_mem_triangle.mpr (by decide))
  have hmin := (deltaPartitionNum_eq_minBlockOrder isBlockGraph_pathGraph_three
    two_le_natCard_of_nontrivial).symm.trans hpart
  exact ⟨isBlockGraph_pathGraph_three, hne,
    deltaCoverNum_eq_two_of_isBlockGraph_ne_top isBlockGraph_pathGraph_three hne, hpart, hmin⟩

private lemma notMem_of_encard_lt_two {s : Set V} (hs : s.encard < (2 : ℕ)) {u v : V}
    (huv : u ≠ v) (hu : u ∈ s) : v ∉ s := fun hv ↦ by
  have hsub : ({u, v} : Set V) ⊆ s := fun z hz ↦
    (Set.mem_insert_iff.mp hz).elim (· ▸ hu) (fun hzv ↦ Set.mem_singleton_iff.mp hzv ▸ hv)
  have hle := Set.encard_mono hsub; rw [Set.encard_pair huv] at hle; exact not_lt_of_ge hle hs
private lemma preconnected_induce_compl_of_isUniversal {G : SimpleGraph V} {s : Set V} {u : V}
    (hus : u ∉ s) (hu : G.IsUniversal u) : (G.induce sᶜ).Preconnected := fun a b ↦ by
  classical
  have hr (v : (sᶜ : Set V)) : (G.induce sᶜ).Reachable v ⟨u, hus⟩ :=
    if hv : v.1 = u then (Subtype.ext hv : v = ⟨u, hus⟩) ▸ Reachable.refl _
    else Adj.reachable (G := G.induce sᶜ) (hu (Ne.symm hv)).symm
  exact (hr a).trans (hr b).symm

/-- `diamondGraph` witnesses a `2`-vertex-connected non-complete chordal graph with
`deltaCoverNum = deltaPartitionNum = 3`. -/
theorem diamondGraph_witness :
    diamondGraph.IsVertexConnected 2 ∧ diamondGraph.IsChordal ∧ diamondGraph ≠ ⊤ ∧
      deltaCoverNum diamondGraph = 3 ∧ deltaPartitionNum diamondGraph = 3 := by
  have hu1 : diamondGraph.IsUniversal 1 := by intro w hw; revert w hw; decide
  have hu2 : diamondGraph.IsUniversal 2 := by intro w hw; revert w hw; decide
  have h2 : diamondGraph.IsVertexConnected 2 := by
    classical
    rw [isVertexConnected_iff]
    refine ⟨by rw [show ENat.card (Fin 4) = 4 by simp]; decide, fun s hs ↦ ?_⟩
    exact if h1 : (1 : Fin 4) ∉ s then preconnected_induce_compl_of_isUniversal h1 hu1
      else preconnected_induce_compl_of_isUniversal
        (notMem_of_encard_lt_two hs (by decide) (not_not.mp h1)) hu2
  have heq := deltaCoverNum_eq_deltaPartitionNum_eq_chromaticNumber_of_isVertexConnected_two h2
    (Or.inl isChordal_diamondGraph)
  rw [chromaticNumber_diamondGraph] at heq
  exact ⟨h2, isChordal_diamondGraph, diamondGraph_ne_top,
    by exact_mod_cast heq.1, by exact_mod_cast heq.2⟩

/-- `wheelGraph 4` witnesses a `2`-vertex-connected dually chordal graph that is not chordal and
satisfies the repaired chromatic equality. -/
theorem wheelGraph_four_witness :
    (wheelGraph 4).IsVertexConnected 2 ∧ (wheelGraph 4).IsDuallyChordal ∧
      ¬ (wheelGraph 4).IsChordal ∧
      (deltaCoverNum (wheelGraph 4) : ℕ∞) = (wheelGraph 4).chromaticNumber ∧
      (deltaPartitionNum (wheelGraph 4) : ℕ∞) = (wheelGraph 4).chromaticNumber := by
  have hc4 (i : Fin 4) : (cycleGraph 4).Reachable 0 i := by
    fin_cases i <;> [rfl; exact Adj.reachable (by decide); skip; exact Adj.reachable (by decide)]
    exact (Adj.reachable (by decide : (cycleGraph 4).Adj 0 1)).trans (Adj.reachable (by decide))
  have hnone_univ : (wheelGraph 4).IsUniversal none
    | none, h => False.elim (h rfl) | some i, _ => wheelGraph_adj_none_some 4 i
  have h2 : (wheelGraph 4).IsVertexConnected 2 := by
    classical
    rw [isVertexConnected_iff]
    refine ⟨by rw [show ENat.card (Option (Fin 4)) = 5 by simp]; decide, fun s hs ↦ ?_⟩
    if hnone : (none : Option (Fin 4)) ∉ s then
      exact preconnected_induce_compl_of_isUniversal hnone hnone_univ
    else
      push Not at hnone; rintro ⟨none | i, ha⟩ ⟨none | j, hb⟩
      · exact False.elim (ha hnone)
      · exact False.elim (ha hnone)
      · exact False.elim (hb hnone)
      · let g : cycleGraph 4 →g (wheelGraph 4).induce sᶜ :=
          ⟨fun k ↦ ⟨some k, notMem_of_encard_lt_two hs (by simp) hnone⟩,
           (Embedding.wheelGraphRim 4).map_adj_iff.mpr⟩
        exact ((hc4 i).symm.trans (hc4 j)).map g
  have heq := deltaCoverNum_eq_deltaPartitionNum_eq_chromaticNumber_of_isVertexConnected_two h2
    (Or.inr (isDuallyChordal_wheelGraph 4))
  exact ⟨h2, isDuallyChordal_wheelGraph 4, not_isChordal_wheelGraph_four, heq.1, heq.2⟩

end Papers.arxiv_2501_16960
