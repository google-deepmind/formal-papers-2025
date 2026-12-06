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

public import Papers.arxiv_2506_21281.GridHamForwardPaths
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Forward-Soundness Local Vertex Cycles, Pure-Literal Adjustment, and Detour Assembly

This module constructs the per-vertex local cycles `localC φ σ v` from a satisfying assignment `σ`
of `(toConnectedPlanarThreeSAT φ).formula`, proves that every local detour satisfies its endpoint,
duplication, and adjacency invariants in the phantom-slot-augmented graph `adjAt φ []`
(`detourOf_ok`), and classifies detour interiors (`detourOf_interior_iff`).

## Main definitions

* `Papers.arxiv_2506_21281.effVal`, `Papers.arxiv_2506_21281.chosenEdge`: pure-literal-adjusted
  variable truth values and per-clause satisfied incident edge witness.
* `Papers.arxiv_2506_21281.edgeAt`, `Papers.arxiv_2506_21281.coreDetourAt`: unique incident-edge
  lookup on cardinal sides and core-mode detour lookup.
* `Papers.arxiv_2506_21281.treeSlotU`, `Papers.arxiv_2506_21281.treeSlotC`,
  `Papers.arxiv_2506_21281.treeRail1`, `Papers.arxiv_2506_21281.treeRail2`,
  `Papers.arxiv_2506_21281.adjAt`: tree-edge splice slots, rails, and stage adjacency.
* `Papers.arxiv_2506_21281.detourOf`, `Papers.arxiv_2506_21281.localC`: per-slot forward detours
  and local vertex macrocell cycles.

## Main results

* `Papers.arxiv_2506_21281.chosenEdge_spec`: every clause receives a satisfied incident edge.
* `Papers.arxiv_2506_21281.edgeAt_eq_some_iff`, `Papers.arxiv_2506_21281.coreDetourAt_ok`:
  exact specifications of `edgeAt` and `coreDetourAt`.
* `Papers.arxiv_2506_21281.detourOf_ok`, `Papers.arxiv_2506_21281.detourOf_interior_iff`:
  verified local detour invariants and complete interior classification.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

private theorem mem_zipIdx_getElem' {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    (l[i]'hi, i) ∈ l.zipIdx := by
  have hg : l.zipIdx[i]'(by simp [hi]) = (l[i]'hi, i) := by simp
  rw [← hg]; exact List.getElem_mem _

/-- Vertex drawing positions of distinct graph vertices are distinct. -/
theorem drawingPos_inj (φ : CNF ℕ) {v1 v2 : ℕ}
    (hv1 : v1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (h : Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v1 =
      Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v2) : v1 = v2 :=
  (List.nodup_map_iff_inj_on (show (SAT.incidenceGraph
    (toConnectedPlanarThreeSAT φ).formula).vertices.Nodup from List.nodup_range)).mp
    (compiled_cells_disjoint φ).1 v1 hv1 v2 hv2 h

/-- No vertex of a compiled route rail (`y ∈ routeLanes`) lies inside any vertex macrocell. -/
theorem routeRailPath_ne_vertex (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {y : ℤ} (hy : y ∈ routeLanes ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1)
    {x : ℤ × ℤ} (hx : x ∈ routeRailPath rt y)
    {w : ℕ} (hw : w ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {q : ℤ × ℤ} (hq : inCell q = true) :
    x ≠ shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing w) q := by
  intro hEq
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  have hpri := compiledRoute_props φ i hi; dsimp only at hpri; rw [hrt] at hpri
  obtain ⟨t, ht, p, hp, rfl⟩ := mem_routeRailPath_iff.mp hx
  obtain ⟨k', hk', rfl, hmi, hne'⟩ :=
    route_triple_info hpri.2.2.2.2.2.2.1 hpri.2.2.2.2.2.2.2.2.2.2.1 ht
  have hpin := (routeTile_ok _ _ _ hne').2.1 p (List.mem_flatMap.mpr ⟨y, hy, hp⟩)
  exact (hdisj.2 i hi _ (by rw [hrt]; exact hmi)).1 w hw (shiftCell_inj hpin hq hEq).1

/-- Route rail vertices of distinct compiled edges `i1 ≠ i2` are disjoint. -/
theorem routeRailPath_disj_edges (φ : CNF ℕ) {i1 i2 : ℕ}
    (hi1 : i1 < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi2 : i2 < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hne : i1 ≠ i2) {rt1 rt2 : List (ℤ × ℤ)}
    (hrt1 : ((compiledEdges φ)[i1]'(by rwa [compiledEdges_length])).2.2.2 = rt1)
    (hrt2 : ((compiledEdges φ)[i2]'(by rwa [compiledEdges_length])).2.2.2 = rt2)
    {y1 y2 : ℤ}
    (hy1 : y1 ∈ routeLanes ((compiledEdges φ)[i1]'(by rwa [compiledEdges_length])).2.2.1)
    (hy2 : y2 ∈ routeLanes ((compiledEdges φ)[i2]'(by rwa [compiledEdges_length])).2.2.1)
    {x : ℤ × ℤ} (hx1 : x ∈ routeRailPath rt1 y1) (hx2 : x ∈ routeRailPath rt2 y2) : False := by
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  have hpr1 := compiledRoute_props φ i1 hi1; dsimp only at hpr1; rw [hrt1] at hpr1
  have hpr2 := compiledRoute_props φ i2 hi2; dsimp only at hpr2; rw [hrt2] at hpr2
  obtain ⟨t1, ht1, p1, hp1, rfl⟩ := mem_routeRailPath_iff.mp hx1
  obtain ⟨t2, ht2, p2, hp2, hEq⟩ := mem_routeRailPath_iff.mp hx2
  obtain ⟨k1, hk1, rfl, hmi1, hne1⟩ :=
    route_triple_info hpr1.2.2.2.2.2.2.1 hpr1.2.2.2.2.2.2.2.2.2.2.1 ht1
  obtain ⟨k2, hk2, rfl, hmi2, hne2⟩ :=
    route_triple_info hpr2.2.2.2.2.2.2.1 hpr2.2.2.2.2.2.2.2.2.2.2.1 ht2
  have hp1in := (routeTile_ok _ _ _ hne1).2.1 p1 (List.mem_flatMap.mpr ⟨y1, hy1, hp1⟩)
  have hp2in := (routeTile_ok _ _ _ hne2).2.1 p2 (List.mem_flatMap.mpr ⟨y2, hy2, hp2⟩)
  have hc_eq := (shiftCell_inj hp2in hp1in hEq).1
  dsimp only at hc_eq
  exact (hdisj.2 i1 hi1 _ (by rw [hrt1]; exact hmi1)).2 i2 hi2 hne
    (by rw [hrt2, ← hc_eq]; exact hmi2)

/-- Proof-irrelevance cast for `List.getElem` on any list. -/
theorem getElem_irrel' {α : Type*} (l : List α) (n : ℕ) (h1 h2 : n < l.length) :
    l[n]'h1 = l[n]'h2 := rfl

/-- Proof-irrelevance cast for the route field of `(compiledEdges φ)[i]`. -/
theorem cRoute_irrel {φ : CNF ℕ} {i : ℕ} {h1 h2 : i < (compiledEdges φ).length}
    {rt : List (ℤ × ℤ)} (h : ((compiledEdges φ)[i]'h1).2.2.2 = rt) :
    ((compiledEdges φ)[i]'h2).2.2.2 = rt := h

/-- No vertex of an E-corridor rail (`y ∈ {15, 16}`) lies inside any vertex macrocell. -/
theorem routeRailPath_ne_v_1516 (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)} {hi' : i < (compiledEdges φ).length}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {y : ℤ} (hy : y = 15 ∨ y = 16)
    {x : ℤ × ℤ} (hx : x ∈ routeRailPath rt y)
    {w : ℕ} (hw : w ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {q : ℤ × ℤ} (hq : inCell q = true) :
    x ≠ shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing w) q :=
  routeRailPath_ne_vertex φ hi (cRoute_irrel hrt)
    (by rcases hy with rfl | rfl <;>
      cases ((compiledEdges φ)[i]'(by rw [compiledEdges_length]; exact hi)).2.2.1 <;> decide)
    hx hw hq

private theorem mem_pathEdges_of_getElem'' (l : List (ℤ × ℤ)) (i : ℕ)
    (hi : i + 1 < l.length) : (l[i]'(by omega), l[i + 1]'hi) ∈ pathEdges l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih j (by simpa using hi))

/-! ### Section 1: Pure-Literal Adjustment `effVal` and Clause Witness `chosenEdge` -/

/-- Effective truth value for variable vertex `u`: on pure variables (`CoreKind.pureVar`), set to
the unique polarity of all incident literals; on mixed variables, keep `σ (distinctVars[u])`. -/
@[expose] def effVal (φ : CNF ℕ) (σ : ℕ → Bool) (u : ℕ) : Bool :=
  let ψ := (toConnectedPlanarThreeSAT φ).formula
  let act := vertexActSide (compiledEdges φ) true u
  let pol := vertexPolSide (compiledEdges φ) true u
  if (chooseCore true act pol).1 == .pureVar then
    pol ((([0, 1, 2, 3] : List (Fin 4)).filter act).headD 0)
  else
    σ (ψ.distinctVars.getD u 0)

/-- On any pure variable vertex `u`, `effVal φ σ u` agrees with the polarity of every incident
compiled edge `i`. -/
theorem effVal_eq_of_pureVar (φ : CNF ℕ) (σ : ℕ → Bool) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hpure : (chooseCore true
      (vertexActSide (compiledEdges φ) true
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1)
      (vertexPolSide (compiledEdges φ) true
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1)).1 = .pureVar) :
    effVal φ σ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 =
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1 := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  have hvs := edge_varSide_ok φ hi rfl; dsimp only at hvs
  set ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
  set act := vertexActSide (compiledEdges φ) true ed.1.1
  set pol := vertexPolSide (compiledEdges φ) true ed.1.1
  have he_mem : ed.1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges := by
    rw [hpr.1]; exact List.getElem_mem hi
  have hu_mem : ed.1.1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices :=
    (hd.endpointsDeclared _ he_mem).1
  have hb := vertexActSide_bounds φ hu_mem; dsimp only at hb
  rw [hvs.1] at hb
  have hcc := chooseCore_ok true act pol hb.1 hb.2.1
  rcases hkr : chooseCore true act pol with ⟨k, r⟩
  rw [hkr] at hcc hpure; dsimp only at hcc hpure
  have hlen : 1 ≤ (([0, 1, 2, 3] : List (Fin 4)).filter act).length := hb.1
  have hs0_act : act ((([0, 1, 2, 3] : List (Fin 4)).filter act).headD 0) = true := by
    cases hl : (([0, 1, 2, 3] : List (Fin 4)).filter act) with
    | nil => rw [hl] at hlen; simp at hlen
    | cons a t =>
      exact (List.mem_filter.mp (hl ▸ List.mem_cons_self : a ∈ [0, 1, 2, 3].filter act)).2
  unfold effVal; dsimp only
  change (if (chooseCore true act pol).1 == .pureVar then
    pol ((([0, 1, 2, 3] : List (Fin 4)).filter act).headD 0) else _) = ed.2.1
  rw [hkr, hpure]; simp only [beq_self_eq_true, ↓reduceIte]
  exact (hcc.2.1 hpure _ _ hs0_act hvs.2.2.1).trans hvs.2.2.2.2

/-- If `σ` satisfies `(toConnectedPlanarThreeSAT φ).formula`, then every clause vertex `vC` has
an incident compiled edge `i` satisfied by `effVal φ σ`. -/
theorem exists_sat_edge_for_clause (φ : CNF ℕ) {σ : ℕ → Bool}
    (hsat : (toConnectedPlanarThreeSAT φ).formula.eval σ = true)
    {vC : ℕ} (hvC : vC ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hge : (toConnectedPlanarThreeSAT φ).formula.distinctVars.length ≤ vC) :
    ∃ (i : ℕ)
      (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length),
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 = vC ∧
      effVal φ σ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 =
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1 := by
  set ψ := (toConnectedPlanarThreeSAT φ).formula
  set G := SAT.incidenceGraph ψ
  have hvC_lt : vC < ψ.distinctVars.length + ψ.length := by
    simpa only [G, SAT.incidenceGraph, List.mem_range] using hvC
  set ci := vC - ψ.distinctVars.length
  have hci : ci < ψ.length := by omega
  have hcl_eval : (ψ[ci]'hci).eval σ = true := by
    simp only [CNF.eval, List.all_eq_true] at hsat
    exact hsat _ (List.getElem_mem hci)
  simp only [Clause.eval, List.any_eq_true] at hcl_eval
  rcases hcl_eval with ⟨l, hl_mem, hl_eval⟩
  obtain ⟨pos, hpos, hget_l⟩ := List.getElem_of_mem hl_mem
  have ho_mem : (⟨ci, pos, l⟩ : Occurrence ℕ) ∈ Cslib.Logic.PL.occurrences ψ :=
    Cslib.Logic.PL.mem_occurrences.mpr ⟨hci, hpos, hget_l.symm⟩
  obtain ⟨i, hi_occ, hget_o⟩ := List.getElem_of_mem ho_mem
  have hi : i < G.edges.length := by
    simpa only [G, SAT.incidenceGraph, List.length_map] using hi_occ
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  have hged : G.edges[i]'hi = (ψ.distinctVars.idxOf l.1, ψ.distinctVars.length + ci) := by
    simp only [G, SAT.incidenceGraph, List.getElem_map, hget_o]
  have hed1 := hpr.1.trans hged
  have hed11 : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 =
      ψ.distinctVars.idxOf l.1 := congrArg Prod.fst hed1
  have hed12 : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 = vC := by
    have := congrArg Prod.snd hed1; dsimp only at this; omega
  have hed21 : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1 = l.2 := by
    have h0 := hpr.2.2.2.2.1
    rw [show (Cslib.Logic.PL.occurrences ψ)[i]'(by simpa only [SAT.incidenceGraph,
      List.length_map] using hi_occ) = (Cslib.Logic.PL.occurrences ψ)[i]'hi_occ from rfl,
      hget_o] at h0
    exact h0
  refine ⟨i, hi, hed12, ?_⟩
  by_cases hpure : (chooseCore true
      (vertexActSide (compiledEdges φ) true
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1)
      (vertexPolSide (compiledEdges φ) true
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1)).1 = .pureVar
  · exact effVal_eq_of_pureVar φ σ hi hpure
  · unfold effVal; dsimp only
    rw [beq_false_of_ne hpure]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx_lt : ψ.distinctVars.idxOf l.1 < ψ.distinctVars.length :=
      List.idxOf_lt_length_of_mem
        (CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho_mem))
    have hgetD : ψ.distinctVars.getD
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 0 = l.1 := by
      rw [hed11, List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_idxOf hidx_lt
    rw [hgetD, hed21]; simp only [Literal.eval] at hl_eval
    cases hl2 : l.2 <;> simp_all

/-- Noncomputable witness picking one satisfied incident compiled edge `i` for each clause vertex
`vC`. -/
noncomputable def chosenEdge (φ : CNF ℕ) (σ : ℕ → Bool) (vC : ℕ) : ℕ :=
  let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
  if h : ∃ (i : ℕ) (hi : i < G.edges.length),
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 = vC ∧
      effVal φ σ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 =
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1 then
    Classical.choose h
  else 0

/-- Specification of `chosenEdge`: for every clause vertex `vC`, `chosenEdge φ σ vC` is an
incident compiled edge satisfied by `effVal φ σ`. -/
theorem chosenEdge_spec (φ : CNF ℕ) {σ : ℕ → Bool}
    (hsat : (toConnectedPlanarThreeSAT φ).formula.eval σ = true)
    {vC : ℕ} (hvC : vC ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hge : (toConnectedPlanarThreeSAT φ).formula.distinctVars.length ≤ vC) :
    ∃ hi : chosenEdge φ σ vC <
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length,
      ((compiledEdges φ)[chosenEdge φ σ vC]'(by rwa [compiledEdges_length])).1.2 = vC ∧
      effVal φ σ ((compiledEdges φ)[chosenEdge φ σ vC]'(by rwa [compiledEdges_length])).1.1 =
        ((compiledEdges φ)[chosenEdge φ σ vC]'(by rwa [compiledEdges_length])).2.1 := by
  have hex := exists_sat_edge_for_clause φ hsat hvC hge
  have heq : chosenEdge φ σ vC = Classical.choose hex := by
    unfold chosenEdge; dsimp only; exact dite_eq_left_of_eq_true (eq_true hex)
  have ⟨hi, h1, h2⟩ := Classical.choose_spec hex
  have hget : (compiledEdges φ)[chosenEdge φ σ vC]'(by rw [compiledEdges_length, heq]; exact hi) =
      (compiledEdges φ)[Classical.choose hex]'(by rwa [compiledEdges_length]) := by
    revert heq; generalize chosenEdge φ σ vC = k; rintro rfl; rfl
  exact ⟨by rw [heq]; exact hi, by rw [hget]; exact h1, by rw [hget]; exact h2⟩

/-! ### Section 2: Incident-Edge Lookup, Core-Detour Lookup, Tree Slots, and `adjAt` -/

/-- Look up the unique compiled edge index `i` incident to vertex `v` (`isVar`) on side `s`. -/
@[expose] def edgeAt (φ : CNF ℕ) (isVar : Bool) (v : ℕ) (s : Fin 4) : Option ℕ :=
  ((compiledEdges φ).zipIdx.find? fun p => edgeAtSide isVar v s p.1).map Prod.snd

private theorem find?_ne_none_of_mem {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = true) : l.find? p ≠ none :=
  fun h => absurd hp (List.find?_eq_none.mp h a ha)

private theorem find?_zipIdx_eq_some {α : Type*} {l : List α} {p : α → Bool} {e : α} {j : ℕ}
    (hfind : l.zipIdx.find? (fun q => p q.1) = some (e, j)) :
    ∃ hj : j < l.length, p (l[j]'hj) = true := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
  have hsat := List.find?_some hfind
  rw [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hget
  obtain ⟨he_eq, hj_eq⟩ := Prod.mk.inj hget
  simp only [Nat.zero_add] at hj_eq; subst hj_eq
  exact ⟨hk, by rw [he_eq]; exact hsat⟩

/-- `edgeAt` returns `some i` iff `i < G.edges.length` and compiled edge `i` exits `(v, s)`. -/
theorem edgeAt_eq_some_iff (φ : CNF ℕ) {v : ℕ} {s : Fin 4} {i : ℕ} :
    edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s = some i ↔
      ∃ hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length,
        edgeAtSide (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  unfold edgeAt
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨e, j⟩, hfind, rfl⟩
    obtain ⟨hj, hsat⟩ := find?_zipIdx_eq_some hfind
    exact ⟨by rwa [compiledEdges_length] at hj, hsat⟩
  · rintro ⟨hi, hside⟩
    have hi' : i < (compiledEdges φ).length := by rwa [compiledEdges_length]
    have hne_none : ((compiledEdges φ).zipIdx.find? fun p => edgeAtSide isVar v s p.1) ≠ none :=
      find?_ne_none_of_mem (mem_zipIdx_getElem' (compiledEdges φ) hi') hside
    rcases Option.ne_none_iff_exists'.mp hne_none with ⟨⟨e, j⟩, hfind⟩
    obtain ⟨hj, hsat⟩ := find?_zipIdx_eq_some hfind
    have hjG : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
      rwa [compiledEdges_length] at hj
    have hji : j = i := compiled_exit_sides_distinct φ hjG hi hsat hside
    subst hji; rw [hfind]; rfl

/-- `edgeAt` returns `none` iff side `s` of vertex `v` is inactive. -/
theorem edgeAt_eq_none_iff (φ : CNF ℕ) {v : ℕ} {s : Fin 4} :
    edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s = none ↔
      vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s = false := by
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  cases h : edgeAt φ isVar v s with
  | none =>
    simp only [true_iff]
    cases ha : vertexActSide (compiledEdges φ) isVar v s with
    | false => rfl
    | true =>
      obtain ⟨i, ⟨hi, hside⟩, _⟩ := existsUnique_edge_of_actSide φ ha
      have hs := (edgeAt_eq_some_iff φ).mpr ⟨hi, hside⟩
      rw [h] at hs; cases hs
  | some i =>
    simp only [reduceCtorEq, false_iff]
    obtain ⟨hi, hside⟩ := (edgeAt_eq_some_iff φ).mp h
    have ha : vertexActSide (compiledEdges φ) isVar v s = true :=
      List.any_eq_true.mpr ⟨_, List.getElem_mem (by rwa [compiledEdges_length]), hside⟩
    rw [ha]; exact Bool.noConfusion

/-- Look up the core-mode detour path for canonical side `cs` in `coreModeDetours k m`. -/
@[expose] def coreDetourAt (k : CoreKind) (m : Fin 3) (cs : Fin 4) : List (ℤ × ℤ) :=
  match (coreModeDetours k m).find? fun d => d.1 == cs with
  | some d => d.2
  | none => []

/-- Verified properties of `coreDetourAt k m cs` whenever `cs` appears in `coreModeDetours k m`. -/
theorem coreDetourAt_ok (k : CoreKind) (m : Fin 3) {cs : Fin 4}
    (hcs : cs ∈ (coreModeDetours k m).map Prod.fst) :
    let (y0, y1) : ℤ × ℤ := if k.isVar then (15, 16) else (7, 8)
    let D := coreDetourAt k m cs
    (cs, D) ∈ coreModeDetours k m ∧
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (rotCell cs (18, y0)) ∧
    D.getLast? = some (rotCell cs (18, y1)) ∧
    (∀ e ∈ pathEdges D, hasUndirEdge (coreEdges k) e.1 e.2 = true) ∧
    (∀ p ∈ D.tail.dropLast, p ∈ coreVerts k ∧ inCoreBox p = true ∧ p ∉ ringVerts) := by
  have hok := coreModeDetours_ok k m; dsimp only at hok ⊢
  rcases List.mem_map.mp hcs with ⟨d0, hd0, rfl⟩
  have hne_none : ((coreModeDetours k m).find? fun d => d.1 == d0.1) ≠ none :=
    find?_ne_none_of_mem hd0 (beq_self_eq_true d0.1)
  rcases Option.ne_none_iff_exists'.mp hne_none with ⟨d, hfind⟩
  have hd_mem := List.mem_of_find?_eq_some hfind
  have hd_sat := List.find?_some hfind
  have hd_eq : d.1 = d0.1 := beq_iff_eq.mp hd_sat
  have hD_eq : coreDetourAt k m d0.1 = d.2 := by unfold coreDetourAt; rw [hfind]
  have hd_props := hok.2.1 d hd_mem
  have hlen2 : 2 ≤ d.2.length := by
    cases hl : d.2 with
    | nil => rw [hl] at hd_props; simp at hd_props
    | cons a t => cases t with
      | nil =>
        rw [hl] at hd_props
        have h3 := rotCell_inj d.1 ((Option.some.inj hd_props.2.2.1).symm.trans
          (Option.some.inj hd_props.2.2.2.1))
        cases hk : k.isVar <;> simp [hk] at h3
      | cons _ _ => simp
  refine ⟨by rw [hD_eq, ← hd_eq]; exact hd_mem, by rw [hD_eq]; exact hd_props.1,
    by rw [hD_eq]; exact hlen2, by rw [hD_eq, ← hd_eq]; exact hd_props.2.2.1,
    by rw [hD_eq, ← hd_eq]; exact hd_props.2.2.2.1, by rw [hD_eq]; exact hd_props.2.2.2.2, ?_⟩
  intro p hp; rw [hD_eq] at hp
  have hpin : p ∈ coreVerts k := (hok.2.2.2 p).mp (List.mem_flatMap.mpr ⟨d, hd_mem, hp⟩)
  have hbox : inCoreBox p = true := (core_ok k).2.1 p hpin
  exact ⟨hpin, hbox, fun hr => by
    have hf := List.all_eq_true.mp (by decide : ringVerts.all (fun q => !inCoreBox q) = true) p hr
    simp [hbox] at hf⟩

/-- Distinct canonical sides in `coreModeDetours k m` have disjoint detour interiors. -/
theorem coreDetourAt_disj (k : CoreKind) (m : Fin 3) {cs1 cs2 : Fin 4}
    (h1 : cs1 ∈ (coreModeDetours k m).map Prod.fst)
    (h2 : cs2 ∈ (coreModeDetours k m).map Prod.fst) (hne : cs1 ≠ cs2) :
    ∀ p ∈ (coreDetourAt k m cs1).tail.dropLast, p ∉ (coreDetourAt k m cs2).tail.dropLast := by
  have hok := coreModeDetours_ok k m; dsimp only at hok
  obtain ⟨a, ha, hga⟩ := List.getElem_of_mem (coreDetourAt_ok k m h1).1
  obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem (coreDetourAt_ok k m h2).1
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hok.2.2.1).2
  intro p hp1 hp2
  have hp1' : p ∈ ((coreModeDetours k m)[a]'ha).2.tail.dropLast := by rw [hga]; exact hp1
  have hp2' : p ∈ ((coreModeDetours k m)[b]'hb).2.tail.dropLast := by rw [hgb]; exact hp2
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · exact hpw a b ha hb hlt hp1' hp2'
  · exact hne (congrArg Prod.fst (hga.symm.trans hgb))
  · exact hpw b a hb ha hgt hp2' hp1'

/-- Variable-end tree-slot endpoint pair `(ptU (18, 7), ptU (18, 8))` of compiled edge `j`. -/
@[expose] def treeSlotU (φ : CNF ℕ) (j : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let inst := toConnectedPlanarThreeSAT φ
  let ed := (compiledEdges φ).getD j ((0, 0), (false, false, []))
  let posU := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing ed.1.1
  let sU := unitStepDir (ed.2.2.2.getD 0 (0, 0)) (ed.2.2.2.getD 1 (0, 0))
  (shiftCell posU (rotCell sU (18, 7)), shiftCell posU (rotCell sU (18, 8)))

/-- Formula for `treeSlotU φ j` when `j < (compiledEdges φ).length`. -/
theorem treeSlotU_eq_of_lt (φ : CNF ℕ) {j : ℕ} (hj : j < (compiledEdges φ).length) :
    let inst := toConnectedPlanarThreeSAT φ
    let ed := (compiledEdges φ)[j]'hj
    let posU := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing ed.1.1
    let sU := unitStepDir (ed.2.2.2.getD 0 (0, 0)) (ed.2.2.2.getD 1 (0, 0))
    treeSlotU φ j = (shiftCell posU (rotCell sU (18, 7)), shiftCell posU (rotCell sU (18, 8))) := by
  unfold treeSlotU; dsimp only; rw [List.getD_eq_getElem _ _ hj]

/-- Clause-end tree-slot endpoint pair `(ptC (18, 16), ptC (18, 15))` of compiled edge `j`. -/
@[expose] def treeSlotC (φ : CNF ℕ) (j : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let inst := toConnectedPlanarThreeSAT φ
  let ed := (compiledEdges φ).getD j ((0, 0), (false, false, []))
  let posC := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing ed.1.2
  let sC := unitStepDir (ed.2.2.2.getD (ed.2.2.2.length - 1) (0, 0))
    (ed.2.2.2.getD (ed.2.2.2.length - 2) (0, 0))
  (shiftCell posC (rotCell sC (18, 16)), shiftCell posC (rotCell sC (18, 15)))

/-- Formula for `treeSlotC φ j` when `j < (compiledEdges φ).length`. -/
theorem treeSlotC_eq_of_lt (φ : CNF ℕ) {j : ℕ} (hj : j < (compiledEdges φ).length) :
    let inst := toConnectedPlanarThreeSAT φ
    let ed := (compiledEdges φ)[j]'hj
    let posC := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing ed.1.2
    let sC := unitStepDir (ed.2.2.2.getD (ed.2.2.2.length - 1) (0, 0))
      (ed.2.2.2.getD (ed.2.2.2.length - 2) (0, 0))
    treeSlotC φ j =
      (shiftCell posC (rotCell sC (18, 16)), shiftCell posC (rotCell sC (18, 15))) := by
  unfold treeSlotC; dsimp only; rw [List.getD_eq_getElem _ _ hj]

/-- Lane-`y` tree rail for compiled edge `j`. -/
@[expose] def treeRailAt (φ : CNF ℕ) (j : ℕ) (y : ℤ) : List (ℤ × ℤ) :=
  let inst := toConnectedPlanarThreeSAT φ
  let G := SAT.incidenceGraph inst.formula
  let ed := (compiledEdges φ).getD j ((0, 0), (false, false, []))
  let rt := ed.2.2.2
  treeRailPath (Graph.drawingPosition G inst.drawing ed.1.1)
    (Graph.drawingPosition G inst.drawing ed.1.2)
    (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)))
    (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))) rt y

/-- Formula for `treeRailAt φ j y` when `j < (compiledEdges φ).length`. -/
theorem treeRailAt_eq_of_lt (φ : CNF ℕ) {j : ℕ} (hj : j < (compiledEdges φ).length) (y : ℤ) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let ed := (compiledEdges φ)[j]'hj
    let rt := ed.2.2.2
    treeRailAt φ j y =
      treeRailPath (Graph.drawingPosition G inst.drawing ed.1.1)
        (Graph.drawingPosition G inst.drawing ed.1.2)
        (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)))
        (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))) rt y := by
  unfold treeRailAt; dsimp only; rw [List.getD_eq_getElem _ _ hj]

/-- Lane-`7` tree rail (`ptU (18, 7) → ptC (18, 16)`) for compiled edge `j`. -/
@[expose] def treeRail1 (φ : CNF ℕ) (j : ℕ) : List (ℤ × ℤ) := treeRailAt φ j 7

/-- Lane-`8` tree rail (`ptU (18, 8) → ptC (18, 15)`) for compiled edge `j`. -/
@[expose] def treeRail2 (φ : CNF ℕ) (j : ℕ) : List (ℤ × ℤ) := treeRailAt φ j 8

/-- Stage adjacency relation during BFS tree splicing: real edges of `toUnitGrid φ` plus phantom
tree-slot edges for all spanning-tree edges not yet spliced in `tree`. -/
@[expose] def adjAt (φ : CNF ℕ) (tree : List ℕ) (x y : ℤ × ℤ) : Prop :=
  adjReal φ x y ∨
  ∃ j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2,
    j ∉ tree ∧
    (isUndirPair (treeSlotU φ j).1 (treeSlotU φ j).2 x y ∨
     isUndirPair (treeSlotC φ j).1 (treeSlotC φ j).2 x y)

/-- Symmetry of `adjAt φ tree`. -/
theorem adjAt_symm (φ : CNF ℕ) (tree : List ℕ) {x y : ℤ × ℤ} (h : adjAt φ tree x y) :
    adjAt φ tree y x := by
  rcases h with h | ⟨j, hj, hnt, h1 | h2⟩
  · exact Or.inl (adjReal_symm φ h)
  · exact Or.inr ⟨j, hj, hnt, Or.inl (h1.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm))⟩
  · exact Or.inr ⟨j, hj, hnt, Or.inr (h2.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm))⟩

/-- Once `tree` contains all spanning-tree edges, `adjAt φ tree` reduces to `adjReal φ`. -/
theorem adjAt_full_iff (φ : CNF ℕ) {x y : ℤ × ℤ} :
    adjAt φ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2 x y ↔
      adjReal φ x y :=
  ⟨fun h => h.elim id fun ⟨_, hj, hnt, _⟩ => absurd hj hnt, Or.inl⟩

/-! ### Section 3: Local Detour Construction `detourOf`, `localC`, and `localC_ok` -/

/-- Forward slot detour for vertex `v`, cardinal side `s`, and slot selector `g` (`false` = `7-8`,
`true` = `15-16`). -/
noncomputable def detourOf (φ : CNF ℕ) (σ : ℕ → Bool) (v : ℕ) (s : Fin 4) (g : Bool) :
    List (ℤ × ℤ) :=
  let inst := toConnectedPlanarThreeSAT φ; let ψ := inst.formula
  let G := SAT.incidenceGraph ψ; let d := inst.drawing
  let isVar := decide (v < ψ.distinctVars.length); let posV := Graph.drawingPosition G d v
  let pt p := shiftCell posV (rotCell s p)
  let (y0, y1) : ℤ × ℤ := if g then (15, 16) else (7, 8)
  let defaultDet := [pt (18, y0), pt (18, y1)]
  if g != isVar then defaultDet
  else
    match edgeAt φ isVar v s with
    | none => defaultDet
    | some i =>
      let ed := (compiledEdges φ).getD i ((0, 0), (false, false, []))
      let rt := ed.2.2.2
      let posU := Graph.drawingPosition G d ed.1.1
      let posC := Graph.drawingPosition G d ed.1.2
      let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
      let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
      let act := vertexActSide (compiledEdges φ) isVar v
      let pol := vertexPolSide (compiledEdges φ) isVar v
      let kr := chooseCore isVar act pol
      if isVar then
        if effVal φ σ v != ed.2.1 then
          (coreDetourAt kr.1 (varCoreMode kr.1 kr.2 pol (effVal φ σ v)) (subRot s kr.2)).map
            fun p => shiftCell posV (rotCell kr.2 p)
        else if i == chosenEdge φ σ ed.1.2 then
          mode4VarDetour posU posC sU sC rt
        else
          arcs12Mode3L.map pt
      else
        if i == chosenEdge φ σ v then
          (coreDetourAt kr.1 (clauseCoreMode kr.1 (subRot s kr.2)) (subRot s kr.2)).map
            fun p => shiftCell posV (rotCell kr.2 p)
        else
          mode23ClauseDetour posU posC sU sC rt
            (if effVal φ σ ed.1.1 == ed.2.1 then arcs12Mode3R else arcs12Mode2)

/-- Local vertex macrocell cycle `localC φ σ v` assembled by splicing `detourOf φ σ v` into the
outer perimeter ring of vertex `v`. -/
noncomputable def localC (φ : CNF ℕ) (σ : ℕ → Bool) (v : ℕ) : List (ℤ × ℤ) :=
  let inst := toConnectedPlanarThreeSAT φ
  let posV := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing v
  ringCycleWithDetours posV (detourOf φ σ v)

/-- Helper: when `edgeAt` returns `some i`, `ed.1.1/ed.1.2` and `sU/sC` match `(v, s)`. -/
theorem edgeAt_some_endpoints (φ : CNF ℕ) {v : ℕ} {s : Fin 4} {i : ℕ}
    (heq : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
      some i) :
    let numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
    ∃ hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length,
      let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
      let rt := ed.2.2.2
      (v < numVars → ed.1.1 = v ∧ unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)) = s) ∧
      (¬ v < numVars → ed.1.2 = v ∧
        unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)) = s) := by
  obtain ⟨hi, hside⟩ := (edgeAt_eq_some_iff φ).mp heq
  refine ⟨hi, fun hlt => ?_, fun hge => ?_⟩
  · rw [decide_eq_true hlt, edgeAtSide_true_iff] at hside
    exact ⟨hside.1.1, hside.2⟩
  · rw [decide_eq_false hge, edgeAtSide_false_iff] at hside
    exact ⟨hside.1.1, hside.2⟩

private theorem detourOf_eq_some (φ : CNF ℕ) (σ : ℕ → Bool) {v : ℕ} {s : Fin 4} {g : Bool}
    {i : ℕ} {rt : List (ℤ × ℤ)} {kv : CoreKind} {rv : Fin 4}
    (hslot : ¬ (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) = true)
    (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
      some i)
    (hi' : i < (compiledEdges φ).length)
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt)
    (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (kv, rv)) :
    let inst := toConnectedPlanarThreeSAT φ; let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing; let isVar := decide (v < inst.formula.distinctVars.length)
    let posV := Graph.drawingPosition G d v
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G d ed.1.1; let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    detourOf φ σ v s g =
      if isVar then
        if effVal φ σ v != ed.2.1 then
          (coreDetourAt kv (varCoreMode kv rv (vertexPolSide (compiledEdges φ) isVar v)
            (effVal φ σ v)) (subRot s rv)).map fun p => shiftCell posV (rotCell rv p)
        else if i == chosenEdge φ σ ed.1.2 then mode4VarDetour posU posC sU sC rt
        else arcs12Mode3L.map fun p => shiftCell posV (rotCell s p)
      else
        if i == chosenEdge φ σ v then
          (coreDetourAt kv (clauseCoreMode kv (subRot s rv)) (subRot s rv)).map
            fun p => shiftCell posV (rotCell rv p)
        else mode23ClauseDetour posU posC sU sC rt
          (if effVal φ σ ed.1.1 == ed.2.1 then arcs12Mode3R else arcs12Mode2) := by
  have hgetD := List.getD_eq_getElem (compiledEdges φ) ((0, 0), (false, false, [])) hi'
  unfold detourOf; dsimp only; simp only [hslot, hea, hgetD, hrt, hkr]; rfl

private theorem mode4VarDetour_ok_at (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) :
    let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
    let d := (toConnectedPlanarThreeSAT φ).drawing
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G d ed.1.1; let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let M := mode4VarDetour posU posC sU sC rt
    M.Nodup ∧ 2 ≤ M.length ∧ M.head? = some (shiftCell posU (rotCell sU (18, 15))) ∧
    M.getLast? = some (shiftCell posU (rotCell sU (18, 16))) ∧
    (∀ (k : ℕ) (hk : k + 1 < M.length), adjReal φ (M[k]'(by omega)) (M[k + 1]'hk)) ∧
    (∀ x, x ∈ M.tail.dropLast ↔
      x ∈ arcs12Verts.map (fun p => shiftCell posU (rotCell sU p)) ∨ x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map (fun p => shiftCell posC (rotCell sC p)) ∨
      x ∈ (segPts (19, 7) (23, 7)).map (fun p => shiftCell posC (rotCell sC p)) ∨
      x ∈ routeRailPath rt 16) := by
  have h := mode4VarDetour_ok φ hi (cRoute_irrel hrt)
  revert h; generalize (by rwa [compiledEdges_length] : i < (compiledEdges φ).length) = p
  intro h; exact Subsingleton.elim p hi' ▸ h

private theorem mode23ClauseDetour_ok_at (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) (isMode3 : Bool) :
    let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
    let d := (toConnectedPlanarThreeSAT φ).drawing
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G d ed.1.1; let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let M := mode23ClauseDetour posU posC sU sC rt (if isMode3 then arcs12Mode3R else arcs12Mode2)
    M.Nodup ∧ 2 ≤ M.length ∧ M.head? = some (shiftCell posC (rotCell sC (18, 7))) ∧
    M.getLast? = some (shiftCell posC (rotCell sC (18, 8))) ∧
    (∀ (k : ℕ) (hk : k + 1 < M.length), adjReal φ (M[k]'(by omega)) (M[k + 1]'hk)) ∧
    (∀ x, x ∈ M.tail.dropLast ↔
      x ∈ (segPts (19, 7) (23, 7)).map (fun p => shiftCell posC (rotCell sC p)) ∨
      x ∈ routeRailPath rt 16 ∨
      x ∈ (if isMode3 then arcs12Mode3R else arcs12Mode2).map
        (fun p => shiftCell posU (rotCell sU p)) ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map (fun p => shiftCell posC (rotCell sC p))) := by
  have h := mode23ClauseDetour_ok φ hi (cRoute_irrel hrt) isMode3
  revert h; generalize (by rwa [compiledEdges_length] : i < (compiledEdges φ).length) = p
  intro h; exact Subsingleton.elim p hi' ▸ h

private def DetourSpec (φ : CNF ℕ) (posV : ℤ × ℤ) (s : Fin 4) (y0 y1 : ℤ)
    (L : List (ℤ × ℤ)) : Prop :=
  L.Nodup ∧ 2 ≤ L.length ∧
  L.head? = some (shiftCell posV (rotCell s (18, y0))) ∧
  L.getLast? = some (shiftCell posV (rotCell s (18, y1))) ∧
  (∀ (m : ℕ) (hm : m + 1 < L.length),
    adjAt φ [] (L[m]'(Nat.lt_of_succ_lt hm)) (L[m + 1]'hm)) ∧
  (∀ p ∈ L.tail.dropLast, p ∉ ringVerts.map (shiftCell posV))

private theorem detourOf_ok_var (φ : CNF ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hlt : v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
    (s : Fin 4) {i : ℕ}
    (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
      some i) :
    let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
    let posV := Graph.drawingPosition G (toConnectedPlanarThreeSAT φ).drawing v
    DetourSpec φ posV s 15 16 (detourOf φ σ v s true) := by
  intro G posV
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  have hisV : isVar = true := decide_eq_true hlt
  have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true := hisV
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
  rw [hkr] at hcc; dsimp only at hcc
  obtain ⟨hi, hvar_e, _⟩ := edgeAt_some_endpoints φ hea
  have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hpr hvar_e
  generalize hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt at hpr
  have hslot' : ¬ (true != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) =
      true := by rw [hisV']; decide
  have hDeq := detourOf_eq_some φ σ hslot' hea hi' hrt hkr; dsimp only at hDeq
  rw [hDeq, hisV']; simp only [↓reduceIte]
  obtain ⟨hv_eq, hs_eq⟩ := hvar_e hlt; rw [hrt] at hs_eq
  have hvs := edge_varSide_ok φ hi (cRoute_irrel hrt)
  dsimp only at hvs; rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
  by_cases hneq : effVal φ σ v ≠ ((compiledEdges φ)[i]'hi').2.1
  · have hbne : (effVal φ σ v != ((compiledEdges φ)[i]'hi').2.1) = true := bne_iff_ne.mpr hneq
    rw [hbne]; simp only [↓reduceIte]
    have hkrT : chooseCore true (vertexActSide (compiledEdges φ) true v)
        (vertexPolSide (compiledEdges φ) true v) = (kv, rv) := by
      have h0 : chooseCore isVar (vertexActSide (compiledEdges φ) isVar v)
          (vertexPolSide (compiledEdges φ) isVar v) = (kv, rv) := hkr
      rwa [hisV] at h0
    have hkv_ne : kv ≠ .pureVar := fun h => by
      have hpure : (chooseCore true
          (vertexActSide (compiledEdges φ) true
            ((compiledEdges φ)[i]'(by rw [compiledEdges_length]; exact hi)).1.1)
          (vertexPolSide (compiledEdges φ) true
            ((compiledEdges φ)[i]'(by rw [compiledEdges_length]; exact hi)).1.1)).1 =
          .pureVar := by rw [getElem_irrel' (compiledEdges φ) i _ hi', hv_eq, hkrT]; exact h
      have heff := effVal_eq_of_pureVar φ σ hi hpure
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hv_eq] at heff; exact hneq heff
    have hcc_np := hcc.2.2 hkv_ne
    have hact_s : act s = true := by
      change vertexActSide (compiledEdges φ) isVar v s = true
      rw [hisV]; have := hvs.2.2.1; rw [hv_eq, hs_eq] at this; exact this
    have hcs_canon : subRot s rv ∈ kv.canonSides := by
      have hm := hcc_np.1 s; rw [hact_s] at hm
      rcases List.mem_map.mp (List.contains_iff_mem.mp hm.symm) with ⟨c, hc, heq⟩
      rw [← heq, subRot_addRot]; exact hc
    have hpol_s : pol (addRot rv (subRot s rv)) = ((compiledEdges φ)[i]'hi').2.1 := by
      change vertexPolSide (compiledEdges φ) isVar v (addRot rv (subRot s rv)) = _
      rw [addRot_subRot, ← hs_eq, ← hv_eq, hisV]; exact hvs.2.2.2.2
    have hcs_mem : subRot s rv ∈
        (coreModeDetours kv (varCoreMode kv rv pol (effVal φ σ v))).map Prod.fst :=
      (varCoreMode_mem_iff kv rv pol (effVal φ σ v) (hcc.1.trans hisV) hkv_ne
        hcc_np.2.1 hcc_np.2.2.1 hcc_np.2.2.2.1 hcc_np.2.2.2.2.1 hcc_np.2.2.2.2.2
        (subRot s rv)).mpr ⟨hcs_canon, by rw [hpol_s]; exact hneq⟩
    have hcd := coreDetourAt_ok kv (varCoreMode kv rv pol (effVal φ σ v)) hcs_mem
    dsimp only at hcd; rw [hcc.1.trans hisV] at hcd; simp only [↓reduceIte] at hcd
    have hpolT : vertexPolSide (compiledEdges φ) true v = pol := by
      change _ = vertexPolSide (compiledEdges φ) isVar v; rw [hisV]
    rw [hpolT]
    refine ⟨hcd.2.1.map fun _ _ h => rotCell_inj rv (shiftCell_right_inj posV h),
      by simpa only [List.length_map] using hcd.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_map, hcd.2.2.2.1]; simp only [Option.map_some, rotCell_add, addRot_subRot]; rfl
    · rw [List.getLast?_map, hcd.2.2.2.2.1]
      simp only [Option.map_some, rotCell_add, addRot_subRot]; rfl
    · intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
      left; exact adjReal_of_core φ hv hkr (hcd.2.2.2.2.2.1 _ (mem_pathEdges_of_getElem'' _ m hm))
    · intro p hp hring
      rw [← List.map_tail, ← List.map_dropLast] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hring with ⟨w, hw, hEq⟩
      exact (hcd.2.2.2.2.2.2 q hq).2.2 ((mem_ringVerts_rotCell rv q).mp
        (shiftCell_right_inj posV hEq ▸ hw))
  · push Not at hneq
    have hbne : (effVal φ σ v != ((compiledEdges φ)[i]'hi').2.1) = false := by simp [hneq]
    rw [hbne]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hch : i = chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2
    · rw [beq_iff_eq.mpr hch]; simp only [↓reduceIte]
      have hm4 := mode4VarDetour_ok_at φ hi hi' hrt; dsimp only at hm4
      have hposU : Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1 = posV := by
        rw [hv_eq]
      refine ⟨hm4.1, hm4.2.1, ?_, ?_, fun m hm => Or.inl (hm4.2.2.2.2.1 m hm), ?_⟩
      · rw [hm4.2.2.1, hposU, hs_eq]
      · rw [hm4.2.2.2.1, hposU, hs_eq]
      · intro p hp hring
        rcases List.mem_map.mp hring with ⟨w, hw, rfl⟩
        have hwin : inCell w = true :=
          List.all_eq_true.mp (by decide : ringVerts.all inCell = true) w hw
        have hposC_ne : Graph.drawingPosition
            (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
            (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.2 ≠ posV := by
          intro hEq
          have he_m : ((compiledEdges φ)[i]'hi').1 ∈ G.edges := by
            rw [hpr.1]; exact List.getElem_mem hi
          have hc_eq := drawingPos_inj φ (hd.endpointsDeclared _ he_m).2 hv hEq
          have := hpr.2.2.1; omega
        rcases (hm4.2.2.2.2.2 _).mp hp with hA | hr15 | hC8 | hC7 | hr16
        · rcases List.mem_map.mp hA with ⟨q, hq, hEq⟩
          rw [hposU, hs_eq] at hEq
          have hsb : q ∈ sideBandVerts true true false := by
            simp only [sideBandVerts_eq_append, ↓reduceIte, Bool.false_eq_true, List.nil_append]
            exact hq
          have hnr := List.all_eq_true.mp (sideBandVerts_geom true true false) q hsb
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
          have hq_in := (mem_ringVerts_rotCell s q).mp (shiftCell_right_inj posV hEq ▸ hw)
          rw [List.contains_iff_mem.mpr hq_in] at hnr; exact Bool.noConfusion hnr.2
        · exact routeRailPath_ne_v_1516 φ hi hrt (Or.inl rfl) hr15 hv hwin rfl
        · rcases List.mem_map.mp hC8 with ⟨q, hq, hEq⟩
          exact hposC_ne (shiftCell_inj ((inCell_rotCell _ q).trans
            (List.all_eq_true.mp (by decide) q hq)) hwin hEq).1
        · rcases List.mem_map.mp hC7 with ⟨q, hq, hEq⟩
          exact hposC_ne (shiftCell_inj ((inCell_rotCell _ q).trans
            (List.all_eq_true.mp (by decide) q hq)) hwin hEq).1
        · exact routeRailPath_ne_v_1516 φ hi hrt (Or.inr rfl) hr16 hv hwin rfl
    · rw [beq_false_of_ne hch]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hm3L := arcs12Modes_ok.2.1
      have hact_s : act s = true := by
        change vertexActSide (compiledEdges φ) isVar v s = true
        rw [hisV]; have := hvs.2.2.1; rw [hv_eq, hs_eq] at this; exact this
      refine ⟨hm3L.1.map fun _ _ h => rotCell_inj s (shiftCell_right_inj posV h),
        by rw [List.length_map]; decide,
        by rw [List.head?_map, hm3L.2.2.1]; rfl,
        by rw [List.getLast?_map, hm3L.2.2.2.1]; rfl, ?_, ?_⟩
      · intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
        left; apply adjReal_of_sideOuter φ hv s
        change hasUndirEdge (sideOuterEdges isVar (act s) (tr s)) _ _ = true
        rw [hisV, hact_s]
        exact arcs12Edges_undir_sub_sideOuter _ (hm3L.2.2.2.2 _ (mem_pathEdges_of_getElem'' _ m hm))
      · intro p hp hring
        rw [← List.map_tail, ← List.map_dropLast] at hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rcases List.mem_map.mp hring with ⟨w, hw, hEq⟩
        have hq_in := (mem_ringVerts_rotCell s q).mp (shiftCell_right_inj posV hEq ▸ hw)
        have hf := List.all_eq_true.mp (by decide :
          arcs12Mode3L.tail.dropLast.all (fun r => !ringVerts.contains r) = true) q hq
        rw [Bool.not_eq_true', List.contains_iff_mem.mpr hq_in] at hf; exact Bool.noConfusion hf

private theorem detourOf_ok_clause (φ : CNF ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hlt : ¬ v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
    (s : Fin 4) {i : ℕ}
    (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
      some i) :
    let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
    let posV := Graph.drawingPosition G (toConnectedPlanarThreeSAT φ).drawing v
    DetourSpec φ posV s 7 8 (detourOf φ σ v s false) := by
  intro G posV
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  have hisV : isVar = false := decide_eq_false hlt
  have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false :=
    hisV
  set act := vertexActSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
  rw [hkr] at hcc; dsimp only at hcc
  obtain ⟨hi, _, hcl_e⟩ := edgeAt_some_endpoints φ hea
  have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hpr hcl_e
  generalize hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt at hpr
  have hslot' : ¬ (false != decide
      (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) = true := by
    rw [hisV']; decide
  have hDeq := detourOf_eq_some φ σ hslot' hea hi' hrt hkr; dsimp only at hDeq
  rw [hDeq, hisV']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hv_eq, hs_eq⟩ := hcl_e hlt; rw [hrt] at hs_eq
  have hcs := edge_clauseSide_ok φ hi (cRoute_irrel hrt)
  dsimp only at hcs; rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcs
  by_cases hch : i = chosenEdge φ σ v
  · rw [beq_iff_eq.mpr hch]; simp only [↓reduceIte]
    have hkv_ne : kv ≠ .pureVar := fun h => by
      have := hcc.1; rw [h, hisV] at this; exact Bool.noConfusion this
    have hcc_np := hcc.2.2 hkv_ne
    have hact_s : act s = true := by
      change vertexActSide (compiledEdges φ) isVar v s = true
      rw [hisV]; have := hcs.2.2.1; rw [hv_eq, hs_eq] at this; exact this
    have hcs_canon : subRot s rv ∈ kv.canonSides := by
      have hm := hcc_np.1 s; rw [hact_s] at hm
      rcases List.mem_map.mp (List.contains_iff_mem.mp hm.symm) with ⟨c, hc, heq⟩
      rw [← heq, subRot_addRot]; exact hc
    have hcs_mem : subRot s rv ∈
        (coreModeDetours kv (clauseCoreMode kv (subRot s rv))).map Prod.fst := by
      rw [clauseCoreMode_ok kv (subRot s rv) (hcc.1.trans hisV) hcs_canon]
      exact List.mem_singleton_self _
    have hcd := coreDetourAt_ok kv (clauseCoreMode kv (subRot s rv)) hcs_mem
    dsimp only at hcd; rw [hcc.1.trans hisV] at hcd
    simp only [Bool.false_eq_true, ↓reduceIte] at hcd
    refine ⟨hcd.2.1.map fun _ _ h => rotCell_inj rv (shiftCell_right_inj posV h),
      by simpa only [List.length_map] using hcd.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_map, hcd.2.2.2.1]; simp only [Option.map_some, rotCell_add, addRot_subRot]; rfl
    · rw [List.getLast?_map, hcd.2.2.2.2.1]
      simp only [Option.map_some, rotCell_add, addRot_subRot]; rfl
    · intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
      left; exact adjReal_of_core φ hv hkr (hcd.2.2.2.2.2.1 _ (mem_pathEdges_of_getElem'' _ m hm))
    · intro p hp hring
      rw [← List.map_tail, ← List.map_dropLast] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hring with ⟨w, hw, hEq⟩
      exact (hcd.2.2.2.2.2.2 q hq).2.2 ((mem_ringVerts_rotCell rv q).mp
        (shiftCell_right_inj posV hEq ▸ hw))
  · rw [beq_false_of_ne hch]; simp only [Bool.false_eq_true, ↓reduceIte]
    set isM3 := effVal φ σ ((compiledEdges φ)[i]'hi').1.1 == ((compiledEdges φ)[i]'hi').2.1
    have hm23 := mode23ClauseDetour_ok_at φ hi hi' hrt isM3; dsimp only at hm23
    have hposC : Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.2 = posV := by
      rw [hv_eq]
    refine ⟨hm23.1, hm23.2.1, ?_, ?_, fun m hm => Or.inl (hm23.2.2.2.2.1 m hm), ?_⟩
    · rw [hm23.2.2.1, hposC, hs_eq]
    · rw [hm23.2.2.2.1, hposC, hs_eq]
    · intro p hp hring
      rcases List.mem_map.mp hring with ⟨w, hw, rfl⟩
      have hwin : inCell w = true :=
        List.all_eq_true.mp (by decide : ringVerts.all inCell = true) w hw
      have hposU_ne : Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1 ≠ posV := by
        intro hEq
        have he_m : ((compiledEdges φ)[i]'hi').1 ∈ G.edges := by
          rw [hpr.1]; exact List.getElem_mem hi
        have hu_eq := drawingPos_inj φ (hd.endpointsDeclared _ he_m).1 hv hEq
        have := hpr.2.1; omega
      rcases (hm23.2.2.2.2.2 _).mp hp with h7 | hr16 | hmid | hr15 | h8
      · rcases List.mem_map.mp h7 with ⟨q, hq, hEq⟩
        rw [hposC, hs_eq] at hEq
        have hq_in := (mem_ringVerts_rotCell s q).mp (shiftCell_right_inj posV hEq ▸ hw)
        have hf := List.all_eq_true.mp (by decide :
          (segPts (19, 7) (23, 7)).all (fun r => !ringVerts.contains r) = true) q hq
        rw [Bool.not_eq_true', List.contains_iff_mem.mpr hq_in] at hf; exact Bool.noConfusion hf
      · exact routeRailPath_ne_v_1516 φ hi hrt (Or.inr rfl) hr16 hv hwin rfl
      · rcases List.mem_map.mp hmid with ⟨q, hq, hEq⟩
        have hqin : inCell (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) q) =
            true := by
          rw [inCell_rotCell]
          split_ifs at hq <;> exact List.all_eq_true.mp (by decide) q hq
        exact hposU_ne (shiftCell_inj hqin hwin hEq).1
      · exact routeRailPath_ne_v_1516 φ hi hrt (Or.inl rfl) hr15 hv hwin rfl
      · rcases List.mem_map.mp h8 with ⟨q, hq, hEq⟩
        rw [hposC, hs_eq] at hEq
        have hq_in := (mem_ringVerts_rotCell s q).mp (shiftCell_right_inj posV hEq ▸ hw)
        have hf := List.all_eq_true.mp (by decide :
          (segPts (19, 8) (23, 8)).all (fun r => !ringVerts.contains r) = true) q hq
        rw [Bool.not_eq_true', List.contains_iff_mem.mpr hq_in] at hf; exact Bool.noConfusion hf

/-- Detailed case classification of any slot detour `detourOf φ σ v s g`: verifies `Nodup`,
`2 ≤ length`, exact endpoints, `adjAt φ []`-validity of every step, and ring-disjointness. -/
theorem detourOf_ok (φ : CNF ℕ) (σ : ℕ → Bool)
    {v : ℕ} (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (s : Fin 4) (g : Bool) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let posV := Graph.drawingPosition G d v
    let y0 : ℤ := if g then 15 else 7
    let y1 : ℤ := if g then 16 else 8
    let D := detourOf φ σ v s g
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (shiftCell posV (rotCell s (18, y0))) ∧
    D.getLast? = some (shiftCell posV (rotCell s (18, y1))) ∧
    (∀ (m : ℕ) (hm : m + 1 < D.length),
      adjAt φ [] (D[m]'(Nat.lt_of_succ_lt hm)) (D[m + 1]'hm)) ∧
    (∀ p ∈ D.tail.dropLast, p ∉ ringVerts.map (shiftCell posV)) := by
  intro inst ψ G d posV y0 y1 D
  set isVar := decide (v < ψ.distinctVars.length)
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  let pt p := shiftCell posV (rotCell s p)
  change DetourSpec φ posV s y0 y1 D
  have hdef_basic : ∀ (_ : adjAt φ [] (pt (18, y0)) (pt (18, y1))),
      DetourSpec φ posV s y0 y1 [pt (18, y0), pt (18, y1)] := by
    intro hstep
    have hne : pt (18, y0) ≠ pt (18, y1) := by
      intro h; have h1 := rotCell_inj s (shiftCell_right_inj posV h)
      cases g <;> simp [y0, y1] at h1
    refine ⟨by simp [hne], le_refl _, rfl, rfl, fun m hm => ?_, fun p hp => by simp at hp⟩
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; exact hstep
  by_cases hslot : (g != isVar) = true
  · have hslot' : (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) =
        true := hslot
    have hDeq : D = [pt (18, y0), pt (18, y1)] := by
      change detourOf φ σ v s g = _; unfold detourOf; dsimp only
      simp only [hslot', ↓reduceIte, y0, y1, pt]; cases g <;> rfl
    rw [hDeq]; apply hdef_basic
    cases htr : tr s with
    | false =>
      left
      have hcl := closedSlot_in_sideOuter isVar (act s) false g
        (by have hne := bne_iff_ne.mp hslot; generalize act s = a; generalize isVar = b at hne ⊢
            revert hne; cases g <;> cases b <;> cases a <;> decide)
      have hre := adjReal_of_sideOuter φ hv s (by
        change hasUndirEdge (sideOuterEdges isVar (act s) (tr s)) _ _ = true
        rw [htr]; exact hcl)
      cases g <;> exact hre
    | true =>
      right
      have hact_s : act s = true := hb.2.2 s htr
      obtain ⟨j, ⟨hj, hsidej⟩, _⟩ := existsUnique_edge_of_actSide φ hact_s
      have hj' : j < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj
      have hprj := compiledRoute_props φ j hj; dsimp only at hprj
      rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hprj hsidej
      generalize hrtj : ((compiledEdges φ)[j]'hj').2.2.2 = rtj at hprj
      have hgetD_j := List.getD_eq_getElem (compiledEdges φ) ((0, 0), (false, false, [])) hj'
      by_cases hlt : v < ψ.distinctVars.length
      · have hisV : isVar = true := decide_eq_true hlt
        have hgF : g = false := by revert hslot; rw [hisV]; cases g <;> decide
        have hvs := edge_varSide_ok φ hj (cRoute_irrel hrtj)
        dsimp only at hvs; rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hvs
        change edgeAtSide isVar v s _ = true at hsidej
        rw [hisV, edgeAtSide_true_iff] at hsidej
        have hv_eq : ((compiledEdges φ)[j]'hj').1.1 = v := hsidej.1.1
        have hs_eq : unitStepDir (rtj.getD 0 (0, 0)) (rtj.getD 1 (0, 0)) = s := by
          rw [← hrtj]; exact hsidej.2
        have hj_inT : ((compiledEdges φ)[j]'hj').2.2.1 = true := by
          have h0 := hvs.2.2.2.1; rw [hv_eq, hs_eq] at h0
          have htr0 : vertexTreeSide (compiledEdges φ) isVar v s = true := htr
          rw [hisV] at htr0; rw [← h0]; exact htr0
        have hj_mem : j ∈ (bfsSpanningTree G).2 :=
          List.contains_iff_mem.mp (hprj.2.2.2.2.2.1.symm.trans hj_inT)
        refine ⟨j, hj_mem, List.not_mem_nil, Or.inl (Or.inl ?_)⟩
        simp only [treeSlotU, hgetD_j, hrtj, hv_eq, hs_eq, hgF, y0, y1, pt]; exact ⟨rfl, rfl⟩
      · have hisV : isVar = false := decide_eq_false hlt
        have hgT : g = true := by revert hslot; rw [hisV]; cases g <;> decide
        have hcs := edge_clauseSide_ok φ hj (cRoute_irrel hrtj)
        dsimp only at hcs; rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hcs
        change edgeAtSide isVar v s _ = true at hsidej
        rw [hisV, edgeAtSide_false_iff] at hsidej
        have hv_eq : ((compiledEdges φ)[j]'hj').1.2 = v := hsidej.1.1
        have hs_eq : unitStepDir (rtj.getD (rtj.length - 1) (0, 0))
            (rtj.getD (rtj.length - 2) (0, 0)) = s := by rw [← hrtj]; exact hsidej.2
        have hj_inT : ((compiledEdges φ)[j]'hj').2.2.1 = true := by
          have h0 := hcs.2.2.2; rw [hv_eq, hs_eq] at h0
          have htr0 : vertexTreeSide (compiledEdges φ) isVar v s = true := htr
          rw [hisV] at htr0; rw [← h0]; exact htr0
        have hj_mem : j ∈ (bfsSpanningTree G).2 :=
          List.contains_iff_mem.mp (hprj.2.2.2.2.2.1.symm.trans hj_inT)
        refine ⟨j, hj_mem, List.not_mem_nil, Or.inr (Or.inr ?_)⟩
        simp only [treeSlotC, hgetD_j, hrtj, hv_eq, hs_eq, hgT, y0, y1, pt, ↓reduceIte]
        exact ⟨rfl, rfl⟩
  · have hg_eq : g = isVar := by revert hslot; cases g <;> cases isVar <;> decide
    have hslot' : ¬ (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) =
        true := hslot
    cases hea : edgeAt φ isVar v s with
    | none =>
      have hea' : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
          v s = none := hea
      have hDeq : D = [pt (18, y0), pt (18, y1)] := by
        change detourOf φ σ v s g = _; unfold detourOf; dsimp only
        simp only [hslot', hea', y0, y1, pt]; cases g <;> rfl
      rw [hDeq]; apply hdef_basic
      left
      have hactF : act s = false := (edgeAt_eq_none_iff φ).mp hea
      have hcl := closedSlot_in_sideOuter isVar false (tr s) g
        (by rw [hg_eq]; cases isVar <;> simp)
      have hre := adjReal_of_sideOuter φ hv s (by
        change hasUndirEdge (sideOuterEdges isVar (act s) (tr s)) _ _ = true
        rw [hactF]; exact hcl)
      cases g <;> exact hre
    | some i =>
      by_cases hlt : v < ψ.distinctVars.length
      · have hgT : g = true := hg_eq.trans (decide_eq_true hlt)
        subst hgT; exact detourOf_ok_var φ σ hv hlt s hea
      · have hgF : g = false := hg_eq.trans (decide_eq_false hlt)
        subst hgF; exact detourOf_ok_clause φ σ hv hlt s hea

/-- Exact interior membership classification of `detourOf φ σ v s g`: every point `x` in the
interior of `detourOf φ σ v s g` lies either in `v`'s core (for the unique core detour on side
`s`) or in the E-corridor of the unique incident edge `i = edgeAt ... v s`. -/
theorem detourOf_interior_iff (φ : CNF ℕ) {σ : ℕ → Bool}
    {v : ℕ} (s : Fin 4) (g : Bool) (x : ℤ × ℤ) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let isVar := decide (v < ψ.distinctVars.length)
    let posV := Graph.drawingPosition G d v
    let act := vertexActSide (compiledEdges φ) isVar v
    let pol := vertexPolSide (compiledEdges φ) isVar v
    let kr := chooseCore isVar act pol
    x ∈ (detourOf φ σ v s g).tail.dropLast ↔
      g = isVar ∧
      ∃ (i : ℕ) (hi : i < G.edges.length),
        edgeAt φ isVar v s = some i ∧
        let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
        let rt := ed.2.2.2
        let posU := Graph.drawingPosition G d ed.1.1
        let posC := Graph.drawingPosition G d ed.1.2
        let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
        let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
        let ptU p := shiftCell posU (rotCell sU p)
        let ptC p := shiftCell posC (rotCell sC p)
        if isVar then
          if effVal φ σ v ≠ ed.2.1 then
            x ∈ ((coreDetourAt kr.1 (varCoreMode kr.1 kr.2 pol (effVal φ σ v))
              (subRot s kr.2)).tail.dropLast).map
              fun p => shiftCell posV (rotCell kr.2 p)
          else if i = chosenEdge φ σ ed.1.2 then
            x ∈ arcs12Verts.map ptU ∨ x ∈ routeRailPath rt 15 ∨
            x ∈ (segPts (19, 8) (23, 8)).map ptC ∨ x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
            x ∈ routeRailPath rt 16
          else
            x ∈ arcs12Mode3L.tail.dropLast.map ptU
        else
          if i = chosenEdge φ σ v then
            x ∈ ((coreDetourAt kr.1 (clauseCoreMode kr.1 (subRot s kr.2))
              (subRot s kr.2)).tail.dropLast).map
              fun p => shiftCell posV (rotCell kr.2 p)
          else
            x ∈ (segPts (19, 7) (23, 7)).map ptC ∨ x ∈ routeRailPath rt 16 ∨
            x ∈ (if effVal φ σ ed.1.1 = ed.2.1 then arcs12Mode3R else arcs12Mode2).map ptU ∨
            x ∈ routeRailPath rt 15 ∨ x ∈ (segPts (19, 8) (23, 8)).map ptC := by
  intro inst ψ G d isVar posV act pol kr
  rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
  have hkr1 : kr.1 = kv := congrArg Prod.fst hkr
  have hkr2 : kr.2 = rv := congrArg Prod.snd hkr
  rw [hkr1, hkr2]
  by_cases hslot : (g != isVar) = true
  · have hne : g ≠ isVar := bne_iff_ne.mp hslot
    have hslot' : (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) =
        true := hslot
    have hD : detourOf φ σ v s g = [shiftCell posV (rotCell s (18, if g then 15 else 7)),
        shiftCell posV (rotCell s (18, if g then 16 else 8))] := by
      unfold detourOf; dsimp only; simp only [hslot', ↓reduceIte]; cases g <;> rfl
    rw [hD]; simp [hne]
  · have hg_eq : g = isVar := by revert hslot; cases g <;> cases isVar <;> decide
    have hslot' : ¬ (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) =
        true := hslot
    cases hea : edgeAt φ isVar v s with
    | none =>
      have hea' : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
          v s = none := hea
      have hD : detourOf φ σ v s g = [shiftCell posV (rotCell s (18, if g then 15 else 7)),
          shiftCell posV (rotCell s (18, if g then 16 else 8))] := by
        unfold detourOf; dsimp only; simp only [hslot', hea']; cases g <;> rfl
      rw [hD]; simp
    | some i =>
      obtain ⟨hi, hvar_e, hcl_e⟩ := edgeAt_some_endpoints φ hea
      have hea' : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
          v s = some i := hea
      generalize hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt
      have hD_eq := detourOf_eq_some φ σ hslot' hea' (by rwa [compiledEdges_length]) hrt hkr
      dsimp only at hD_eq
      rw [hD_eq]
      simp only [Option.some.injEq, hg_eq, true_and]
      have huniq : ∀ (P : (j : ℕ) → j < G.edges.length → Prop),
          (∃ j hj, i = j ∧ P j hj) ↔ P i hi := fun P =>
        ⟨fun ⟨_, _, rfl, hP⟩ => hP, fun hP => ⟨i, hi, rfl, hP⟩⟩
      rw [huniq, hrt]
      by_cases hlt : v < ψ.distinctVars.length
      · have hisV : isVar = true := decide_eq_true hlt
        have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) =
            true := hisV
        obtain ⟨hv_eq, hs_eq⟩ := hvar_e hlt; rw [hrt] at hs_eq
        rw [hisV, hisV']; simp only [↓reduceIte]
        by_cases hneq : effVal φ σ v ≠ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1
        · simp only [bne_iff_ne, eq_true hneq, ↓reduceIte, ← List.map_tail, ← List.map_dropLast]
          dsimp only [pol]; rw [hisV]
        · simp only [bne_iff_ne, eq_false hneq, ↓reduceIte]
          by_cases hch : i = chosenEdge φ σ
              ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2
          · simp only [beq_iff_eq, eq_true hch, ↓reduceIte]
            exact (mode4VarDetour_ok φ hi hrt).2.2.2.2.2 x
          · simp only [beq_iff_eq, eq_false hch, ↓reduceIte, ← List.map_tail, ← List.map_dropLast,
              hv_eq, hs_eq]; rfl
      · have hisV : isVar = false := decide_eq_false hlt
        have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) =
            false := hisV
        rw [hisV, hisV']; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hch : i = chosenEdge φ σ v
        · simp only [beq_iff_eq, eq_true hch, ↓reduceIte, ← List.map_tail, ← List.map_dropLast]; rfl
        · simp only [beq_iff_eq, eq_false hch, ↓reduceIte]
          set b := effVal φ σ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 ==
            ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1
          have hm23 := (mode23ClauseDetour_ok φ hi hrt b).2.2.2.2.2 x
          by_cases he : effVal φ σ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 =
              ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.1
          · have hbt : b = true := beq_iff_eq.mpr he
            simpa only [hbt, eq_true he, ↓reduceIte] using hm23
          · have hbf : b = false := beq_false_of_ne he
            simpa only [hbf, eq_false he, Bool.false_eq_true, ↓reduceIte] using hm23

/-- Unfolding equation for `localC` as a `ringCycleWithDetours`. -/
theorem localC_eq (φ : CNF ℕ) (σ : ℕ → Bool) (v : ℕ) :
    localC φ σ v =
      ringCycleWithDetours
        (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing v)
        (detourOf φ σ v) := by rfl

/-- When slot selector `g` differs from `isVar`, `detourOf φ σ v s g` is the 2-vertex default
slot edge. -/
theorem detourOf_of_ne_isVar (φ : CNF ℕ) (σ : ℕ → Bool) {v : ℕ} (s : Fin 4) (g : Bool)
    (h : (g != decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) = true) :
    let posV := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v
    let (y0, y1) : ℤ × ℤ := if g then (15, 16) else (7, 8)
    detourOf φ σ v s g = [shiftCell posV (rotCell s (18, y0)),
      shiftCell posV (rotCell s (18, y1))] := by
  unfold detourOf; dsimp only; simp only [h, ↓reduceIte]

end Papers.arxiv_2506_21281
