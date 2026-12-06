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

public import Papers.arxiv_2506_21281.GridHamWellFormed
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Local Edge Classification for Vertex and Route Macrocells in `toUnitGrid`

This module classifies every undirected edge of `toUnitGrid φ` incident to a point inside:
- a vertex macrocell (`toUnitGrid_vertex_edge_classify`), and
- an interior route macrocell (`toUnitGrid_route_edge_classify`).

These two local classification theorems isolate every vertex tile and every corridor cut cleanly
for the backward soundness proof in `GridHamMain.lean`.

## Main results

* `Papers.arxiv_2506_21281.toUnitGrid_vertex_edge_classify`: every edge incident to a vertex
  macrocell is either an internal edge of that tile or a border seam edge.
* `Papers.arxiv_2506_21281.toUnitGrid_route_edge_classify`: every edge incident to an interior
  route macrocell is either an internal edge of that route tile or one of its incoming/outgoing
  border seam edges.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

private theorem getElem_rec_irrel (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
    (h1 h2 : n < l.length) : l[n]'h1 = l[n]'h2 := rfl

private theorem getElem_rt_irrel (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
    (h1 h2 : n < l.length) : (l[n]'h1).2.2.2 = (l[n]'h2).2.2.2 := rfl

private theorem seamEdges_elim {c1 c2 : ℤ × ℤ} {inT : Bool} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (hseam : e ∈ seamEdges c1 (unitStepDir c1 c2) inT) :
    ∃ y ∈ routeLanes inT,
      e = (shiftCell c1 (rotCell (unitStepDir c1 c2) (23, y)),
        shiftCell (ptAdd c1 (dirVec (unitStepDir c1 c2))) (rotCell (unitStepDir c1 c2) (0, y))) ∧
      inCell (rotCell (unitStepDir c1 c2) (23, y)) = true ∧
      inCell (rotCell (unitStepDir c1 c2) (0, y)) = true := by
  rw [seamEdges_eq_map] at hseam
  rcases List.mem_map.mp hseam with ⟨y, hy, rfl⟩
  have hyb : 0 ≤ y ∧ y ≤ 23 := by cases inT <;> simp at hy <;> omega
  exact ⟨y, hy, rfl, by rw [inCell_rotCell, inCell_eq_true_iff]; omega,
    by rw [inCell_rotCell, inCell_eq_true_iff]; omega⟩

private theorem edgeAtSide_var_of_eq {e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))}
    {v : ℕ} {s : Fin 4} {rt : List (ℤ × ℤ)} (hrt : e.2.2.2 = rt)
    (hu : e.1.1 = v) (hlen : 2 ≤ rt.length)
    (hdir : unitStepDir (rt[0]'(by omega)) (rt[1]'(by omega)) = s) :
    edgeAtSide true v s e = true := by
  rcases e with ⟨⟨u, c⟩, ⟨pol, inT, r⟩⟩
  dsimp only at hrt hu; subst hrt
  rw [edgeAtSide_true_iff]; dsimp only
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact ⟨⟨hu, hlen⟩, hdir⟩

private theorem edgeAtSide_clause_of_eq {e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))}
    {v : ℕ} {s : Fin 4} {rt : List (ℤ × ℤ)} (hrt : e.2.2.2 = rt)
    (hc : e.1.2 = v) (hlen : 2 ≤ rt.length)
    (hdir : unitStepDir (rt[rt.length - 1]'(by omega)) (rt[rt.length - 2]'(by omega)) = s) :
    edgeAtSide false v s e = true := by
  rcases e with ⟨⟨u, c⟩, ⟨pol, inT, r⟩⟩
  dsimp only at hrt hc; subst hrt
  rw [edgeAtSide_false_iff]; dsimp only
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact ⟨⟨hc, hlen⟩, hdir⟩

private theorem vEdge_of_vTile (φ : CNF ℕ) {v v' : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv' : v' ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {p w : ℤ × ℤ} (hp : inCell p = true) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (hev' : e ∈ emitVertexTileEdges (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing (compiledEdges φ)
      (toConnectedPlanarThreeSAT φ).formula.distinctVars.length v')
    (hEq : e = (shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p, w) ∨
      e = (w, shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p))
    {kv : CoreKind} {rv : Fin 4}
    (hkr_v : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (kv, rv)) :
    ∃ q, w = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) q ∧
      hasUndirEdge (vertexTileEdges kv rv
        (vertexActSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
        (vertexTreeSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)) p q =
        true := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  set numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  set edgeData := compiledEdges φ
  rw [emitVertexTileEdges_eq_map] at hev'
  rcases hkr' : chooseCore (decide (v' < numVars))
    (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexPolSide edgeData (decide (v' < numVars)) v') with ⟨k', r'⟩
  rw [hkr'] at hev'; dsimp only at hev'
  rcases List.mem_map.mp hev' with ⟨⟨a0, b0⟩, he0, rfl⟩
  have hb' := vertexActSide_bounds φ hv'; dsimp only at hb'
  have hcc' := chooseCore_ok (decide (v' < numVars))
    (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexPolSide edgeData (decide (v' < numVars)) v') hb'.1 hb'.2.1
  rw [hkr'] at hcc'
  have hvt' := vertexTile_ok k' r' (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexTreeSide edgeData (decide (v' < numVars)) v') hb'.2.2 (fun hne => (hcc'.2.2 hne).1)
  have he0' := hvt'.2.2.1 (a0, b0) he0
  have hin1 := hvt'.2.1 a0 he0'.2.1
  have hin2 := hvt'.2.1 b0 he0'.2.2
  rcases hEq with h1 | h2
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h1
    have hcell := shiftCell_inj hin1 hp ha
    have hv_eq := Graph.OrthogonalDrawing.drawingPosition_injOn hd hv' hv hcell.1
    subst hv_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hkr'.symm.trans hkr_v)
    refine ⟨b0, hb.symm, ?_⟩
    rw [hasUndirEdge_eq_true_iff]
    exact Or.inl (hcell.2 ▸ he0)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
    have hcell := shiftCell_inj hin2 hp hb
    have hv_eq := Graph.OrthogonalDrawing.drawingPosition_injOn hd hv' hv hcell.1
    subst hv_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hkr'.symm.trans hkr_v)
    refine ⟨a0, ha.symm, ?_⟩
    rw [hasUndirEdge_eq_true_iff]
    exact Or.inr (hcell.2 ▸ he0)

private theorem vEdge_of_rTile_absurd (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {p w : ℤ × ℤ} (hp : inCell p = true) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    {ed : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed : ed ∈ compiledEdges φ)
    (her : e ∈ emitRouteEdges ed.2.2.1 ed.2.2.2)
    (hEq : e = (shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p, w) ∨
      e = (w, shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p)) : False := by
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
  have hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
    rwa [compiledEdges_length] at hi'
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  generalize hrt_def :
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt at hpr
  have hrt' : ((compiledEdges φ)[i]'hi').2.2.2 = rt :=
    (getElem_rt_irrel (compiledEdges φ) i hi' _).trans hrt_def
  have her' : e ∈ emitRouteEdges ((compiledEdges φ)[i]'hi').2.2.1 rt := by
    rw [← hrt']; exact her
  simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap, List.mem_map] at her'
  rcases her' with ⟨t, ht, e0, he0, rfl⟩
  obtain ⟨k, hk, rfl, hmi, hne⟩ :=
    route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht
  have hrok := routeTile_ok _ _ ((compiledEdges φ)[i]'hi').2.2.1 hne
  have he0' := hrok.2.2.1 e0 he0
  have hmi' : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
    rw [hrt_def]; exact hmi
  rcases hEq with h1 | h2
  · exact (hdisj.2 i hi _ hmi').1 v hv
      (shiftCell_inj (hrok.2.1 e0.1 he0'.2.1) hp (Prod.mk.inj h1).1).1
  · exact (hdisj.2 i hi _ hmi').1 v hv
      (shiftCell_inj (hrok.2.1 e0.2 he0'.2.2) hp (Prod.mk.inj h2).2).1

private theorem vEdge_of_seam (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {p w : ℤ × ℤ} (hp : inCell p = true) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    {ed : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed : ed ∈ compiledEdges φ)
    (hes : e ∈ emitRouteSeams ed.2.2.1 ed.2.2.2)
    (hEq : e = (shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p, w) ∨
      e = (w, shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p)) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let isVar := decide (v < ψ.distinctVars.length)
    onCellBorder p = true ∧
      ∃ (i : ℕ) (hi : i < G.edges.length) (s : Fin 4) (y : ℤ),
        let ed0 := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
        edgeAtSide isVar v s ed0 = true ∧
        y ∈ routeLanes ed0.2.2.1 ∧
        ((isVar = true ∧ p = rotCell s (23, y) ∧
          w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s)) (rotCell s (0, y))) ∨
         (isVar = false ∧ p = rotCell s (23, 23 - y) ∧
          w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s))
            (rotCell (oppSide s) (23, y)))) := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  set numVars := ψ.distinctVars.length
  set posV := Graph.drawingPosition G d v
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
  have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  generalize hrt_def :
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt at hpr
  have hed_eq : (compiledEdges φ)[i]'hi' =
      (compiledEdges φ)[i]'(by rwa [compiledEdges_length]) :=
    getElem_rec_irrel (compiledEdges φ) i hi' _
  have hes' : e ∈ emitRouteSeams
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1 rt := by
    rw [← hrt_def, ← hed_eq]; exact hes
  simp only [emitRouteSeams_eq_flatMap, List.mem_flatMap] at hes'
  rcases hes' with ⟨⟨c1, c2⟩, hcp, hseam⟩
  obtain ⟨k, hk1, hc1', hc2'⟩ := mem_zip_tail_elim hcp
  have hc1 : c1 = rt[k]'(by omega) := hc1'.symm
  have hc2 : c2 = rt[k + 1]'hk1 := hc2'.symm
  have hadj_c : intGridGraph.Adj c1 c2 := hpr.2.2.2.2.2.2.2.2.2.2.1 (c1, c2) hcp
  have hc2_add : c2 = ptAdd c1 (dirVec (unitStepDir c1 c2)) := ptAdd_unitStepDir hadj_c
  obtain ⟨y, hy, rfl, hin23, hin0⟩ := seamEdges_elim hseam
  rcases hEq with h1 | h2
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h1
    have hcell := shiftCell_inj hin23 hp ha
    dsimp only at hcell
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hmi : c1 ∈ rt.tail.dropLast := by
        have hk_dl : k - 1 < rt.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; omega
        have hg : rt.tail.dropLast[k - 1]'hk_dl = c1 := by
          rw [List.getElem_dropLast, List.getElem_tail, hc1]; congr 1; omega
        rw [← hg]; exact List.getElem_mem hk_dl
      have hmi' : c1 ∈ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast :=
        by rw [hrt_def]; exact hmi
      exact (hdisj.2 i hi c1 hmi').1 v hv hcell.1
    subst hk0
    have hu_pos : c1 = Graph.drawingPosition G d
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 := by
      have hhd := hpr.2.2.2.2.2.2.2.2.1
      have hne : rt ≠ [] := by intro h; rw [h] at hhd; simp at hhd
      rw [List.head?_eq_some_head hne, List.head_eq_getElem hne] at hhd
      exact hc1.trans (Option.some.inj hhd)
    have hu_mem : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 ∈ G.vertices :=
      (hd.endpointsDeclared _ (hpr.1 ▸ List.getElem_mem hi)).1
    have hv_eq : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.1 = v :=
      Graph.OrthogonalDrawing.drawingPosition_injOn hd hu_mem hv (hu_pos.symm.trans hcell.1)
    have hlt : v < numVars := hv_eq ▸ hpr.2.1
    have hp_eq : p = rotCell (unitStepDir c1 c2) (23, y) := hcell.2.symm
    have hbor : onCellBorder p = true := by
      rw [hp_eq, onCellBorder_rotCell, onCellBorder_eq_true_iff]; simp
    refine ⟨hbor, i, hi, unitStepDir c1 c2, y, ?_, hy, Or.inl ⟨decide_eq_true hlt, hp_eq, ?_⟩⟩
    · rw [decide_eq_true hlt]
      exact edgeAtSide_var_of_eq hrt_def hv_eq hpr.2.2.2.2.2.2.2.1 (by rw [← hc1, ← hc2])
    · dsimp only at hb ⊢; rw [← hb, hcell.1]
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
    have hcell := shiftCell_inj hin0 hp hb
    dsimp only at hcell
    have hkL : k + 1 = rt.length - 1 := by
      by_contra hk_ne
      have hmi : c2 ∈ rt.tail.dropLast := by
        have hk_dl : k < rt.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; omega
        have hg : rt.tail.dropLast[k]'hk_dl = c2 := by
          rw [List.getElem_dropLast, List.getElem_tail, hc2]
        rw [← hg]; exact List.getElem_mem hk_dl
      have hmi' : c2 ∈ ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast :=
        by rw [hrt_def]; exact hmi
      exact (hdisj.2 i hi c2 hmi').1 v hv (hc2_add.symm ▸ hcell.1)
    have hc_pos : c2 = Graph.drawingPosition G d
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 := by
      have hlast := hpr.2.2.2.2.2.2.2.2.2.1
      have hne : rt ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hlast
      have : c2 = rt[rt.length - 1]'(by omega) := by rw [hc2]; congr 1
      exact this.trans (Option.some.inj hlast)
    have hc_mem : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 ∈ G.vertices :=
      (hd.endpointsDeclared _ (hpr.1 ▸ List.getElem_mem hi)).2
    have hv_eq : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).1.2 = v :=
      Graph.OrthogonalDrawing.drawingPosition_injOn hd hc_mem hv
        (hc_pos.symm.trans (hc2_add.symm ▸ hcell.1))
    have hnot_lt : ¬ v < numVars := by
      have hge := hpr.2.2.1; rw [hv_eq] at hge; exact Nat.not_lt.mpr hge
    set sC := oppSide (unitStepDir c1 c2)
    have hsC_eq : sC = unitStepDir c2 c1 := (unitStepDir_symm hadj_c).symm
    have hopp_sC : oppSide sC = unitStepDir c1 c2 := by
      change oppSide (oppSide (unitStepDir c1 c2)) = unitStepDir c1 c2
      generalize unitStepDir c1 c2 = d0; fin_cases d0 <;> decide
    have hp_eq : p = rotCell sC (23, 23 - y) := by
      rw [← rotCell_opp_port]; exact hcell.2.symm
    have hbor : onCellBorder p = true := by
      rw [hp_eq, onCellBorder_rotCell, onCellBorder_eq_true_iff]; simp
    have hc1_from_c2 : c1 = ptAdd posV (dirVec sC) := by
      rw [← hcell.1, ← hc2_add, hsC_eq]
      exact ptAdd_unitStepDir (intGridGraph.symm.symm _ _ hadj_c)
    refine ⟨hbor, i, hi, sC, y, ?_, hy, Or.inr ⟨decide_eq_false hnot_lt, hp_eq, ?_⟩⟩
    · rw [decide_eq_false hnot_lt]
      have h1' : rt[rt.length - 1]'(by omega) = c2 := by
        have hidx : rt.length - 1 = k + 1 := hkL.symm
        simp only [hidx]; exact hc2'
      have h2' : rt[rt.length - 2]'(by omega) = c1 := by
        have hidx : rt.length - 2 = k := by clear * - hkL hk1; omega
        simp only [hidx]; exact hc1'
      exact edgeAtSide_clause_of_eq hrt_def hv_eq hpr.2.2.2.2.2.2.2.1 (by rw [h1', h2', hsC_eq])
    · dsimp only at ha ⊢; rw [← ha, hopp_sC]; exact congrArg (shiftCell · _) hc1_from_c2

/-- Local edge classification inside a vertex macrocell: any edge of `toUnitGrid φ` incident to a
vertex `shiftCell (pos v) p` (`inCell p = true`) is either an edge of `v`'s own tile (when its
other endpoint is also in `pos v`) or a seam edge crossing out a border port of `pos v`. -/
theorem toUnitGrid_vertex_edge_classify (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {p w : ℤ × ℤ} (hp : inCell p = true)
    (hedge : (shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p, w) ∈ (toUnitGrid φ).edges ∨
      (w, shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) p) ∈ (toUnitGrid φ).edges) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let isVar := decide (v < ψ.distinctVars.length)
    let act := vertexActSide (compiledEdges φ) isVar v
    let tr := vertexTreeSide (compiledEdges φ) isVar v
    let pol := vertexPolSide (compiledEdges φ) isVar v
    let (k, r) := chooseCore isVar act pol
    (∃ q, w = shiftCell (Graph.drawingPosition G d v) q ∧
      hasUndirEdge (vertexTileEdges k r act tr) p q = true) ∨
    (onCellBorder p = true ∧
      ∃ (i : ℕ) (hi : i < G.edges.length) (s : Fin 4) (y : ℤ),
        let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
        edgeAtSide isVar v s ed = true ∧
        y ∈ routeLanes ed.2.2.1 ∧
        ((isVar = true ∧ p = rotCell s (23, y) ∧
          w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s)) (rotCell s (0, y))) ∨
         (isVar = false ∧ p = rotCell s (23, 23 - y) ∧
          w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s))
            (rotCell (oppSide s) (23, y))))) := by
  have hcheck : ∀ e ∈ (toUnitGrid φ).edges,
      (e = (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing v) p, w) ∨
       e = (w, shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing v) p)) →
      let inst := toConnectedPlanarThreeSAT φ
      let ψ := inst.formula
      let G := SAT.incidenceGraph ψ
      let d := inst.drawing
      let isVar := decide (v < ψ.distinctVars.length)
      let act := vertexActSide (compiledEdges φ) isVar v
      let tr := vertexTreeSide (compiledEdges φ) isVar v
      let pol := vertexPolSide (compiledEdges φ) isVar v
      let (k, r) := chooseCore isVar act pol
      (∃ q, w = shiftCell (Graph.drawingPosition G d v) q ∧
        hasUndirEdge (vertexTileEdges k r act tr) p q = true) ∨
      (onCellBorder p = true ∧
        ∃ (i : ℕ) (hi : i < G.edges.length) (s : Fin 4) (y : ℤ),
          let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
          edgeAtSide isVar v s ed = true ∧
          y ∈ routeLanes ed.2.2.1 ∧
          ((isVar = true ∧ p = rotCell s (23, y) ∧
            w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s)) (rotCell s (0, y))) ∨
           (isVar = false ∧ p = rotCell s (23, 23 - y) ∧
            w = shiftCell (ptAdd (Graph.drawingPosition G d v) (dirVec s))
              (rotCell (oppSide s) (23, y))))) := by
    intro e he hEq
    rcases hkr_v : chooseCore
      (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) with ⟨kv, rv⟩
    dsimp only
    rw [hkr_v]
    dsimp only
    rw [toUnitGrid_edges_eq] at he
    simp only [List.mem_append, List.mem_flatMap] at he
    rcases he with (⟨v', hv', hev'⟩ | ⟨ed, hed, her⟩) | ⟨ed, hed, hes⟩
    · exact Or.inl (vEdge_of_vTile φ hv hv' hp hev' hEq hkr_v)
    · exact False.elim (vEdge_of_rTile_absurd φ hv hp hed her hEq)
    · exact Or.inr (vEdge_of_seam φ hv hp hed hes hEq)
  rcases hedge with h1 | h2
  · exact hcheck _ h1 (Or.inl rfl)
  · exact hcheck _ h2 (Or.inr rfl)

private theorem mem_tail_dropLast_of_lt {rt : List (ℤ × ℤ)} {k : ℕ} (hk : k + 2 < rt.length) :
    rt[k + 1]'(by omega) ∈ rt.tail.dropLast := by
  have hk_dl : k < rt.tail.dropLast.length := by
    rw [List.length_dropLast, List.length_tail]; omega
  have hg : rt.tail.dropLast[k]'hk_dl = rt[k + 1]'(by omega) := by
    rw [List.getElem_dropLast, List.getElem_tail]
  rw [← hg]; exact List.getElem_mem hk_dl

private theorem rEdge_of_vTile_absurd (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    {v' : ℕ} (hv' : v' ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (hev' : e ∈ emitVertexTileEdges (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing (compiledEdges φ)
      (toConnectedPlanarThreeSAT φ).formula.distinctVars.length v')
    (hEq : e = (shiftCell (rt[k + 1]'(by omega)) p, w) ∨
      e = (w, shiftCell (rt[k + 1]'(by omega)) p)) : False := by
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  set numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  set edgeData := compiledEdges φ
  have hmi_i : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast :=
    hrt ▸ mem_tail_dropLast_of_lt hk
  rw [emitVertexTileEdges_eq_map] at hev'
  rcases hkr' : chooseCore (decide (v' < numVars))
    (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexPolSide edgeData (decide (v' < numVars)) v') with ⟨k', r'⟩
  rw [hkr'] at hev'; dsimp only at hev'
  rcases List.mem_map.mp hev' with ⟨⟨a0, b0⟩, he0, rfl⟩
  have hb' := vertexActSide_bounds φ hv'; dsimp only at hb'
  have hcc' := chooseCore_ok (decide (v' < numVars))
    (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexPolSide edgeData (decide (v' < numVars)) v') hb'.1 hb'.2.1
  rw [hkr'] at hcc'
  have hvt' := vertexTile_ok k' r' (vertexActSide edgeData (decide (v' < numVars)) v')
    (vertexTreeSide edgeData (decide (v' < numVars)) v') hb'.2.2 (fun hne => (hcc'.2.2 hne).1)
  have he0' := hvt'.2.2.1 (a0, b0) he0
  rcases hEq with h1 | h2
  · exact (hdisj.2 i hi _ hmi_i).1 v' hv'
      (shiftCell_inj (hvt'.2.1 a0 he0'.2.1) hp (Prod.mk.inj h1).1).1.symm
  · exact (hdisj.2 i hi _ hmi_i).1 v' hv'
      (shiftCell_inj (hvt'.2.1 b0 he0'.2.2) hp (Prod.mk.inj h2).2).1.symm

private theorem compiledEdge_mem_route_elim (φ : CNF ℕ)
    {ed' : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed' : ed' ∈ compiledEdges φ) :
    ∃ (j : ℕ), j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length ∧
      ∃ (hj' : j < (compiledEdges φ).length) (rtj : List (ℤ × ℤ)),
        ed' = (compiledEdges φ)[j]'hj' ∧
        ((compiledEdges φ)[j]'hj').2.2.2 = rtj := by
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hed'
  exact ⟨j, by rwa [compiledEdges_length] at hj', hj', _, rfl, rfl⟩

private theorem route_mid_ne_vertex (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {hi' : i < (compiledEdges φ).length} {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices) :
    rt[k + 1]'(by omega) ≠ Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v := by
  have hmi : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
    rw [getElem_rt_irrel (compiledEdges φ) i _ hi', hrt]
    exact mem_tail_dropLast_of_lt hk
  exact ((compiled_cells_disjoint φ).2 i hi _ hmi).1 v hv

private theorem route_mid_eq_index (φ : CNF ℕ) {i j : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {hi' : i < (compiledEdges φ).length} {hj' : j < (compiledEdges φ).length}
    {rt rtj : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt)
    (hrtj : ((compiledEdges φ)[j]'hj').2.2.2 = rtj)
    {k : ℕ} (hk : k + 2 < rt.length) {c : ℤ × ℤ}
    (hmj : c ∈ rtj.tail.dropLast) (hc : c = rt[k + 1]'(by omega)) :
    i = j := by
  by_contra hne_ij
  have hmi_i : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
    rw [getElem_rt_irrel (compiledEdges φ) i _ hi', hrt]
    exact mem_tail_dropLast_of_lt hk
  have hmj' : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
    rw [getElem_rt_irrel (compiledEdges φ) j _ hj', hrtj, ← hc]; exact hmj
  exact ((compiled_cells_disjoint φ).2 i hi _ hmi_i).2 j hj hne_ij hmj'

private theorem rEdge_of_rTile (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    {ed' : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed' : ed' ∈ compiledEdges φ)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (her' : e ∈ emitRouteEdges ed'.2.2.1 ed'.2.2.2)
    (hEq : e = (shiftCell (rt[k + 1]'(by omega)) p, w) ∨
      e = (w, shiftCell (rt[k + 1]'(by omega)) p)) :
    let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
    let sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
    let sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
    ∃ q, w = shiftCell (rt[k + 1]'(by omega)) q ∧
      hasUndirEdge (routeTileEdges sIn sOut inT) p q = true := by
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr; rw [hrt] at hpr
  obtain ⟨j, hj, hj', rtj, rfl, hrtj_def⟩ := compiledEdge_mem_route_elim φ hed'
  have hprj := compiledRoute_props φ j hj; dsimp only at hprj
  rw [getElem_rec_irrel (compiledEdges φ) j _ hj', hrtj_def] at hprj
  rw [hrtj_def] at her'
  simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap, List.mem_map] at her'
  rcases her' with ⟨t', ht', ⟨a0, b0⟩, he0, rfl⟩
  obtain ⟨k', hk', rfl, hmj, hne'⟩ :=
    route_triple_info hprj.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.2.2.2.1 ht'
  have hrok' := routeTile_ok _ _ ((compiledEdges φ)[j]'hj').2.2.1 hne'
  have he0' := hrok'.2.2.1 (a0, b0) he0
  have hin1 := hrok'.2.1 a0 he0'.2.1
  have hin2 := hrok'.2.1 b0 he0'.2.2
  have hcell_eq : rtj[k' + 1]'(by omega) = rt[k + 1]'(by omega) := by
    rcases hEq with h1 | h2
    · exact (shiftCell_inj hin1 hp (Prod.mk.inj h1).1).1
    · exact (shiftCell_inj hin2 hp (Prod.mk.inj h2).2).1
  have hij : i = j := route_mid_eq_index φ hi hj hrt hrtj_def hk hmj hcell_eq
  subst hij
  have hrt_eq : rtj = rt :=
    hrtj_def.symm.trans ((getElem_rt_irrel (compiledEdges φ) i _ _).trans hrt)
  subst hrt_eq
  have hk_eq : k' = k := by
    have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hpr.2.2.2.2.2.2.1
      (a₁ := ⟨k' + 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) hcell_eq)
    dsimp only at this; omega
  subst hk_eq
  rw [getElem_rec_irrel (compiledEdges φ) i hj' (by rwa [compiledEdges_length])] at he0
  rcases hEq with h1 | h2
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h1
    have hp_eq := shiftCell_right_inj _ ha
    refine ⟨b0, hb.symm, ?_⟩
    rw [hasUndirEdge_eq_true_iff]
    exact Or.inl (hp_eq ▸ he0)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
    have hp_eq := shiftCell_right_inj _ hb
    refine ⟨a0, ha.symm, ?_⟩
    rw [hasUndirEdge_eq_true_iff]
    exact Or.inr (hp_eq ▸ he0)

private theorem rEdge_of_seam_fwd (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    {ed' : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed' : ed' ∈ compiledEdges φ)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (hes' : e ∈ emitRouteSeams ed'.2.2.1 ed'.2.2.2)
    (h1 : e = (shiftCell (rt[k + 1]'(by omega)) p, w)) :
    let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
    let sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
    ∃ y ∈ routeLanes inT,
      p = rotCell sOut (23, y) ∧
      w = shiftCell (rt[k + 2]'hk) (rotCell sOut (0, y)) := by
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr; rw [hrt] at hpr
  set inst := toConnectedPlanarThreeSAT φ
  set G := SAT.incidenceGraph inst.formula
  set d := inst.drawing
  obtain ⟨j, hj, hj', rtj, rfl, hrtj_def⟩ := compiledEdge_mem_route_elim φ hed'
  have hprj := compiledRoute_props φ j hj; dsimp only at hprj
  rw [getElem_rec_irrel (compiledEdges φ) j _ hj', hrtj_def] at hprj
  rw [hrtj_def] at hes'
  simp only [emitRouteSeams_eq_flatMap, List.mem_flatMap] at hes'
  rcases hes' with ⟨⟨c1, c2⟩, hcp, hseam⟩
  obtain ⟨m, hm1, hc1', hc2'⟩ := mem_zip_tail_elim hcp
  have hc1 : c1 = rtj[m]'(by omega) := hc1'.symm
  have hc2 : c2 = rtj[m + 1]'hm1 := hc2'.symm
  have hadj_c : intGridGraph.Adj c1 c2 := hprj.2.2.2.2.2.2.2.2.2.2.1 (c1, c2) hcp
  have hc2_add : c2 = ptAdd c1 (dirVec (unitStepDir c1 c2)) := ptAdd_unitStepDir hadj_c
  obtain ⟨y, hy, rfl, hin23, _⟩ := seamEdges_elim hseam
  obtain ⟨ha, hb⟩ := Prod.mk.inj h1
  have hcell := shiftCell_inj hin23 hp ha
  dsimp only at hcell
  have hm0 : 0 < m := by
    by_contra hm_z
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hhd := hprj.2.2.2.2.2.2.2.2.1
    have hne : rtj ≠ [] := by intro h; rw [h] at hhd; simp at hhd
    rw [List.head?_eq_some_head hne, List.head_eq_getElem hne] at hhd
    have hc1_pos : c1 = Graph.drawingPosition G d ((compiledEdges φ)[j]'hj').1.1 :=
      hc1.trans (Option.some.inj hhd)
    have hu_mem : ((compiledEdges φ)[j]'hj').1.1 ∈ G.vertices := by
      have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
      exact (hd.endpointsDeclared _ (hprj.1 ▸ List.getElem_mem hj)).1
    exact route_mid_ne_vertex φ hi hrt hk hu_mem (hcell.1.symm.trans hc1_pos)
  have hmj : c1 ∈ rtj.tail.dropLast := by
    have hm_dl : m - 1 < rtj.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; omega
    have hg : rtj.tail.dropLast[m - 1]'hm_dl = c1 := by
      rw [List.getElem_dropLast, List.getElem_tail, hc1]
      have hidx : m - 1 + 1 = m := by omega
      simp only [hidx]
    rw [← hg]; exact List.getElem_mem hm_dl
  have hij : i = j := route_mid_eq_index φ hi hj hrt hrtj_def hk hmj hcell.1
  subst hij
  have hrt_eq : rtj = rt :=
    hrtj_def.symm.trans ((getElem_rt_irrel (compiledEdges φ) i _ _).trans hrt)
  subst hrt_eq
  have hm_eq : m = k + 1 := by
    have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hpr.2.2.2.2.2.2.1
      (a₁ := ⟨m, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) (hc1.symm.trans hcell.1))
    dsimp only at hidx; exact hidx
  subst hm_eq
  have hdir_eq : unitStepDir c1 c2 =
      unitStepDir (rtj[k + 1]'(by omega)) (rtj[k + 2]'hk) := by rw [hc1, hc2]
  rw [getElem_rec_irrel (compiledEdges φ) i hj' (by rwa [compiledEdges_length])] at hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [← hdir_eq]; exact hcell.2.symm
  · dsimp only at hb ⊢; rw [← hb, ← hc2_add, hdir_eq, hc2]

private theorem rEdge_of_seam_rev (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    {ed' : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed' : ed' ∈ compiledEdges φ)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (hes' : e ∈ emitRouteSeams ed'.2.2.1 ed'.2.2.2)
    (h2 : e = (w, shiftCell (rt[k + 1]'(by omega)) p)) :
    let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
    let sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
    ∃ y ∈ routeLanes inT,
      p = rotCell (oppSide sIn) (0, y) ∧
      w = shiftCell (rt[k]'(by omega)) (rotCell (oppSide sIn) (23, y)) := by
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr; rw [hrt] at hpr
  set inst := toConnectedPlanarThreeSAT φ
  set G := SAT.incidenceGraph inst.formula
  set d := inst.drawing
  obtain ⟨j, hj, hj', rtj, rfl, hrtj_def⟩ := compiledEdge_mem_route_elim φ hed'
  have hprj := compiledRoute_props φ j hj; dsimp only at hprj
  rw [getElem_rec_irrel (compiledEdges φ) j _ hj', hrtj_def] at hprj
  rw [hrtj_def] at hes'
  simp only [emitRouteSeams_eq_flatMap, List.mem_flatMap] at hes'
  rcases hes' with ⟨⟨c1, c2⟩, hcp, hseam⟩
  obtain ⟨m, hm1, hc1', hc2'⟩ := mem_zip_tail_elim hcp
  have hc1 : c1 = rtj[m]'(by omega) := hc1'.symm
  have hc2 : c2 = rtj[m + 1]'hm1 := hc2'.symm
  have hadj_c : intGridGraph.Adj c1 c2 := hprj.2.2.2.2.2.2.2.2.2.2.1 (c1, c2) hcp
  have hc2_add : c2 = ptAdd c1 (dirVec (unitStepDir c1 c2)) := ptAdd_unitStepDir hadj_c
  obtain ⟨y, hy, rfl, _, hin0⟩ := seamEdges_elim hseam
  obtain ⟨ha, hb⟩ := Prod.mk.inj h2
  have hcell := shiftCell_inj hin0 hp hb
  dsimp only at hcell
  have hc2_eq : c2 = rt[k + 1]'(by omega) := hc2_add.trans hcell.1
  have hmL : m + 1 < rtj.length - 1 := by
    by_contra hm_end
    have hm_eq : m + 1 = rtj.length - 1 := by omega
    have hlast := hprj.2.2.2.2.2.2.2.2.2.1
    have hne : rtj ≠ [] := by intro h; rw [h] at hlast; simp at hlast
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hlast
    have hc2_pos : c2 = Graph.drawingPosition G d ((compiledEdges φ)[j]'hj').1.2 := by
      have : c2 = rtj[rtj.length - 1]'(by omega) := by
        rw [hc2]
        have hidx : m + 1 = rtj.length - 1 := hm_eq
        simp only [hidx]
      exact this.trans (Option.some.inj hlast)
    have hc_mem : ((compiledEdges φ)[j]'hj').1.2 ∈ G.vertices := by
      have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
      exact (hd.endpointsDeclared _ (hprj.1 ▸ List.getElem_mem hj)).2
    exact route_mid_ne_vertex φ hi hrt hk hc_mem (hc2_eq.symm.trans hc2_pos)
  have hmj : c2 ∈ rtj.tail.dropLast := by
    have hm_dl : m < rtj.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; omega
    have hg : rtj.tail.dropLast[m]'hm_dl = c2 := by
      rw [List.getElem_dropLast, List.getElem_tail, hc2]
    rw [← hg]; exact List.getElem_mem hm_dl
  have hij : i = j := route_mid_eq_index φ hi hj hrt hrtj_def hk hmj hc2_eq
  subst hij
  have hrt_eq : rtj = rt :=
    hrtj_def.symm.trans ((getElem_rt_irrel (compiledEdges φ) i _ _).trans hrt)
  subst hrt_eq
  have hm_eq : m = k := by
    have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hpr.2.2.2.2.2.2.1
      (a₁ := ⟨m + 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) (hc2.symm.trans hc2_eq))
    dsimp only at hidx; omega
  subst hm_eq
  have hdir_eq : unitStepDir c1 c2 =
      oppSide (unitStepDir (rtj[m + 1]'(by omega)) (rtj[m]'(by omega))) := by
    have hsym := unitStepDir_symm (intGridGraph.symm.symm _ _ hadj_c)
    rw [hc1, hc2] at hsym ⊢
    exact hsym
  rw [getElem_rec_irrel (compiledEdges φ) i hj' (by rwa [compiledEdges_length])] at hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [← hdir_eq]; exact hcell.2.symm
  · dsimp only at ha ⊢; rw [← ha, hdir_eq, hc1]

private theorem rEdge_of_seam (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    {ed' : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))} (hed' : ed' ∈ compiledEdges φ)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (hes' : e ∈ emitRouteSeams ed'.2.2.1 ed'.2.2.2)
    (hEq : e = (shiftCell (rt[k + 1]'(by omega)) p, w) ∨
      e = (w, shiftCell (rt[k + 1]'(by omega)) p)) :
    let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
    let sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
    let sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
    (∃ y ∈ routeLanes inT,
      p = rotCell (oppSide sIn) (0, y) ∧
      w = shiftCell (rt[k]'(by omega)) (rotCell (oppSide sIn) (23, y))) ∨
    (∃ y ∈ routeLanes inT,
      p = rotCell sOut (23, y) ∧
      w = shiftCell (rt[k + 2]'hk) (rotCell sOut (0, y))) := by
  rcases hEq with h1 | h2
  · exact Or.inr (rEdge_of_seam_fwd φ hi hrt hk hp hed' hes' h1)
  · exact Or.inl (rEdge_of_seam_rev φ hi hrt hk hp hed' hes' h2)

/-- Local edge classification inside an interior route macrocell `rt[k + 1]` of edge `i`: any edge
of `toUnitGrid φ` incident to `shiftCell (rt[k + 1]) p` (`inCell p = true`) is either an edge of
that route tile, an incoming border seam edge from `rt[k]`, or an outgoing border seam edge to
`rt[k + 2]`. -/
theorem toUnitGrid_route_edge_classify (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {k : ℕ} (hk : k + 2 < rt.length) {p w : ℤ × ℤ} (hp : inCell p = true)
    (hedge : (shiftCell (rt[k + 1]'(by omega)) p, w) ∈ (toUnitGrid φ).edges ∨
      (w, shiftCell (rt[k + 1]'(by omega)) p) ∈ (toUnitGrid φ).edges) :
    let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
    let sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
    let sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
    (∃ q, w = shiftCell (rt[k + 1]'(by omega)) q ∧
      hasUndirEdge (routeTileEdges sIn sOut inT) p q = true) ∨
    (∃ y ∈ routeLanes inT,
      p = rotCell (oppSide sIn) (0, y) ∧
      w = shiftCell (rt[k]'(by omega)) (rotCell (oppSide sIn) (23, y))) ∨
    (∃ y ∈ routeLanes inT,
      p = rotCell sOut (23, y) ∧
      w = shiftCell (rt[k + 2]'hk) (rotCell sOut (0, y))) := by
  have hcheck : ∀ e ∈ (toUnitGrid φ).edges,
      (e = (shiftCell (rt[k + 1]'(by omega)) p, w) ∨
       e = (w, shiftCell (rt[k + 1]'(by omega)) p)) →
      let inT := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1
      let sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
      let sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
      (∃ q, w = shiftCell (rt[k + 1]'(by omega)) q ∧
        hasUndirEdge (routeTileEdges sIn sOut inT) p q = true) ∨
      (∃ y ∈ routeLanes inT,
        p = rotCell (oppSide sIn) (0, y) ∧
        w = shiftCell (rt[k]'(by omega)) (rotCell (oppSide sIn) (23, y))) ∨
      (∃ y ∈ routeLanes inT,
        p = rotCell sOut (23, y) ∧
        w = shiftCell (rt[k + 2]'hk) (rotCell sOut (0, y))) := by
    intro e he hEq
    rw [toUnitGrid_edges_eq] at he
    simp only [List.mem_append, List.mem_flatMap] at he
    rcases he with (⟨v', hv', hev'⟩ | ⟨ed', hed', her'⟩) | ⟨ed', hed', hes'⟩
    · exact False.elim (rEdge_of_vTile_absurd φ hi hrt hk hp hv' hev' hEq)
    · exact Or.inl (rEdge_of_rTile φ hi hrt hk hp hed' her' hEq)
    · exact Or.inr (rEdge_of_seam φ hi hrt hk hp hed' hes' hEq)
  rcases hedge with h1 | h2
  · exact hcheck _ h1 (Or.inl rfl)
  · exact hcheck _ h2 (Or.inr rfl)

end Papers.arxiv_2506_21281
