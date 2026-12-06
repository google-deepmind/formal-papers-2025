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

public import Papers.arxiv_2506_21281.GridHamBackLocal
public import Papers.arxiv_2506_21281.GridHamClassify
import Papers.arxiv_2506_21281.GridHamForwardLocal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Backward Soundness Corridor Cut-Forcing for `toUnitGrid`

This module establishes the cycle-edge classification lemmas on vertex macrocells, the `arcs12`
left-port equivalence `arcs12_left_ports_eq`, and the E-corridor cut-forcing lemma
`eCorridor_cut_forces_clause` used in the backward soundness proof of `ThreeSAT → UnitGridHamCycle`.

## Main results

* `Papers.arxiv_2506_21281.vTile_mem_verts`: vertices of a vertex macrocell belong to
  `(toUnitGrid φ).verts`.
* `Papers.arxiv_2506_21281.vTile_int_cycle_nbr`: any Hamiltonian-cycle neighbor of an interior
  vertex-macrocell point lies inside the same vertex macrocell along an emitted tile edge.
* `Papers.arxiv_2506_21281.edge_ends_mem`: variable and clause endpoint bounds for compiled edges.
* `Papers.arxiv_2506_21281.arcs12_left_ports_eq`: the two outer ports `(18, 15)–(19, 15)` and
  `(18, 16)–(19, 16)` of a variable E-band are entered/exited together by any Hamiltonian cycle.
* `Papers.arxiv_2506_21281.eCorridor_cut_forces_clause`: if a Hamiltonian cycle does not enter a
  variable-side E-band, the corridor cut forces both clause-side E-band ports to be traversed.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

private theorem mem_fin4_list (s : Fin 4) : s ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases s <;> decide

private theorem hasCycleEdge_imp_edges (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {u v : ℤ × ℤ} (h : hasCycleEdge L u v) :
    (u, v) ∈ (toUnitGrid φ).edges ∨ (v, u) ∈ (toUnitGrid φ).edges := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hasCycleEdge_props hnd hL3 h).1
  rcases (hasCycleEdge_iff_pred_or_succ hnd hL3 hk v).mp h with rfl | rfl
  · set j := (k + L.length - 1) % L.length
    have hj : j < L.length := Nat.mod_lt _ (by omega)
    have hsucc : (j + 1) % L.length = k := by
      have h1 : (j + 1) % L.length = (k + L.length - 1 + 1) % L.length := by
        dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show k + L.length - 1 + 1 = k + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    have hs := (hstep j hj).2.symm
    have heq : L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k]'hk := by simp only [hsucc]
    rwa [heq] at hs
  · exact (hstep k hk).2

/-- Every point of the macrocell emitted at incidence vertex `v` lies in `(toUnitGrid φ).verts`. -/
theorem vTile_mem_verts (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {kv : CoreKind} {rv : Fin 4}
    (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (kv, rv))
    {p : ℤ × ℤ}
    (hp : p ∈ vertexTileVerts kv rv
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexTreeSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)) :
    shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v) p ∈ (toUnitGrid φ).verts := by
  rw [toUnitGrid_verts_eq]
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  rw [emitVertexTileVerts_eq_map, hkr]; dsimp only
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem ring_mem_verts (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {p : ℤ × ℤ} (hp : p ∈ ringVerts) :
    shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v) p ∈ (toUnitGrid φ).verts := by
  rw [toUnitGrid_verts_eq]
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  rw [emitVertexTileVerts_eq_map]
  refine List.mem_map.mpr ⟨p, ?_, rfl⟩
  rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append]
  exact List.mem_append_left _ (List.mem_append_left _ hp)

/-- Any Hamiltonian-cycle neighbor of an interior (non-border) point in vertex `v`'s macrocell
lies in the same macrocell along an undirected edge of `vertexTileEdges`. -/
theorem vTile_int_cycle_nbr (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {v : ℕ} (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {kv : CoreKind} {rv : Fin 4}
    (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (kv, rv))
    {p w : ℤ × ℤ} (hpin : inCell p = true) (hnb : onCellBorder p = false)
    (he : hasCycleEdge L (shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v) p) w) :
    ∃ q, w = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) q ∧
      hasUndirEdge (vertexTileEdges kv rv
        (vertexActSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
        (vertexTreeSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)) p q = true :=
  by
  have hcl := toUnitGrid_vertex_edge_classify φ hv hpin (hasCycleEdge_imp_edges φ hnd hL3 hstep he)
  dsimp only at hcl; rw [hkr] at hcl
  rcases hcl with h1 | ⟨hb, _⟩
  · exact h1
  · rw [hnb] at hb; exact Bool.noConfusion hb

/-- Endpoint membership and variable/clause index split for the `i`-th compiled edge. -/
theorem edge_ends_mem (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) :
    let G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
    let numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
    ((compiledEdges φ)[i]'hi').1.1 ∈ G.vertices ∧
    ((compiledEdges φ)[i]'hi').1.2 ∈ G.vertices ∧
    ((compiledEdges φ)[i]'hi').1.1 < numVars ∧
    numVars ≤ ((compiledEdges φ)[i]'hi').1.2 := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hpr
  have hm : ((compiledEdges φ)[i]'hi').1 ∈
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges := by
    rw [hpr.1]; exact List.getElem_mem hi
  exact ⟨(hd.endpointsDeclared _ hm).1, (hd.endpointsDeclared _ hm).2, hpr.2.1, hpr.2.2.1⟩

private theorem arcs12_tile_int_nbr (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {u : ℕ} (hu : u ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hvar : decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true)
    {sU : Fin 4} (hact : vertexActSide (compiledEdges φ) true u sU = true)
    {p0 w : ℤ × ℤ} (hp0 : p0 ∈ arcs12Verts) (hnb : onCellBorder p0 = false)
    (he : hasCycleEdge L (shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing u) (rotCell sU p0)) w) :
    ∃ q0, w = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing u) (rotCell sU q0) ∧
      hasUndirEdge (sideOuterEdges true true (vertexTreeSide (compiledEdges φ) true u sU))
        p0 q0 = true := by
  have hb := vertexActSide_bounds φ hu; dsimp only at hb
  set isVar := decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar u
  set tr := vertexTreeSide (compiledEdges φ) isVar u
  set pol := vertexPolSide (compiledEdges φ) isVar u
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨ku, ru⟩
  rw [hkr] at hcc; dsimp only at hcc
  have hpin : inCell (rotCell sU p0) = true := by
    rw [inCell_rotCell]
    exact List.all_eq_true.mp (by decide : arcs12Verts.all inCell = true) p0 hp0
  have hnb' : onCellBorder (rotCell sU p0) = false := by rw [onCellBorder_rotCell]; exact hnb
  obtain ⟨q, rfl, hq⟩ := vTile_int_cycle_nbr φ hnd hL3 hstep hu hkr hpin hnb' he
  rcases hasUndirEdge_vertexTileEdges_elim ku ru act tr hq with ⟨s', hs'⟩ | hcore
  · by_cases hs_eq : s' = sU
    · subst hs_eq
      rw [rotCell_subRot_zero] at hs'
      have hact' : act s' = true := by
        change vertexActSide (compiledEdges φ) _ u s' = true; rwa [hvar]
      have htr' : tr s' = vertexTreeSide (compiledEdges φ) true u s' := by
        change vertexTreeSide (compiledEdges φ) _ u s' = _; rw [hvar]
      rw [hcc.1.trans hvar, hact', htr'] at hs'
      exact ⟨rotCell (subRot 0 s') q, by rw [rotCell_subRot_zero'], hs'⟩
    · exact False.elim (sideOuter_other_side_disj sU s' (Ne.symm hs_eq) _ _ _ (Or.inl hp0) hs')
  · have hrb := (coreEdges_in_ringBox ku hcore).1
    rw [inRingBox_rotCell, inRingBox_rotCell, eBand_not_inRingBox (Or.inl hp0)] at hrb
    exact Bool.noConfusion hrb

private theorem arcs12_mem_verts (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {p0 : ℤ × ℤ} (hp0 : p0 ∈ arcs12Verts) :
    shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
      (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
        (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) p0) ∈ (toUnitGrid φ).verts := by
  have he := edge_ends_mem φ hi hi'; dsimp only at he
  have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hvs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
  have hb := vertexActSide_bounds φ he.1; dsimp only at hb
  set u := ((compiledEdges φ)[i]'hi').1.1
  set sU := unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
    (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))
  rcases hkr : chooseCore
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u)
      (vertexPolSide (compiledEdges φ)
        (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u) with ⟨ku, ru⟩
  have hcc := chooseCore_ok
    (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
    (vertexActSide (compiledEdges φ)
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u)
    (vertexPolSide (compiledEdges φ)
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u) hb.1 hb.2.1
  rw [hkr] at hcc; dsimp only at hcc
  refine vTile_mem_verts φ he.1 hkr ?_
  rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append]
  apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨sU, mem_fin4_list sU, List.mem_map.mpr ⟨p0, ?_, rfl⟩⟩
  have hvar : decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true := hvs.1
  rw [hcc.1.trans hvar]
  have hact_s : vertexActSide (compiledEdges φ)
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u sU = true := by
    rw [hvar]; exact hvs.2.2.1
  rw [hact_s, sideBandVerts_eq_append]; simp only [↓reduceIte]
  exact List.mem_append_right _ hp0

/-- The two variable-side E-band outer ports `(18, 15)–(19, 15)` and `(18, 16)–(19, 16)` are
either both present or both absent in any Hamiltonian cycle `L` of `toUnitGrid φ`. -/
theorem arcs12_left_ports_eq (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {i : ℕ} (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G inst.drawing ed.1.1
    let sU := unitStepDir (ed.2.2.2.getD 0 (0, 0)) (ed.2.2.2.getD 1 (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    hasCycleEdge L (ptU (18, 15)) (ptU (19, 15)) ↔ hasCycleEdge L (ptU (18, 16)) (ptU (19, 16)) :=
  by
  intro inst G ed posU sU ptU
  have he := edge_ends_mem φ hi hi'; dsimp only at he
  have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hvs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
  have hmemA : ∀ p0 ∈ arcs12Verts, ptU p0 ∈ L := fun p0 hp0 =>
    (hmem _).mpr (arcs12_mem_verts φ hi hi' hp0)
  have hsn := arcs12_side_nbrs (vertexTreeSide (compiledEdges φ) true ed.1.1 sU)
  have hnbr : ∀ p0 ∈ arcs12Verts, onCellBorder p0 = false →
      ∀ w, hasCycleEdge L (ptU p0) w →
        ∃ q0, w = ptU q0 ∧
          hasUndirEdge (sideOuterEdges true true (vertexTreeSide (compiledEdges φ) true ed.1.1 sU))
            p0 q0 = true := fun p0 hp0 hnb w hw =>
    arcs12_tile_int_nbr φ hnd hL3 hstep he.1 hvs.1 hvs.2.2.1 hp0 hnb hw
  exact arcs12_left_ports_iff hnd hL3 ptU
    (fun _ _ h => rotCell_inj sU (shiftCell_right_inj posU h))
    (hmemA (19, 14) (by decide)) (hmemA (19, 15) (by decide))
    (hmemA (19, 16) (by decide)) (hmemA (20, 16) (by decide))
    (fun w hw => by
      obtain ⟨q0, rfl, hq⟩ := hnbr (19, 14) (by decide) (by decide) w hw
      rcases hsn.1 q0 hq with rfl | rfl <;> simp)
    (fun w hw => by
      obtain ⟨q0, rfl, hq⟩ := hnbr (20, 16) (by decide) (by decide) w hw
      rcases hsn.2.1 q0 hq with rfl | rfl <;> simp)
    (fun w hw => by
      obtain ⟨q0, rfl, hq⟩ := hnbr (19, 15) (by decide) (by decide) w hw
      rcases hsn.2.2.1 q0 hq with rfl | rfl | rfl <;> simp)
    (fun w hw => by
      obtain ⟨q0, rfl, hq⟩ := hnbr (19, 16) (by decide) (by decide) w hw
      rcases hsn.2.2.2.1 q0 hq with rfl | rfl | rfl <;> simp)

private theorem mem_routeRailPath_of_triple {rt : List (ℤ × ℤ)} {k : ℕ} (hk : k + 2 < rt.length)
    {y : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ routeLanePts (unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega)))
      (unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)) y) :
    shiftCell (rt[k + 1]'(by omega)) p ∈ routeRailPath rt y := by
  have htrip : ((rt[k]'(by omega), rt[k + 1]'(by omega)), rt[k + 2]'hk) ∈
      (rt.zip rt.tail).zip rt.tail.tail := by
    have hk_len : k < ((rt.zip rt.tail).zip rt.tail.tail).length := by simp; omega
    have hg : ((rt.zip rt.tail).zip rt.tail.tail)[k]'hk_len =
        ((rt[k]'(by omega), rt[k + 1]'(by omega)), rt[k + 2]'hk) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hg]; exact List.getElem_mem hk_len
  exact List.mem_flatMap.mpr ⟨_, htrip, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

private theorem routeLanePts_head_last {sIn sOut : Fin 4} (hne : sIn ≠ sOut)
    {inT : Bool} {y : ℤ} (hy : y ∈ routeLanes inT) :
    rotCell (oppSide sIn) (0, y) ∈ routeLanePts sIn sOut y ∧
    rotCell sOut (23, y) ∈ routeLanePts sIn sOut y := by
  have hok := (routeTile_ok sIn sOut inT hne).2.2.2.2.2 y hy
  exact ⟨List.mem_of_head? hok.2.2.1, List.mem_of_getLast? hok.2.2.2⟩

private theorem arcs12Verts_inCell : arcs12Verts.all inCell = true := by decide
private theorem segPts7_inCell : (segPts (19, 7) (23, 7)).all inCell = true := by decide
private theorem segPts8_inCell : (segPts (19, 8) (23, 8)).all inCell = true := by decide

private theorem oppSide_inv (s : Fin 4) : oppSide (oppSide s) = s := by
  fin_cases s <;> decide

private theorem unitStepDir_eq_opp {p q : ℤ × ℤ} (h : intGridGraph.Adj p q) :
    unitStepDir p q = oppSide (unitStepDir q p) := by
  rw [unitStepDir_symm h, oppSide_inv]

private theorem routeLanes_subset_true (b : Bool) {y : ℤ} (h : y ∈ routeLanes b) :
    y ∈ routeLanes true := by
  cases b with
  | false =>
    simp only [routeLanes_false, routeLanes_true, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | true => exact h

private def eCorridorS (posU posC : ℤ × ℤ) (sU sC : Fin 4) (rt : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  arcs12Verts.map (fun p => shiftCell posU (rotCell sU p)) ++
    routeRailPath rt 15 ++ routeRailPath rt 16 ++
    (segPts (19, 7) (23, 7)).map (fun p => shiftCell posC (rotCell sC p)) ++
    (segPts (19, 8) (23, 8)).map (fun p => shiftCell posC (rotCell sC p))

private abbrev ePosU (φ : CNF ℕ) {i : ℕ} (hi' : i < (compiledEdges φ).length) : ℤ × ℤ :=
  Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
    (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1

private abbrev ePosC (φ : CNF ℕ) {i : ℕ} (hi' : i < (compiledEdges φ).length) : ℤ × ℤ :=
  Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
    (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.2

private abbrev eCorridorSAt (φ : CNF ℕ) {i : ℕ} (hi' : i < (compiledEdges φ).length)
    (rt : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  eCorridorS (ePosU φ hi') (ePosC φ hi')
    (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)))
    (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))) rt

private theorem compiledRoute_steps (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    rt.Nodup ∧ 2 ≤ rt.length ∧
    (∀ h0 : 0 < rt.length, rt[0]'h0 = ePosU φ hi') ∧
    (∀ hL : rt.length - 1 < rt.length, rt[rt.length - 1]'hL = ePosC φ hi') ∧
    (∀ (h0 : 0 < rt.length) (h1 : 1 < rt.length), sU = unitStepDir (rt[0]'h0) (rt[1]'h1)) ∧
    (∀ (h1 : rt.length - 1 < rt.length) (h2 : rt.length - 2 < rt.length),
      sC = unitStepDir (rt[rt.length - 1]'h1) (rt[rt.length - 2]'h2)) ∧
    (∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) ∧
    (∀ (k : ℕ) (hk : k + 1 < rt.length),
      intGridGraph.Adj (rt[k]'(by omega)) (rt[k + 1]'hk)) := by
  intro sU sC
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) i _ hi', hrt] at hpr
  have hrt_nd := hpr.2.2.2.2.2.2.1
  have hrt_len := hpr.2.2.2.2.2.2.2.1
  have hrt_hd := hpr.2.2.2.2.2.2.2.2.1
  have hrt_last := hpr.2.2.2.2.2.2.2.2.2.1
  have hrt_unit := hpr.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hrt_nd, hrt_len, fun h0 => ?_, fun hL => ?_, fun h0 h1 => ?_, fun h1 h2 => ?_,
    hrt_unit, fun k hk => hrt_unit (rt[k]'(by omega), rt[k + 1]'hk) ?_⟩
  · have hne : rt ≠ [] := List.ne_nil_of_length_pos h0
    rw [List.head?_eq_some_head hne, List.head_eq_getElem hne] at hrt_hd
    exact Option.some.inj hrt_hd
  · have hne : rt ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hrt_last
    exact Option.some.inj hrt_last
  · dsimp only [sU]; rw [List.getD_eq_getElem rt (0, 0) h0, List.getD_eq_getElem rt (0, 0) h1]
  · dsimp only [sC]; rw [List.getD_eq_getElem rt (0, 0) h1, List.getD_eq_getElem rt (0, 0) h2]
  · have hkl : k < (rt.zip rt.tail).length := by simp; omega
    have hg : (rt.zip rt.tail)[k]'hkl = (rt[k]'(by omega), rt[k + 1]'hk) := by
      simp only [List.getElem_zip, List.getElem_tail]
    change (rt[k]'(by omega), rt[k + 1]'hk) ∈ rt.zip rt.tail
    rw [← hg]; exact List.getElem_mem hkl

private theorem eCorridor_seam_from_U (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {y : ℤ} (hy : y = 15 ∨ y = 16) :
    shiftCell (ptAdd (ePosU φ hi') (dirVec (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)))))
      (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) (0, y)) ∈
      eCorridorSAt φ hi' rt := by
  obtain ⟨hrt_nd, hrt_len, hrt0, hrtL, hsU_eq, hsC_eq, _, hadj_step⟩ :=
    compiledRoute_steps φ hi hi' hrt
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  have hpt1 : ptAdd (ePosU φ hi') (dirVec sU) = rt[1]'(by omega) := by
    rw [← hrt0 (by omega), hsU_eq (by omega) (by omega)]
    exact (ptAdd_unitStepDir (hadj_step 0 (by omega))).symm
  change shiftCell (ptAdd (ePosU φ hi') (dirVec sU)) (rotCell sU (0, y)) ∈ eCorridorSAt φ hi' rt
  rw [hpt1]
  by_cases hlen2 : rt.length = 2
  · have h1L : rt[1]'(by omega) = ePosC φ hi' := by
      have hidx : rt.length - 1 = 1 := by omega
      simpa only [hidx] using hrtL (by omega)
    have hsU_opp : sU = oppSide sC := by
      rw [hsU_eq (by omega) (by omega), hsC_eq (by omega) (by omega)]
      have h1 : rt.length - 1 = 1 := by omega
      have h2 : rt.length - 2 = 0 := by omega
      simp only [h1, h2]; exact unitStepDir_eq_opp (hadj_step 0 (by omega))
    rw [h1L, hsU_opp, rotCell_opp_port, oppSide_inv]
    simp only [eCorridorSAt, eCorridorS, List.mem_append]
    rcases hy with rfl | rfl
    · exact Or.inr (List.mem_map.mpr ⟨(23, 8), by decide, rfl⟩)
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨(23, 7), by decide, rfl⟩))
  · have h3 : 2 < rt.length := by omega
    have hne0 : unitStepDir (rt[1]'(by omega)) (rt[0]'(by omega)) ≠
        unitStepDir (rt[1]'(by omega)) (rt[2]'h3) := fun hEq => by
      have h02 := eq_of_unitStepDir_eq (intGridGraph.symm.symm _ _ (hadj_step 0 (by omega)))
        (hadj_step 1 h3) hEq
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, h3⟩) h02)
      dsimp only at this; omega
    have hs_eq : oppSide (unitStepDir (rt[1]'(by omega)) (rt[0]'(by omega))) = sU := by
      rw [hsU_eq (by omega) (by omega), unitStepDir_symm (hadj_step 0 (by omega)), oppSide_inv]
    have hyL : y ∈ routeLanes false := by rcases hy with rfl | rfl <;> decide
    have hrm := mem_routeRailPath_of_triple (k := 0) h3 (routeLanePts_head_last hne0 hyL).1
    rw [hs_eq] at hrm; simp only [eCorridorSAt, eCorridorS, List.mem_append]
    rcases hy with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr hrm)))
    · exact Or.inl (Or.inl (Or.inr hrm))

private theorem eCorridor_seam_from_C (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {y : ℤ} (hy : y = 15 ∨ y = 16) :
    shiftCell (ptAdd (ePosC φ hi')
      (dirVec (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)))))
      (rotCell (oppSide (unitStepDir (rt.getD (rt.length - 1) (0, 0))
        (rt.getD (rt.length - 2) (0, 0)))) (23, y)) ∈ eCorridorSAt φ hi' rt := by
  obtain ⟨hrt_nd, hrt_len, hrt0, hrtL, hsU_eq, hsC_eq, _, hadj_step⟩ :=
    compiledRoute_steps φ hi hi' hrt
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  have hpt2 : ptAdd (ePosC φ hi') (dirVec sC) = rt[rt.length - 2]'(by omega) := by
    rw [← hrtL (by omega), hsC_eq (by omega) (by omega)]
    exact (ptAdd_unitStepDir (intGridGraph.symm.symm _ _
      (by
        have h0 := hadj_step (rt.length - 2) (by omega)
        have heq : rt.length - 2 + 1 = rt.length - 1 := by omega
        simpa only [heq] using h0))).symm
  change shiftCell (ptAdd (ePosC φ hi') (dirVec sC)) (rotCell (oppSide sC) (23, y)) ∈
    eCorridorSAt φ hi' rt
  rw [hpt2]
  by_cases hlen2 : rt.length = 2
  · have h0U : rt[rt.length - 2]'(by omega) = ePosU φ hi' := by
      have : rt.length - 2 = 0 := by omega
      simpa only [this] using hrt0 (by omega)
    have hsC_opp : oppSide sC = sU := by
      rw [hsU_eq (by omega) (by omega), hsC_eq (by omega) (by omega)]
      have h1 : rt.length - 1 = 1 := by omega
      have h2 : rt.length - 2 = 0 := by omega
      simp only [h1, h2]; exact (unitStepDir_eq_opp (hadj_step 0 (by omega))).symm
    rw [h0U, hsC_opp]
    simp only [eCorridorSAt, eCorridorS, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr
      ⟨(23, y), by rcases hy with rfl | rfl <;> decide, rfl⟩))))
  · have h3 : (rt.length - 3) + 2 < rt.length := by omega
    have ha1 : rt.length - 3 + 1 = rt.length - 2 := by omega
    have ha2 : rt.length - 3 + 2 = rt.length - 1 := by omega
    have hadj_last : intGridGraph.Adj (rt[rt.length - 3 + 1]'(by omega))
        (rt[rt.length - 3 + 2]'h3) := by
      simpa only [Nat.add_assoc] using hadj_step (rt.length - 3 + 1) h3
    have hneL : unitStepDir (rt[rt.length - 3 + 1]'(by omega)) (rt[rt.length - 3]'(by omega)) ≠
        unitStepDir (rt[rt.length - 3 + 1]'(by omega)) (rt[rt.length - 3 + 2]'h3) := fun hEq => by
      have h02 := eq_of_unitStepDir_eq
        (intGridGraph.symm.symm _ _ (hadj_step (rt.length - 3) (by omega))) hadj_last hEq
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
        (a₁ := ⟨rt.length - 3, by omega⟩) (a₂ := ⟨rt.length - 3 + 2, h3⟩) h02)
      dsimp only at this; omega
    have hs_eq : unitStepDir (rt[rt.length - 3 + 1]'(by omega)) (rt[rt.length - 3 + 2]'h3) =
        oppSide sC := by
      rw [hsC_eq (by omega) (by omega), unitStepDir_eq_opp hadj_last]; simp only [ha1, ha2]
    have hyL : y ∈ routeLanes false := by rcases hy with rfl | rfl <;> decide
    have hrm := mem_routeRailPath_of_triple (k := rt.length - 3) h3
      (routeLanePts_head_last hneL hyL).2
    rw [hs_eq] at hrm; simp only [ha1] at hrm
    simp only [eCorridorSAt, eCorridorS, List.mem_append]
    rcases hy with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr hrm)))
    · exact Or.inl (Or.inl (Or.inr hrm))

private theorem eCorridor_bdry_var (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {p0 w : ℤ × ℤ} (hp0 : p0 ∈ arcs12Verts)
    (hedges :
      (shiftCell (ePosU φ hi') (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) p0),
        w) ∈ (toUnitGrid φ).edges ∨
      (w, shiftCell (ePosU φ hi')
        (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) p0)) ∈ (toUnitGrid φ).edges)
    (hw_not : w ∉ eCorridorSAt φ hi' rt) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let ptU p := shiftCell (ePosU φ hi') (rotCell sU p)
    (ptU p0, w) = (ptU (19, 15), ptU (18, 15)) ∨ (ptU p0, w) = (ptU (19, 16), ptU (18, 16)) := by
  intro sU ptU
  have he := edge_ends_mem φ hi hi'; dsimp only at he
  have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') hrt); dsimp only at hvs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
  have hb := vertexActSide_bounds φ he.1; dsimp only at hb
  set u := ((compiledEdges φ)[i]'hi').1.1
  rcases hkr : chooseCore
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u)
      (vertexPolSide (compiledEdges φ)
        (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u) with ⟨ku, ru⟩
  have hcc := chooseCore_ok
    (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
    (vertexActSide (compiledEdges φ)
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u)
    (vertexPolSide (compiledEdges φ)
      (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u) hb.1 hb.2.1
  rw [hkr] at hcc; dsimp only at hcc
  have hpin : inCell (rotCell sU p0) = true := by
    rw [inCell_rotCell]; exact List.all_eq_true.mp arcs12Verts_inCell p0 hp0
  have hcl := toUnitGrid_vertex_edge_classify φ he.1 hpin hedges
  dsimp only at hcl; rw [hkr] at hcl
  rcases hcl with ⟨q, rfl, hq⟩ | ⟨_, j, hj, s', y', _, hy', hseam⟩
  · rcases hasUndirEdge_vertexTileEdges_elim ku ru _ _ hq with ⟨s', hs'⟩ | hcore
    · by_cases hs_eq : s' = sU
      · subst hs_eq
        rw [rotCell_subRot_zero] at hs'
        have hvar : decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true :=
          hvs.1
        have hact_s : vertexActSide (compiledEdges φ)
            (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) u sU = true :=
          by rw [hvar]; exact hvs.2.2.1
        rw [hcc.1.trans hvar, hact_s] at hs'
        set q0 := rotCell (subRot 0 sU) q
        have hq_eq : q = rotCell sU q0 := (rotCell_subRot_zero' sU q).symm
        by_cases hqA : q0 ∈ arcs12Verts
        · exfalso; apply hw_not; rw [hq_eq]
          simp only [eCorridorSAt, eCorridorS, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨q0, hqA, rfl⟩))))
        · rcases (arcs12_side_nbrs _).2.2.2.2 p0 q0 hp0 hqA hs' with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
          · left; rw [hq_eq, hq0]
          · right; rw [hq_eq, hq0]
      · exact False.elim (sideOuter_other_side_disj sU s' (Ne.symm hs_eq) _ _ _ (Or.inl hp0) hs')
    · have hrb := (coreEdges_in_ringBox ku hcore).1
      rw [inRingBox_rotCell, inRingBox_rotCell, eBand_not_inRingBox (Or.inl hp0)] at hrb
      exact Bool.noConfusion hrb
  · exfalso
    rcases hseam with ⟨_, hp_eq, rfl⟩ | ⟨hF, _, _⟩
    · have hyT := routeLanes_subset_true _ hy'
      obtain ⟨hs_eq, hy1516⟩ := eBand_border_port_unique.1 sU s' p0 hp0 y' hyT hp_eq
      subst hs_eq; exact hw_not (eCorridor_seam_from_U φ hi hi' hrt hy1516)
    · rw [hvs.1] at hF; exact Bool.noConfusion hF

private theorem eCorridor_bdry_rail (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {y : ℤ} (hy : y = 15 ∨ y = 16)
    {u w : ℤ × ℤ} (huR : u ∈ routeRailPath rt y)
    (hedges : (u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)
    (hw_not : w ∉ eCorridorSAt φ hi' rt) : False := by
  obtain ⟨hrt_nd, hrt_len, hrt0, hrtL, hsU_eq, hsC_eq, hrt_unit, hadj_step⟩ :=
    compiledRoute_steps φ hi hi' hrt
  set posU := ePosU φ hi'
  set posC := ePosC φ hi'
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  rw [mem_routeRailPath_iff] at huR
  rcases huR with ⟨t, ht, p, hp, rfl⟩
  obtain ⟨k, hk, rfl, _, hne_dir⟩ := route_triple_info hrt_nd hrt_unit ht
  have hyL : y ∈ routeLanes ((compiledEdges φ)[i]'hi').2.2.1 := by
    cases ((compiledEdges φ)[i]'hi').2.2.1 <;> rcases hy with rfl | rfl <;> decide
  have hpin := (routeTile_ok _ _ _ hne_dir).2.1 p (List.mem_flatMap.mpr ⟨y, hyL, hp⟩)
  have hcl := toUnitGrid_route_edge_classify φ hi (cRoute_irrel (h1 := hi') hrt) hk hpin hedges
  dsimp only at hcl; rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcl
  have hlc := routeTile_lane_closed_and_port _ _ hne_dir ((compiledEdges φ)[i]'hi').2.2.1
  apply hw_not
  rcases hcl with ⟨q, rfl, hq⟩ | ⟨y', hy', hp_eq, rfl⟩ | ⟨y', hy', hp_eq, rfl⟩
  · have hrm := mem_routeRailPath_of_triple hk (hlc.1 y hyL p hp q hq)
    simp only [eCorridorSAt, eCorridorS, List.mem_append]
    rcases hy with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr hrm)))
    · exact Or.inl (Or.inl (Or.inr hrm))
  · have hy_eq : y' = y := hlc.2.1 y hyL y' hy' (hp_eq ▸ hp); subst hy_eq
    by_cases hk0 : k = 0
    · subst hk0
      have hs_eq : oppSide (unitStepDir (rt[0 + 1]'(by omega)) (rt[0]'(by omega))) = sU := by
        rw [hsU_eq (by omega) (by omega), unitStepDir_symm (hadj_step 0 (by omega)), oppSide_inv]
      rw [hs_eq, hrt0 (by omega)]; simp only [eCorridorSAt, eCorridorS, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr
        ⟨(23, y'), by rcases hy with rfl | rfl <;> decide, rfl⟩))))
    · have hk1 : (k - 1) + 2 < rt.length := by omega
      have ha1 : k - 1 + 1 = k := by omega
      have ha2 : k - 1 + 2 = k + 1 := by omega
      have hadjP : intGridGraph.Adj (rt[k - 1 + 1]'(by omega)) (rt[k - 1 + 2]'hk1) := by
        simpa only [Nat.add_assoc] using hadj_step (k - 1 + 1) hk1
      have hneP : unitStepDir (rt[k - 1 + 1]'(by omega)) (rt[k - 1]'(by omega)) ≠
          unitStepDir (rt[k - 1 + 1]'(by omega)) (rt[k - 1 + 2]'hk1) := fun hEq => by
        have h02 := eq_of_unitStepDir_eq
          (intGridGraph.symm.symm _ _ (hadj_step (k - 1) (by omega))) hadjP hEq
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
          (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k - 1 + 2, hk1⟩) h02)
        dsimp only at this; omega
      have hs_eq : unitStepDir (rt[k - 1 + 1]'(by omega)) (rt[k - 1 + 2]'hk1) =
          oppSide (unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))) := by
        rw [unitStepDir_eq_opp hadjP]; simp only [ha1, ha2]
      have hrm := mem_routeRailPath_of_triple (k := k - 1) hk1 (routeLanePts_head_last hneP hyL).2
      rw [hs_eq] at hrm; simp only [ha1] at hrm
      simp only [eCorridorSAt, eCorridorS, List.mem_append]
      rcases hy with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inr hrm)))
      · exact Or.inl (Or.inl (Or.inr hrm))
  · have hy_eq : y' = y := hlc.2.2 y hyL y' hy' (hp_eq ▸ hp); subst hy_eq
    by_cases hkL : k + 2 = rt.length - 1
    · have h2C : rt[k + 2]'hk = posC := by simp only [hkL]; exact hrtL (by omega)
      have hadjL : intGridGraph.Adj (rt[k + 1]'(by omega)) (rt[k + 2]'hk) := by
        simpa only [Nat.add_assoc] using hadj_step (k + 1) hk
      have hs_eq : unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk) = oppSide sC := by
        rw [hsC_eq (by omega) (by omega), unitStepDir_eq_opp hadjL]
        have hk1 : k + 1 = rt.length - 2 := by omega
        simp only [hkL, hk1]
      rw [hs_eq, h2C, rotCell_opp_port, oppSide_inv]
      simp only [eCorridorSAt, eCorridorS, List.mem_append]
      rcases hy with rfl | rfl
      · exact Or.inr (List.mem_map.mpr ⟨(23, 8), by decide, rfl⟩)
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨(23, 7), by decide, rfl⟩))
    · have hkN : (k + 1) + 2 < rt.length := by omega
      have hadjL : intGridGraph.Adj (rt[k + 1]'(by omega)) (rt[k + 2]'hk) := by
        simpa only [Nat.add_assoc] using hadj_step (k + 1) hk
      have hadjN : intGridGraph.Adj (rt[k + 1 + 1]'(by omega)) (rt[k + 1 + 2]'hkN) := by
        simpa only [Nat.add_assoc] using hadj_step (k + 1 + 1) hkN
      have hneN : unitStepDir (rt[k + 1 + 1]'(by omega)) (rt[k + 1]'(by omega)) ≠
          unitStepDir (rt[k + 1 + 1]'(by omega)) (rt[k + 1 + 2]'hkN) := fun hEq => by
        have h02 := eq_of_unitStepDir_eq (intGridGraph.symm.symm _ _ hadjL) hadjN hEq
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
          (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨k + 1 + 2, hkN⟩) h02)
        dsimp only at this; omega
      have hs_eq : oppSide (unitStepDir (rt[k + 1 + 1]'(by omega)) (rt[k + 1]'(by omega))) =
          unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk) :=
        (unitStepDir_eq_opp hadjL).symm
      have hrm := mem_routeRailPath_of_triple (k := k + 1) hkN (routeLanePts_head_last hneN hyL).1
      rw [hs_eq] at hrm; simp only [eCorridorSAt, eCorridorS, List.mem_append]
      rcases hy with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inr hrm)))
      · exact Or.inl (Or.inl (Or.inr hrm))

private theorem eCorridor_bdry_clause (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) {p0 w : ℤ × ℤ}
    (hp0 : p0 ∈ segPts (19, 7) (23, 7) ∨ p0 ∈ segPts (19, 8) (23, 8))
    (hedges :
      (shiftCell (ePosC φ hi')
        (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)))
          p0), w) ∈ (toUnitGrid φ).edges ∨
      (w, shiftCell (ePosC φ hi')
        (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)))
          p0)) ∈ (toUnitGrid φ).edges)
    (hw_not : w ∉ eCorridorSAt φ hi' rt) :
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptC p := shiftCell (ePosC φ hi') (rotCell sC p)
    (ptC p0, w) = (ptC (19, 7), ptC (18, 7)) ∨ (ptC p0, w) = (ptC (19, 8), ptC (18, 8)) := by
  intro sC ptC
  have he := edge_ends_mem φ hi hi'; dsimp only at he
  have hcs := edge_clauseSide_ok φ hi (cRoute_irrel (h1 := hi') hrt); dsimp only at hcs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcs
  have hb := vertexActSide_bounds φ he.2.1; dsimp only at hb
  set c := ((compiledEdges φ)[i]'hi').1.2
  rcases hkr : chooseCore
      (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c)
      (vertexPolSide (compiledEdges φ)
        (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c) with ⟨kc, rc⟩
  have hcc := chooseCore_ok
    (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
    (vertexActSide (compiledEdges φ)
      (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c)
    (vertexPolSide (compiledEdges φ)
      (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c) hb.1 hb.2.1
  rw [hkr] at hcc; dsimp only at hcc
  have hpin : inCell (rotCell sC p0) = true := by
    rw [inCell_rotCell]
    rcases hp0 with h | h
    · exact List.all_eq_true.mp segPts7_inCell p0 h
    · exact List.all_eq_true.mp segPts8_inCell p0 h
  have hcl := toUnitGrid_vertex_edge_classify φ he.2.1 hpin hedges
  dsimp only at hcl; rw [hkr] at hcl
  rcases hcl with ⟨q, rfl, hq⟩ | ⟨_, j, hj, s', y', _, hy', hseam⟩
  · rcases hasUndirEdge_vertexTileEdges_elim kc rc _ _ hq with ⟨s', hs'⟩ | hcore
    · by_cases hs_eq : s' = sC
      · subst hs_eq
        rw [rotCell_subRot_zero] at hs'
        have hclv : decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) =
            false := hcs.1
        have hact_s : vertexActSide (compiledEdges φ)
            (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c sC = true :=
          by rw [hclv]; exact hcs.2.2.1
        rw [hcc.1.trans hclv, hact_s] at hs'
        set q0 := rotCell (subRot 0 sC) q
        have hq_eq : q = rotCell sC q0 := (rotCell_subRot_zero' sC q).symm
        by_cases hq7 : q0 ∈ segPts (19, 7) (23, 7)
        · exfalso; apply hw_not; rw [hq_eq]; simp only [eCorridorSAt, eCorridorS, List.mem_append]
          exact Or.inl (Or.inr (List.mem_map.mpr ⟨q0, hq7, rfl⟩))
        · by_cases hq8 : q0 ∈ segPts (19, 8) (23, 8)
          · exfalso; apply hw_not; rw [hq_eq]; simp only [eCorridorSAt, eCorridorS, List.mem_append]
            exact Or.inr (List.mem_map.mpr ⟨q0, hq8, rfl⟩)
          · rcases clauseE_side_bdry _ hp0 ⟨hq7, hq8⟩ hs' with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
            · left; rw [hq_eq, hq0]
            · right; rw [hq_eq, hq0]
      · exact False.elim (sideOuter_other_side_disj sC s' (Ne.symm hs_eq) _ _ _ (Or.inr hp0) hs')
    · have hrb := (coreEdges_in_ringBox kc hcore).1
      rw [inRingBox_rotCell, inRingBox_rotCell, eBand_not_inRingBox (Or.inr hp0)] at hrb
      exact Bool.noConfusion hrb
  · exfalso
    rcases hseam with ⟨hT, _, _⟩ | ⟨_, hp_eq, rfl⟩
    · rw [hcs.1] at hT; exact Bool.noConfusion hT
    · have hyT := routeLanes_subset_true _ hy'
      obtain ⟨hs_eq, hy1516⟩ := eBand_border_port_unique.2 sC s' p0
        (List.mem_append.mpr hp0) y' hyT hp_eq
      subst hs_eq; exact hw_not (eCorridor_seam_from_C φ hi hi' hrt hy1516)

/-- E-corridor cut forcing: if a Hamiltonian cycle `L` of `toUnitGrid φ` does not traverse the
variable-side outer port `(18, 15)–(19, 15)` of compiled edge `i`, then it must traverse both
clause-side outer ports `(18, 7)–(19, 7)` and `(18, 8)–(19, 8)`. -/
theorem eCorridor_cut_forces_clause (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {i : ℕ} (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length)
    (hnvar : ¬ hasCycleEdge L
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) (18, 15)))
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) (19, 15)))) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let ed := (compiledEdges φ)[i]'hi'
    let posC := Graph.drawingPosition G inst.drawing ed.1.2
    let sC := unitStepDir (ed.2.2.2.getD (ed.2.2.2.length - 1) (0, 0))
      (ed.2.2.2.getD (ed.2.2.2.length - 2) (0, 0))
    let ptC p := shiftCell posC (rotCell sC p)
    hasCycleEdge L (ptC (18, 7)) (ptC (19, 7)) ∧ hasCycleEdge L (ptC (18, 8)) (ptC (19, 8)) := by
  intro inst G ed posC sC ptC
  let rt := ((compiledEdges φ)[i]'hi').2.2.2
  let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  let ptU p := shiftCell (ePosU φ hi') (rotCell sU p)
  have hnvar2 : ¬ hasCycleEdge L (ptU (18, 16)) (ptU (19, 16)) :=
    fun h => hnvar ((arcs12_left_ports_eq φ hnd hL3 hmem hstep hi hi').mpr h)
  have he := edge_ends_mem φ hi hi'; dsimp only at he
  let S : List (ℤ × ℤ) := eCorridorSAt φ hi' rt
  have hU_mem_L : ptU (19, 15) ∈ L :=
    (hmem _).mpr (arcs12_mem_verts φ hi hi' (p0 := (19, 15)) (by decide))
  have hring_mem_L : ptU (18, 15) ∈ L :=
    (hmem _).mpr (ring_mem_verts φ he.1 ((mem_ringVerts_rotCell sU (18, 15)).mpr (by decide)))
  have hring_not_S : ptU (18, 15) ∉ S := by
    intro hm
    have hin18 : inCell (rotCell sU (18, 15)) = true := by rw [inCell_rotCell]; decide
    simp only [S, eCorridorS, List.mem_append] at hm
    rcases hm with (((hA | h15) | h16) | h7) | h8
    · rcases List.mem_map.mp hA with ⟨q, hq, hEq⟩
      have hq_eq : q = (18, 15) := rotCell_inj sU (shiftCell_right_inj (ePosU φ hi') hEq)
      subst hq_eq; exact absurd hq (by decide)
    · exact routeRailPath_ne_v_1516 φ hi (rfl : ((compiledEdges φ)[i]'hi').2.2.2 = rt)
        (Or.inl rfl) h15 he.1 hin18 rfl
    · exact routeRailPath_ne_v_1516 φ hi (rfl : ((compiledEdges φ)[i]'hi').2.2.2 = rt)
        (Or.inr rfl) h16 he.1 hin18 rfl
    · rcases List.mem_map.mp h7 with ⟨q, hq, hEq⟩
      have hsc := shiftCell_inj
        (by rw [inCell_rotCell]; exact List.all_eq_true.mp segPts7_inCell q hq) hin18 hEq
      have := drawingPos_inj φ he.2.1 he.1 hsc.1; omega
    · rcases List.mem_map.mp h8 with ⟨q, hq, hEq⟩
      have hsc := shiftCell_inj
        (by rw [inCell_rotCell]; exact List.all_eq_true.mp segPts8_inCell q hq) hin18 hEq
      have := drawingPos_inj φ he.2.1 he.1 hsc.1; omega
  have hU_in_S : ptU (19, 15) ∈ S := by
    simp only [S, eCorridorS, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨(19, 15), by decide, rfl⟩))))
  have hcut := cut_two_ports_forced hnd hL3 (fun x => S.contains x)
    ⟨ptU (19, 15), hU_mem_L, List.contains_iff_mem.mpr hU_in_S⟩
    ⟨ptU (18, 15), hring_mem_L, by
      cases hc : S.contains (ptU (18, 15)) with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hring_not_S⟩
    (ptU (19, 15), ptU (18, 15)) (ptU (19, 16), ptU (18, 16))
    (ptC (19, 7), ptC (18, 7)) (ptC (19, 8), ptC (18, 8))
    (fun u w huS hwS huw => ?_) (fun h => hnvar (hasCycleEdge_symm h))
    (fun h => hnvar2 (hasCycleEdge_symm h))
  · exact ⟨hasCycleEdge_symm hcut.1, hasCycleEdge_symm hcut.2⟩
  · have hu_in : u ∈ S := List.contains_iff_mem.mp huS
    have hw_not : w ∉ S := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hwS; exact Bool.noConfusion hwS
    have hedges := hasCycleEdge_imp_edges φ hnd hL3 hstep huw
    simp only [S, eCorridorS, List.mem_append] at hu_in
    rcases hu_in with (((hA | h15) | h16) | h7) | h8
    · rcases List.mem_map.mp hA with ⟨p0, hp0, rfl⟩
      rcases eCorridor_bdry_var φ hi hi' rfl hp0 hedges hw_not with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact False.elim (eCorridor_bdry_rail φ hi hi' rfl (Or.inl rfl) h15 hedges hw_not)
    · exact False.elim (eCorridor_bdry_rail φ hi hi' rfl (Or.inr rfl) h16 hedges hw_not)
    · rcases List.mem_map.mp h7 with ⟨p0, hp0, rfl⟩
      rcases eCorridor_bdry_clause φ hi hi' rfl (Or.inl hp0) hedges hw_not with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
    · rcases List.mem_map.mp h8 with ⟨p0, hp0, rfl⟩
      rcases eCorridor_bdry_clause φ hi hi' rfl (Or.inr hp0) hedges hw_not with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))

end Papers.arxiv_2506_21281
