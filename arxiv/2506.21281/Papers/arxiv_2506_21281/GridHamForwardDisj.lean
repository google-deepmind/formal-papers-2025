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

public import Papers.arxiv_2506_21281.GridHamForwardLocal
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Forward Disjointness and Local Cycle Construction for `toUnitGrid`

This module proves the global disjointness of all local vertex macrocell cycles `localC φ σ v`
and spanning-tree rails `treeRail1 φ j`, `treeRail2 φ j`, as well as validity of each local cycle
and disjointness of all spanning-tree phantom slot pairs.

## Main results

* `Papers.arxiv_2506_21281.mem_bfsTree_lt`: every spanning-tree edge index lies below
  `G.edges.length`.
* `Papers.arxiv_2506_21281.treeRail_ok_at`: verified properties of `treeRailAt φ j y`.
* `Papers.arxiv_2506_21281.localC_ok`: each `localC φ σ v` is a valid `adjAt φ []`-cycle
  retaining all incident spanning-tree slots.
* `Papers.arxiv_2506_21281.localC_disj`, `Papers.arxiv_2506_21281.treeRail_disj_localC`,
  `Papers.arxiv_2506_21281.treeRails_disj`, `Papers.arxiv_2506_21281.treeSlots_disj`:
  complete pairwise disjointness needed for BFS tree splicing.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Spanning-Tree Indices and `treeRailAt` Specification -/

/-- Every edge index in `(bfsSpanningTree G).2` lies strictly below `G.edges.length`. -/
theorem mem_bfsTree_lt (φ : CNF ℕ) {j : ℕ}
    (hj : j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2) :
    j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length :=
  ((bfsSpanningTree_foldl_ind (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
    (fun _ _ => True) trivial fun _ _ _ _ _ _ _ _ _ _ _ => trivial).2.2.2 j hj).1

/-- Compiled `inTree` flag is `true` for every spanning-tree edge index `j`. -/
theorem compiled_inTree_of_mem_bfsTree (φ : CNF ℕ) {j : ℕ}
    (hj : j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hj' : j < (compiledEdges φ).length) :
    ((compiledEdges φ)[j]'hj').2.2.1 = true := by
  have hlt := mem_bfsTree_lt φ hj
  have hpr := compiledRoute_props φ j hlt; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hpr
  exact hpr.2.2.2.2.2.1.trans (List.contains_iff_mem.mpr hj)

private theorem treeRailPath_ok_at (φ : CNF ℕ) {j : ℕ}
    (hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hj' : j < (compiledEdges φ).length) {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[j]'hj').2.2.2 = rt)
    (hinT : ((compiledEdges φ)[j]'hj').2.2.1 = true) (y : ℤ) (hy78 : y = 7 ∨ y = 8) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing
    let ed := (compiledEdges φ)[j]'hj'
    let posU := Graph.drawingPosition G d ed.1.1
    let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let R := treeRailPath posU posC sU sC rt y
    R.Nodup ∧ 2 ≤ R.length ∧ R.head? = some (ptU (18, y)) ∧
    R.getLast? = some (ptC (18, 23 - y)) ∧
    (∀ (m : ℕ) (hm : m + 1 < R.length), adjReal φ (R[m]'(Nat.lt_of_succ_lt hm)) (R[m + 1]'hm)) ∧
    (∀ x, x ∈ R.tail.dropLast ↔
      x ∈ (segPts (19, y) (23, y)).map ptU ∨ x ∈ routeRailPath rt y ∨
      x ∈ (segPts (19, 23 - y) (23, 23 - y)).map ptC) := by
  have h := treeRailPath_ok φ hj (cRoute_irrel hrt)
    (by rw [getElem_irrel' (compiledEdges φ) j _ hj']; exact hinT) y hy78
  revert h
  generalize (by rwa [compiledEdges_length] : j < (compiledEdges φ).length) = p
  intro h; exact Subsingleton.elim p hj' ▸ h

/-- Unfolding equation for `treeSlotU φ j` at an in-bounds compiled edge index `j`. -/
theorem treeSlotU_eq (φ : CNF ℕ) {j : ℕ} (hj' : j < (compiledEdges φ).length) :
    treeSlotU φ j =
      (shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0))) (18, 7)),
       shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0))) (18, 8))) := by
  exact treeSlotU_eq_of_lt φ hj'

/-- Unfolding equation for `treeSlotC φ j` at an in-bounds compiled edge index `j`. -/
theorem treeSlotC_eq (φ : CNF ℕ) {j : ℕ} (hj' : j < (compiledEdges φ).length) :
    treeSlotC φ j =
      (shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.2)
        (rotCell (unitStepDir
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
            (0, 0))) (18, 16)),
       shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.2)
        (rotCell (unitStepDir
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
            (0, 0))) (18, 15))) := by
  exact treeSlotC_eq_of_lt φ hj'

/-- Verified properties of `treeRailAt φ j y` for `j ∈ (bfsSpanningTree G).2` and `y ∈ {7, 8}`. -/
theorem treeRail_ok_at (φ : CNF ℕ) {j : ℕ}
    (hj_mem : j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hj' : j < (compiledEdges φ).length)
    (y : ℤ) (hy78 : y = 7 ∨ y = 8) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing
    let ed := (compiledEdges φ)[j]'hj'
    let rt := ed.2.2.2
    let posU := Graph.drawingPosition G d ed.1.1
    let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let R := treeRailAt φ j y
    R.Nodup ∧ 2 ≤ R.length ∧
    R.head? = some (if y = 7 then (treeSlotU φ j).1 else (treeSlotU φ j).2) ∧
    R.getLast? = some (if y = 7 then (treeSlotC φ j).1 else (treeSlotC φ j).2) ∧
    (∀ (m : ℕ) (hm : m + 1 < R.length), adjReal φ (R[m]'(Nat.lt_of_succ_lt hm)) (R[m + 1]'hm)) ∧
    (∀ x, x ∈ R.tail.dropLast ↔
      x ∈ (segPts (19, y) (23, y)).map ptU ∨ x ∈ routeRailPath rt y ∨
      x ∈ (segPts (19, 23 - y) (23, 23 - y)).map ptC) := by
  have hj := mem_bfsTree_lt φ hj_mem
  have hinT := compiled_inTree_of_mem_bfsTree φ hj_mem hj'
  have hok := treeRailPath_ok_at φ hj hj' rfl hinT y hy78
  have hReq : treeRailAt φ j y =
      treeRailPath
        (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.1)
        (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.2)
        (unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0)))
        (unitStepDir
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
            (0, 0)))
        ((compiledEdges φ)[j]'hj').2.2.2 y :=
    treeRailAt_eq_of_lt φ hj' y
  have hU_eq : (if y = 7 then (treeSlotU φ j).1 else (treeSlotU φ j).2) =
      shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0))) (18, y)) := by
    rw [treeSlotU_eq φ hj']; rcases hy78 with rfl | rfl <;> rfl
  have hC_eq : (if y = 7 then (treeSlotC φ j).1 else (treeSlotC φ j).2) =
      shiftCell (Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j]'hj').1.2)
        (rotCell (unitStepDir
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
            (0, 0))) (18, 23 - y)) := by
    rw [treeSlotC_eq φ hj']; rcases hy78 with rfl | rfl <;> rfl
  dsimp only; rw [hReq, hU_eq, hC_eq]
  exact hok

/-! ### Section 2: Unified Geometric Classification `DetourLoc` and Disjointness -/

private theorem ringVerts_inCell {p : ℤ × ℤ} (h : p ∈ ringVerts) : inCell p = true :=
  List.all_eq_true.mp (by decide : ringVerts.all inCell = true) p h

private theorem ringVerts_not_inCoreBox {p : ℤ × ℤ} (h : p ∈ ringVerts) :
    inCoreBox p = false := by
  have hf := List.all_eq_true.mp (by decide : ringVerts.all (fun q => !inCoreBox q) = true) p h
  simp only [Bool.not_eq_true'] at hf; exact hf

private theorem sideBand_inCell {isVar inAct inTree : Bool} {p : ℤ × ℤ}
    (h : p ∈ sideBandVerts isVar inAct inTree) : inCell p = true := by
  have hg := List.all_eq_true.mp (sideBandVerts_geom isVar inAct inTree) p h
  simp only [Bool.and_eq_true] at hg; exact hg.1.1

private theorem sideBand_not_inCoreBox {isVar inAct inTree : Bool} {p : ℤ × ℤ}
    (h : p ∈ sideBandVerts isVar inAct inTree) : inCoreBox p = false := by
  have hg := List.all_eq_true.mp (sideBandVerts_geom isVar inAct inTree) p h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg; exact hg.1.2

private theorem sideBand_not_ringVerts {isVar inAct inTree : Bool} {p : ℤ × ℤ}
    (h : p ∈ sideBandVerts isVar inAct inTree) : p ∉ ringVerts := by
  have hg := List.all_eq_true.mp (sideBandVerts_geom isVar inAct inTree) p h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
  intro hr; rw [List.contains_iff_mem.mpr hr] at hg; exact Bool.noConfusion hg.2

private theorem mem_sideBand_arcs12 {q : ℤ × ℤ} (hq : q ∈ arcs12Verts) :
    q ∈ sideBandVerts true true false := by
  simp only [sideBandVerts_eq_append, ↓reduceIte, Bool.false_eq_true, List.nil_append]; exact hq

private theorem mem_sideBand_clauseE {q : ℤ × ℤ}
    (hq : q ∈ segPts (19, 7) (23, 7) ∨ q ∈ segPts (19, 8) (23, 8)) :
    q ∈ sideBandVerts false true false := by
  simp only [sideBandVerts_eq_append, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.mem_append]
  exact hq

private theorem mem_sideBand_treeVar {y : ℤ} (hy : y = 7 ∨ y = 8) {q : ℤ × ℤ}
    (hq : q ∈ segPts (19, y) (23, y)) : q ∈ sideBandVerts true false true := by
  simp only [sideBandVerts_eq_append, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.mem_append]
  rcases hy with rfl | rfl
  · exact Or.inl hq
  · exact Or.inr hq

private theorem mem_sideBand_treeClause {y : ℤ} (hy : y = 7 ∨ y = 8) {q : ℤ × ℤ}
    (hq : q ∈ segPts (19, 23 - y) (23, 23 - y)) : q ∈ sideBandVerts false false true := by
  simp only [sideBandVerts_eq_append, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_append]
  rcases hy with rfl | rfl
  · exact Or.inr hq
  · exact Or.inl hq

private inductive DetourLoc (φ : CNF ℕ) (σ : ℕ → Bool) (v : ℕ) (s : Fin 4) (x : ℤ × ℤ) : Prop
  | inCore (i : ℕ)
      (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
      (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
        some i)
      (kv : CoreKind) (rv : Fin 4)
      (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
        (vertexActSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
        (vertexPolSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (kv, rv))
      (m : Fin 3)
      (hm : m = if decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) then
        varCoreMode kv rv (vertexPolSide (compiledEdges φ) true v) (effVal φ σ v)
        else clauseCoreMode kv (subRot s rv))
      (hcs : subRot s rv ∈ (coreModeDetours kv m).map Prod.fst)
      (hcl : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false →
        i = chosenEdge φ σ v)
      (q : ℤ × ℤ) (hq : q ∈ (coreDetourAt kv m (subRot s rv)).tail.dropLast)
      (hx : x = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) (rotCell rv q))
  | inEVar (i : ℕ)
      (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
      (hi' : i < (compiledEdges φ).length)
      (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
        some i)
      (q : ℤ × ℤ) (hq : q ∈ arcs12Verts)
      (hmodeV : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true →
        effVal φ σ v = ((compiledEdges φ)[i]'hi').2.1 ∧
        (i ≠ chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2 → q ∈ arcs12Mode3L.tail.dropLast))
      (hmodeC : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false →
        i ≠ chosenEdge φ σ v ∧
        (effVal φ σ ((compiledEdges φ)[i]'hi').1.1 = ((compiledEdges φ)[i]'hi').2.1 →
          q ∈ arcs12Mode3R))
      (hx : x = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
        (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) q))
  | inERoute (i : ℕ)
      (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
      (hi' : i < (compiledEdges φ).length)
      (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
        some i)
      (y : ℤ) (hy : y = 15 ∨ y = 16)
      (hmodeV : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true →
        i = chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2)
      (hmodeC : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false →
        i ≠ chosenEdge φ σ v)
      (hx : x ∈ routeRailPath ((compiledEdges φ)[i]'hi').2.2.2 y)
  | inEClause (i : ℕ)
      (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
      (hi' : i < (compiledEdges φ).length)
      (hea : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s =
        some i)
      (q : ℤ × ℤ) (hq : q ∈ segPts (19, 7) (23, 7) ∨ q ∈ segPts (19, 8) (23, 8))
      (hmodeV : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true →
        i = chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2)
      (hmodeC : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false →
        i ≠ chosenEdge φ σ v)
      (hx : x = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.2)
        (rotCell (unitStepDir
          (((compiledEdges φ)[i]'hi').2.2.2.getD (((compiledEdges φ)[i]'hi').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[i]'hi').2.2.2.getD (((compiledEdges φ)[i]'hi').2.2.2.length - 2)
            (0, 0))) q))

private theorem detourOf_loc_of_mem (φ : CNF ℕ) {σ : ℕ → Bool} {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {s : Fin 4} {g : Bool} {x : ℤ × ℤ}
    (hx : x ∈ (detourOf φ σ v s g).tail.dropLast) :
    g = decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) ∧
    DetourLoc φ σ v s x := by
  have hiff := (detourOf_interior_iff φ s g x).mp hx
  dsimp only at hiff
  rcases hiff with ⟨hg, i, hi, hea, hbody⟩
  refine ⟨hg, ?_⟩
  have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hbody
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
  rw [hkr] at hcc hbody; dsimp only at hcc hbody
  obtain ⟨_, hvar_e, hcl_e⟩ := edgeAt_some_endpoints φ hea
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvar_e hcl_e
  by_cases hlt : v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  · have hisV : isVar = true := decide_eq_true hlt
    have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true :=
      hisV
    rw [hisV] at hbody; simp only [↓reduceIte] at hbody
    obtain ⟨hv_eq, hs_eq⟩ := hvar_e hlt
    have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') rfl)
    dsimp only at hvs; rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
    by_cases hneq : effVal φ σ v ≠ ((compiledEdges φ)[i]'hi').2.1
    · simp only [eq_true hneq, ↓reduceIte] at hbody
      rcases List.mem_map.mp hbody with ⟨q, hq, hqEq⟩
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
      have hpolT : vertexPolSide (compiledEdges φ) true v = pol := by
        change _ = vertexPolSide (compiledEdges φ) isVar v; rw [hisV]
      have hcs_mem : subRot s rv ∈
          (coreModeDetours kv (varCoreMode kv rv pol (effVal φ σ v))).map Prod.fst :=
        (varCoreMode_mem_iff kv rv pol (effVal φ σ v) (hcc.1.trans hisV) hkv_ne
          hcc_np.2.1 hcc_np.2.2.1 hcc_np.2.2.2.1 hcc_np.2.2.2.2.1 hcc_np.2.2.2.2.2
          (subRot s rv)).mpr ⟨hcs_canon, by rw [hpol_s]; exact hneq⟩
      exact DetourLoc.inCore i hi hea kv rv hkr (varCoreMode kv rv pol (effVal φ σ v))
        (by rw [hisV', hpolT]; simp) hcs_mem (fun h => by rw [hisV'] at h; exact Bool.noConfusion h)
        q hq hqEq.symm
    · simp only [eq_false hneq, ↓reduceIte] at hbody; push Not at hneq
      by_cases hch : i = chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2
      · simp only [eq_true hch, ↓reduceIte] at hbody
        rcases hbody with hA | hr15 | hC8 | hC7 | hr16
        · rcases List.mem_map.mp hA with ⟨q, hq, hqEq⟩
          exact DetourLoc.inEVar i hi hi' hea q hq
            (fun _ => ⟨hneq, fun hn => absurd hch hn⟩)
            (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hqEq.symm
        · exact DetourLoc.inERoute i hi hi' hea 15 (Or.inl rfl)
            (fun _ => hch) (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hr15
        · rcases List.mem_map.mp hC8 with ⟨q, hq, hqEq⟩
          exact DetourLoc.inEClause i hi hi' hea q (Or.inr hq)
            (fun _ => hch) (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hqEq.symm
        · rcases List.mem_map.mp hC7 with ⟨q, hq, hqEq⟩
          exact DetourLoc.inEClause i hi hi' hea q (Or.inl hq)
            (fun _ => hch) (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hqEq.symm
        · exact DetourLoc.inERoute i hi hi' hea 16 (Or.inr rfl)
            (fun _ => hch) (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hr16
      · simp only [eq_false hch, ↓reduceIte] at hbody
        rcases List.mem_map.mp hbody with ⟨q, hq, hqEq⟩
        have hqA : q ∈ arcs12Verts :=
          (arcs12Modes_ok.2.2.2.1.2 q).mp (List.mem_append_left _ hq)
        exact DetourLoc.inEVar i hi hi' hea q hqA (fun _ => ⟨hneq, fun _ => hq⟩)
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) hqEq.symm
  · have hisV : isVar = false := decide_eq_false hlt
    have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false :=
      hisV
    rw [hisV] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    obtain ⟨hv_eq, hs_eq⟩ := hcl_e hlt
    have hcs := edge_clauseSide_ok φ hi (cRoute_irrel (h1 := hi') rfl)
    dsimp only at hcs; rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcs
    by_cases hch : i = chosenEdge φ σ v
    · simp only [eq_true hch, ↓reduceIte] at hbody
      rcases List.mem_map.mp hbody with ⟨q, hq, hqEq⟩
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
      exact DetourLoc.inCore i hi hea kv rv hkr (clauseCoreMode kv (subRot s rv))
        (by rw [hisV']; simp) hcs_mem (fun _ => hch) q hq hqEq.symm
    · simp only [eq_false hch, ↓reduceIte] at hbody
      rcases hbody with h7 | hr16 | hmid | hr15 | h8
      · rcases List.mem_map.mp h7 with ⟨q, hq, hqEq⟩
        exact DetourLoc.inEClause i hi hi' hea q (Or.inl hq)
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) (fun _ => hch) hqEq.symm
      · exact DetourLoc.inERoute i hi hi' hea 16 (Or.inr rfl)
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) (fun _ => hch) hr16
      · rcases List.mem_map.mp hmid with ⟨q, hq, hqEq⟩
        have hqA : q ∈ arcs12Verts := by
          split_ifs at hq
          · exact (arcs12Modes_ok.2.2.2.1.2 q).mp (List.mem_append_right _ hq)
          · exact (arcs12Modes_ok.1.2.2.2.2.2 q).mp hq
        exact DetourLoc.inEVar i hi hi' hea q hqA
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h)
          (fun _ => ⟨hch, fun heq => by simpa only [eq_true heq, ↓reduceIte] using hq⟩) hqEq.symm
      · exact DetourLoc.inERoute i hi hi' hea 15 (Or.inl rfl)
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) (fun _ => hch) hr15
      · rcases List.mem_map.mp h8 with ⟨q, hq, hqEq⟩
        exact DetourLoc.inEClause i hi hi' hea q (Or.inr hq)
          (fun h => by rw [hisV'] at h; exact Bool.noConfusion h) (fun _ => hch) hqEq.symm

private theorem edge_endpoints_mem (φ : CNF ℕ) {i : ℕ}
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

private theorem edgeAt_eq_of_same_v_i (φ : CNF ℕ) {v i : ℕ} {s1 s2 : Fin 4}
    (h1 : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s1 =
      some i)
    (h2 : edgeAt φ (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s2 =
      some i) : s1 = s2 := by
  obtain ⟨_, hv1, hc1⟩ := edgeAt_some_endpoints φ h1
  obtain ⟨_, hv2, hc2⟩ := edgeAt_some_endpoints φ h2
  by_cases hlt : v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  · exact (hv1 hlt).2.symm.trans (hv2 hlt).2
  · exact (hc1 hlt).2.symm.trans (hc2 hlt).2

private theorem core_disj_side {c1 c2 p1 p2 : ℤ × ℤ} (h1 : inCoreBox p1 = true)
    (h2in : inCell p2 = true) (h2nc : inCoreBox p2 = false)
    (hEq : shiftCell c1 p1 = shiftCell c2 p2) : False := by
  have h := (shiftCell_inj (inCell_of_inCoreBox h1) h2in hEq).2
  rw [h, h2nc] at h1; exact Bool.noConfusion h1

private theorem core_disj_ring {c1 c2 p1 p2 : ℤ × ℤ} (h1 : inCoreBox p1 = true)
    (h2 : p2 ∈ ringVerts) (hEq : shiftCell c1 p1 = shiftCell c2 p2) : False :=
  core_disj_side h1 (ringVerts_inCell h2) (ringVerts_not_inCoreBox h2) hEq

private theorem side_disj_ring {c1 c2 : ℤ × ℤ} {s : Fin 4} {b1 b2 b3 : Bool} {q w : ℤ × ℤ}
    (hq : q ∈ sideBandVerts b1 b2 b3) (hw : w ∈ ringVerts)
    (hEq : shiftCell c1 (rotCell s q) = shiftCell c2 w) : False := by
  have h := (shiftCell_inj (by rw [inCell_rotCell]; exact sideBand_inCell hq)
    (ringVerts_inCell hw) hEq).2
  exact sideBand_not_ringVerts hq ((mem_ringVerts_rotCell s q).mp (h ▸ hw))

private theorem detourLoc_disj_core (φ : CNF ℕ) {σ : ℕ → Bool} {v1 v2 : ℕ}
    (hv1 : v1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {s1 s2 : Fin 4} (hne : (v1, s1) ≠ (v2, s2)) {x : ℤ × ℤ}
    {i1 : ℕ}
    {hea1 : edgeAt φ (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v1 s1
      = some i1}
    {kv1 : CoreKind} {rv1 : Fin 4}
    {hkr1 : chooseCore (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v1)
      (vertexPolSide (compiledEdges φ)
        (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v1) = (kv1, rv1)}
    {m1 : Fin 3}
    {hm1 : m1 = if decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) then
      varCoreMode kv1 rv1 (vertexPolSide (compiledEdges φ) true v1) (effVal φ σ v1)
      else clauseCoreMode kv1 (subRot s1 rv1)}
    {hcs1 : subRot s1 rv1 ∈ (coreModeDetours kv1 m1).map Prod.fst}
    {hcl1 : decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false →
      i1 = chosenEdge φ σ v1}
    {q1 : ℤ × ℤ} {hq1 : q1 ∈ (coreDetourAt kv1 m1 (subRot s1 rv1)).tail.dropLast}
    (hx1 : x = shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v1) (rotCell rv1 q1))
    (hl2 : DetourLoc φ σ v2 s2 x) : False := by
  have hbox1 : inCoreBox (rotCell rv1 q1) = true := by
    rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv1 m1 hcs1).2.2.2.2.2.2 q1 hq1).2.1
  cases hl2 with
  | inCore i2 hi2 hea2 kv2 rv2 hkr2 m2 hm2 hcs2 hcl2 q2 hq2 hx2 =>
    have hbox2 : inCoreBox (rotCell rv2 q2) = true := by
      rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv2 m2 hcs2).2.2.2.2.2.2 q2 hq2).2.1
    have hsc := shiftCell_inj (inCell_of_inCoreBox hbox1) (inCell_of_inCoreBox hbox2)
      (hx1.symm.trans hx2)
    have hv_eq : v1 = v2 := drawingPos_inj φ hv1 hv2 hsc.1
    subst hv_eq
    have hs_ne : s1 ≠ s2 := fun h => hne (by subst h; rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hkr1.symm.trans hkr2)
    have hq_eq : q1 = q2 := rotCell_inj rv1 hsc.2
    subst hq_eq
    cases hisV : decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) with
    | true =>
      have hm_eq : m1 = m2 := by rw [hm1, hm2, hisV]; rfl
      subst hm_eq
      have hsub_ne : subRot s1 rv1 ≠ subRot s2 rv1 := fun h => hs_ne (by
        have h0 := congrArg (addRot rv1) h; rwa [addRot_subRot, addRot_subRot] at h0)
      exact coreDetourAt_disj kv1 m1 hcs1 hcs2 hsub_ne q1 hq1 hq2
    | false =>
      have hi_eq : i1 = i2 := (hcl1 hisV).trans (hcl2 hisV).symm
      subst hi_eq
      exact hs_ne (edgeAt_eq_of_same_v_i φ hea1 hea2)
  | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
    have hsb := mem_sideBand_arcs12 hq2
    exact core_disj_side hbox1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb)
      (by rw [inCoreBox_rotCell]; exact sideBand_not_inCoreBox hsb) (hx1.symm.trans hx2)
  | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
    exact routeRailPath_ne_v_1516 φ hi2 (hi' := hi2') rfl hy2 hx2 hv1 (inCell_of_inCoreBox hbox1)
      hx1
  | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
    have hsb := mem_sideBand_clauseE hq2
    exact core_disj_side hbox1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb)
      (by rw [inCoreBox_rotCell]; exact sideBand_not_inCoreBox hsb) (hx1.symm.trans hx2)

private theorem same_edge_pair_ne_mode (φ : CNF ℕ) {v1 v2 i : ℕ} {s1 s2 : Fin 4}
    (hne : (v1, s1) ≠ (v2, s2))
    (hi' : i < (compiledEdges φ).length)
    (hea1 : edgeAt φ (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v1 s1
      = some i)
    (hea2 : edgeAt φ (decide (v2 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v2 s2
      = some i) :
    (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true ∧
      decide (v2 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false ∧
      v1 = ((compiledEdges φ)[i]'hi').1.1 ∧ v2 = ((compiledEdges φ)[i]'hi').1.2) ∨
    (decide (v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false ∧
      decide (v2 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true ∧
      v1 = ((compiledEdges φ)[i]'hi').1.2 ∧ v2 = ((compiledEdges φ)[i]'hi').1.1) := by
  obtain ⟨_, hv1, hc1⟩ := edgeAt_some_endpoints φ hea1
  obtain ⟨_, hv2, hc2⟩ := edgeAt_some_endpoints φ hea2
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hv1 hc1 hv2 hc2
  by_cases h1 : v1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length <;>
  by_cases h2 : v2 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  · have hv_eq : v1 = v2 := (hv1 h1).1.symm.trans (hv2 h2).1
    subst hv_eq; exact absurd (edgeAt_eq_of_same_v_i φ hea1 hea2) (fun h => hne (by subst h; rfl))
  · exact Or.inl ⟨decide_eq_true h1, decide_eq_false h2, (hv1 h1).1.symm, (hc2 h2).1.symm⟩
  · exact Or.inr ⟨decide_eq_false h1, decide_eq_true h2, (hc1 h1).1.symm, (hv2 h2).1.symm⟩
  · have hv_eq : v1 = v2 := (hc1 h1).1.symm.trans (hc2 h2).1
    subst hv_eq; exact absurd (edgeAt_eq_of_same_v_i φ hea1 hea2) (fun h => hne (by subst h; rfl))

private theorem detourLoc_disj (φ : CNF ℕ) {σ : ℕ → Bool} {v1 v2 : ℕ}
    (hv1 : v1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {s1 s2 : Fin 4} (hne : (v1, s1) ≠ (v2, s2)) {x : ℤ × ℤ}
    (hl1 : DetourLoc φ σ v1 s1 x) (hl2 : DetourLoc φ σ v2 s2 x) : False := by
  cases hl1 with
  | inCore i1 _ hea1 kv1 rv1 hkr1 m1 hm1 hcs1 hcl1 q1 hq1 hx1 =>
    exact detourLoc_disj_core φ hv1 hv2 hne (hea1 := hea1) (hkr1 := hkr1)
      (hm1 := hm1) (hcs1 := hcs1) (hcl1 := hcl1) (hq1 := hq1) hx1 hl2
  | inEVar i1 hi1 hi1' hea1 q1 hq1 hmodeV1 hmodeC1 hx1 =>
    have he1 := edge_endpoints_mem φ hi1 hi1'
    have hsb1 := mem_sideBand_arcs12 hq1
    have hin1 : inCell (rotCell (unitStepDir (((compiledEdges φ)[i1]'hi1').2.2.2.getD 0 (0, 0))
        (((compiledEdges φ)[i1]'hi1').2.2.2.getD 1 (0, 0))) q1) = true := by
      rw [inCell_rotCell]; exact sideBand_inCell hsb1
    cases hl2 with
    | inCore i2 _ hea2 kv2 rv2 hkr2 m2 hm2 hcs2 hcl2 q2 hq2 hx2 =>
      exact detourLoc_disj_core φ hv2 hv1 (Ne.symm hne) (hea1 := hea2) (hkr1 := hkr2)
        (hm1 := hm2) (hcs1 := hcs2) (hcl1 := hcl2) (hq1 := hq2) hx2
        (DetourLoc.inEVar i1 hi1 hi1' hea1 q1 hq1 hmodeV1 hmodeC1 hx1)
    | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
      exact routeRailPath_ne_v_1516 φ hi2 (hi' := hi2') rfl hy2 hx2 he1.1 hin1 hx1
    | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      have hsb2 := mem_sideBand_clauseE hq2
      have hsc := shiftCell_inj hin1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
        (hx1.symm.trans hx2)
      have hu_eq := drawingPos_inj φ he1.1 he2.2.1 hsc.1
      omega
    | inEVar i2 hi2 hi2' hea2 q2 hq2 hmodeV2 hmodeC2 hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      have hsb2 := mem_sideBand_arcs12 hq2
      have hsc := shiftCell_inj hin1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
        (hx1.symm.trans hx2)
      have hu_eq := drawingPos_inj φ he1.1 he2.1 hsc.1
      have hs_eq : unitStepDir (((compiledEdges φ)[i1]'hi1').2.2.2.getD 0 (0, 0))
            (((compiledEdges φ)[i1]'hi1').2.2.2.getD 1 (0, 0)) =
          unitStepDir (((compiledEdges φ)[i2]'hi2').2.2.2.getD 0 (0, 0))
            (((compiledEdges φ)[i2]'hi2').2.2.2.getD 1 (0, 0)) := by
        by_contra hne_s
        exact sideBandVerts_rot_disj _ _ hne_s true true false true true false q1 hsb1 q2 hsb2 hsc.2
      have hvs1 := edge_varSide_ok φ hi1 (cRoute_irrel (h1 := hi1') rfl)
      have hvs2 := edge_varSide_ok φ hi2 (cRoute_irrel (h1 := hi2') rfl)
      dsimp only at hvs1 hvs2
      have hi_eq : i1 = i2 := compiled_exit_sides_distinct φ hi1 hi2
        (by rw [getElem_irrel' (compiledEdges φ) i1 _ hi1', hvs1.1]; exact hvs1.2.1)
        (by rw [getElem_irrel' (compiledEdges φ) i1 _ hi1', hvs1.1, hu_eq, hs_eq]
            rw [getElem_irrel' (compiledEdges φ) i2 _ hi2']; exact hvs2.2.1)
      subst hi_eq
      have hq_eq : q1 = q2 := rotCell_inj _ (by rw [← hs_eq] at hsc; exact hsc.2)
      subst hq_eq
      have hnd3 := List.nodup_append.mp arcs12Modes_ok.2.2.2.1.1
      rcases same_edge_pair_ne_mode φ hne hi1' hea1 hea2 with
        ⟨hd1, hd2, hv1e, hv2e⟩ | ⟨hd1, hd2, hv1e, hv2e⟩
      · obtain ⟨heff, h3L⟩ := hmodeV1 hd1
        obtain ⟨hnc, h3R⟩ := hmodeC2 hd2
        rw [hv2e] at hnc
        exact hnd3.2.2 q1 (h3L hnc) q1 (h3R (by rw [← hv1e]; exact heff)) rfl
      · obtain ⟨heff, h3L⟩ := hmodeV2 hd2
        obtain ⟨hnc, h3R⟩ := hmodeC1 hd1
        rw [hv1e] at hnc
        exact hnd3.2.2 q1 (h3L hnc) q1 (h3R (by rw [← hv2e]; exact heff)) rfl
  | inERoute i1 hi1 hi1' hea1 y1 hy1 hmodeV1 hmodeC1 hx1 =>
    cases hl2 with
    | inCore i2 _ hea2 kv2 rv2 hkr2 m2 hm2 hcs2 hcl2 q2 hq2 hx2 =>
      exact detourLoc_disj_core φ hv2 hv1 (Ne.symm hne) (hea1 := hea2) (hkr1 := hkr2)
        (hm1 := hm2) (hcs1 := hcs2) (hcl1 := hcl2) (hq1 := hq2) hx2
        (DetourLoc.inERoute i1 hi1 hi1' hea1 y1 hy1 hmodeV1 hmodeC1 hx1)
    | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      exact routeRailPath_ne_v_1516 φ hi1 (hi' := hi1') rfl hy1 hx1 he2.1
        (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_arcs12 hq2)) hx2
    | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      exact routeRailPath_ne_v_1516 φ hi1 (hi' := hi1') rfl hy1 hx1 he2.2.1
        (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_clauseE hq2)) hx2
    | inERoute i2 hi2 hi2' hea2 y2 hy2 hmodeV2 hmodeC2 hx2 =>
      by_cases hi_eq : i1 = i2
      · subst hi_eq
        rcases same_edge_pair_ne_mode φ hne hi1' hea1 hea2 with
          ⟨hd1, hd2, _, hv2e⟩ | ⟨hd1, hd2, hv1e, _⟩
        · exact (hmodeC2 hd2) (by rw [hv2e]; exact hmodeV1 hd1)
        · exact (hmodeC1 hd1) (by rw [hv1e]; exact hmodeV2 hd2)
      · exact routeRailPath_disj_edges φ hi1 hi2 hi_eq (cRoute_irrel (h1 := hi1') rfl)
          (cRoute_irrel (h1 := hi2') rfl)
          (by rcases hy1 with rfl | rfl <;>
            cases ((compiledEdges φ)[i1]'(by rw [compiledEdges_length]; exact hi1)).2.2.1 <;>
              decide)
          (by rcases hy2 with rfl | rfl <;>
            cases ((compiledEdges φ)[i2]'(by rw [compiledEdges_length]; exact hi2)).2.2.1 <;>
              decide)
          hx1 hx2
  | inEClause i1 hi1 hi1' hea1 q1 hq1 hmodeV1 hmodeC1 hx1 =>
    have he1 := edge_endpoints_mem φ hi1 hi1'
    have hsb1 := mem_sideBand_clauseE hq1
    have hin1 : inCell (rotCell (unitStepDir
        (((compiledEdges φ)[i1]'hi1').2.2.2.getD (((compiledEdges φ)[i1]'hi1').2.2.2.length - 1)
          (0, 0))
        (((compiledEdges φ)[i1]'hi1').2.2.2.getD (((compiledEdges φ)[i1]'hi1').2.2.2.length - 2)
          (0, 0))) q1) = true := by
      rw [inCell_rotCell]; exact sideBand_inCell hsb1
    cases hl2 with
    | inCore i2 _ hea2 kv2 rv2 hkr2 m2 hm2 hcs2 hcl2 q2 hq2 hx2 =>
      exact detourLoc_disj_core φ hv2 hv1 (Ne.symm hne) (hea1 := hea2) (hkr1 := hkr2)
        (hm1 := hm2) (hcs1 := hcs2) (hcl1 := hcl2) (hq1 := hq2) hx2
        (DetourLoc.inEClause i1 hi1 hi1' hea1 q1 hq1 hmodeV1 hmodeC1 hx1)
    | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
      exact routeRailPath_ne_v_1516 φ hi2 (hi' := hi2') rfl hy2 hx2 he1.2.1 hin1 hx1
    | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      have hsb2 := mem_sideBand_arcs12 hq2
      have hsc := shiftCell_inj hin1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
        (hx1.symm.trans hx2)
      have hc_eq := drawingPos_inj φ he1.2.1 he2.1 hsc.1
      omega
    | inEClause i2 hi2 hi2' hea2 q2 hq2 hmodeV2 hmodeC2 hx2 =>
      have he2 := edge_endpoints_mem φ hi2 hi2'
      have hsb2 := mem_sideBand_clauseE hq2
      have hsc := shiftCell_inj hin1 (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
        (hx1.symm.trans hx2)
      have hc_eq := drawingPos_inj φ he1.2.1 he2.2.1 hsc.1
      have hs_eq : unitStepDir
            (((compiledEdges φ)[i1]'hi1').2.2.2.getD (((compiledEdges φ)[i1]'hi1').2.2.2.length - 1)
              (0, 0))
            (((compiledEdges φ)[i1]'hi1').2.2.2.getD (((compiledEdges φ)[i1]'hi1').2.2.2.length - 2)
              (0, 0)) =
          unitStepDir
            (((compiledEdges φ)[i2]'hi2').2.2.2.getD (((compiledEdges φ)[i2]'hi2').2.2.2.length - 1)
              (0, 0))
            (((compiledEdges φ)[i2]'hi2').2.2.2.getD (((compiledEdges φ)[i2]'hi2').2.2.2.length - 2)
              (0, 0)) := by
        by_contra hne_s
        exact sideBandVerts_rot_disj _ _ hne_s false true false false true false
          q1 hsb1 q2 hsb2 hsc.2
      have hcs1 := edge_clauseSide_ok φ hi1 (cRoute_irrel (h1 := hi1') rfl)
      have hcs2 := edge_clauseSide_ok φ hi2 (cRoute_irrel (h1 := hi2') rfl)
      dsimp only at hcs1 hcs2
      have hi_eq : i1 = i2 := compiled_exit_sides_distinct φ hi1 hi2
        (by rw [getElem_irrel' (compiledEdges φ) i1 _ hi1', hcs1.1]; exact hcs1.2.1)
        (by rw [getElem_irrel' (compiledEdges φ) i1 _ hi1', hcs1.1, hc_eq, hs_eq]
            rw [getElem_irrel' (compiledEdges φ) i2 _ hi2']; exact hcs2.2.1)
      subst hi_eq
      rcases same_edge_pair_ne_mode φ hne hi1' hea1 hea2 with
        ⟨hd1, hd2, _, hv2e⟩ | ⟨hd1, hd2, hv1e, _⟩
      · exact (hmodeC2 hd2) (by rw [hv2e]; exact hmodeV1 hd1)
      · exact (hmodeC1 hd1) (by rw [hv1e]; exact hmodeV2 hd2)

/-- Distinct vertex/side/slot detours have pairwise disjoint interiors. -/
theorem detourOf_disj_all (φ : CNF ℕ) (σ : ℕ → Bool) {v1 v2 : ℕ}
    (hv1 : v1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {s1 s2 : Fin 4} {g1 g2 : Bool} (hne : (v1, s1, g1) ≠ (v2, s2, g2))
    {x : ℤ × ℤ} (h1 : x ∈ (detourOf φ σ v1 s1 g1).tail.dropLast)
    (h2 : x ∈ (detourOf φ σ v2 s2 g2).tail.dropLast) : False := by
  obtain ⟨hg1, hl1⟩ := detourOf_loc_of_mem φ hv1 h1
  obtain ⟨hg2, hl2⟩ := detourOf_loc_of_mem φ hv2 h2
  have hvs_ne : (v1, s1) ≠ (v2, s2) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hne (by rw [hg1, hg2])
  exact detourLoc_disj φ hv1 hv2 hvs_ne hl1 hl2

private theorem detourLoc_disj_ring (φ : CNF ℕ) {σ : ℕ → Bool} {v1 v2 : ℕ}
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {s1 : Fin 4} {x : ℤ × ℤ} (hl1 : DetourLoc φ σ v1 s1 x)
    (hr2 : x ∈ ringVerts.map (shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v2))) : False := by
  rcases List.mem_map.mp hr2 with ⟨w, hw, hEq⟩
  cases hl1 with
  | inCore _ _ _ kv rv _ m _ hcs _ q hq hx1 =>
    have hbox : inCoreBox (rotCell rv q) = true := by
      rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv m hcs).2.2.2.2.2.2 q hq).2.1
    exact core_disj_ring hbox hw (hx1.symm.trans hEq.symm)
  | inEVar _ _ _ _ q hq _ _ hx1 =>
    exact side_disj_ring (mem_sideBand_arcs12 hq) hw (hx1.symm.trans hEq.symm)
  | inERoute i hi hi' _ y hy _ _ hx1 =>
    exact routeRailPath_ne_v_1516 φ hi (hi' := hi') rfl hy hx1 hv2 (ringVerts_inCell hw) hEq.symm
  | inEClause _ _ _ _ q hq _ _ hx1 =>
    exact side_disj_ring (mem_sideBand_clauseE hq) hw (hx1.symm.trans hEq.symm)

/-! ### Section 3: Local Cycle Specification `localC_ok` and Pairwise Disjointness -/

/-- Each local vertex cycle `localC φ σ v` is a valid `adjAt φ []`-cycle covering `ringVerts` plus
its detour interiors, and preserves every incident spanning-tree slot as a cycle edge. -/
theorem localC_ok (φ : CNF ℕ) (σ : ℕ → Bool) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing
    let posV := Graph.drawingPosition G d v
    let C := localC φ σ v
    C.Nodup ∧ 3 ≤ C.length ∧
    (∀ p, p ∈ C ↔ p ∈ ringVerts.map (shiftCell posV) ∨
      ∃ (s : Fin 4) (g : Bool), p ∈ (detourOf φ σ v s g).tail.dropLast) ∧
    (∀ (i : ℕ) (hi : i < C.length),
      adjAt φ [] (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
    (∀ j ∈ (bfsSpanningTree G).2,
      ∀ (hj' : j < (compiledEdges φ).length),
        (((compiledEdges φ)[j]'hj').1.1 = v →
          hasCycleEdge C (treeSlotU φ j).1 (treeSlotU φ j).2) ∧
        (((compiledEdges φ)[j]'hj').1.2 = v →
          hasCycleEdge C (treeSlotC φ j).1 (treeSlotC φ j).2)) := by
  intro inst G d posV C
  have hrc := ringCycleWithDetours_ok (adj := adjAt φ []) posV (detourOf φ σ v)
    (fun s e he => Or.inl (adjReal_of_sideOuter φ hv s (by
      have hrb := List.all_eq_true.mp (ringBaseEdges_sub_sideOuter
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
        (vertexActSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s)
        (vertexTreeSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s)) e he
      exact hrb)))
    (fun s g => by
      have h := detourOf_ok φ σ hv s g
      cases g <;> exact h)
    (fun s1 g1 s2 g2 hne p hp1 hp2 => detourOf_disj_all φ σ hv hv
      (fun h => hne (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
        (Prod.mk.inj (Prod.mk.inj h).2).2)) hp1 hp2)
  have hstep_congr : ∀ {L1 L2 : List (ℤ × ℤ)}, L1 = L2 →
      (∀ (i : ℕ) (hi : i < L2.length),
        adjAt φ [] (L2[i]'hi) (L2[(i + 1) % L2.length]'(Nat.mod_lt _ (by omega)))) →
      (∀ (i : ℕ) (hi : i < L1.length),
        adjAt φ [] (L1[i]'hi) (L1[(i + 1) % L1.length]'(Nat.mod_lt _ (by omega)))) := by
    rintro L1 _ rfl h; exact h
  refine ⟨by dsimp only [C]; rw [localC_eq]; exact hrc.1,
    by dsimp only [C]; rw [localC_eq]; exact hrc.2.1,
    fun p => by dsimp only [C]; rw [localC_eq]; exact hrc.2.2.1 p,
    hstep_congr (localC_eq φ σ v) hrc.2.2.2.1, fun j hj_mem hj' => ?_⟩
  have hj := mem_bfsTree_lt φ hj_mem
  constructor
  · intro hv_eq
    have hvs := edge_varSide_ok φ hj (cRoute_irrel (h1 := hj') rfl)
    dsimp only at hvs; rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hvs
    set sU := unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
      (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0))
    have hdec : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true := by
      rw [← hv_eq]; exact hvs.1
    have hD : detourOf φ σ v sU false =
        [shiftCell posV (rotCell sU (18, 7)), shiftCell posV (rotCell sU (18, 8))] :=
      detourOf_of_ne_isVar φ σ sU false (by rw [hdec]; rfl)
    have hedge := hrc.2.2.2.2 sU false hD
    have hslot : treeSlotU φ j =
        (shiftCell posV (rotCell sU (18, 7)), shiftCell posV (rotCell sU (18, 8))) := by
      rw [treeSlotU_eq_of_lt φ hj', hv_eq]
    dsimp only [C]; rw [localC_eq, hslot]; exact hedge
  · intro hv_eq
    have hcs := edge_clauseSide_ok φ hj (cRoute_irrel (h1 := hj') rfl)
    dsimp only at hcs; rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hcs
    set sC := unitStepDir
      (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1) (0, 0))
      (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2) (0, 0))
    have hdec : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false := by
      rw [← hv_eq]; exact hcs.1
    have hD : detourOf φ σ v sC true =
        [shiftCell posV (rotCell sC (18, 15)), shiftCell posV (rotCell sC (18, 16))] :=
      detourOf_of_ne_isVar φ σ sC true (by rw [hdec]; rfl)
    have hedge := hasCycleEdge_symm (hrc.2.2.2.2 sC true hD)
    have hslot : treeSlotC φ j =
        (shiftCell posV (rotCell sC (18, 16)), shiftCell posV (rotCell sC (18, 15))) := by
      rw [treeSlotC_eq_of_lt φ hj', hv_eq]
    dsimp only [C]; rw [localC_eq, hslot]; exact hedge

/-- Local cycles of distinct graph vertices `v1 ≠ v2` are vertex-disjoint. -/
theorem localC_disj (φ : CNF ℕ) (σ : ℕ → Bool) {v1 v2 : ℕ}
    (hv1 : v1 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hv2 : v2 ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hne : v1 ≠ v2) : ∀ x ∈ localC φ σ v1, x ∉ localC φ σ v2 := by
  intro x hx1 hx2
  rcases ((localC_ok φ σ hv1).2.2.1 x).mp hx1 with hr1 | ⟨s1, g1, hd1⟩
  · rcases ((localC_ok φ σ hv2).2.2.1 x).mp hx2 with hr2 | ⟨s2, g2, hd2⟩
    · rcases List.mem_map.mp hr1 with ⟨w1, hw1, rfl⟩
      rcases List.mem_map.mp hr2 with ⟨w2, hw2, hEq⟩
      exact hne (drawingPos_inj φ hv1 hv2
        (shiftCell_inj (ringVerts_inCell hw1) (ringVerts_inCell hw2) hEq.symm).1)
    · exact detourLoc_disj_ring φ hv1 (detourOf_loc_of_mem φ hv2 hd2).2 hr1
  · rcases ((localC_ok φ σ hv2).2.2.1 x).mp hx2 with hr2 | ⟨s2, g2, hd2⟩
    · exact detourLoc_disj_ring φ hv2 (detourOf_loc_of_mem φ hv1 hd1).2 hr2
    · exact detourOf_disj_all φ σ hv1 hv2 (fun h => hne (Prod.mk.inj h).1) hd1 hd2

/-- Every spanning-tree rail interior (`y ∈ {7, 8}`) is disjoint from every local cycle `localC`. -/
theorem treeRail_disj_localC (φ : CNF ℕ) (σ : ℕ → Bool) {j : ℕ}
    (hj_mem : j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    {y : ℤ} (hy78 : y = 7 ∨ y = 8) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices) :
    ∀ x ∈ (treeRailAt φ j y).tail.dropLast, x ∉ localC φ σ v := by
  have hj := mem_bfsTree_lt φ hj_mem
  have hj' : j < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj
  have hinT := compiled_inTree_of_mem_bfsTree φ hj_mem hj'
  have hej := edge_endpoints_mem φ hj hj'
  have hprj := compiledRoute_props φ j hj; dsimp only at hprj
  rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hprj
  have htr := (treeRail_ok_at φ hj_mem hj' y hy78).2.2.2.2.2
  intro x hxT hxC
  have hT_mem := (htr x).mp hxT
  rcases ((localC_ok φ σ hv).2.2.1 x).mp hxC with hrV | ⟨s, g, hdV⟩
  · rcases List.mem_map.mp hrV with ⟨w, hw, hEq⟩
    rcases hT_mem with hU | hR | hC
    · rcases List.mem_map.mp hU with ⟨q, hq, hqEq⟩
      exact side_disj_ring (mem_sideBand_treeVar hy78 hq) hw (hqEq.trans hEq.symm)
    · exact routeRailPath_ne_vertex φ hj (cRoute_irrel (h1 := hj') rfl)
        (by rw [getElem_irrel' (compiledEdges φ) j _ hj', hinT]
            rcases hy78 with rfl | rfl <;> decide)
        hR hv (ringVerts_inCell hw) hEq.symm
    · rcases List.mem_map.mp hC with ⟨q, hq, hqEq⟩
      exact side_disj_ring (mem_sideBand_treeClause hy78 hq) hw (hqEq.trans hEq.symm)
  · have hl := (detourOf_loc_of_mem φ hv hdV).2
    rcases hT_mem with hU | hR | hC
    · rcases List.mem_map.mp hU with ⟨q, hq, hqEq⟩
      have hsbT := mem_sideBand_treeVar hy78 hq
      have hinT_q : inCell (rotCell (unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0))) q) = true := by
        rw [inCell_rotCell]; exact sideBand_inCell hsbT
      cases hl with
      | inCore _ _ _ kv rv _ m _ hcs _ q2 hq2 hx2 =>
        have hbox : inCoreBox (rotCell rv q2) = true := by
          rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv m hcs).2.2.2.2.2.2 q2 hq2).2.1
        exact core_disj_side hbox hinT_q
          (by rw [inCoreBox_rotCell]; exact sideBand_not_inCoreBox hsbT) (hx2.symm.trans hqEq.symm)
      | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
        exact routeRailPath_ne_v_1516 φ hi2 (hi' := hi2') rfl hy2 hx2 hej.1 hinT_q hqEq.symm
      | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have he2 := edge_endpoints_mem φ hi2 hi2'
        have hsc := shiftCell_inj hinT_q
          (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_clauseE hq2))
          (hqEq.trans hx2)
        have hEqv := drawingPos_inj φ hej.1 he2.2.1 hsc.1
        omega
      | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have hsb2 := mem_sideBand_arcs12 hq2
        have hsc := shiftCell_inj hinT_q (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
          (hqEq.trans hx2)
        by_cases hs_eq : unitStepDir (((compiledEdges φ)[j]'hj').2.2.2.getD 0 (0, 0))
              (((compiledEdges φ)[j]'hj').2.2.2.getD 1 (0, 0)) =
            unitStepDir (((compiledEdges φ)[i2]'hi2').2.2.2.getD 0 (0, 0))
              (((compiledEdges φ)[i2]'hi2').2.2.2.getD 1 (0, 0))
        · have hq_eq : q = q2 := rotCell_inj _ (by rw [← hs_eq] at hsc; exact hsc.2)
          subst hq_eq
          rcases hy78 with rfl | rfl
          · exact (eastStrips_disj.1 q hq).2.2.2 hq2
          · exact (eastStrips_disj.2.1 q hq).2.2 hq2
        · exact sideBandVerts_rot_disj _ _ hs_eq true false true true true false q hsbT q2 hsb2
            hsc.2
    · have hyL : y ∈ routeLanes
          ((compiledEdges φ)[j]'(by rw [compiledEdges_length]; exact hj)).2.2.1 := by
        rw [getElem_irrel' (compiledEdges φ) j _ hj', hinT]
        rcases hy78 with rfl | rfl <;> decide
      cases hl with
      | inCore _ _ _ kv rv _ m _ hcs _ q2 hq2 hx2 =>
        have hbox : inCoreBox (rotCell rv q2) = true := by
          rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv m hcs).2.2.2.2.2.2 q2 hq2).2.1
        exact routeRailPath_ne_vertex φ hj (cRoute_irrel (h1 := hj') rfl) hyL hR hv
          (inCell_of_inCoreBox hbox) hx2
      | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have he2 := edge_endpoints_mem φ hi2 hi2'
        exact routeRailPath_ne_vertex φ hj (cRoute_irrel (h1 := hj') rfl) hyL hR he2.1
          (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_arcs12 hq2)) hx2
      | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have he2 := edge_endpoints_mem φ hi2 hi2'
        exact routeRailPath_ne_vertex φ hj (cRoute_irrel (h1 := hj') rfl) hyL hR he2.2.1
          (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_clauseE hq2)) hx2
      | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
        by_cases hi_eq : j = i2
        · subst hi_eq
          have hyne : y ≠ y2 := by
            rcases hy78 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> decide
          exact routeRailPath_lanes_disj true
            (by rcases hy78 with rfl | rfl <;> decide)
            (by rcases hy2 with rfl | rfl <;> decide)
            hyne hprj.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.2.2.2.1 x hR
            (by rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hx2; exact hx2)
        · exact routeRailPath_disj_edges φ hj hi2 hi_eq (cRoute_irrel (h1 := hj') rfl)
            (cRoute_irrel (h1 := hi2') rfl) hyL
            (by rcases hy2 with rfl | rfl <;>
              cases ((compiledEdges φ)[i2]'(by rw [compiledEdges_length]; exact hi2)).2.2.1 <;>
                decide)
            hR hx2
    · rcases List.mem_map.mp hC with ⟨q, hq, hqEq⟩
      have hsbT := mem_sideBand_treeClause hy78 hq
      have hinT_q : inCell (rotCell (unitStepDir
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
            (0, 0))
          (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
            (0, 0))) q) = true := by
        rw [inCell_rotCell]; exact sideBand_inCell hsbT
      cases hl with
      | inCore _ _ _ kv rv _ m _ hcs _ q2 hq2 hx2 =>
        have hbox : inCoreBox (rotCell rv q2) = true := by
          rw [inCoreBox_rotCell]; exact ((coreDetourAt_ok kv m hcs).2.2.2.2.2.2 q2 hq2).2.1
        exact core_disj_side hbox hinT_q
          (by rw [inCoreBox_rotCell]; exact sideBand_not_inCoreBox hsbT) (hx2.symm.trans hqEq.symm)
      | inERoute i2 hi2 hi2' _ y2 hy2 _ _ hx2 =>
        exact routeRailPath_ne_v_1516 φ hi2 (hi' := hi2') rfl hy2 hx2 hej.2.1 hinT_q hqEq.symm
      | inEVar i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have he2 := edge_endpoints_mem φ hi2 hi2'
        have hsc := shiftCell_inj hinT_q
          (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_arcs12 hq2))
          (hqEq.trans hx2)
        have hEqv := drawingPos_inj φ hej.2.1 he2.1 hsc.1
        omega
      | inEClause i2 hi2 hi2' _ q2 hq2 _ _ hx2 =>
        have hsb2 := mem_sideBand_clauseE hq2
        have hsc := shiftCell_inj hinT_q (by rw [inCell_rotCell]; exact sideBand_inCell hsb2)
          (hqEq.trans hx2)
        by_cases hs_eq : unitStepDir
              (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 1)
                (0, 0))
              (((compiledEdges φ)[j]'hj').2.2.2.getD (((compiledEdges φ)[j]'hj').2.2.2.length - 2)
                (0, 0)) =
            unitStepDir
              (((compiledEdges φ)[i2]'hi2').2.2.2.getD
                (((compiledEdges φ)[i2]'hi2').2.2.2.length - 1) (0, 0))
              (((compiledEdges φ)[i2]'hi2').2.2.2.getD
                (((compiledEdges φ)[i2]'hi2').2.2.2.length - 2) (0, 0))
        · have hq_eq : q = q2 := rotCell_inj _ (by rw [← hs_eq] at hsc; exact hsc.2)
          subst hq_eq
          rcases hy78 with rfl | rfl <;> rcases hq2 with h7 | h8
          · exact (eastStrips_disj.1 q h7).2.2.1 hq
          · exact (eastStrips_disj.2.1 q h8).2.1 hq
          · exact (eastStrips_disj.1 q h7).2.1 hq
          · exact (eastStrips_disj.2.1 q h8).1 hq
        · exact sideBandVerts_rot_disj _ _ hs_eq false false true false true false q hsbT q2 hsb2
            hsc.2

/-- Distinct spanning-tree rail interiors (`(j1, y1) ≠ (j2, y2)`) are pairwise disjoint. -/
theorem treeRails_disj (φ : CNF ℕ) {j1 j2 : ℕ}
    (hj1 : j1 ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hj2 : j2 ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    {y1 y2 : ℤ} (hy1 : y1 = 7 ∨ y1 = 8) (hy2 : y2 = 7 ∨ y2 = 8) (hne : (j1, y1) ≠ (j2, y2)) :
    ∀ x ∈ (treeRailAt φ j1 y1).tail.dropLast, x ∉ (treeRailAt φ j2 y2).tail.dropLast := by
  have hj1_lt := mem_bfsTree_lt φ hj1
  have hj2_lt := mem_bfsTree_lt φ hj2
  have hj1' : j1 < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj1_lt
  have hj2' : j2 < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj2_lt
  have hin1 := compiled_inTree_of_mem_bfsTree φ hj1 hj1'
  have hin2 := compiled_inTree_of_mem_bfsTree φ hj2 hj2'
  have he1 := edge_endpoints_mem φ hj1_lt hj1'
  have he2 := edge_endpoints_mem φ hj2_lt hj2'
  have hpr1 := compiledRoute_props φ j1 hj1_lt; dsimp only at hpr1
  rw [getElem_irrel' (compiledEdges φ) j1 _ hj1'] at hpr1
  have hy1L : y1 ∈ routeLanes
      ((compiledEdges φ)[j1]'(by rw [compiledEdges_length]; exact hj1_lt)).2.2.1 := by
    rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hin1]; rcases hy1 with rfl | rfl <;> decide
  have hy2L : y2 ∈ routeLanes
      ((compiledEdges φ)[j2]'(by rw [compiledEdges_length]; exact hj2_lt)).2.2.1 := by
    rw [getElem_irrel' (compiledEdges φ) j2 _ hj2', hin2]; rcases hy2 with rfl | rfl <;> decide
  intro x hx1 hx2
  have hm1 := ((treeRail_ok_at φ hj1 hj1' y1 hy1).2.2.2.2.2 x).mp hx1
  have hm2 := ((treeRail_ok_at φ hj2 hj2' y2 hy2).2.2.2.2.2 x).mp hx2
  generalize hrt1 : ((compiledEdges φ)[j1]'hj1').2.2.2 = rt1 at hm1 hpr1
  generalize hrt2 : ((compiledEdges φ)[j2]'hj2').2.2.2 = rt2 at hm2
  rcases hm1 with hU1 | hR1 | hC1 <;> rcases hm2 with hU2 | hR2 | hC2
  · rcases List.mem_map.mp hU1 with ⟨q1, hq1, hEq1⟩
    rcases List.mem_map.mp hU2 with ⟨q2, hq2, hEq2⟩
    have hsb1 := mem_sideBand_treeVar hy1 hq1
    have hsb2 := mem_sideBand_treeVar hy2 hq2
    have hsc := shiftCell_inj (by rw [inCell_rotCell]; exact sideBand_inCell hsb1)
      (by rw [inCell_rotCell]; exact sideBand_inCell hsb2) (hEq1.trans hEq2.symm)
    have hu_eq := drawingPos_inj φ he1.1 he2.1 hsc.1
    have hs_eq : unitStepDir (rt1.getD 0 (0, 0)) (rt1.getD 1 (0, 0)) =
        unitStepDir (rt2.getD 0 (0, 0)) (rt2.getD 1 (0, 0)) := by
      by_contra hne_s
      exact sideBandVerts_rot_disj _ _ hne_s true false true true false true q1 hsb1 q2 hsb2 hsc.2
    have hvs1 := edge_varSide_ok φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1)
    have hvs2 := edge_varSide_ok φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2)
    dsimp only at hvs1 hvs2
    have hj_eq : j1 = j2 := compiled_exit_sides_distinct φ hj1_lt hj2_lt
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hvs1.1]; exact hvs1.2.1)
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hvs1.1, hu_eq, hs_eq]
          rw [getElem_irrel' (compiledEdges φ) j2 _ hj2']; exact hvs2.2.1)
    subst hj_eq
    have hy_ne : y1 ≠ y2 := fun h => hne (by subst h; rfl)
    have hq_eq : q1 = q2 := rotCell_inj _ (by rw [← hs_eq] at hsc; exact hsc.2)
    subst hq_eq
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl
    · exact hy_ne rfl
    · exact (eastStrips_disj.1 q1 hq1).1 hq2
    · exact (eastStrips_disj.1 q1 hq2).1 hq1
    · exact hy_ne rfl
  · rcases List.mem_map.mp hU1 with ⟨q1, hq1, hEq1⟩
    exact routeRailPath_ne_vertex φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2) hy2L hR2 he1.1
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeVar hy1 hq1)) hEq1.symm
  · rcases List.mem_map.mp hU1 with ⟨q1, hq1, hEq1⟩
    rcases List.mem_map.mp hC2 with ⟨q2, hq2, hEq2⟩
    have hsc := shiftCell_inj
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeVar hy1 hq1))
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeClause hy2 hq2))
      (hEq1.trans hEq2.symm)
    have hEqv := drawingPos_inj φ he1.1 he2.2.1 hsc.1; omega
  · rcases List.mem_map.mp hU2 with ⟨q2, hq2, hEq2⟩
    exact routeRailPath_ne_vertex φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1) hy1L hR1 he2.1
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeVar hy2 hq2)) hEq2.symm
  · by_cases hj_eq : j1 = j2
    · subst hj_eq
      have hrt_eq : rt2 = rt1 := hrt2.symm.trans hrt1
      subst hrt_eq
      have hy_ne : y1 ≠ y2 := fun h => hne (by subst h; rfl)
      exact routeRailPath_lanes_disj true
        (by rcases hy1 with rfl | rfl <;> decide)
        (by rcases hy2 with rfl | rfl <;> decide)
        hy_ne hpr1.2.2.2.2.2.2.1 hpr1.2.2.2.2.2.2.2.2.2.2.1 x hR1 hR2
    · exact routeRailPath_disj_edges φ hj1_lt hj2_lt hj_eq
        (cRoute_irrel (h1 := hj1') hrt1) (cRoute_irrel (h1 := hj2') hrt2) hy1L hy2L hR1 hR2
  · rcases List.mem_map.mp hC2 with ⟨q2, hq2, hEq2⟩
    exact routeRailPath_ne_vertex φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1) hy1L hR1 he2.2.1
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeClause hy2 hq2)) hEq2.symm
  · rcases List.mem_map.mp hC1 with ⟨q1, hq1, hEq1⟩
    rcases List.mem_map.mp hU2 with ⟨q2, hq2, hEq2⟩
    have hsc := shiftCell_inj
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeClause hy1 hq1))
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeVar hy2 hq2))
      (hEq1.trans hEq2.symm)
    have hEqv := drawingPos_inj φ he1.2.1 he2.1 hsc.1; omega
  · rcases List.mem_map.mp hC1 with ⟨q1, hq1, hEq1⟩
    exact routeRailPath_ne_vertex φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2) hy2L hR2 he1.2.1
      (by rw [inCell_rotCell]; exact sideBand_inCell (mem_sideBand_treeClause hy1 hq1)) hEq1.symm
  · rcases List.mem_map.mp hC1 with ⟨q1, hq1, hEq1⟩
    rcases List.mem_map.mp hC2 with ⟨q2, hq2, hEq2⟩
    have hsb1 := mem_sideBand_treeClause hy1 hq1
    have hsb2 := mem_sideBand_treeClause hy2 hq2
    have hsc := shiftCell_inj (by rw [inCell_rotCell]; exact sideBand_inCell hsb1)
      (by rw [inCell_rotCell]; exact sideBand_inCell hsb2) (hEq1.trans hEq2.symm)
    have hc_eq := drawingPos_inj φ he1.2.1 he2.2.1 hsc.1
    have hs_eq : unitStepDir (rt1.getD (rt1.length - 1) (0, 0)) (rt1.getD (rt1.length - 2) (0, 0)) =
        unitStepDir (rt2.getD (rt2.length - 1) (0, 0)) (rt2.getD (rt2.length - 2) (0, 0)) := by
      by_contra hne_s
      exact sideBandVerts_rot_disj _ _ hne_s false false true false false true q1 hsb1 q2 hsb2
        hsc.2
    have hcs1 := edge_clauseSide_ok φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1)
    have hcs2 := edge_clauseSide_ok φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2)
    dsimp only at hcs1 hcs2
    have hj_eq : j1 = j2 := compiled_exit_sides_distinct φ hj1_lt hj2_lt
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hcs1.1]; exact hcs1.2.1)
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hcs1.1, hc_eq, hs_eq]
          rw [getElem_irrel' (compiledEdges φ) j2 _ hj2']; exact hcs2.2.1)
    subst hj_eq
    have hy_ne : y1 ≠ y2 := fun h => hne (by subst h; rfl)
    have hq_eq : q1 = q2 := rotCell_inj _ (by rw [← hs_eq] at hsc; exact hsc.2)
    subst hq_eq
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl
    · exact hy_ne rfl
    · exact (eastStrips_disj.2.2 q1 hq2) hq1
    · exact (eastStrips_disj.2.2 q1 hq1) hq2
    · exact hy_ne rfl

/-- Distinct spanning-tree slots (`treeSlotU`/`treeSlotC`) are disjoint as unordered pairs. -/
theorem treeSlots_disj (φ : CNF ℕ) {j1 j2 : ℕ}
    (hj1 : j1 ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hj2 : j2 ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2) :
    ¬ isUndirPair (treeSlotU φ j1).1 (treeSlotU φ j1).2 (treeSlotC φ j2).1 (treeSlotC φ j2).2 ∧
    (j1 ≠ j2 →
      ¬ isUndirPair (treeSlotU φ j1).1 (treeSlotU φ j1).2 (treeSlotU φ j2).1 (treeSlotU φ j2).2 ∧
      ¬ isUndirPair (treeSlotC φ j1).1 (treeSlotC φ j1).2 (treeSlotC φ j2).1 (treeSlotC φ j2).2) :=
  by
  have hj1_lt := mem_bfsTree_lt φ hj1
  have hj2_lt := mem_bfsTree_lt φ hj2
  have hj1' : j1 < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj1_lt
  have hj2' : j2 < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj2_lt
  have he1 := edge_endpoints_mem φ hj1_lt hj1'
  have he2 := edge_endpoints_mem φ hj2_lt hj2'
  have hrot_78 : ∀ s1 s2 : Fin 4, s1 ≠ s2 →
      rotCell s1 (18, 7) ≠ rotCell s2 (18, 7) ∧ rotCell s1 (18, 7) ≠ rotCell s2 (18, 8) := by
    decide
  have hrot_1615 : ∀ s1 s2 : Fin 4, s1 ≠ s2 →
      rotCell s1 (18, 16) ≠ rotCell s2 (18, 16) ∧ rotCell s1 (18, 16) ≠ rotCell s2 (18, 15) := by
    decide
  have hin7 : ∀ s : Fin 4, inCell (rotCell s (18, 7)) = true := fun s => by
    rw [inCell_rotCell]; decide
  have hin8 : ∀ s : Fin 4, inCell (rotCell s (18, 8)) = true := fun s => by
    rw [inCell_rotCell]; decide
  have hin15 : ∀ s : Fin 4, inCell (rotCell s (18, 15)) = true := fun s => by
    rw [inCell_rotCell]; decide
  have hin16 : ∀ s : Fin 4, inCell (rotCell s (18, 16)) = true := fun s => by
    rw [inCell_rotCell]; decide
  refine ⟨fun h => ?_, fun hne => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [isUndirPair_iff, treeSlotU_eq φ hj1', treeSlotC_eq φ hj2'] at h
    rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · have hsc := shiftCell_inj (hin7 _) (hin16 _) hEq.symm
      have := drawingPos_inj φ he1.1 he2.2.1 hsc.1; omega
    · have hsc := shiftCell_inj (hin8 _) (hin16 _) hEq.symm
      have := drawingPos_inj φ he1.1 he2.2.1 hsc.1; omega
  · simp only [isUndirPair_iff, treeSlotU_eq φ hj1', treeSlotU_eq φ hj2'] at h
    generalize hrt1 : ((compiledEdges φ)[j1]'hj1').2.2.2 = rt1 at h
    generalize hrt2 : ((compiledEdges φ)[j2]'hj2').2.2.2 = rt2 at h
    have hsc : Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j1]'hj1').1.1 =
        Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j2]'hj2').1.1 ∧
        unitStepDir (rt1.getD 0 (0, 0)) (rt1.getD 1 (0, 0)) =
        unitStepDir (rt2.getD 0 (0, 0)) (rt2.getD 1 (0, 0)) := by
      rcases h with ⟨hEq, _⟩ | ⟨_, hEq⟩
      · have h0 := shiftCell_inj (hin7 _) (hin7 _) hEq.symm
        exact ⟨h0.1, by by_contra hs; exact (hrot_78 _ _ hs).1 h0.2⟩
      · have h0 := shiftCell_inj (hin7 _) (hin8 _) hEq.symm
        exact ⟨h0.1, by by_contra hs; exact (hrot_78 _ _ hs).2 h0.2⟩
    have hu_eq := drawingPos_inj φ he1.1 he2.1 hsc.1
    have hvs1 := edge_varSide_ok φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1)
    have hvs2 := edge_varSide_ok φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2)
    dsimp only at hvs1 hvs2
    exact hne (compiled_exit_sides_distinct φ hj1_lt hj2_lt
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hvs1.1]; exact hvs1.2.1)
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hvs1.1, hu_eq, hsc.2]
          rw [getElem_irrel' (compiledEdges φ) j2 _ hj2']; exact hvs2.2.1))
  · simp only [isUndirPair_iff, treeSlotC_eq φ hj1', treeSlotC_eq φ hj2'] at h
    generalize hrt1 : ((compiledEdges φ)[j1]'hj1').2.2.2 = rt1 at h
    generalize hrt2 : ((compiledEdges φ)[j2]'hj2').2.2.2 = rt2 at h
    have hsc : Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j1]'hj1').1.2 =
        Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[j2]'hj2').1.2 ∧
        unitStepDir (rt1.getD (rt1.length - 1) (0, 0)) (rt1.getD (rt1.length - 2) (0, 0)) =
        unitStepDir (rt2.getD (rt2.length - 1) (0, 0)) (rt2.getD (rt2.length - 2) (0, 0)) := by
      rcases h with ⟨hEq, _⟩ | ⟨_, hEq⟩
      · have h0 := shiftCell_inj (hin16 _) (hin16 _) hEq.symm
        exact ⟨h0.1, by by_contra hs; exact (hrot_1615 _ _ hs).1 h0.2⟩
      · have h0 := shiftCell_inj (hin16 _) (hin15 _) hEq.symm
        exact ⟨h0.1, by by_contra hs; exact (hrot_1615 _ _ hs).2 h0.2⟩
    have hc_eq := drawingPos_inj φ he1.2.1 he2.2.1 hsc.1
    have hcs1 := edge_clauseSide_ok φ hj1_lt (cRoute_irrel (h1 := hj1') hrt1)
    have hcs2 := edge_clauseSide_ok φ hj2_lt (cRoute_irrel (h1 := hj2') hrt2)
    dsimp only at hcs1 hcs2
    exact hne (compiled_exit_sides_distinct φ hj1_lt hj2_lt
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hcs1.1]; exact hcs1.2.1)
      (by rw [getElem_irrel' (compiledEdges φ) j1 _ hj1', hcs1.1, hc_eq, hsc.2]
          rw [getElem_irrel' (compiledEdges φ) j2 _ hj2']; exact hcs2.2.1))

end Papers.arxiv_2506_21281
