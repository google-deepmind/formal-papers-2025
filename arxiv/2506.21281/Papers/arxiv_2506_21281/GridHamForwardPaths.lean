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

public import Papers.arxiv_2506_21281.GridHamForwardBase
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Forward-Soundness Edge Realizability, Region Disjointness, and Corridor Paths

This module proves the local edge realizability lemmas, finite macrocell region-disjointness
lemmas, and corridor/tree-rail path specifications used by `GridHamForward.lean` to assemble a
Hamiltonian cycle of `toUnitGrid φ` from a satisfying assignment.

## Main definitions

* `Papers.arxiv_2506_21281.adjReal`: undirected edge membership in `toUnitGrid φ`.
* `Papers.arxiv_2506_21281.treeRailPath`: tree-edge splice rail for lane `y ∈ {7, 8}`.
* `Papers.arxiv_2506_21281.mode23ClauseDetour`, `Papers.arxiv_2506_21281.mode4VarDetour`:
  forward E-corridor detour paths for Modes 2, 3, and 4.

## Main results

* `Papers.arxiv_2506_21281.adjReal_of_vertexTile`, `Papers.arxiv_2506_21281.adjReal_of_route`:
  lifting tile and route edges into `adjReal φ`.
* `Papers.arxiv_2506_21281.treeRailPath_ok`, `Papers.arxiv_2506_21281.mode23ClauseDetour_ok`,
  `Papers.arxiv_2506_21281.mode4VarDetour_ok`: verified path invariants and interior coverage.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Undirected Edge Membership `adjReal` in `toUnitGrid φ` -/

/-- Undirected edge relation of `toUnitGrid φ`. -/
@[expose] def adjReal (φ : CNF ℕ) (u v : ℤ × ℤ) : Prop :=
  (u, v) ∈ (toUnitGrid φ).edges ∨ (v, u) ∈ (toUnitGrid φ).edges

/-- Symmetry of `adjReal φ`. -/
theorem adjReal_symm (φ : CNF ℕ) {u v : ℤ × ℤ} (h : adjReal φ u v) : adjReal φ v u :=
  h.symm

/-- Lift any undirected edge of vertex `v`'s tile into `adjReal φ`. -/
theorem adjReal_of_vertexTile (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {k : CoreKind} {r : Fin 4}
    (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (k, r))
    {p q : ℤ × ℤ}
    (he : hasUndirEdge (vertexTileEdges k r
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexTreeSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)) p q = true) :
    let inst := toConnectedPlanarThreeSAT φ
    let posV := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing v
    adjReal φ (shiftCell posV p) (shiftCell posV q) := by
  simp only [hasUndirEdge_eq_true_iff] at he
  have hmem : ∀ e0 ∈ vertexTileEdges k r
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexTreeSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v),
      shiftEdge (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) e0 ∈ (toUnitGrid φ).edges := by
    intro e0 he0
    rw [toUnitGrid_edges_eq]
    apply List.mem_append_left; apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
    rw [emitVertexTileEdges_eq_map, hkr]; dsimp only
    exact List.mem_map.mpr ⟨e0, he0, rfl⟩
  rcases he with h1 | h2
  · exact Or.inl (hmem (p, q) h1)
  · exact Or.inr (hmem (q, p) h2)

/-- Lift any undirected edge from `sideOuterEdges` of vertex `v` on side `s` into `adjReal φ`. -/
theorem adjReal_of_sideOuter (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (s : Fin 4) {p q : ℤ × ℤ}
    (he : hasUndirEdge (sideOuterEdges
      (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s)
      (vertexTreeSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s)) p q =
      true) :
    let inst := toConnectedPlanarThreeSAT φ
    let posV := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing v
    adjReal φ (shiftCell posV (rotCell s p)) (shiftCell posV (rotCell s q)) := by
  set ψ := (toConnectedPlanarThreeSAT φ).formula
  set isVar := decide (v < ψ.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨k, r⟩
  rw [hkr] at hcc; dsimp only at hcc
  apply adjReal_of_vertexTile φ hv hkr
  simp only [hasUndirEdge_eq_true_iff] at he ⊢
  have hl : ∀ a b, (a, b) ∈ sideOuterEdges isVar (act s) (tr s) →
      (rotCell s a, rotCell s b) ∈ vertexTileEdges k r act tr := by
    intro a b hab
    rw [vertexTileEdges_eq_append, vertexOuterEdges_eq_flatMap]
    rw [hcc.1]
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨s, by fin_cases s <;> decide, ?_⟩
    exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩
  rcases he with h1 | h2
  · exact Or.inl (hl p q h1)
  · exact Or.inr (hl q p h2)

/-- Lift any undirected edge of `coreEdges k` rotated by `r` into `adjReal φ`. -/
theorem adjReal_of_core (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {k : CoreKind} {r : Fin 4}
    (hkr : chooseCore (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      (vertexActSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
      (vertexPolSide (compiledEdges φ)
        (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) = (k, r))
    {p q : ℤ × ℤ} (he : hasUndirEdge (coreEdges k) p q = true) :
    let inst := toConnectedPlanarThreeSAT φ
    let posV := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing v
    adjReal φ (shiftCell posV (rotCell r p)) (shiftCell posV (rotCell r q)) := by
  apply adjReal_of_vertexTile φ hv hkr
  simp only [hasUndirEdge_eq_true_iff] at he ⊢
  have hl : ∀ a b, (a, b) ∈ coreEdges k →
      (rotCell r a, rotCell r b) ∈ vertexTileEdges k r
        (vertexActSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v)
        (vertexTreeSide (compiledEdges φ)
          (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v) := by
    intro a b hab
    rw [vertexTileEdges_eq_append]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
  rcases he with h1 | h2
  · exact Or.inl (hl p q h1)
  · exact Or.inr (hl q p h2)

/-- Lift any route-tile or seam edge of compiled edge `i` into `adjReal φ`. -/
theorem adjReal_of_route (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    {u v : ℤ × ℤ}
    (he : (u, v) ∈ emitRouteEdges
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1 rt ++
        emitRouteSeams ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1 rt) :
    adjReal φ u v := by
  left
  rw [toUnitGrid_edges_eq]
  rcases List.mem_append.mp he with h1 | h2
  · apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(compiledEdges φ)[i]'(by rwa [compiledEdges_length]),
      List.getElem_mem _, ?_⟩
    rwa [hrt]
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(compiledEdges φ)[i]'(by rwa [compiledEdges_length]),
      List.getElem_mem _, ?_⟩
    rwa [hrt]

/-! ### Section 2: Finite Local-Box Region Disjointness and `segPts` Helpers -/

/-- Ring perimeter edges on any side `s` are always present in `sideOuterEdges`. -/
theorem ringBaseEdges_sub_sideOuter (isVar inAct inTree : Bool) :
    (pathEdges (segPts (18, 5) (18, 7)) ++ pathEdges (segPts (18, 8) (18, 15)) ++
      pathEdges (segPts (18, 16) (18, 18))).all
        (fun e => hasUndirEdge (sideOuterEdges isVar inAct inTree) e.1 e.2) = true := by
  cases isVar <;> cases inAct <;> cases inTree <;> decide

/-- Untouched slot edges (`7-8` or `15-16`) are present in `sideOuterEdges` whenever not opened. -/
theorem closedSlot_in_sideOuter (isVar inAct inTree g : Bool)
    (hclosed : (if g then (if isVar then inAct else inTree)
      else (if isVar then inTree else inAct)) = false) :
    hasUndirEdge (sideOuterEdges isVar inAct inTree)
      (18, if g then 15 else 7) (18, if g then 16 else 8) = true := by
  revert hclosed
  cases isVar <;> cases inAct <;> cases inTree <;> cases g <;> decide

/-- `arcs12Edges` are contained in `sideOuterEdges true true inTree`. -/
theorem arcs12Edges_sub_sideOuter (inTree : Bool) :
    arcs12Edges.all (fun e => hasUndirEdge (sideOuterEdges true true inTree) e.1 e.2) = true := by
  cases inTree <;> decide

/-- Undirected lifting of `arcs12Edges_sub_sideOuter`. -/
theorem arcs12Edges_undir_sub_sideOuter (inTree : Bool) {a b : ℤ × ℤ}
    (h : hasUndirEdge arcs12Edges a b = true) :
    hasUndirEdge (sideOuterEdges true true inTree) a b = true := by
  simp only [hasUndirEdge_eq_true_iff] at h
  rcases h with h1 | h2
  · exact List.all_eq_true.mp (arcs12Edges_sub_sideOuter inTree) (a, b) h1
  · have h' := List.all_eq_true.mp (arcs12Edges_sub_sideOuter inTree) (b, a) h2
    simp only [hasUndirEdge_eq_true_iff] at h' ⊢
    exact h'.symm

/-- Clause E-band edges (`(18..23, 7)`, `(18..23, 8)`, `((19, 7), (19, 8))`) lie in
`sideOuterEdges false true inTree`. -/
theorem clauseEBandEdges_sub_sideOuter (inTree : Bool) :
    (pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
      [((19, 7), (19, 8))]).all
        (fun e => hasUndirEdge (sideOuterEdges false true inTree) e.1 e.2) = true := by
  cases inTree <;> decide

/-- Tree-band edges on side `s` lie in `sideOuterEdges isVar inAct true`. -/
theorem treeBandEdges_sub_sideOuter (isVar inAct : Bool) :
    let (ty0, ty1) : ℤ × ℤ := if isVar then (7, 8) else (15, 16)
    (pathEdges (segPts (18, ty0) (23, ty0)) ++ pathEdges (segPts (18, ty1) (23, ty1))).all
      (fun e => hasUndirEdge (sideOuterEdges isVar inAct true) e.1 e.2) = true := by
  cases isVar <;> cases inAct <;> decide

/-- Every side-band vertex lies inside `[0..23]²`, outside `inCoreBox`, and outside `ringVerts`. -/
theorem sideBandVerts_geom (isVar inAct inTree : Bool) :
    (sideBandVerts isVar inAct inTree).all
      (fun p => inCell p && !inCoreBox p && !ringVerts.contains p) = true := by
  cases isVar <;> cases inAct <;> cases inTree <;> decide

/-- Side bands on distinct cardinal sides `s1 ≠ s2` are pairwise disjoint. -/
theorem sideBandVerts_rot_disj :
    ∀ (s1 s2 : Fin 4), s1 ≠ s2 →
      ∀ (b1 b2 b3 c1 c2 c3 : Bool),
        ∀ p ∈ sideBandVerts b1 b2 b3, ∀ q ∈ sideBandVerts c1 c2 c3,
          rotCell s1 p ≠ rotCell s2 q := by
  decide

/-- Pairwise disjointness of horizontal band strips on the East side (`x ∈ [19..23]`). -/
theorem eastStrips_disj :
    (∀ p ∈ segPts (19, 7) (23, 7), p ∉ segPts (19, 8) (23, 8) ∧
      p ∉ segPts (19, 15) (23, 15) ∧ p ∉ segPts (19, 16) (23, 16) ∧ p ∉ arcs12Verts) ∧
    (∀ p ∈ segPts (19, 8) (23, 8), p ∉ segPts (19, 15) (23, 15) ∧
      p ∉ segPts (19, 16) (23, 16) ∧ p ∉ arcs12Verts) ∧
    (∀ p ∈ segPts (19, 15) (23, 15), p ∉ segPts (19, 16) (23, 16)) := by
  have hc :
      (segPts (19, 7) (23, 7)).all (fun p =>
        !(segPts (19, 8) (23, 8)).contains p && !(segPts (19, 15) (23, 15)).contains p &&
        !(segPts (19, 16) (23, 16)).contains p && !arcs12Verts.contains p) &&
      (segPts (19, 8) (23, 8)).all (fun p =>
        !(segPts (19, 15) (23, 15)).contains p && !(segPts (19, 16) (23, 16)).contains p &&
        !arcs12Verts.contains p) &&
      (segPts (19, 15) (23, 15)).all (fun p => !(segPts (19, 16) (23, 16)).contains p) = true := by
    decide
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
  have hnm : ∀ (l : List (ℤ × ℤ)) (p : ℤ × ℤ), l.contains p = false → p ∉ l := fun l p h hm => by
    rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => hnm _ p (hc.2 p hp)⟩
  · have h := hc.1.1 p hp
    exact ⟨hnm _ p h.1.1.1, hnm _ p h.1.1.2, hnm _ p h.1.2, hnm _ p h.2⟩
  · have h := hc.1.2 p hp
    exact ⟨hnm _ p h.1.1, hnm _ p h.1.2, hnm _ p h.2⟩

/-- `ringVerts` is invariant under cardinal rotation `rotCell s`. -/
theorem mem_ringVerts_rotCell (s : Fin 4) (p : ℤ × ℤ) :
    rotCell s p ∈ ringVerts ↔ p ∈ ringVerts := by
  have h1 : ∀ k : Fin 4, ∀ q ∈ ringVerts, rotCell k q ∈ ringVerts := by decide
  constructor
  · intro hp
    have hinv : rotCell (subRot 0 s) (rotCell s p) = p := rotCell_subRot_zero s p
    rw [← hinv]; exact h1 _ _ hp
  · exact h1 s p

/-- Distinct lanes `y1 ≠ y2` along the same simple route `rt` have disjoint `routeRailPath`s. -/
theorem routeRailPath_lanes_disj (inTree : Bool) {y1 y2 : ℤ}
    (hy1 : y1 ∈ routeLanes inTree) (hy2 : y2 ∈ routeLanes inTree) (hne : y1 ≠ y2)
    {rt : List (ℤ × ℤ)} (hrt_nd : rt.Nodup)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) :
    ∀ x ∈ routeRailPath rt y1, x ∉ routeRailPath rt y2 := by
  intro x hx1 hx2
  simp only [mem_routeRailPath_iff] at hx1 hx2
  rcases hx1 with ⟨t1, ht1, p1, hp1, rfl⟩
  rcases hx2 with ⟨t2, ht2, p2, hp2, hEq⟩
  obtain ⟨k1, hk1, rfl, _, hdir1⟩ := route_triple_info hrt_nd hrt_unit ht1
  obtain ⟨k2, hk2, rfl, _, hdir2⟩ := route_triple_info hrt_nd hrt_unit ht2
  have hrok1 := routeTile_ok _ _ inTree hdir1
  have hrok2 := routeTile_ok _ _ inTree hdir2
  have hin1 := hrok1.2.1 p1 (List.mem_flatMap.mpr ⟨y1, hy1, hp1⟩)
  have hin2 := hrok2.2.1 p2 (List.mem_flatMap.mpr ⟨y2, hy2, hp2⟩)
  have hsc := shiftCell_inj hin2 hin1 hEq
  have hk_eq : k2 = k1 := by
    have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
      (a₁ := ⟨k2 + 1, by omega⟩) (a₂ := ⟨k1 + 1, by omega⟩) hsc.1)
    dsimp only at this; omega
  subst hk_eq
  have hp_eq : p2 = p1 := hsc.2
  subst hp_eq
  have hnd_v : (routeTileVerts (unitStepDir (rt[k2 + 1]'(by omega)) (rt[k2]'(by omega)))
      (unitStepDir (rt[k2 + 1]'(by omega)) (rt[k2 + 2]'hk2)) inTree).Nodup := hrok2.1
  rw [routeTileVerts_eq_flatMap] at hnd_v
  rw [List.nodup_flatMap] at hnd_v
  have hpw := hnd_v.2
  rw [List.pairwise_iff_getElem] at hpw
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hy1
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy2
  dsimp only at hp1 hp2
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · exact hpw a b ha hb hlt hp1 hp2
  · exact hne rfl
  · exact hpw b a hb ha hgt hp2 hp1

/-! ### Section 3: Pure Geometric Specifications for Tree-Rail and Corridor Detour Paths -/

private theorem decomp_endpoints' {R : List (ℤ × ℤ)} {x y : ℤ × ℤ} (hlen : 2 ≤ R.length)
    (hhd : R.head? = some x) (hlast : R.getLast? = some y) :
    R = [x] ++ R.tail.dropLast ++ [y] := by
  cases R with
  | nil => simp at hlen
  | cons r0 rs =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rs with
    | nil => simp at hlen
    | cons r1 rs' =>
      have hrs_ne : r1 :: rs' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hrs_ne] at hlast
      have hrlast : (r1 :: rs').getLast hrs_ne = y := Option.some.inj hlast
      rw [List.tail_cons, List.singleton_append, List.cons_append]
      have hdl := List.dropLast_append_getLast hrs_ne
      rw [hrlast] at hdl
      exact congrArg (r0 :: ·) hdl.symm

private theorem mem_pathEdges_of_getElem' (l : List (ℤ × ℤ)) (i : ℕ)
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

private theorem routeRailPath_mem_cells {rt : List (ℤ × ℤ)} {inTree : Bool} {y : ℤ}
    (hrt_nd : rt.Nodup) (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    (hy : y ∈ routeLanes inTree) {x : ℤ × ℤ} (hx : x ∈ routeRailPath rt y) :
    ∃ c ∈ rt.tail.dropLast, ∃ p, inCell p = true ∧ x = shiftCell c p := by
  simp only [mem_routeRailPath_iff] at hx
  rcases hx with ⟨t, ht, p, hp, rfl⟩
  obtain ⟨k, hk, rfl, hmi, hne⟩ := route_triple_info hrt_nd hrt_unit ht
  have hrok := routeTile_ok _ _ inTree hne
  have hpv : p ∈ routeTileVerts _ _ inTree := List.mem_flatMap.mpr ⟨y, hy, hp⟩
  exact ⟨rt[k + 1]'(by omega), hmi, p, hrok.2.1 p hpv, rfl⟩

private theorem list_getElem_eq' {A B : List (ℤ × ℤ)} (h : A = B) (k : ℕ)
    (hk : k < A.length) : A[k]'hk = B[k]'(h ▸ hk) := by
  subst h; rfl

private theorem list_getElem_idx' {A : List (ℤ × ℤ)} {i j : ℕ}
    (hi : i < A.length) (hj : j < A.length) (h : i = j) : A[i]'hi = A[j]'hj := by
  subst h; rfl

private theorem chain_interior_steps' {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    {R : List (ℤ × ℤ)} {x y : ℤ × ℤ}
    (hlen : 2 ≤ R.length) (hhd : R.head? = some x) (hlast : R.getLast? = some y)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < R.length), adj (R[i]'(by omega)) (R[i + 1]'hi)) :
    let I := R.tail.dropLast
    (∀ (i : ℕ) (hi : i + 1 < I.length), adj (I[i]'(by omega)) (I[i + 1]'hi)) ∧
    (I = [] → adj x y) ∧
    (∀ z, I.head? = some z → adj x z) ∧
    (∀ z, I.getLast? = some z → adj z y) := by
  intro I
  have hReq : R = x :: (I ++ [y]) := by
    have h0 := decomp_endpoints' hlen hhd hlast
    rwa [List.singleton_append, List.cons_append] at h0
  have hRlen : R.length = I.length + 2 := by rw [hReq]; simp
  have hget : ∀ (k : ℕ) (hk : k < R.length),
      R[k]'hk = (x :: (I ++ [y]))[k]'(hReq ▸ hk) := fun k hk => list_getElem_eq' hReq k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hst := hstep (i + 1) (by omega)
    rw [hget (i + 1) (by omega), hget (i + 2) (by omega)] at hst
    simpa only [List.getElem_cons_succ, List.getElem_append_left (show i < I.length by omega),
      List.getElem_append_left hi] using hst
  · intro hInil
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [hInil, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hz0 : I[0]'hpos = z := by
      rw [List.head?_eq_some_head hIne, List.head_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.getElem_append_left hpos, hz0] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hzL : I[I.length - 1]'(by omega) = z := by
      rw [List.getLast?_eq_some_getLast hIne, List.getLast_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep I.length (by omega)
    rw [hget I.length (by omega), hget (I.length + 1) (by omega)] at hst
    have hg1 : (x :: (I ++ [y]))[I.length]'(by simp) = z := by
      have h1 : I.length = (I.length - 1) + 1 := by omega
      have hcongr : (x :: (I ++ [y]))[I.length]'(by simp) =
          (x :: (I ++ [y]))[(I.length - 1) + 1]'(by simp) := list_getElem_idx' _ _ h1
      rw [hcongr, List.getElem_cons_succ, List.getElem_append_left (by omega), hzL]
    have hg2 : (x :: (I ++ [y]))[I.length + 1]'(by simp) = y := by
      rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    rwa [hg1, hg2] at hst

/-- Endpoints of `attachRailEnds rt y` expressed directly in Variable/Clause frame coordinates. -/
theorem attachRailEnds_endpoints (inTree : Bool) (y : ℤ) (hy : y ∈ routeLanes inTree)
    (rt : List (ℤ × ℤ)) (posU posC : ℤ × ℤ)
    (hrt_nd : rt.Nodup) (hlen : 2 ≤ rt.length)
    (hhd : rt.head? = some posU) (hlast : rt.getLast? = some posC)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let R := attachRailEnds rt y
    R.Nodup ∧ 2 ≤ R.length ∧
    R.head? = some (shiftCell posU (rotCell sU (23, y))) ∧
    R.getLast? = some (shiftCell posC (rotCell sC (23, 23 - y))) ∧
    R.tail.dropLast = routeRailPath rt y ∧
    (∀ (i : ℕ) (hi : i + 1 < R.length),
      (R[i]'(by omega), R[i + 1]'hi) ∈ emitRouteEdges inTree rt ++ emitRouteSeams inTree rt) := by
  have hok := attachRailEnds_ok inTree y hy rt hrt_nd hlen hrt_unit
  dsimp only at hok ⊢
  have hne : rt ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hget0 : rt.getD 0 (0, 0) = posU := by
    rw [List.getD_eq_getElem _ _ (by omega), ← List.head_eq_getElem hne]
    rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
  have hgetL : rt.getD (rt.length - 1) (0, 0) = posC := by
    rw [List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem hne]
    rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
  have hadj_last : intGridGraph.Adj (rt.getD (rt.length - 2) (0, 0))
      (rt.getD (rt.length - 1) (0, 0)) := by
    have hidx : rt.length - 2 < (rt.zip rt.tail).length := by simp; omega
    have hg : (rt.zip rt.tail)[rt.length - 2]'hidx =
        (rt.getD (rt.length - 2) (0, 0), rt.getD (rt.length - 1) (0, 0)) := by
      rw [List.getElem_zip, List.getElem_tail, List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega)]
      congr 1; congr 1; omega
    exact hrt_unit _ (hg ▸ List.getElem_mem hidx)
  have hdir_last : unitStepDir (rt.getD (rt.length - 2) (0, 0))
      (rt.getD (rt.length - 1) (0, 0)) =
      oppSide (unitStepDir (rt.getD (rt.length - 1) (0, 0))
        (rt.getD (rt.length - 2) (0, 0))) := by
    rw [unitStepDir_symm (intGridGraph.symm.symm _ _ hadj_last)]
  have hrot_last : rotCell (unitStepDir (rt.getD (rt.length - 2) (0, 0))
      (rt.getD (rt.length - 1) (0, 0))) (0, y) =
      rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
        (rt.getD (rt.length - 2) (0, 0))) (23, 23 - y) := by
    rw [hdir_last, rotCell_opp_port]
    have hopp2 : oppSide (oppSide (unitStepDir (rt.getD (rt.length - 1) (0, 0))
        (rt.getD (rt.length - 2) (0, 0)))) =
        unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)) := by
      generalize unitStepDir (rt.getD (rt.length - 1) (0, 0))
        (rt.getD (rt.length - 2) (0, 0)) = d0
      fin_cases d0 <;> decide
    rw [hopp2]
  have hgl := hok.2.2.2.1
  rw [hrot_last, hgetL] at hgl
  refine ⟨hok.1, hok.2.1, ?_, ?_, hok.2.2.2.2.1, hok.2.2.2.2.2⟩
  · simpa only [hget0] using hok.2.2.1
  · simpa only [hgetL] using hgl

/-- Tree-edge rail path on lane `y ∈ {7, 8}` from Variable ring slot `(18, y)` to Clause ring
slot `(18, 23 - y)`. -/
@[expose] def treeRailPath (posU posC : ℤ × ℤ) (sU sC : Fin 4) (rt : List (ℤ × ℤ)) (y : ℤ) :
    List (ℤ × ℤ) :=
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  (segPts (18, y) (22, y)).map ptU ++
    attachRailEnds rt y ++
    ((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse

private theorem treeRailPath_geom {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hadj_symm : ∀ {x z}, adj x z → adj z x)
    (posU posC : ℤ × ℤ) (hne_pos : posU ≠ posC)
    (rt : List (ℤ × ℤ)) (hrt_nd : rt.Nodup) (hlen : 2 ≤ rt.length)
    (hhd : rt.head? = some posU) (hlast : rt.getLast? = some posC)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    (hdisj_U : ∀ c ∈ rt.tail.dropLast, c ≠ posU)
    (hdisj_C : ∀ c ∈ rt.tail.dropLast, c ≠ posC)
    (y : ℤ) (hy78 : y = 7 ∨ y = 8)
    (hU_edge : ∀ e ∈ pathEdges (segPts (18, y) (23, y)),
      adj (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.1))
          (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.2)))
    (hC_edge : ∀ e ∈ pathEdges (segPts (18, 23 - y) (23, 23 - y)),
      adj (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.1))
          (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.2)))
    (hR_edge : ∀ u v, (u, v) ∈ emitRouteEdges true rt ++ emitRouteSeams true rt → adj u v) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let R := treeRailPath posU posC sU sC rt y
    R.Nodup ∧ 2 ≤ R.length ∧
    R.head? = some (ptU (18, y)) ∧
    R.getLast? = some (ptC (18, 23 - y)) ∧
    (∀ (m : ℕ) (hm : m + 1 < R.length), adj (R[m]'(by omega)) (R[m + 1]'hm)) ∧
    (∀ x, x ∈ R.tail.dropLast ↔
      x ∈ (segPts (19, y) (23, y)).map ptU ∨
      x ∈ routeRailPath rt y ∨
      x ∈ (segPts (19, 23 - y) (23, 23 - y)).map ptC) := by
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  have hy_lane : y ∈ routeLanes true := by rcases hy78 with rfl | rfl <;> decide
  have hrail := attachRailEnds_endpoints true y hy_lane rt posU posC
    hrt_nd hlen hhd hlast hrt_unit
  dsimp only at hrail
  have hrail_decomp : attachRailEnds rt y =
      [ptU (23, y)] ++ routeRailPath rt y ++ [ptC (23, 23 - y)] := by
    have h0 := decomp_endpoints' hrail.2.1 hrail.2.2.1 hrail.2.2.2.1
    rwa [hrail.2.2.2.2.1] at h0
  have hA_nd : ((segPts (18, y) (22, y)).map ptU).Nodup :=
    (by rcases hy78 with rfl | rfl <;> decide : (segPts (18, y) (22, y)).Nodup).map
      (fun _ _ h => rotCell_inj sU (shiftCell_right_inj posU h))
  have hC_nd : (((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse).Nodup :=
    List.nodup_reverse.mpr
      ((by rcases hy78 with rfl | rfl <;> decide :
          (segPts (18, 23 - y) (22, 23 - y)).Nodup).map
        (fun _ _ h => rotCell_inj sC (shiftCell_right_inj posC h)))
  have hA_in : ∀ p ∈ segPts (18, y) (22, y), inCell (rotCell sU p) = true := fun p hp => by
    rw [inCell_rotCell]
    rcases hy78 with rfl | rfl <;>
      exact List.all_eq_true.mp (by decide : (segPts (18, _) (22, _)).all inCell = true) p hp
  have hC_in : ∀ p ∈ segPts (18, 23 - y) (22, 23 - y), inCell (rotCell sC p) = true :=
    fun p hp => by
      rw [inCell_rotCell]
      rcases hy78 with rfl | rfl <;>
        exact List.all_eq_true.mp (by decide : (segPts (18, _) (22, _)).all inCell = true) p hp
  have hin23U : inCell (rotCell sU (23, y)) = true := by
    rw [inCell_rotCell]; rcases hy78 with rfl | rfl <;> decide
  have hin23C : inCell (rotCell sC (23, 23 - y)) = true := by
    rw [inCell_rotCell]; rcases hy78 with rfl | rfl <;> decide
  have hrail_not_pos : ∀ pos, (∀ c ∈ rt.tail.dropLast, c ≠ pos) → ∀ p, inCell p = true →
      shiftCell pos p ∉ routeRailPath rt y := by
    intro pos hpos p hp hm
    obtain ⟨c, hc, q, hq, hEq⟩ := routeRailPath_mem_cells hrt_nd hrt_unit hy_lane hm
    exact hpos c hc (shiftCell_inj hp hq hEq).1.symm
  have hnd : (treeRailPath posU posC sU sC rt y).Nodup := by
    unfold treeRailPath
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hA_nd, hrail.1, fun x hx z hz hEq => ?_⟩, hC_nd, fun x hx z hz hEq => ?_⟩
    · subst hEq
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [hrail_decomp, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hz
      rcases hz with (h23 | hmid) | h23c
      · have hpeq := rotCell_inj sU (shiftCell_right_inj posU h23)
        rw [hpeq] at hp; rcases hy78 with rfl | rfl <;> exact absurd hp (by decide)
      · exact hrail_not_pos posU hdisj_U _ (hA_in p hp) hmid
      · exact hne_pos (shiftCell_inj (hA_in p hp) hin23C h23c).1
    · subst hEq
      rw [List.mem_reverse] at hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hx with hA | hR
      · rcases List.mem_map.mp hA with ⟨q, hq, hEq⟩
        exact hne_pos (shiftCell_inj (hA_in q hq) (hC_in p hp) hEq).1
      · rw [hrail_decomp, List.mem_append, List.mem_append, List.mem_singleton,
          List.mem_singleton] at hR
        rcases hR with (h23u | hmid) | h23c
        · exact hne_pos (shiftCell_inj (hC_in p hp) hin23U h23u).1.symm
        · exact hrail_not_pos posC hdisj_C _ (hC_in p hp) hmid
        · have hpeq := rotCell_inj sC (shiftCell_right_inj posC h23c)
          rw [hpeq] at hp; rcases hy78 with rfl | rfl <;> exact absurd hp (by decide)
  have hA_ne : (segPts (18, y) (22, y)).map ptU ≠ [] := by
    rcases hy78 with rfl | rfl <;> exact List.cons_ne_nil _ _
  have hC_ne : ((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse ≠ [] := by
    rcases hy78 with rfl | rfl <;> exact List.cons_ne_nil _ _
  have hA_hd : ((segPts (18, y) (22, y)).map ptU).head? = some (ptU (18, y)) := by
    rcases hy78 with rfl | rfl <;> rfl
  have hA_last : ((segPts (18, y) (22, y)).map ptU).getLast? = some (ptU (22, y)) := by
    rcases hy78 with rfl | rfl <;> rfl
  have hC_hd : (((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse).head? =
      some (ptC (22, 23 - y)) := by rcases hy78 with rfl | rfl <;> rfl
  have hC_last : (((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse).getLast? =
      some (ptC (18, 23 - y)) := by rcases hy78 with rfl | rfl <;> rfl
  have hA_step : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, y) (22, y)).map ptU).length),
      adj (((segPts (18, y) (22, y)).map ptU)[m]'(by omega))
        (((segPts (18, y) (22, y)).map ptU)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    have hsub : ∀ e ∈ pathEdges (segPts (18, y) (22, y)),
        e ∈ pathEdges (segPts (18, y) (23, y)) := by rcases hy78 with rfl | rfl <;> decide
    exact hU_edge _ (hsub _ (mem_pathEdges_of_getElem' (segPts (18, y) (22, y)) m hm))
  have hR_step : ∀ (m : ℕ) (hm : m + 1 < (attachRailEnds rt y).length),
      adj ((attachRailEnds rt y)[m]'(by omega)) ((attachRailEnds rt y)[m + 1]'hm) :=
    fun m hm => hR_edge _ _ (hrail.2.2.2.2.2 m hm)
  have hC_step : ∀ (m : ℕ) (hm : m +
    1 < (((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse).length),
      adj ((((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse)[m]'(by omega))
        ((((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse)[m + 1]'hm) := by
    apply chain_reverse_adj (adj := adj) (fun _ _ h => hadj_symm h)
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    have hsub : ∀ e ∈ pathEdges (segPts (18, 23 - y) (22, 23 - y)),
        e ∈ pathEdges (segPts (18, 23 - y) (23, 23 - y)) := by
      rcases hy78 with rfl | rfl <;> decide
    exact hC_edge _ (hsub _ (mem_pathEdges_of_getElem' (segPts (18, 23 - y) (22, 23 - y)) m hm))
  have hAR_step : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, y) (22, y)).map ptU ++
      attachRailEnds rt y).length),
      adj (((segPts (18, y) (22, y)).map ptU ++ attachRailEnds rt y)[m]'(by omega))
        (((segPts (18, y) (22, y)).map ptU ++ attachRailEnds rt y)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hA_step hR_step
    intro x z hx hz
    rw [hA_last] at hx; rw [hrail.2.2.1] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hU_edge ((22, y), (23, y)) (by rcases hy78 with rfl | rfl <;> decide)
  have hARC_step : ∀ (m : ℕ) (hm : m + 1 < (treeRailPath posU posC sU sC rt y).length),
      adj ((treeRailPath posU posC sU sC rt y)[m]'(by omega))
        ((treeRailPath posU posC sU sC rt y)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hAR_step hC_step
    intro x z hx hz
    have hRne : attachRailEnds rt y ≠ [] := by
      intro h; have := hrail.2.1; rw [h] at this; simp at this
    rw [List.getLast?_append_of_ne_nil _ hRne, hrail.2.2.2.1] at hx
    rw [hC_hd] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hadj_symm
      (hC_edge ((22, 23 - y), (23, 23 - y)) (by rcases hy78 with rfl | rfl <;> decide))
  have hhd_full : (treeRailPath posU posC sU sC rt y).head? = some (ptU (18, y)) := by
    unfold treeRailPath; rw [List.append_assoc, List.head?_append_of_ne_nil _ hA_ne, hA_hd]
  have hlast_full : (treeRailPath posU posC sU sC rt y).getLast? = some (ptC (18, 23 - y)) := by
    unfold treeRailPath; rw [List.getLast?_append_of_ne_nil _ hC_ne, hC_last]
  have hlen2 : 2 ≤ (treeRailPath posU posC sU sC rt y).length := by
    unfold treeRailPath; simp only [List.length_append]; have := hrail.2.1; omega
  have hmem_int : ∀ x, x ∈ (treeRailPath posU posC sU sC rt y).tail.dropLast ↔
      x ∈ (segPts (19, y) (23, y)).map ptU ∨
      x ∈ routeRailPath rt y ∨
      x ∈ (segPts (19, 23 - y) (23, 23 - y)).map ptC := by
    have hA_eq : (segPts (18, y) (22, y)).map ptU =
        [ptU (18, y)] ++ (segPts (19, y) (22, y)).map ptU := by rcases hy78 with rfl | rfl <;> rfl
    have hC_eq : ((segPts (18, 23 - y) (22, 23 - y)).map ptC).reverse =
        ((segPts (19, 23 - y) (22, 23 - y)).map ptC).reverse ++ [ptC (18, 23 - y)] := by
      rcases hy78 with rfl | rfl <;> rfl
    have hA23 : (segPts (19, y) (23, y)).map ptU =
        (segPts (19, y) (22, y)).map ptU ++ [ptU (23, y)] := by rcases hy78 with rfl | rfl <;> rfl
    have hC23 : (segPts (19, 23 - y) (23, 23 - y)).map ptC =
        (segPts (19, 23 - y) (22, 23 - y)).map ptC ++ [ptC (23, 23 - y)] := by
      rcases hy78 with rfl | rfl <;> rfl
    have hfull_eq : treeRailPath posU posC sU sC rt y =
        [ptU (18, y)] ++
          ((segPts (19, y) (22, y)).map ptU ++ [ptU (23, y)] ++
            routeRailPath rt y ++ [ptC (23, 23 - y)] ++
            ((segPts (19, 23 - y) (22, 23 - y)).map ptC).reverse) ++
          [ptC (18, 23 - y)] := by
      unfold treeRailPath; dsimp only; rw [hA_eq, hrail_decomp, hC_eq]
      simp only [List.append_assoc]
    have htd : (treeRailPath posU posC sU sC rt y).tail.dropLast =
        (segPts (19, y) (22, y)).map ptU ++ [ptU (23, y)] ++
          routeRailPath rt y ++ [ptC (23, 23 - y)] ++
          ((segPts (19, 23 - y) (22, 23 - y)).map ptC).reverse := by
      rw [hfull_eq, List.append_assoc, List.singleton_append, List.tail_cons, List.dropLast_concat]
    intro x; rw [htd, hA23, hC23]
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton]
    constructor
    · rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inr h4))
      · exact Or.inr (Or.inr (Or.inl h5))
    · rintro ((h1 | h2) | h3 | (h4 | h5))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inr h4
      · exact Or.inl (Or.inr h5)
  exact ⟨hnd, hlen2, hhd_full, hlast_full, hARC_step, hmem_int⟩

/-- Forward Clause E-corridor detour for Modes 2 and 3, parameterized by `midArc` (`arcs12Mode2`
or `arcs12Mode3R`), from Clause ring slot `(18, 7)` to `(18, 8)`. -/
@[expose] def mode23ClauseDetour (posU posC : ℤ × ℤ) (sU sC : Fin 4) (rt : List (ℤ × ℤ))
    (midArc : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  (segPts (18, 7) (22, 7)).map ptC ++
    (attachRailEnds rt 16).reverse ++
    midArc.tail.dropLast.map ptU ++
    attachRailEnds rt 15 ++
    ((segPts (18, 8) (22, 8)).map ptC).reverse

private theorem mode23ClauseDetour_geom {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hadj_symm : ∀ {x z}, adj x z → adj z x)
    (inTree isMode3 : Bool)
    (posU posC : ℤ × ℤ) (hne_pos : posU ≠ posC)
    (rt : List (ℤ × ℤ)) (hrt_nd : rt.Nodup) (hlen : 2 ≤ rt.length)
    (hhd : rt.head? = some posU) (hlast : rt.getLast? = some posC)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    (hdisj_U : ∀ c ∈ rt.tail.dropLast, c ≠ posU)
    (hdisj_C : ∀ c ∈ rt.tail.dropLast, c ≠ posC)
    (hU_edge : ∀ e : (ℤ × ℤ) × (ℤ × ℤ), hasUndirEdge arcs12Edges e.1 e.2 = true →
      adj (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.1))
          (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.2)))
    (hC_edge : ∀ e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)),
      adj (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.1))
          (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.2)))
    (hR_edge : ∀ u v, (u, v) ∈ emitRouteEdges inTree rt ++ emitRouteSeams inTree rt → adj u v) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let midArc := if isMode3 then arcs12Mode3R else arcs12Mode2
    let D := mode23ClauseDetour posU posC sU sC rt midArc
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (ptC (18, 7)) ∧
    D.getLast? = some (ptC (18, 8)) ∧
    (∀ (m : ℕ) (hm : m + 1 < D.length), adj (D[m]'(by omega)) (D[m + 1]'hm)) ∧
    (∀ x, x ∈ D.tail.dropLast ↔
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16 ∨
      x ∈ midArc.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC) := by
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  set midArc := if isMode3 then arcs12Mode3R else arcs12Mode2
  have hy15 : (15 : ℤ) ∈ routeLanes inTree := by cases inTree <;> decide
  have hy16 : (16 : ℤ) ∈ routeLanes inTree := by cases inTree <;> decide
  have hr15 := attachRailEnds_endpoints inTree 15 hy15 rt posU posC hrt_nd hlen hhd hlast hrt_unit
  have hr16 := attachRailEnds_endpoints inTree 16 hy16 rt posU posC hrt_nd hlen hhd hlast hrt_unit
  dsimp only at hr15 hr16
  have hr15_dec : attachRailEnds rt 15 =
      [ptU (23, 15)] ++ routeRailPath rt 15 ++ [ptC (23, 8)] := by
    have h0 := decomp_endpoints' hr15.2.1 hr15.2.2.1 hr15.2.2.2.1
    rwa [hr15.2.2.2.2.1] at h0
  have hr16_dec : attachRailEnds rt 16 =
      [ptU (23, 16)] ++ routeRailPath rt 16 ++ [ptC (23, 7)] := by
    have h0 := decomp_endpoints' hr16.2.1 hr16.2.2.1 hr16.2.2.2.1
    rwa [hr16.2.2.2.2.1] at h0
  have hr16_rev : (attachRailEnds rt 16).reverse =
      [ptC (23, 7)] ++ (routeRailPath rt 16).reverse ++ [ptU (23, 16)] := by
    rw [hr16_dec]; simp
  have hmid_props : midArc.Nodup ∧ 3 ≤ midArc.length ∧
      midArc.head? = some (23, 16) ∧ midArc.getLast? = some (23, 15) ∧
      (∀ e ∈ pathEdges midArc, hasUndirEdge arcs12Edges e.1 e.2 = true) ∧
      (∀ p ∈ midArc, inCell p = true) := by
    cases isMode3 <;> (dsimp only [midArc]; decide)
  have hmid_dec : midArc = [(23, 16)] ++ midArc.tail.dropLast ++ [(23, 15)] :=
    decomp_endpoints' (by omega) hmid_props.2.2.1 hmid_props.2.2.2.1
  have hmid_eq : midArc.map ptU =
      [ptU (23, 16)] ++ midArc.tail.dropLast.map ptU ++ [ptU (23, 15)] := by
    conv_lhs => rw [hmid_dec]
    simp [List.map_append]
  have h7_23 : (segPts (18, 7) (23, 7)).map ptC =
      (segPts (18, 7) (22, 7)).map ptC ++ [ptC (23, 7)] := rfl
  have h8_23 : (segPts (18, 8) (23, 8)).map ptC =
      (segPts (18, 8) (22, 8)).map ptC ++ [ptC (23, 8)] := rfl
  have hrail_not_pos : ∀ y ∈ routeLanes inTree, ∀ pos, (∀ c ∈ rt.tail.dropLast, c ≠ pos) →
      ∀ p, inCell p = true → shiftCell pos p ∉ routeRailPath rt y := by
    intro y hy pos hpos p hp hm
    obtain ⟨c, hc, q, hq, hEq⟩ := routeRailPath_mem_cells hrt_nd hrt_unit hy hm
    exact hpos c hc (shiftCell_inj hp hq hEq).1.symm
  have h15_16_disj : ∀ x ∈ routeRailPath rt 16, x ∉ routeRailPath rt 15 :=
    routeRailPath_lanes_disj inTree hy16 hy15 (by omega) hrt_nd hrt_unit
  have hnd : (mode23ClauseDetour posU posC sU sC rt midArc).Nodup := by
    have hperm : (mode23ClauseDetour posU posC sU sC rt midArc).Perm
        (((segPts (18, 7) (23, 7) ++ segPts (18, 8) (23, 8)).map ptC) ++
          midArc.map ptU ++ routeRailPath rt 16 ++ routeRailPath rt 15) := by
      unfold mode23ClauseDetour; dsimp only
      rw [hr16_rev, hr15_dec, List.perm_iff_count]
      intro x
      simp only [List.map_append, h7_23, h8_23, hmid_eq, ptU, ptC, List.count_append,
        List.count_reverse]
      omega
    rw [hperm.nodup_iff]
    have hC_nd : ((segPts (18, 7) (23, 7) ++ segPts (18, 8) (23, 8)).map ptC).Nodup :=
      (by decide : (segPts (18, 7) (23, 7) ++ segPts (18, 8) (23, 8)).Nodup).map
        (fun _ _ h => rotCell_inj sC (shiftCell_right_inj posC h))
    have hU_nd : (midArc.map ptU).Nodup :=
      hmid_props.1.map fun _ _ h => rotCell_inj sU (shiftCell_right_inj posU h)
    have hr16_nd : (routeRailPath rt 16).Nodup := by
      have := hr16.1; rw [hr16_dec, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
    have hr15_nd : (routeRailPath rt 15).Nodup := by
      have := hr15.1; rw [hr15_dec, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
    have hC_in : ∀ p ∈ segPts (18, 7) (23, 7) ++ segPts (18, 8) (23, 8),
        inCell (rotCell sC p) = true := fun p hp => by
      rw [inCell_rotCell]; exact List.all_eq_true.mp (by decide) p hp
    have hU_in : ∀ p ∈ midArc, inCell (rotCell sU p) = true := fun p hp => by
      rw [inCell_rotCell]; exact hmid_props.2.2.2.2.2 p hp
    simp only [List.nodup_append]
    refine ⟨⟨⟨hC_nd, hU_nd, fun x hx z hz hEq => ?_⟩, hr16_nd, fun x hx z hz hEq => ?_⟩,
      hr15_nd, fun x hx z hz hEq => ?_⟩
    · subst hEq
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hz with ⟨q, hq, hEq⟩
      exact hne_pos (shiftCell_inj (hU_in q hq) (hC_in p hp) hEq).1
    · subst hEq
      rcases List.mem_append.mp hx with hC | hU
      · rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
        exact hrail_not_pos 16 hy16 posC hdisj_C _ (hC_in p hp) hz
      · rcases List.mem_map.mp hU with ⟨p, hp, rfl⟩
        exact hrail_not_pos 16 hy16 posU hdisj_U _ (hU_in p hp) hz
    · subst hEq
      rcases List.mem_append.mp hx with hCU | hr16m
      · rcases List.mem_append.mp hCU with hC | hU
        · rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
          exact hrail_not_pos 15 hy15 posC hdisj_C _ (hC_in p hp) hz
        · rcases List.mem_map.mp hU with ⟨p, hp, rfl⟩
          exact hrail_not_pos 15 hy15 posU hdisj_U _ (hU_in p hp) hz
      · exact h15_16_disj _ hr16m hz
  have hmid_steps : ∀ (m : ℕ) (hm : m + 1 < (midArc.map ptU).length),
      adj ((midArc.map ptU)[m]'(by omega)) ((midArc.map ptU)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hU_edge _ (hmid_props.2.2.2.2.1 _ (mem_pathEdges_of_getElem' midArc m hm))
  obtain ⟨hmidI_step, _, hmidI_hd, hmidI_last⟩ := chain_interior_steps'
    (by simp only [List.length_map]; omega)
    (by rw [List.head?_map, hmid_props.2.2.1]; rfl)
    (by rw [List.getLast?_map, hmid_props.2.2.2.1]; rfl)
    hmid_steps
  have hmidI_map : (midArc.map ptU).tail.dropLast = midArc.tail.dropLast.map ptU := by
    rw [← List.map_tail, ← List.map_dropLast]
  have hmidI_step' : ∀ (m : ℕ) (hm : m + 1 < (midArc.tail.dropLast.map ptU).length),
      adj ((midArc.tail.dropLast.map ptU)[m]'(by omega))
        ((midArc.tail.dropLast.map ptU)[m + 1]'hm) := fun m hm => by
    have hm' : m + 1 < (midArc.map ptU).tail.dropLast.length := by rw [hmidI_map]; exact hm
    rw [← list_getElem_eq' hmidI_map m (by omega), ← list_getElem_eq' hmidI_map (m + 1) hm']
    exact hmidI_step m hm'
  rw [hmidI_map] at hmidI_hd hmidI_last
  have h7_step : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, 7) (22, 7)).map ptC).length),
      adj (((segPts (18, 7) (22, 7)).map ptC)[m]'(by omega))
        (((segPts (18, 7) (22, 7)).map ptC)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hC_edge _ (List.mem_append_left _
      ((by decide : ∀ e ∈ pathEdges (segPts (18, 7) (22, 7)),
        e ∈ pathEdges (segPts (18, 7) (23, 7))) _ (mem_pathEdges_of_getElem' _ m hm)))
  have hr16_step : ∀ (m : ℕ) (hm : m + 1 < (attachRailEnds rt 16).reverse.length),
      adj ((attachRailEnds rt 16).reverse[m]'(by omega))
        ((attachRailEnds rt 16).reverse[m + 1]'hm) :=
    chain_reverse_adj (adj := adj) (fun _ _ h => hadj_symm h) fun m hm =>
      hR_edge _ _ (hr16.2.2.2.2.2 m hm)
  have hr15_step : ∀ (m : ℕ) (hm : m + 1 < (attachRailEnds rt 15).length),
      adj ((attachRailEnds rt 15)[m]'(by omega)) ((attachRailEnds rt 15)[m + 1]'hm) :=
    fun m hm => hR_edge _ _ (hr15.2.2.2.2.2 m hm)
  have h8_step : ∀ (m : ℕ) (hm : m + 1 < (((segPts (18, 8) (22, 8)).map ptC).reverse).length),
      adj ((((segPts (18, 8) (22, 8)).map ptC).reverse)[m]'(by omega))
        ((((segPts (18, 8) (22, 8)).map ptC).reverse)[m + 1]'hm) := by
    apply chain_reverse_adj (adj := adj) (fun _ _ h => hadj_symm h)
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hC_edge _ (List.mem_append_right _
      ((by decide : ∀ e ∈ pathEdges (segPts (18, 8) (22, 8)),
        e ∈ pathEdges (segPts (18, 8) (23, 8))) _ (mem_pathEdges_of_getElem' _ m hm)))
  have hmidI_ne : midArc.tail.dropLast.map ptU ≠ [] := by
    cases isMode3 <;> (dsimp only [midArc]; exact List.cons_ne_nil _ _)
  have hr16_ne : (attachRailEnds rt 16).reverse ≠ [] := by
    intro h; have := hr16.2.1; rw [← List.length_reverse, h] at this; simp at this
  have hr15_ne : attachRailEnds rt 15 ≠ [] := by
    intro h; have := hr15.2.1; rw [h] at this; simp at this
  have hs12 : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, 7) (22, 7)).map ptC ++
      (attachRailEnds rt 16).reverse).length),
      adj (((segPts (18, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse)[m]'(by omega))
        (((segPts (18, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ h7_step hr16_step
    intro x z hx hz
    rw [show ((segPts (18, 7) (22, 7)).map ptC).getLast? = some (ptC (22, 7)) from rfl] at hx
    rw [List.head?_reverse, hr16.2.2.2.1] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hC_edge ((22, 7), (23, 7)) (by decide)
  have hs123 : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, 7) (22, 7)).map ptC ++
      (attachRailEnds rt 16).reverse ++ midArc.tail.dropLast.map ptU).length),
      adj (((segPts (18, 7) (22, 7)).map ptC ++
        (attachRailEnds rt 16).reverse ++ midArc.tail.dropLast.map ptU)[m]'(by omega))
        (((segPts (18, 7) (22, 7)).map ptC ++
          (attachRailEnds rt 16).reverse ++ midArc.tail.dropLast.map ptU)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs12 hmidI_step'
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ hr16_ne, List.getLast?_reverse, hr16.2.2.1] at hx
    obtain rfl := Option.some.inj hx; exact hmidI_hd z hz
  have hs1234 : ∀ (m : ℕ) (hm : m + 1 < ((segPts (18, 7) (22, 7)).map ptC ++
      (attachRailEnds rt 16).reverse ++ midArc.tail.dropLast.map ptU ++
      attachRailEnds rt 15).length),
      adj (((segPts (18, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse ++
        midArc.tail.dropLast.map ptU ++ attachRailEnds rt 15)[m]'(by omega))
        (((segPts (18, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse ++
          midArc.tail.dropLast.map ptU ++ attachRailEnds rt 15)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs123 hr15_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ hmidI_ne] at hx
    rw [hr15.2.2.1] at hz; obtain rfl := Option.some.inj hz
    exact hmidI_last x hx
  have hfull_step : ∀ (m : ℕ) (hm : m + 1 < (mode23ClauseDetour posU posC sU sC rt midArc).length),
      adj ((mode23ClauseDetour posU posC sU sC rt midArc)[m]'(by omega))
        ((mode23ClauseDetour posU posC sU sC rt midArc)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs1234 h8_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ hr15_ne, hr15.2.2.2.1] at hx
    rw [show (((segPts (18, 8) (22, 8)).map ptC).reverse).head? = some (ptC (22, 8)) from rfl] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hadj_symm (hC_edge ((22, 8), (23, 8)) (by decide))
  have hhd_full : (mode23ClauseDetour posU posC sU sC rt midArc).head? = some (ptC (18, 7)) := by
    unfold mode23ClauseDetour; dsimp only; simp only [List.append_assoc]
    rw [List.head?_append_of_ne_nil _ (mt List.map_eq_nil_iff.mp (segPts_ne_nil _ _))]; rfl
  have hlast_full : (mode23ClauseDetour posU posC sU sC rt midArc).getLast? =
    some (ptC (18, 8)) := by
    unfold mode23ClauseDetour; dsimp only
    rw [List.getLast?_append_of_ne_nil _
      (List.reverse_ne_nil_iff.mpr (mt List.map_eq_nil_iff.mp (segPts_ne_nil _ _)))]; rfl
  have hlen2 : 2 ≤ (mode23ClauseDetour posU posC sU sC rt midArc).length := by
    unfold mode23ClauseDetour; simp only [List.length_append]; have := hr15.2.1; omega
  have hmem_int : ∀ x, x ∈ (mode23ClauseDetour posU posC sU sC rt midArc).tail.dropLast ↔
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16 ∨
      x ∈ midArc.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC := by
    have h7_eq : (segPts (18, 7) (22, 7)).map ptC =
        [ptC (18, 7)] ++ (segPts (19, 7) (22, 7)).map ptC := rfl
    have h8_eq : ((segPts (18, 8) (22, 8)).map ptC).reverse =
        ((segPts (19, 8) (22, 8)).map ptC).reverse ++ [ptC (18, 8)] := rfl
    have hfull_eq : mode23ClauseDetour posU posC sU sC rt midArc =
        [ptC (18, 7)] ++
          ((segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] ++
            (routeRailPath rt 16).reverse ++
            ([ptU (23, 16)] ++ midArc.tail.dropLast.map ptU ++ [ptU (23, 15)]) ++
            routeRailPath rt 15 ++ [ptC (23, 8)] ++
            ((segPts (19, 8) (22, 8)).map ptC).reverse) ++
          [ptC (18, 8)] := by
      unfold mode23ClauseDetour; dsimp only; rw [h7_eq, hr16_rev, hr15_dec, h8_eq]
      simp only [List.append_assoc]
      rfl
    have htd : (mode23ClauseDetour posU posC sU sC rt midArc).tail.dropLast =
        (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] ++
          (routeRailPath rt 16).reverse ++
          ([ptU (23, 16)] ++ midArc.tail.dropLast.map ptU ++ [ptU (23, 15)]) ++
          routeRailPath rt 15 ++ [ptC (23, 8)] ++
          ((segPts (19, 8) (22, 8)).map ptC).reverse := by
      rw [hfull_eq, List.append_assoc, List.singleton_append, List.tail_cons, List.dropLast_concat]
    have h7_19 : (segPts (19, 7) (23, 7)).map ptC =
        (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] := rfl
    have h8_19 : (segPts (19, 8) (23, 8)).map ptC =
        (segPts (19, 8) (22, 8)).map ptC ++ [ptC (23, 8)] := rfl
    intro x; rw [htd, ← hmid_eq, h7_19, h8_19]
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton]
    constructor
    · rintro ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
    · rintro ((h1 | h2) | h3 | h4 | h5 | (h6 | h7))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
      · exact Or.inl (Or.inl (Or.inr h5))
      · exact Or.inr h6
      · exact Or.inl (Or.inr h7)
  exact ⟨hnd, hlen2, hhd_full, hlast_full, hfull_step, hmem_int⟩

/-- Forward Variable E-corridor detour for Mode 4 (`varAct = true`, `i = chosen c`), from Variable
ring slot `(18, 15)` through `arcs12Mode4Top`, lane `15`, Clause E-band turnaround `(19, 8) →
(19, 7)`, lane `16`, and `arcs12Mode4Bot` back to `(18, 16)`. -/
@[expose] def mode4VarDetour (posU posC : ℤ × ℤ) (sU sC : Fin 4) (rt : List (ℤ × ℤ)) :
    List (ℤ × ℤ) :=
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  arcs12Mode4Top.dropLast.map ptU ++
    attachRailEnds rt 15 ++
    ((segPts (19, 8) (22, 8)).map ptC).reverse ++
    (segPts (19, 7) (22, 7)).map ptC ++
    (attachRailEnds rt 16).reverse ++
    arcs12Mode4Bot.tail.map ptU

private theorem mode4VarDetour_geom {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hadj_symm : ∀ {x z}, adj x z → adj z x)
    (inTree : Bool)
    (posU posC : ℤ × ℤ) (hne_pos : posU ≠ posC)
    (rt : List (ℤ × ℤ)) (hrt_nd : rt.Nodup) (hlen : 2 ≤ rt.length)
    (hhd : rt.head? = some posU) (hlast : rt.getLast? = some posC)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    (hdisj_U : ∀ c ∈ rt.tail.dropLast, c ≠ posU)
    (hdisj_C : ∀ c ∈ rt.tail.dropLast, c ≠ posC)
    (hU_edge : ∀ e : (ℤ × ℤ) × (ℤ × ℤ), hasUndirEdge arcs12Edges e.1 e.2 = true →
      adj (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.1))
          (shiftCell posU (rotCell (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))) e.2)))
    (hC_edge : ∀ e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
        [((19, 7), (19, 8))],
      adj (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.1))
          (shiftCell posC (rotCell (unitStepDir (rt.getD (rt.length - 1) (0, 0))
            (rt.getD (rt.length - 2) (0, 0))) e.2)))
    (hR_edge : ∀ u v, (u, v) ∈ emitRouteEdges inTree rt ++ emitRouteSeams inTree rt → adj u v) :
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let D := mode4VarDetour posU posC sU sC rt
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (ptU (18, 15)) ∧
    D.getLast? = some (ptU (18, 16)) ∧
    (∀ (m : ℕ) (hm : m + 1 < D.length), adj (D[m]'(by omega)) (D[m + 1]'hm)) ∧
    (∀ x, x ∈ D.tail.dropLast ↔
      x ∈ arcs12Verts.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC ∨
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16) := by
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  let ptU p := shiftCell posU (rotCell sU p)
  let ptC p := shiftCell posC (rotCell sC p)
  have hy15 : (15 : ℤ) ∈ routeLanes inTree := by cases inTree <;> decide
  have hy16 : (16 : ℤ) ∈ routeLanes inTree := by cases inTree <;> decide
  have hr15 := attachRailEnds_endpoints inTree 15 hy15 rt posU posC hrt_nd hlen hhd hlast hrt_unit
  have hr16 := attachRailEnds_endpoints inTree 16 hy16 rt posU posC hrt_nd hlen hhd hlast hrt_unit
  dsimp only at hr15 hr16
  have hr15_dec : attachRailEnds rt 15 =
      [ptU (23, 15)] ++ routeRailPath rt 15 ++ [ptC (23, 8)] := by
    have h0 := decomp_endpoints' hr15.2.1 hr15.2.2.1 hr15.2.2.2.1
    rwa [hr15.2.2.2.2.1] at h0
  have hr16_dec : attachRailEnds rt 16 =
      [ptU (23, 16)] ++ routeRailPath rt 16 ++ [ptC (23, 7)] := by
    have h0 := decomp_endpoints' hr16.2.1 hr16.2.2.1 hr16.2.2.2.1
    rwa [hr16.2.2.2.2.1] at h0
  have hr16_rev : (attachRailEnds rt 16).reverse =
      [ptC (23, 7)] ++ (routeRailPath rt 16).reverse ++ [ptU (23, 16)] := by
    rw [hr16_dec]; simp
  have hrail_not_pos : ∀ y ∈ routeLanes inTree, ∀ pos, (∀ c ∈ rt.tail.dropLast, c ≠ pos) →
      ∀ p, inCell p = true → shiftCell pos p ∉ routeRailPath rt y := by
    intro y hy pos hpos p hp hm
    obtain ⟨c, hc, q, hq, hEq⟩ := routeRailPath_mem_cells hrt_nd hrt_unit hy hm
    exact hpos c hc (shiftCell_inj hp hq hEq).1.symm
  have h15_16_disj : ∀ x ∈ routeRailPath rt 15, x ∉ routeRailPath rt 16 :=
    routeRailPath_lanes_disj inTree hy15 hy16 (by omega) hrt_nd hrt_unit
  have hU_in : ∀ p ∈ arcs12Mode4Top.dropLast ++ [(23, 15), (23, 16)] ++ arcs12Mode4Bot.tail,
      inCell (rotCell sU p) = true := fun p hp => by
    rw [inCell_rotCell]; exact List.all_eq_true.mp (by decide) p hp
  have hC_in : ∀ p ∈ segPts (19, 8) (23, 8) ++ segPts (19, 7) (23, 7),
      inCell (rotCell sC p) = true := fun p hp => by
    rw [inCell_rotCell]; exact List.all_eq_true.mp (by decide) p hp
  have hU_nd_all : (arcs12Mode4Top.dropLast ++ [(23, 15), (23, 16)] ++
      arcs12Mode4Bot.tail).Nodup := by decide
  have hC_nd_all : (segPts (19, 8) (23, 8) ++ segPts (19, 7) (23, 7)).Nodup := by decide
  have hnd : (mode4VarDetour posU posC sU sC rt).Nodup := by
    have hperm : (mode4VarDetour posU posC sU sC rt).Perm
        (((arcs12Mode4Top.dropLast ++ [(23, 15), (23, 16)] ++ arcs12Mode4Bot.tail).map ptU) ++
         ((segPts (19, 8) (23, 8) ++ segPts (19, 7) (23, 7)).map ptC) ++
         routeRailPath rt 15 ++ routeRailPath rt 16) := by
      unfold mode4VarDetour; dsimp only
      have h8_23 : (segPts (19, 8) (23, 8)).map ptC =
          (segPts (19, 8) (22, 8)).map ptC ++ [ptC (23, 8)] := rfl
      have h7_23 : (segPts (19, 7) (23, 7)).map ptC =
          (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] := rfl
      rw [hr15_dec, hr16_rev, List.perm_iff_count]
      intro x
      simp only [List.map_append, List.map_cons, List.map_nil, h8_23, h7_23, ptU, ptC,
        List.count_append, List.count_reverse, List.count_cons, List.count_nil]
      omega
    rw [hperm.nodup_iff]
    have hU_nd : ((arcs12Mode4Top.dropLast ++ [(23, 15), (23, 16)] ++
        arcs12Mode4Bot.tail).map ptU).Nodup :=
      hU_nd_all.map fun _ _ h => rotCell_inj sU (shiftCell_right_inj posU h)
    have hC_nd : ((segPts (19, 8) (23, 8) ++ segPts (19, 7) (23, 7)).map ptC).Nodup :=
      hC_nd_all.map fun _ _ h => rotCell_inj sC (shiftCell_right_inj posC h)
    have hr15_nd : (routeRailPath rt 15).Nodup := by
      have := hr15.1; rw [hr15_dec, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
    have hr16_nd : (routeRailPath rt 16).Nodup := by
      have := hr16.1; rw [hr16_dec, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
    simp only [List.nodup_append]
    refine ⟨⟨⟨hU_nd, hC_nd, fun x hx z hz hEq => ?_⟩, hr15_nd, fun x hx z hz hEq => ?_⟩,
      hr16_nd, fun x hx z hz hEq => ?_⟩
    · subst hEq
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hz with ⟨q, hq, hEq⟩
      exact hne_pos (shiftCell_inj (hC_in q hq) (hU_in p hp) hEq).1.symm
    · subst hEq
      rcases List.mem_append.mp hx with hU | hC
      · rcases List.mem_map.mp hU with ⟨p, hp, rfl⟩
        exact hrail_not_pos 15 hy15 posU hdisj_U _ (hU_in p hp) hz
      · rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
        exact hrail_not_pos 15 hy15 posC hdisj_C _ (hC_in p hp) hz
    · subst hEq
      rcases List.mem_append.mp hx with hUC | hr15m
      · rcases List.mem_append.mp hUC with hU | hC
        · rcases List.mem_map.mp hU with ⟨p, hp, rfl⟩
          exact hrail_not_pos 16 hy16 posU hdisj_U _ (hU_in p hp) hz
        · rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
          exact hrail_not_pos 16 hy16 posC hdisj_C _ (hC_in p hp) hz
      · exact h15_16_disj _ hr15m hz
  have hTop_step : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Top.dropLast.map ptU).length),
      adj ((arcs12Mode4Top.dropLast.map ptU)[m]'(by omega))
        ((arcs12Mode4Top.dropLast.map ptU)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hU_edge _ ((by decide : ∀ e ∈ pathEdges arcs12Mode4Top.dropLast,
      hasUndirEdge arcs12Edges e.1 e.2 = true) _ (mem_pathEdges_of_getElem' _ m hm))
  have hr15_step : ∀ (m : ℕ) (hm : m + 1 < (attachRailEnds rt 15).length),
      adj ((attachRailEnds rt 15)[m]'(by omega)) ((attachRailEnds rt 15)[m + 1]'hm) :=
    fun m hm => hR_edge _ _ (hr15.2.2.2.2.2 m hm)
  have h8_step : ∀ (m : ℕ) (hm : m + 1 < (((segPts (19, 8) (22, 8)).map ptC).reverse).length),
      adj ((((segPts (19, 8) (22, 8)).map ptC).reverse)[m]'(by omega))
        ((((segPts (19, 8) (22, 8)).map ptC).reverse)[m + 1]'hm) := by
    apply chain_reverse_adj (adj := adj) (fun _ _ h => hadj_symm h)
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hC_edge _ ((by decide : ∀ e ∈ pathEdges (segPts (19, 8) (22, 8)),
      e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
        [((19, 7), (19, 8))]) _ (mem_pathEdges_of_getElem' _ m hm))
  have h7_step : ∀ (m : ℕ) (hm : m + 1 < ((segPts (19, 7) (22, 7)).map ptC).length),
      adj (((segPts (19, 7) (22, 7)).map ptC)[m]'(by omega))
        (((segPts (19, 7) (22, 7)).map ptC)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hC_edge _ ((by decide : ∀ e ∈ pathEdges (segPts (19, 7) (22, 7)),
      e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
        [((19, 7), (19, 8))]) _ (mem_pathEdges_of_getElem' _ m hm))
  have hr16_step : ∀ (m : ℕ) (hm : m + 1 < (attachRailEnds rt 16).reverse.length),
      adj ((attachRailEnds rt 16).reverse[m]'(by omega))
        ((attachRailEnds rt 16).reverse[m + 1]'hm) :=
    chain_reverse_adj (adj := adj) (fun _ _ h => hadj_symm h) fun m hm =>
      hR_edge _ _ (hr16.2.2.2.2.2 m hm)
  have hBot_step : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Bot.tail.map ptU).length),
      adj ((arcs12Mode4Bot.tail.map ptU)[m]'(by omega))
        ((arcs12Mode4Bot.tail.map ptU)[m + 1]'hm) := by
    intro m hm; simp only [List.length_map] at hm; simp only [List.getElem_map]
    exact hU_edge _ ((by decide : ∀ e ∈ pathEdges arcs12Mode4Bot.tail,
      hasUndirEdge arcs12Edges e.1 e.2 = true) _ (mem_pathEdges_of_getElem' _ m hm))
  have hr15_ne : attachRailEnds rt 15 ≠ [] := by
    intro h; have := hr15.2.1; rw [h] at this; simp at this
  have hr16_ne : (attachRailEnds rt 16).reverse ≠ [] := by
    intro h; have := hr16.2.1; rw [← List.length_reverse, h] at this; simp at this
  have hs12 : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Top.dropLast.map ptU ++
      attachRailEnds rt 15).length),
      adj ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15)[m]'(by omega))
        ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hTop_step hr15_step
    intro x z hx hz
    rw [show (arcs12Mode4Top.dropLast.map ptU).getLast? = some (ptU (22, 15)) from rfl] at hx
    rw [hr15.2.2.1] at hz; obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hU_edge ((22, 15), (23, 15)) (by decide)
  have hs123 : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Top.dropLast.map ptU ++
      attachRailEnds rt 15 ++ ((segPts (19, 8) (22, 8)).map ptC).reverse).length),
      adj ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
        ((segPts (19, 8) (22, 8)).map ptC).reverse)[m]'(by omega))
        ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
          ((segPts (19, 8) (22, 8)).map ptC).reverse)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs12 h8_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ hr15_ne, hr15.2.2.2.1] at hx
    rw [show (((segPts (19, 8) (22, 8)).map ptC).reverse).head? = some (ptC (22, 8)) from rfl] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hadj_symm (hC_edge ((22, 8), (23, 8)) (by decide))
  have hs1234 : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Top.dropLast.map ptU ++
      attachRailEnds rt 15 ++ ((segPts (19, 8) (22, 8)).map ptC).reverse ++
      (segPts (19, 7) (22, 7)).map ptC).length),
      adj ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
        ((segPts (19, 8) (22, 8)).map ptC).reverse ++
        (segPts (19, 7) (22, 7)).map ptC)[m]'(by omega))
        ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
          ((segPts (19, 8) (22, 8)).map ptC).reverse ++
          (segPts (19, 7) (22, 7)).map ptC)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs123 h7_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _
      (List.reverse_ne_nil_iff.mpr (mt List.map_eq_nil_iff.mp (segPts_ne_nil _ _))),
      show (((segPts (19, 8) (22, 8)).map ptC).reverse).getLast? = some (ptC (19, 8)) from rfl]
      at hx
    rw [show ((segPts (19, 7) (22, 7)).map ptC).head? = some (ptC (19, 7)) from rfl] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hadj_symm (hC_edge ((19, 7), (19, 8)) (by decide))
  have hs12345 : ∀ (m : ℕ) (hm : m + 1 < (arcs12Mode4Top.dropLast.map ptU ++
      attachRailEnds rt 15 ++ ((segPts (19, 8) (22, 8)).map ptC).reverse ++
      (segPts (19, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse).length),
      adj ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
        ((segPts (19, 8) (22, 8)).map ptC).reverse ++
        (segPts (19, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse)[m]'(by omega))
        ((arcs12Mode4Top.dropLast.map ptU ++ attachRailEnds rt 15 ++
          ((segPts (19, 8) (22, 8)).map ptC).reverse ++
          (segPts (19, 7) (22, 7)).map ptC ++ (attachRailEnds rt 16).reverse)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs1234 hr16_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ (mt List.map_eq_nil_iff.mp (segPts_ne_nil _ _)),
      show ((segPts (19, 7) (22, 7)).map ptC).getLast? = some (ptC (22, 7)) from rfl] at hx
    rw [List.head?_reverse, hr16.2.2.2.1] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hC_edge ((22, 7), (23, 7)) (by decide)
  have hfull_step : ∀ (m : ℕ) (hm : m + 1 < (mode4VarDetour posU posC sU sC rt).length),
      adj ((mode4VarDetour posU posC sU sC rt)[m]'(by omega))
        ((mode4VarDetour posU posC sU sC rt)[m + 1]'hm) := by
    apply chain_append_adj_pub _ _ hs12345 hBot_step
    intro x z hx hz
    rw [List.getLast?_append_of_ne_nil _ hr16_ne, List.getLast?_reverse, hr16.2.2.1] at hx
    rw [show (arcs12Mode4Bot.tail.map ptU).head? = some (ptU (22, 16)) from rfl] at hz
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hz
    exact hadj_symm (hU_edge ((22, 16), (23, 16)) (by decide))
  have hhd_full : (mode4VarDetour posU posC sU sC rt).head? = some (ptU (18, 15)) := by
    unfold mode4VarDetour; dsimp only; simp only [List.append_assoc]
    rw [List.head?_append_of_ne_nil _
      (mt List.map_eq_nil_iff.mp (by decide : arcs12Mode4Top.dropLast ≠ []))]; rfl
  have hlast_full : (mode4VarDetour posU posC sU sC rt).getLast? = some (ptU (18, 16)) := by
    unfold mode4VarDetour; dsimp only
    rw [List.getLast?_append_of_ne_nil _
      (mt List.map_eq_nil_iff.mp (by decide : arcs12Mode4Bot.tail ≠ []))]; rfl
  have hlen2 : 2 ≤ (mode4VarDetour posU posC sU sC rt).length := by
    unfold mode4VarDetour; simp only [List.length_append]; have := hr15.2.1; omega
  have hmem_int : ∀ x, x ∈ (mode4VarDetour posU posC sU sC rt).tail.dropLast ↔
      x ∈ arcs12Verts.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC ∨
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16 := by
    have hTop_eq : arcs12Mode4Top.dropLast.map ptU =
        [ptU (18, 15)] ++ arcs12Mode4Top.tail.dropLast.map ptU := rfl
    have hBot_eq : arcs12Mode4Bot.tail.map ptU =
        arcs12Mode4Bot.tail.dropLast.map ptU ++ [ptU (18, 16)] := rfl
    have hfull_eq : mode4VarDetour posU posC sU sC rt =
        [ptU (18, 15)] ++
          (arcs12Mode4Top.tail.dropLast.map ptU ++ [ptU (23, 15)] ++
            routeRailPath rt 15 ++ [ptC (23, 8)] ++
            ((segPts (19, 8) (22, 8)).map ptC).reverse ++
            (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] ++
            (routeRailPath rt 16).reverse ++ [ptU (23, 16)] ++
            arcs12Mode4Bot.tail.dropLast.map ptU) ++
          [ptU (18, 16)] := by
      unfold mode4VarDetour; dsimp only; rw [hTop_eq, hr15_dec, hr16_rev, hBot_eq]
      simp only [List.append_assoc]
      rfl
    have htd : (mode4VarDetour posU posC sU sC rt).tail.dropLast =
        arcs12Mode4Top.tail.dropLast.map ptU ++ [ptU (23, 15)] ++
          routeRailPath rt 15 ++ [ptC (23, 8)] ++
          ((segPts (19, 8) (22, 8)).map ptC).reverse ++
          (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] ++
          (routeRailPath rt 16).reverse ++ [ptU (23, 16)] ++
          arcs12Mode4Bot.tail.dropLast.map ptU := by
      rw [hfull_eq, List.append_assoc, List.singleton_append, List.tail_cons, List.dropLast_concat]
    have harcs_cov : ∀ p, p ∈ arcs12Mode4Top.tail.dropLast ∨ p = (23, 15) ∨
        p = (23, 16) ∨ p ∈ arcs12Mode4Bot.tail.dropLast ↔ p ∈ arcs12Verts := by
      have h1 : (arcs12Mode4Top.tail.dropLast ++ [(23, 15), (23, 16)] ++
          arcs12Mode4Bot.tail.dropLast).all (fun q => arcs12Verts.contains q) = true := by decide
      have h2 : arcs12Verts.all (fun q =>
          (arcs12Mode4Top.tail.dropLast ++ [(23, 15), (23, 16)] ++
            arcs12Mode4Bot.tail.dropLast).contains q) = true := by decide
      simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at h1 h2
      intro p
      constructor
      · rintro (h | h | h | h)
        · exact h1 p (Or.inl (Or.inl h))
        · exact h1 p (Or.inl (Or.inr (Or.inl h)))
        · exact h1 p (Or.inl (Or.inr (Or.inr h)))
        · exact h1 p (Or.inr h)
      · intro h
        rcases h2 p h with (h | h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have h8_23 : (segPts (19, 8) (23, 8)).map ptC =
        (segPts (19, 8) (22, 8)).map ptC ++ [ptC (23, 8)] := rfl
    have h7_23 : (segPts (19, 7) (23, 7)).map ptC =
        (segPts (19, 7) (22, 7)).map ptC ++ [ptC (23, 7)] := rfl
    intro x; rw [htd, h8_23, h7_23]
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton, List.mem_map]
    constructor
    · rintro (((((((((⟨p, hp, rfl⟩ | rfl) | hr15m) | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) |
        rfl) | hr16m) | rfl) | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p, (harcs_cov p).mp (Or.inl hp), rfl⟩
      · exact Or.inl ⟨(23, 15), (harcs_cov _).mp (Or.inr (Or.inl rfl)), rfl⟩
      · exact Or.inr (Or.inl hr15m)
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨p, hp, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hr16m)))
      · exact Or.inl ⟨(23, 16), (harcs_cov _).mp (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact Or.inl ⟨p, (harcs_cov p).mp (Or.inr (Or.inr (Or.inr hp))), rfl⟩
    · rintro (⟨p, hp, rfl⟩ | hr15m | (⟨p, hp, rfl⟩ | rfl) | (⟨p, hp, rfl⟩ | rfl) | hr16m)
      · rcases (harcs_cov p).mpr hp with h1 | rfl | rfl | h4
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, h1,
          rfl⟩))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨p, h4, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr15m)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · exact Or.inl (Or.inl (Or.inr hr16m))
  exact ⟨hnd, hlen2, hhd_full, hlast_full, hfull_step, hmem_int⟩

/-! ### Section 4: Compiled-Edge Instantiations (`*_ok`) -/

private theorem getElem_pf_irrel {α : Type*} (l : List α) (n : ℕ) (h1 h2 : n < l.length) :
    l[n]'h1 = l[n]'h2 := rfl

private theorem compiledEdge_route_geom (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {hi' : i < (compiledEdges φ).length} {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'hi').2.2.2 = rt) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G d ed.1.1
    let posC := Graph.drawingPosition G d ed.1.2
    ed.1.1 ∈ G.vertices ∧ ed.1.2 ∈ G.vertices ∧ posU ≠ posC ∧
    rt.Nodup ∧ 2 ≤ rt.length ∧ rt.head? = some posU ∧ rt.getLast? = some posC ∧
    (∀ p ∈ rt.zip rt.tail, intGridGraph.Adj p.1 p.2) ∧
    (∀ c ∈ rt.tail.dropLast, c ≠ posU) ∧
    (∀ c ∈ rt.tail.dropLast, c ≠ posC) := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hdisj := compiled_cells_disjoint φ; dsimp only at hdisj
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  have hirrel := getElem_pf_irrel (compiledEdges φ) i (by rwa [compiledEdges_length]) hi'
  rw [hirrel, hrt] at hpr
  have he_mem : ((compiledEdges φ)[i]'hi').1 ∈
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges := by
    rw [hpr.1]; exact List.getElem_mem hi
  have hu := (hd.endpointsDeclared _ he_mem).1
  have hc := (hd.endpointsDeclared _ he_mem).2
  refine ⟨hu, hc, fun hEq => hd.loopless _ he_mem
      (Graph.OrthogonalDrawing.drawingPosition_injOn hd hu hc hEq),
    hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1,
    hpr.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.1,
    fun c hcm => (hdisj.2 i hi c (by rw [hirrel, hrt]; exact hcm)).1 _ hu,
    fun c hcm => (hdisj.2 i hi c (by rw [hirrel, hrt]; exact hcm)).1 _ hc⟩

/-- Verified properties of `treeRailPath` for lane `y ∈ {7, 8}` along a tree edge `i`. -/
theorem treeRailPath_ok (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    (hinT : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.1 = true)
    (y : ℤ) (hy78 : y = 7 ∨ y = 8) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    let posU := Graph.drawingPosition G inst.drawing ed.1.1
    let posC := Graph.drawingPosition G inst.drawing ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let R := treeRailPath posU posC sU sC rt y
    R.Nodup ∧ 2 ≤ R.length ∧
    R.head? = some (ptU (18, y)) ∧
    R.getLast? = some (ptC (18, 23 - y)) ∧
    (∀ (m : ℕ) (hm : m + 1 < R.length), adjReal φ (R[m]'(by omega)) (R[m + 1]'hm)) ∧
    (∀ x, x ∈ R.tail.dropLast ↔
      x ∈ (segPts (19, y) (23, y)).map ptU ∨
      x ∈ routeRailPath rt y ∨
      x ∈ (segPts (19, 23 - y) (23, 23 - y)).map ptC) := by
  have hvs := edge_varSide_ok φ hi hrt; dsimp only at hvs
  have hcs := edge_clauseSide_ok φ hi hrt; dsimp only at hcs
  obtain ⟨hu_mem, hc_mem, hne_pos, hnd, hlen, hhd, hlast, hadj, hdu, hdc⟩ :=
    compiledEdge_route_geom φ hi hrt
  refine treeRailPath_geom (fun h => adjReal_symm φ h) _ _ hne_pos rt
    hnd hlen hhd hlast hadj hdu hdc y hy78 ?_ ?_
    (fun u v huv => adjReal_of_route φ hi hrt (by simpa only [hinT] using huv))
  · intro e he
    apply adjReal_of_sideOuter φ hu_mem _
    rw [hvs.1, hvs.2.2.1, hvs.2.2.2.1, hinT]
    have hall := List.all_eq_true.mp (treeBandEdges_sub_sideOuter true true) e
    rcases hy78 with rfl | rfl
    · exact hall (List.mem_append_left _ he)
    · exact hall (List.mem_append_right _ he)
  · intro e he
    apply adjReal_of_sideOuter φ hc_mem _
    rw [hcs.1, hcs.2.2.1, hcs.2.2.2, hinT]
    have hall := List.all_eq_true.mp (treeBandEdges_sub_sideOuter false true) e
    rcases hy78 with rfl | rfl
    · exact hall (List.mem_append_right _ he)
    · exact hall (List.mem_append_left _ he)

/-- Verified properties of `mode23ClauseDetour` for `midArc = arcs12Mode2` or `arcs12Mode3R`. -/
theorem mode23ClauseDetour_ok (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt)
    (isMode3 : Bool) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    let d := inst.drawing
    let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    let posU := Graph.drawingPosition G d ed.1.1
    let posC := Graph.drawingPosition G d ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let midArc := if isMode3 then arcs12Mode3R else arcs12Mode2
    let D := mode23ClauseDetour posU posC sU sC rt midArc
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (ptC (18, 7)) ∧
    D.getLast? = some (ptC (18, 8)) ∧
    (∀ (m : ℕ) (hm : m + 1 < D.length), adjReal φ (D[m]'(by omega)) (D[m + 1]'hm)) ∧
    (∀ x, x ∈ D.tail.dropLast ↔
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16 ∨
      x ∈ midArc.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC) := by
  intro inst G d ed posU posC sU sC ptU ptC midArc D
  have hvs := edge_varSide_ok φ hi hrt; dsimp only at hvs
  have hcs := edge_clauseSide_ok φ hi hrt; dsimp only at hcs
  have hrg := compiledEdge_route_geom φ hi hrt; dsimp only at hrg
  obtain ⟨hu_mem, hc_mem, hne_pos, hnd, hlen, hhd, hlast, hadj, hdu, hdc⟩ := hrg
  have hU_e : ∀ e : (ℤ × ℤ) × (ℤ × ℤ), hasUndirEdge arcs12Edges e.1 e.2 = true →
      adjReal φ (shiftCell posU (rotCell sU e.1)) (shiftCell posU (rotCell sU e.2)) := by
    intro e he
    apply adjReal_of_sideOuter φ hu_mem sU
    rw [hvs.1, hvs.2.2.1]
    exact arcs12Edges_undir_sub_sideOuter _ he
  have hC_e : ∀ e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)),
      adjReal φ (shiftCell posC (rotCell sC e.1)) (shiftCell posC (rotCell sC e.2)) := by
    intro e he
    apply adjReal_of_sideOuter φ hc_mem sC
    rw [hcs.1, hcs.2.2.1]
    exact List.all_eq_true.mp (clauseEBandEdges_sub_sideOuter _) e (List.mem_append_left _ he)
  have hR_e : ∀ u v, (u, v) ∈ emitRouteEdges ed.2.2.1 rt ++ emitRouteSeams ed.2.2.1 rt →
      adjReal φ u v := fun u v huv => adjReal_of_route φ hi hrt huv
  exact mode23ClauseDetour_geom (fun h => adjReal_symm φ h) ed.2.2.1 isMode3 posU posC hne_pos rt
    hnd hlen hhd hlast hadj hdu hdc hU_e hC_e hR_e

/-- Verified properties of `mode4VarDetour` along any compiled edge `i`. -/
theorem mode4VarDetour_ok (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt) :
    let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    let posU := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing ed.1.1
    let posC := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing ed.1.2
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    let ptU p := shiftCell posU (rotCell sU p)
    let ptC p := shiftCell posC (rotCell sC p)
    let D := mode4VarDetour posU posC sU sC rt
    D.Nodup ∧ 2 ≤ D.length ∧
    D.head? = some (ptU (18, 15)) ∧
    D.getLast? = some (ptU (18, 16)) ∧
    (∀ (m : ℕ) (hm : m + 1 < D.length), adjReal φ (D[m]'(by omega)) (D[m + 1]'hm)) ∧
    (∀ x, x ∈ D.tail.dropLast ↔
      x ∈ arcs12Verts.map ptU ∨
      x ∈ routeRailPath rt 15 ∨
      x ∈ (segPts (19, 8) (23, 8)).map ptC ∨
      x ∈ (segPts (19, 7) (23, 7)).map ptC ∨
      x ∈ routeRailPath rt 16) := by
  intro ed posU posC sU sC ptU ptC D
  have hvs := edge_varSide_ok φ hi hrt; dsimp only at hvs
  have hcs := edge_clauseSide_ok φ hi hrt; dsimp only at hcs
  have hrg := compiledEdge_route_geom φ hi hrt; dsimp only at hrg
  obtain ⟨hu_mem, hc_mem, hne_pos, hnd, hlen, hhd, hlast, hadj, hdu, hdc⟩ := hrg
  have hU_e : ∀ e : (ℤ × ℤ) × (ℤ × ℤ), hasUndirEdge arcs12Edges e.1 e.2 = true →
      adjReal φ (shiftCell posU (rotCell sU e.1)) (shiftCell posU (rotCell sU e.2)) := by
    intro e he
    apply adjReal_of_sideOuter φ hu_mem sU
    rw [hvs.1, hvs.2.2.1]
    exact arcs12Edges_undir_sub_sideOuter _ he
  have hC_e : ∀ e ∈ pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
      [((19, 7), (19, 8))],
      adjReal φ (shiftCell posC (rotCell sC e.1)) (shiftCell posC (rotCell sC e.2)) := by
    intro e he
    apply adjReal_of_sideOuter φ hc_mem sC
    rw [hcs.1, hcs.2.2.1]
    exact List.all_eq_true.mp (clauseEBandEdges_sub_sideOuter _) e he
  have hR_e : ∀ u v, (u, v) ∈ emitRouteEdges ed.2.2.1 rt ++ emitRouteSeams ed.2.2.1 rt →
      adjReal φ u v := fun u v huv => adjReal_of_route φ hi hrt huv
  exact mode4VarDetour_geom (fun h => adjReal_symm φ h) ed.2.2.1 posU posC hne_pos rt
    hnd hlen hhd hlast hadj hdu hdc hU_e hC_e hR_e

end Papers.arxiv_2506_21281
