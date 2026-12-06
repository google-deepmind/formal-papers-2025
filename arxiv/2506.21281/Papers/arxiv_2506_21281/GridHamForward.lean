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

public import Papers.arxiv_2506_21281.GridHamForwardDisj
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Forward Soundness of the `ThreeSAT → UnitGridHamCycle` Compiler

This module completes the forward direction of the `ThreeSAT → UnitGridHamCycle` polynomial-time
reduction: given any satisfying assignment `σ` of `toConnectedPlanarThreeSAT φ`, we prove that the
union of all local vertex macrocell cycles `localC φ σ v` and spanning-tree rail interiors covers
every vertex of `toUnitGrid φ`, and splice the local cycles inductively along `bfsSpanningTree G`
via `cyclic_splice_two_elim` into a global `CyclicHamCycle` of `toUnitGrid φ`.

## Main results

* `Papers.arxiv_2506_21281.verts_mem_local_or_tree`: every vertex of `toUnitGrid φ` belongs to
  some local cycle `localC φ σ v` or some spanning-tree rail interior (`treeRail1`/`treeRail2`).
* `Papers.arxiv_2506_21281.toUnitGrid_mem_of_mem`: forward soundness
  `φ ∈ ThreeSAT → toUnitGrid φ ∈ UnitGridHamCycle`.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Small List and Core-Detour Helpers -/

private theorem tail_dropLast_reverse {α : Type*} (l : List α) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  cases l with
  | nil => rfl
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton m b _ =>
      simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
        List.cons_append, List.tail_cons, List.dropLast_concat]

private theorem mem_tail_dropLast_reverse {α : Type*} (l : List α) (x : α) :
    x ∈ l.reverse.tail.dropLast ↔ x ∈ l.tail.dropLast := by
  rw [tail_dropLast_reverse, List.mem_reverse]

private theorem eq_coreDetourAt_of_mem (k : CoreKind) (m : Fin 3) {d : Fin 4 × List (ℤ × ℤ)}
    (hd : d ∈ coreModeDetours k m) : d.2 = coreDetourAt k m d.1 := by
  have hnd := (coreModeDetours_ok k m).1
  have hmem2 := (coreDetourAt_ok k m (List.mem_map.mpr ⟨d, hd, rfl⟩)).1
  obtain ⟨a, ha, hga⟩ := List.getElem_of_mem hd
  obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem hmem2
  have ha' : a < ((coreModeDetours k m).map Prod.fst).length := by simpa using ha
  have hb' : b < ((coreModeDetours k m).map Prod.fst).length := by simpa using hb
  have hfst : ((coreModeDetours k m).map Prod.fst)[a]'ha' =
      ((coreModeDetours k m).map Prod.fst)[b]'hb' := by
    simp only [List.getElem_map, hga, hgb]
  have hab : a = b := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
    (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hfst)
  subst hab
  exact congrArg Prod.snd (hga.symm.trans hgb)

private theorem endpoints_of_compiled (φ : CNF ℕ) {i : ℕ}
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

private theorem edgeAt_var_of_edge (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) :
    let ed := (compiledEdges φ)[i]'hi'
    let sU := unitStepDir (ed.2.2.2.getD 0 (0, 0)) (ed.2.2.2.getD 1 (0, 0))
    edgeAt φ (decide (ed.1.1 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      ed.1.1 sU = some i := by
  have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hvs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs
  exact (edgeAt_eq_some_iff φ).mpr ⟨hi, by
    rw [getElem_irrel' (compiledEdges φ) i _ hi', hvs.1]; exact hvs.2.1⟩

private theorem edgeAt_clause_of_edge (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) :
    let ed := (compiledEdges φ)[i]'hi'
    let sC := unitStepDir (ed.2.2.2.getD (ed.2.2.2.length - 1) (0, 0))
      (ed.2.2.2.getD (ed.2.2.2.length - 2) (0, 0))
    edgeAt φ (decide (ed.1.2 < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      ed.1.2 sC = some i := by
  have hcs := edge_clauseSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hcs
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcs
  exact (edgeAt_eq_some_iff φ).mpr ⟨hi, by
    rw [getElem_irrel' (compiledEdges φ) i _ hi', hcs.1]; exact hcs.2.1⟩

/-! ### Section 2: Global Vertex Coverage `verts_mem_local_or_tree` -/

private theorem eCorridor_mem_local (φ : CNF ℕ) {σ : ℕ → Bool}
    (hsat : (toConnectedPlanarThreeSAT φ).formula.eval σ = true) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi' : i < (compiledEdges φ).length) {x : ℤ × ℤ}
    (hx :
      let inst := toConnectedPlanarThreeSAT φ
      let G := SAT.incidenceGraph inst.formula
      let d := inst.drawing
      let ed := (compiledEdges φ)[i]'hi'
      let rt := ed.2.2.2
      let posU := Graph.drawingPosition G d ed.1.1
      let posC := Graph.drawingPosition G d ed.1.2
      let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
      let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
      x ∈ arcs12Verts.map (fun p => shiftCell posU (rotCell sU p)) ∨
      x ∈ routeRailPath rt 15 ∨ x ∈ routeRailPath rt 16 ∨
      x ∈ (segPts (19, 7) (23, 7)).map (fun p => shiftCell posC (rotCell sC p)) ∨
      x ∈ (segPts (19, 8) (23, 8)).map (fun p => shiftCell posC (rotCell sC p))) :
    ∃ v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices,
      x ∈ localC φ σ v := by
  have he := endpoints_of_compiled φ hi hi'; dsimp only at he
  set u := ((compiledEdges φ)[i]'hi').1.1
  set c := ((compiledEdges φ)[i]'hi').1.2
  set rt := ((compiledEdges φ)[i]'hi').2.2.2
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  have hu_dec : decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true :=
    decide_eq_true he.2.2.1
  have hc_dec : decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false :=
    decide_eq_false (by omega)
  have heaU : edgeAt φ (decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      u sU = some i := edgeAt_var_of_edge φ hi hi'
  have heaC : edgeAt φ (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length))
      c sC = some i := edgeAt_clause_of_edge φ hi hi'
  have hmemU : x ∈ (detourOf φ σ u sU true).tail.dropLast →
      ∃ v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices,
        x ∈ localC φ σ v := fun h =>
    ⟨u, he.1, ((localC_ok φ σ he.1).2.2.1 x).mpr (Or.inr ⟨sU, true, h⟩)⟩
  have hmemC : x ∈ (detourOf φ σ c sC false).tail.dropLast →
      ∃ v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices,
        x ∈ localC φ σ v := fun h =>
    ⟨c, he.2.1, ((localC_ok φ σ he.2.1).2.2.1 x).mpr (Or.inr ⟨sC, false, h⟩)⟩
  by_cases hch : i = chosenEdge φ σ c
  · obtain ⟨hch_lt, _, hch_sat⟩ := chosenEdge_spec φ hsat he.2.1 he.2.2.2
    have heff : effVal φ σ u = ((compiledEdges φ)[i]'hi').2.1 := by
      have hget : ∀ (h1 : chosenEdge φ σ c < (compiledEdges φ).length),
          (compiledEdges φ)[chosenEdge φ σ c]'h1 = (compiledEdges φ)[i]'hi' := fun h1 => by
        have hcongr : ∀ a b (ha : a < (compiledEdges φ).length)
            (hb : b < (compiledEdges φ).length),
            a = b → (compiledEdges φ)[a]'ha = (compiledEdges φ)[b]'hb := by
          rintro a _ ha hb rfl; rfl
        exact hcongr _ _ h1 hi' hch.symm
      rw [hget _] at hch_sat; exact hch_sat
    have hch' : i = chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2 := hch
    apply hmemU
    refine (detourOf_interior_iff φ sU true x).mpr ?_; dsimp only
    refine ⟨hu_dec.symm, i, hi, heaU, ?_⟩
    rw [getElem_irrel' (compiledEdges φ) i _ hi', hu_dec]
    simp only [↓reduceIte, not_not.mpr heff, eq_true hch']
    rcases hx with hA | h15 | h16 | h7 | h8
    · exact Or.inl hA
    · exact Or.inr (Or.inl h15)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h16)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
    · exact Or.inr (Or.inr (Or.inl h8))
  · have hch' : i ≠ chosenEdge φ σ ((compiledEdges φ)[i]'hi').1.2 := hch
    rcases hx with hA | h15 | h16 | h7 | h8
    · rcases List.mem_map.mp hA with ⟨q, hq, rfl⟩
      by_cases heff : effVal φ σ u = ((compiledEdges φ)[i]'hi').2.1
      · have heff' : effVal φ σ ((compiledEdges φ)[i]'hi').1.1 =
            ((compiledEdges φ)[i]'hi').2.1 := heff
        rcases List.mem_append.mp ((arcs12Modes_ok.2.2.2.1.2 q).mpr hq) with h3L | h3R
        · apply hmemU
          refine (detourOf_interior_iff φ sU true _).mpr ?_; dsimp only
          refine ⟨hu_dec.symm, i, hi, heaU, ?_⟩
          rw [getElem_irrel' (compiledEdges φ) i _ hi', hu_dec]
          simp only [↓reduceIte, not_not.mpr heff, eq_false hch']
          exact List.mem_map.mpr ⟨q, h3L, rfl⟩
        · apply hmemC
          refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
          refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
          rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
          simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch, eq_true heff']
          exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨q, h3R, rfl⟩)))
      · have heff' : effVal φ σ ((compiledEdges φ)[i]'hi').1.1 ≠
            ((compiledEdges φ)[i]'hi').2.1 := heff
        apply hmemC
        refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
        refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
        rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
        simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch, eq_false heff']
        exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr
          ⟨q, (arcs12Modes_ok.1.2.2.2.2.2 q).mpr hq, rfl⟩)))
    · apply hmemC; refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
      refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch]
      exact Or.inr (Or.inr (Or.inr (Or.inl h15)))
    · apply hmemC; refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
      refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch]
      exact Or.inr (Or.inl h16)
    · apply hmemC; refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
      refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch]
      exact Or.inl h7
    · apply hmemC; refine (detourOf_interior_iff φ sC false _).mpr ?_; dsimp only
      refine ⟨hc_dec.symm, i, hi, heaC, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hc_dec]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_false hch]
      exact Or.inr (Or.inr (Or.inr (Or.inr h8)))

private theorem vVert_mem_local_or_tree (φ : CNF ℕ) {σ : ℕ → Bool}
    (hsat : (toConnectedPlanarThreeSAT φ).formula.eval σ = true) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    {x : ℤ × ℤ}
    (hx : x ∈ emitVertexTileVerts (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing (compiledEdges φ)
      (toConnectedPlanarThreeSAT φ).formula.distinctVars.length v) :
    (∃ w ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices,
      x ∈ localC φ σ w) ∨
    (∃ j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2,
      x ∈ (treeRail1 φ j).tail.dropLast ∨ x ∈ (treeRail2 φ j).tail.dropLast) := by
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set isVar := decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1
  rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
  rw [hkr] at hcc; dsimp only at hcc
  rw [emitVertexTileVerts_eq_map, hkr] at hx; dsimp only at hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append] at hp
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
  rcases hp with (hring | ⟨s, _, q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · left
    exact ⟨v, hv, ((localC_ok φ σ hv).2.2.1 _).mpr (Or.inl (List.mem_map.mpr ⟨p, hring, rfl⟩))⟩
  · rw [hcc.1] at hq
    change q ∈ sideBandVerts isVar (act s) (tr s) at hq
    rw [sideBandVerts_eq_append] at hq; dsimp only at hq
    rcases List.mem_append.mp hq with hT | hE
    · right
      have htr_s : tr s = true := by
        cases hts : tr s with
        | true => rfl
        | false => rw [hts] at hT; simp at hT
      have hact_s : act s = true := hb.2.2 s htr_s
      obtain ⟨j, ⟨hj, hsidej⟩, _⟩ := existsUnique_edge_of_actSide φ hact_s
      have hj' : j < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hj
      have hprj := compiledRoute_props φ j hj; dsimp only at hprj
      rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hprj hsidej
      have hj_tree : j ∈ (bfsSpanningTree
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2 := by
        cases hisV : isVar with
        | true =>
          have hvs := edge_varSide_ok φ hj (cRoute_irrel (h1 := hj') rfl); dsimp only at hvs
          rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hvs
          change edgeAtSide isVar v s _ = true at hsidej
          rw [hisV, edgeAtSide_true_iff] at hsidej
          have htr_eq : ((compiledEdges φ)[j]'hj').2.2.1 = true := by
            have h0 := hvs.2.2.2.1; rw [hsidej.1.1, hsidej.2] at h0
            have h1 : vertexTreeSide (compiledEdges φ) isVar v s = true := htr_s
            rw [hisV] at h1; exact h0.symm.trans h1
          exact List.contains_iff_mem.mp (hprj.2.2.2.2.2.1.symm.trans htr_eq)
        | false =>
          have hcs := edge_clauseSide_ok φ hj (cRoute_irrel (h1 := hj') rfl); dsimp only at hcs
          rw [getElem_irrel' (compiledEdges φ) j _ hj'] at hcs
          change edgeAtSide isVar v s _ = true at hsidej
          rw [hisV, edgeAtSide_false_iff] at hsidej
          have htr_eq : ((compiledEdges φ)[j]'hj').2.2.1 = true := by
            have h0 := hcs.2.2.2; rw [hsidej.1.1, hsidej.2] at h0
            have h1 : vertexTreeSide (compiledEdges φ) isVar v s = true := htr_s
            rw [hisV] at h1; exact h0.symm.trans h1
          exact List.contains_iff_mem.mp (hprj.2.2.2.2.2.1.symm.trans htr_eq)
      refine ⟨j, hj_tree, ?_⟩
      cases hisV : isVar with
      | true =>
        change edgeAtSide isVar v s _ = true at hsidej
        rw [hisV, edgeAtSide_true_iff] at hsidej
        rw [htr_s, hisV] at hT; simp only [↓reduceIte, List.mem_append] at hT
        rcases hT with h7 | h8
        · left
          refine ((treeRail_ok_at φ hj_tree hj' 7 (Or.inl rfl)).2.2.2.2.2 _).mpr (Or.inl ?_)
          rw [hsidej.1.1, hsidej.2]; exact List.mem_map.mpr ⟨q, h7, rfl⟩
        · right
          refine ((treeRail_ok_at φ hj_tree hj' 8 (Or.inr rfl)).2.2.2.2.2 _).mpr (Or.inl ?_)
          rw [hsidej.1.1, hsidej.2]; exact List.mem_map.mpr ⟨q, h8, rfl⟩
      | false =>
        change edgeAtSide isVar v s _ = true at hsidej
        rw [hisV, edgeAtSide_false_iff] at hsidej
        rw [htr_s, hisV] at hT; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hT
        rcases hT with h15 | h16
        · right
          refine ((treeRail_ok_at φ hj_tree hj' 8 (Or.inr rfl)).2.2.2.2.2 _).mpr
            (Or.inr (Or.inr ?_))
          rw [hsidej.1.1, hsidej.2]; exact List.mem_map.mpr ⟨q, h15, rfl⟩
        · left
          refine ((treeRail_ok_at φ hj_tree hj' 7 (Or.inl rfl)).2.2.2.2.2 _).mpr
            (Or.inr (Or.inr ?_))
          rw [hsidej.1.1, hsidej.2]; exact List.mem_map.mpr ⟨q, h16, rfl⟩
    · left
      have hact_s : act s = true := by
        cases has : act s with
        | true => rfl
        | false => rw [has] at hE; simp at hE
      obtain ⟨i, ⟨hi, hsidei⟩, _⟩ := existsUnique_edge_of_actSide φ hact_s
      have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
      rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hsidei
      apply eCorridor_mem_local φ hsat hi hi'
      cases hisV : isVar with
      | true =>
        change edgeAtSide isVar v s _ = true at hsidei
        rw [hisV, edgeAtSide_true_iff] at hsidei
        rw [hact_s, hisV] at hE; simp only [↓reduceIte] at hE
        exact Or.inl (by rw [hsidei.1.1, hsidei.2]; exact List.mem_map.mpr ⟨q, hE, rfl⟩)
      | false =>
        change edgeAtSide isVar v s _ = true at hsidei
        rw [hisV, edgeAtSide_false_iff] at hsidei
        rw [hact_s, hisV] at hE; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hE
        rcases hE with h7 | h8
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (by rw [hsidei.1.1, hsidei.2]; exact List.mem_map.mpr ⟨q, h7, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (by rw [hsidei.1.1, hsidei.2]; exact List.mem_map.mpr ⟨q, h8, rfl⟩))))
  · left
    have hkv_ne : kv ≠ .pureVar := fun h => by rw [h, coreVerts_pureVar] at hq; simp at hq
    have hcc_np := hcc.2.2 hkv_ne
    by_cases hlt : v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
    · have hisV : isVar = true := decide_eq_true hlt
      have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = true :=
        decide_eq_true hlt
      set m := varCoreMode kv rv pol (effVal φ σ v)
      have hcov := ((coreModeDetours_ok kv m).2.2.2 q).mpr hq
      rcases List.mem_flatMap.mp hcov with ⟨d, hd, hqd⟩
      have hd_eq := eq_coreDetourAt_of_mem kv m hd
      rw [hd_eq] at hqd
      have hcs_mem : d.1 ∈ (coreModeDetours kv m).map Prod.fst := List.mem_map.mpr ⟨d, hd, rfl⟩
      obtain ⟨hcs_canon, hne_pol⟩ := (varCoreMode_mem_iff kv rv pol (effVal φ σ v)
        (hcc.1.trans hisV) hkv_ne hcc_np.2.1 hcc_np.2.2.1 hcc_np.2.2.2.1 hcc_np.2.2.2.2.1
        hcc_np.2.2.2.2.2 d.1).mp hcs_mem
      set s := addRot rv d.1
      have hact_s : act s = true := by
        rw [hcc_np.1 s, List.contains_iff_mem]
        exact List.mem_map.mpr ⟨d.1, hcs_canon, rfl⟩
      obtain ⟨i, ⟨hi, hsidei⟩, _⟩ := existsUnique_edge_of_actSide φ hact_s
      have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
      have hea : edgeAt φ isVar v s = some i := (edgeAt_eq_some_iff φ).mpr ⟨hi, hsidei⟩
      have hvs := edge_varSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hvs
      rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hvs hsidei
      change edgeAtSide isVar v s _ = true at hsidei
      rw [hisV, edgeAtSide_true_iff] at hsidei
      have hpol_s : pol s = ((compiledEdges φ)[i]'hi').2.1 := by
        change vertexPolSide (compiledEdges φ) isVar v s = _
        rw [hisV, ← hsidei.1.1, ← hsidei.2]; exact hvs.2.2.2.2
      have hneq : effVal φ σ v ≠ ((compiledEdges φ)[i]'hi').2.1 := by rwa [← hpol_s]
      have hs_sub : subRot s rv = d.1 := subRot_addRot rv d.1
      refine ⟨v, hv, ((localC_ok φ σ hv).2.2.1 _).mpr (Or.inr ⟨s, true, ?_⟩)⟩
      refine (detourOf_interior_iff φ s true _).mpr ?_; dsimp only
      refine ⟨hisV.symm, i, hi, hea, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hkr, hisV']
      simp only [↓reduceIte, eq_true hneq, hs_sub]
      exact List.mem_map.mpr ⟨q, by simpa only [m, pol, hisV] using hqd, rfl⟩
    · have hisV : isVar = false := decide_eq_false hlt
      have hisV' : decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false :=
        decide_eq_false hlt
      obtain ⟨hi, hch_c, _⟩ := chosenEdge_spec φ hsat hv (by omega)
      set i := chosenEdge φ σ v
      have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
      rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hch_c
      have hcs := edge_clauseSide_ok φ hi (cRoute_irrel (h1 := hi') rfl); dsimp only at hcs
      rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hcs
      set s := unitStepDir
        (((compiledEdges φ)[i]'hi').2.2.2.getD (((compiledEdges φ)[i]'hi').2.2.2.length - 1) (0, 0))
        (((compiledEdges φ)[i]'hi').2.2.2.getD (((compiledEdges φ)[i]'hi').2.2.2.length - 2) (0, 0))
      have hea : edgeAt φ isVar v s = some i := by
        have h0 := edgeAt_clause_of_edge φ hi hi'; dsimp only at h0; rwa [hch_c] at h0
      have hact_s : act s = true := by
        change vertexActSide (compiledEdges φ) isVar v s = true
        rw [hisV, ← hch_c]; exact hcs.2.2.1
      have hcs_canon : subRot s rv ∈ kv.canonSides := by
        have hm := hcc_np.1 s; rw [hact_s] at hm
        rcases List.mem_map.mp (List.contains_iff_mem.mp hm.symm) with ⟨c0, hc0, heq⟩
        rw [← heq, subRot_addRot]; exact hc0
      set m := clauseCoreMode kv (subRot s rv)
      have hcov := ((coreModeDetours_ok kv m).2.2.2 q).mpr hq
      rcases List.mem_flatMap.mp hcov with ⟨d, hd, hqd⟩
      have hd_eq := eq_coreDetourAt_of_mem kv m hd
      have hd1 : d.1 = subRot s rv := by
        have hm1 : d.1 ∈ (coreModeDetours kv m).map Prod.fst := List.mem_map.mpr ⟨d, hd, rfl⟩
        rw [clauseCoreMode_ok kv (subRot s rv) (hcc.1.trans hisV) hcs_canon] at hm1
        exact List.mem_singleton.mp hm1
      rw [hd_eq, hd1] at hqd
      refine ⟨v, hv, ((localC_ok φ σ hv).2.2.1 _).mpr (Or.inr ⟨s, false, ?_⟩)⟩
      refine (detourOf_interior_iff φ s false _).mpr ?_; dsimp only
      refine ⟨hisV.symm, i, hi, hea, ?_⟩
      rw [getElem_irrel' (compiledEdges φ) i _ hi', hkr, hisV']
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hne
      · exact List.mem_map.mpr ⟨q, hqd, rfl⟩
      · exact absurd rfl hne

/-- Every vertex of `toUnitGrid φ` belongs to either some `localC φ σ v` (`v ∈ G.vertices`) or
some spanning-tree rail interior (`treeRail1 φ j` / `treeRail2 φ j`, `j ∈ (bfsSpanningTree G).2`),
whenever `σ` satisfies `(toConnectedPlanarThreeSAT φ).formula`. -/
theorem verts_mem_local_or_tree (φ : CNF ℕ) {σ : ℕ → Bool}
    (hsat : (toConnectedPlanarThreeSAT φ).formula.eval σ = true) {x : ℤ × ℤ}
    (hx : x ∈ (toUnitGrid φ).verts) :
    (∃ v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices,
      x ∈ localC φ σ v) ∨
    (∃ j ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2,
      x ∈ (treeRail1 φ j).tail.dropLast ∨ x ∈ (treeRail2 φ j).tail.dropLast) := by
  rw [toUnitGrid_verts_eq] at hx
  simp only [List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨v, hv, hxv⟩ | ⟨ed, hed, hxr⟩
  · exact vVert_mem_local_or_tree φ hsat hv hxv
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
    have hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
      rwa [compiledEdges_length] at hi'
    have hpri := compiledRoute_props φ i hi; dsimp only at hpri
    rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hpri
    rw [emitRouteVerts_eq_flatMap] at hxr
    simp only [List.mem_flatMap, List.mem_map, routeTileVerts_eq_flatMap] at hxr
    rcases hxr with ⟨t, ht, p, ⟨y, hy, hp⟩, rfl⟩
    have hx_rail : shiftCell t.1.2 p ∈ routeRailPath ((compiledEdges φ)[i]'hi').2.2.2 y :=
      List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    cases hinT : ((compiledEdges φ)[i]'hi').2.2.1 with
    | false =>
      rw [hinT, routeLanes_false] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      left; apply eCorridor_mem_local φ hsat hi hi'
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl hx_rail)
      · exact Or.inr (Or.inr (Or.inl hx_rail))
    | true =>
      rw [hinT, routeLanes_true] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · right
        have hi_tree : i ∈ (bfsSpanningTree
            (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2 :=
          List.contains_iff_mem.mp (hpri.2.2.2.2.2.1.symm.trans hinT)
        exact ⟨i, hi_tree, Or.inl (((treeRail_ok_at φ hi_tree hi' 7 (Or.inl rfl)).2.2.2.2.2 _).mpr
          (Or.inr (Or.inl hx_rail)))⟩
      · right
        have hi_tree : i ∈ (bfsSpanningTree
            (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2 :=
          List.contains_iff_mem.mp (hpri.2.2.2.2.2.1.symm.trans hinT)
        exact ⟨i, hi_tree, Or.inr (((treeRail_ok_at φ hi_tree hi' 8 (Or.inr rfl)).2.2.2.2.2 _).mpr
          (Or.inr (Or.inl hx_rail)))⟩
      · left; exact eCorridor_mem_local φ hsat hi hi' (Or.inr (Or.inl hx_rail))
      · left; exact eCorridor_mem_local φ hsat hi hi' (Or.inr (Or.inr (Or.inl hx_rail)))

/-! ### Section 3: BFS Spanning-Tree Splicing and Forward Soundness -/

private theorem treeSlotU_mem_localC (φ : CNF ℕ) (σ : ℕ → Bool) {k : ℕ}
    (hk : k ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hk' : k < (compiledEdges φ).length) :
    (treeSlotU φ k).1 ∈ localC φ σ ((compiledEdges φ)[k]'hk').1.1 := by
  have hk_lt := mem_bfsTree_lt φ hk
  have he := endpoints_of_compiled φ hk_lt hk'
  refine ((localC_ok φ σ he.1).2.2.1 _).mpr (Or.inl ?_)
  rw [treeSlotU_eq_of_lt φ hk']; dsimp only
  exact List.mem_map.mpr ⟨_, (mem_ringVerts_rotCell _ (18, 7)).mpr (by decide), rfl⟩

private theorem treeSlotC_mem_localC (φ : CNF ℕ) (σ : ℕ → Bool) {k : ℕ}
    (hk : k ∈ (bfsSpanningTree (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)).2)
    (hk' : k < (compiledEdges φ).length) :
    (treeSlotC φ k).1 ∈ localC φ σ ((compiledEdges φ)[k]'hk').1.2 := by
  have hk_lt := mem_bfsTree_lt φ hk
  have he := endpoints_of_compiled φ hk_lt hk'
  refine ((localC_ok φ σ he.2.1).2.2.1 _).mpr (Or.inl ?_)
  rw [treeSlotC_eq_of_lt φ hk']; dsimp only
  exact List.mem_map.mpr ⟨_, (mem_ringVerts_rotCell _ (18, 16)).mpr (by decide), rfl⟩

private theorem not_isUndirPair_of_mem_disj {a b x y : ℤ × ℤ} {S : ℤ × ℤ → Prop}
    (hx : S x) (hy : S y) (hna : ¬ S a) : ¬ isUndirPair a b x y := by
  rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
  · exact hna hx
  · exact hna hy

private theorem mem_splice_iff {P1 P2 P3 P4 : Prop} :
    ((P1 ∨ P2) ∨ P3 ∨ P4) ↔ ((P3 ∨ P1) ∨ (P4 ∨ P2)) := by
  constructor
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rintro ((h | h) | (h | h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)

/-- Forward soundness: every satisfiable `CNF ℕ` compiles under `toUnitGrid` to a yes-instance of
`UnitGridHamCycle`. -/
theorem toUnitGrid_mem_of_mem (φ : CNF ℕ) (h : φ ∈ ThreeSAT) :
    toUnitGrid φ ∈ UnitGridHamCycle := by
  have ⟨hsat_iff, _, _, hd, _, hge2, hreach⟩ := toConnectedPlanarThreeSAT_props φ
  obtain ⟨σ, hsat⟩ := hsat_iff.mpr h
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set fullTree := (bfsSpanningTree G).2
  have h0G : 0 ∈ G.vertices := by
    have hlen : G.vertices.length = ψ.distinctVars.length + ψ.length := by
      simp [G, SAT.incidenceGraph]
    simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  let P (vis tree : List ℕ) : Prop :=
    (∀ x ∈ vis, x ∈ G.vertices) ∧
    (∀ k ∈ tree, ∃ hk : k < G.edges.length,
      (G.edges[k]'hk).1 ∈ vis ∧ (G.edges[k]'hk).2 ∈ vis) ∧
    ((∀ k ∈ tree, k ∈ fullTree) →
      ∃ C : List (ℤ × ℤ),
        C.Nodup ∧ 3 ≤ C.length ∧
        (∀ x, x ∈ C ↔
          (∃ v ∈ vis, x ∈ localC φ σ v) ∨
          (∃ k ∈ tree, x ∈ (treeRail1 φ k).tail.dropLast ∨
            x ∈ (treeRail2 φ k).tail.dropLast)) ∧
        (∀ (m : ℕ) (hm : m < C.length),
          adjAt φ tree (C[m]'hm) (C[(m + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
        (∀ k ∈ fullTree, k ∉ tree →
          ∀ (hk' : k < (compiledEdges φ).length),
            (((compiledEdges φ)[k]'hk').1.1 ∈ vis →
              hasCycleEdge C (treeSlotU φ k).1 (treeSlotU φ k).2) ∧
            (((compiledEdges φ)[k]'hk').1.2 ∈ vis →
              hasCycleEdge C (treeSlotC φ k).1 (treeSlotC φ k).2)))
  have hbase : P [0] [] := by
    refine ⟨fun x hx => (List.mem_singleton.mp hx) ▸ h0G, fun _ hk => (List.not_mem_nil hk).elim,
      fun _ => ?_⟩
    have h0 := localC_ok φ σ h0G
    refine ⟨localC φ σ 0, h0.1, h0.2.1, fun x => ?_, h0.2.2.2.1, fun k hk _ hk' => ?_⟩
    · simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false,
        or_false]
    · have hk0 := h0.2.2.2.2 k hk hk'
      exact ⟨fun hu => hk0.1 (List.mem_singleton.mp hu), fun hc => hk0.2 (List.mem_singleton.mp hc)⟩
  have hstep : ∀ vis tree u v idx, P vis tree → (hi : idx < G.edges.length) → idx ∉ tree →
      (G.edges[idx]'hi = (u, v) ∨ G.edges[idx]'hi = (v, u)) → u ∈ vis → v ∉ vis →
      P (v :: vis) (idx :: tree) := by
    intro vis tree u v idx ⟨hvisG, htreeE, hIH⟩ hi hidx_nt hedge hu hv_not
    have he_mem : G.edges[idx]'hi ∈ G.edges := List.getElem_mem hi
    have hvG : v ∈ G.vertices := by
      rcases hedge with h1 | h2
      · have := (hd.endpointsDeclared _ he_mem).2; rwa [h1] at this
      · have := (hd.endpointsDeclared _ he_mem).1; rwa [h2] at this
    refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hvG) (hvisG x), fun k hk => ?_,
      fun hsub => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · rcases hedge with h1 | h2
        · exact ⟨hi, by rw [h1]; exact List.mem_cons_of_mem _ hu,
            by rw [h1]; exact List.mem_cons_self⟩
        · exact ⟨hi, by rw [h2]; exact List.mem_cons_self,
            by rw [h2]; exact List.mem_cons_of_mem _ hu⟩
      · obtain ⟨hk_lt, h1, h2⟩ := htreeE k hk'
        exact ⟨hk_lt, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · have hidx_full : idx ∈ fullTree := hsub idx List.mem_cons_self
      have htree_sub : ∀ k ∈ tree, k ∈ fullTree := fun k hk => hsub k (List.mem_cons_of_mem _ hk)
      obtain ⟨C1, hC1nd, hC13, hC1mem, hC1step, hC1slots⟩ := hIH htree_sub
      have hC2 := localC_ok φ σ hvG
      have hi' : idx < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
      have hpr := compiledRoute_props φ idx hi; dsimp only at hpr
      rw [getElem_irrel' (compiledEdges φ) idx _ hi'] at hpr
      have hC1_disj_C2 : ∀ x ∈ C1, x ∉ localC φ σ v := by
        intro x hx1 hx2
        rcases (hC1mem x).mp hx1 with ⟨w, hw, hxw⟩ | ⟨k, hk, hxk | hxk⟩
        · exact localC_disj φ σ (hvisG w hw) hvG (fun h => hv_not (h ▸ hw)) x hxw hx2
        · exact treeRail_disj_localC φ σ (htree_sub k hk) (Or.inl rfl) hvG x hxk hx2
        · exact treeRail_disj_localC φ σ (htree_sub k hk) (Or.inr rfl) hvG x hxk hx2
      have hR1 := treeRail_ok_at φ hidx_full hi' 7 (Or.inl rfl)
      have hR2 := treeRail_ok_at φ hidx_full hi' 8 (Or.inr rfl)
      have hR1_disj1 : ∀ x ∈ (treeRail1 φ idx).tail.dropLast, x ∉ C1 := by
        intro x hxR hx1
        rcases (hC1mem x).mp hx1 with ⟨w, hw, hxw⟩ | ⟨k, hk, hxk | hxk⟩
        · exact treeRail_disj_localC φ σ hidx_full (Or.inl rfl) (hvisG w hw) x hxR hxw
        · exact treeRails_disj φ hidx_full (htree_sub k hk) (Or.inl rfl) (Or.inl rfl)
            (fun h => hidx_nt ((Prod.mk.inj h).1 ▸ hk)) x hxR hxk
        · exact treeRails_disj φ hidx_full (htree_sub k hk) (Or.inl rfl) (Or.inr rfl)
            (fun h => by cases (Prod.mk.inj h).2) x hxR hxk
      have hR2_disj1 : ∀ x ∈ (treeRail2 φ idx).tail.dropLast, x ∉ C1 := by
        intro x hxR hx1
        rcases (hC1mem x).mp hx1 with ⟨w, hw, hxw⟩ | ⟨k, hk, hxk | hxk⟩
        · exact treeRail_disj_localC φ σ hidx_full (Or.inr rfl) (hvisG w hw) x hxR hxw
        · exact treeRails_disj φ hidx_full (htree_sub k hk) (Or.inr rfl) (Or.inl rfl)
            (fun h => by cases (Prod.mk.inj h).2) x hxR hxk
        · exact treeRails_disj φ hidx_full (htree_sub k hk) (Or.inr rfl) (Or.inr rfl)
            (fun h => hidx_nt ((Prod.mk.inj h).1 ▸ hk)) x hxR hxk
      have hR1_disj2 : ∀ x ∈ (treeRail1 φ idx).tail.dropLast, x ∉ localC φ σ v :=
        treeRail_disj_localC φ σ hidx_full (Or.inl rfl) hvG
      have hR2_disj2 : ∀ x ∈ (treeRail2 φ idx).tail.dropLast, x ∉ localC φ σ v :=
        treeRail_disj_localC φ σ hidx_full (Or.inr rfl) hvG
      have hR12_disj : ∀ x ∈ (treeRail1 φ idx).tail.dropLast,
          x ∉ (treeRail2 φ idx).tail.dropLast :=
        treeRails_disj φ hidx_full hidx_full (Or.inl rfl) (Or.inr rfl)
          (fun h => by cases (Prod.mk.inj h).2)
      have hC2_not_tree : ∀ k ∈ tree, ∀ (hk' : k < (compiledEdges φ).length),
          (treeSlotU φ k).1 ∉ localC φ σ v ∧ (treeSlotC φ k).1 ∉ localC φ σ v := by
        intro k hk hk'
        obtain ⟨hk_lt, h1, h2⟩ := htreeE k hk
        have hprk := compiledRoute_props φ k hk_lt; dsimp only at hprk
        rw [getElem_irrel' (compiledEdges φ) k _ hk'] at hprk
        have hu_vis : ((compiledEdges φ)[k]'hk').1.1 ∈ vis := by rw [hprk.1]; exact h1
        have hc_vis : ((compiledEdges φ)[k]'hk').1.2 ∈ vis := by rw [hprk.1]; exact h2
        exact ⟨localC_disj φ σ (hvisG _ hu_vis) hvG (fun h => hv_not (h ▸ hu_vis)) _
            (treeSlotU_mem_localC φ σ (htree_sub k hk) hk'),
          localC_disj φ σ (hvisG _ hc_vis) hvG (fun h => hv_not (h ▸ hc_vis)) _
            (treeSlotC_mem_localC φ σ (htree_sub k hk) hk')⟩
      rcases hedge with h1 | h2
      · have hedU : ((compiledEdges φ)[idx]'hi').1.1 = u := by rw [hpr.1, h1]
        have hedC : ((compiledEdges φ)[idx]'hi').1.2 = v := by rw [hpr.1, h1]
        have hC1_step' : ∀ (m : ℕ) (hm : m < C1.length),
            adjAt φ (idx :: tree) (C1[m]'hm) (C1[(m + 1) % C1.length]'(Nat.mod_lt _ (by omega))) ∨
            isUndirPair (treeSlotU φ idx).1 (treeSlotU φ idx).2
              (C1[m]'hm) (C1[(m + 1) % C1.length]'(Nat.mod_lt _ (by omega))) := by
          intro m hm
          rcases hC1step m hm with hreal | ⟨k, hkF, hknt, hU | hC⟩
          · exact Or.inl (Or.inl hreal)
          · by_cases hki : k = idx
            · subst hki; exact Or.inr hU
            · exact Or.inl (Or.inr ⟨k, hkF, by simp [hki, hknt], Or.inl hU⟩)
          · by_cases hki : k = idx
            · subst hki
              exfalso
              have hC_in_C2 : (treeSlotC φ k).1 ∈ localC φ σ v := by
                have := treeSlotC_mem_localC φ σ hidx_full hi'; rwa [hedC] at this
              exact not_isUndirPair_of_mem_disj (S := (· ∈ C1)) (List.getElem_mem hm)
                (List.getElem_mem _) (fun hm1 => hC1_disj_C2 _ hm1 hC_in_C2) hC
            · exact Or.inl (Or.inr ⟨k, hkF, by simp [hki, hknt], Or.inr hC⟩)
        have hC2_step' : ∀ (m : ℕ) (hm : m < (localC φ σ v).length),
            adjAt φ (idx :: tree) ((localC φ σ v)[m]'hm)
              ((localC φ σ v)[(m + 1) % (localC φ σ v).length]'(Nat.mod_lt _ (by omega))) ∨
            isUndirPair (treeSlotC φ idx).1 (treeSlotC φ idx).2 ((localC φ σ v)[m]'hm)
              ((localC φ σ v)[(m + 1) % (localC φ σ v).length]'(Nat.mod_lt _ (by omega))) := by
          intro m hm
          rcases hC2.2.2.2.1 m hm with hreal | ⟨k, hkF, _, hU | hC⟩
          · exact Or.inl (Or.inl hreal)
          · by_cases hk_in : k ∈ idx :: tree
            · exfalso
              rcases List.mem_cons.mp hk_in with rfl | hk_t
              · have hU_in : (treeSlotU φ k).1 ∈ C1 :=
                  (hC1mem _).mpr (Or.inl ⟨u, hu, by
                    have := treeSlotU_mem_localC φ σ hidx_full hi'; rwa [hedU] at this⟩)
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC1_disj_C2 _ hU_in) hU
              · have hk' : k < (compiledEdges φ).length := by
                  rw [compiledEdges_length]; exact mem_bfsTree_lt φ hkF
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC2_not_tree k hk_t hk').1 hU
            · exact Or.inl (Or.inr ⟨k, hkF, hk_in, Or.inl hU⟩)
          · by_cases hk_in : k ∈ idx :: tree
            · rcases List.mem_cons.mp hk_in with rfl | hk_t
              · exact Or.inr hC
              · exfalso
                have hk' : k < (compiledEdges φ).length := by
                  rw [compiledEdges_length]; exact mem_bfsTree_lt φ hkF
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC2_not_tree k hk_t hk').2 hC
            · exact Or.inl (Or.inr ⟨k, hkF, hk_in, Or.inr hC⟩)
        obtain ⟨M, hMnd, hM3, hMmem, hMstep, hMpres1, hMpres2⟩ :=
          cyclic_splice_two_elim (adjOut := adjAt φ (idx :: tree))
            (fun _ _ h => adjAt_symm φ (idx :: tree) h)
            hC1nd hC13 hC1_step' hC2.1 hC2.2.1 hC2_step' hC1_disj_C2
            ((hC1slots idx hidx_full hidx_nt hi').1 (by rw [hedU]; exact hu))
            ((hC2.2.2.2.2 idx hidx_full hi').2 hedC)
            hR1.1 (by simpa using hR1.2.2.1) (by simpa using hR1.2.2.2.1)
            (fun m hm => Or.inl (hR1.2.2.2.2.1 m hm))
            hR2.1 (by simpa using hR2.2.2.1) (by simpa using hR2.2.2.2.1)
            (fun m hm => Or.inl (hR2.2.2.2.2.1 m hm))
            hR1.2.1 hR2.2.1 hR1_disj1 hR1_disj2 hR2_disj1 hR2_disj2 hR12_disj
        refine ⟨M, hMnd, hM3, fun x => ?_, hMstep, fun k hkF hknt hk' => ?_⟩
        · rw [hMmem, hC1mem]
          simp only [List.mem_cons, exists_eq_or_imp]
          exact mem_splice_iff
        · have hkne : k ≠ idx := fun h => hknt (h ▸ List.mem_cons_self)
          have hknt' : k ∉ tree := fun h => hknt (List.mem_cons_of_mem _ h)
          have hdisj_ki := treeSlots_disj φ hidx_full hkF
          have hdisj_ik := treeSlots_disj φ hkF hidx_full
          constructor
          · intro hkU
            rcases List.mem_cons.mp hkU with hv_eq | hvis_in
            · exact hMpres2 _ _ ((hC2.2.2.2.2 k hkF hk').1 hv_eq)
                (fun h => hdisj_ik.1 (h.elim (fun p => Or.inl ⟨p.1.symm, p.2.symm⟩)
                  (fun p => Or.inr ⟨p.2.symm, p.1.symm⟩)))
            · exact hMpres1 _ _ ((hC1slots k hkF hknt' hk').1 hvis_in) (hdisj_ki.2 hkne.symm).1
          · intro hkC
            rcases List.mem_cons.mp hkC with hv_eq | hvis_in
            · exact hMpres2 _ _ ((hC2.2.2.2.2 k hkF hk').2 hv_eq) (hdisj_ki.2 hkne.symm).2
            · exact hMpres1 _ _ ((hC1slots k hkF hknt' hk').2 hvis_in) hdisj_ki.1
      · have hedU : ((compiledEdges φ)[idx]'hi').1.1 = v := by rw [hpr.1, h2]
        have hedC : ((compiledEdges φ)[idx]'hi').1.2 = u := by rw [hpr.1, h2]
        have hC1_step' : ∀ (m : ℕ) (hm : m < C1.length),
            adjAt φ (idx :: tree) (C1[m]'hm) (C1[(m + 1) % C1.length]'(Nat.mod_lt _ (by omega))) ∨
            isUndirPair (treeSlotC φ idx).1 (treeSlotC φ idx).2
              (C1[m]'hm) (C1[(m + 1) % C1.length]'(Nat.mod_lt _ (by omega))) := by
          intro m hm
          rcases hC1step m hm with hreal | ⟨k, hkF, hknt, hU | hC⟩
          · exact Or.inl (Or.inl hreal)
          · by_cases hki : k = idx
            · subst hki
              exfalso
              have hU_in_C2 : (treeSlotU φ k).1 ∈ localC φ σ v := by
                have := treeSlotU_mem_localC φ σ hidx_full hi'; rwa [hedU] at this
              exact not_isUndirPair_of_mem_disj (S := (· ∈ C1)) (List.getElem_mem hm)
                (List.getElem_mem _) (fun hm1 => hC1_disj_C2 _ hm1 hU_in_C2) hU
            · exact Or.inl (Or.inr ⟨k, hkF, by simp [hki, hknt], Or.inl hU⟩)
          · by_cases hki : k = idx
            · subst hki; exact Or.inr hC
            · exact Or.inl (Or.inr ⟨k, hkF, by simp [hki, hknt], Or.inr hC⟩)
        have hC2_step' : ∀ (m : ℕ) (hm : m < (localC φ σ v).length),
            adjAt φ (idx :: tree) ((localC φ σ v)[m]'hm)
              ((localC φ σ v)[(m + 1) % (localC φ σ v).length]'(Nat.mod_lt _ (by omega))) ∨
            isUndirPair (treeSlotU φ idx).1 (treeSlotU φ idx).2 ((localC φ σ v)[m]'hm)
              ((localC φ σ v)[(m + 1) % (localC φ σ v).length]'(Nat.mod_lt _ (by omega))) := by
          intro m hm
          rcases hC2.2.2.2.1 m hm with hreal | ⟨k, hkF, _, hU | hC⟩
          · exact Or.inl (Or.inl hreal)
          · by_cases hk_in : k ∈ idx :: tree
            · rcases List.mem_cons.mp hk_in with rfl | hk_t
              · exact Or.inr hU
              · exfalso
                have hk' : k < (compiledEdges φ).length := by
                  rw [compiledEdges_length]; exact mem_bfsTree_lt φ hkF
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC2_not_tree k hk_t hk').1 hU
            · exact Or.inl (Or.inr ⟨k, hkF, hk_in, Or.inl hU⟩)
          · by_cases hk_in : k ∈ idx :: tree
            · exfalso
              rcases List.mem_cons.mp hk_in with rfl | hk_t
              · have hC_in : (treeSlotC φ k).1 ∈ C1 :=
                  (hC1mem _).mpr (Or.inl ⟨u, hu, by
                    have := treeSlotC_mem_localC φ σ hidx_full hi'; rwa [hedC] at this⟩)
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC1_disj_C2 _ hC_in) hC
              · have hk' : k < (compiledEdges φ).length := by
                  rw [compiledEdges_length]; exact mem_bfsTree_lt φ hkF
                exact not_isUndirPair_of_mem_disj (S := (· ∈ localC φ σ v)) (List.getElem_mem hm)
                  (List.getElem_mem _) (hC2_not_tree k hk_t hk').2 hC
            · exact Or.inl (Or.inr ⟨k, hkF, hk_in, Or.inr hC⟩)
        obtain ⟨M, hMnd, hM3, hMmem, hMstep, hMpres1, hMpres2⟩ :=
          cyclic_splice_two_elim (adjOut := adjAt φ (idx :: tree))
            (fun _ _ h => adjAt_symm φ (idx :: tree) h)
            hC1nd hC13 hC1_step' hC2.1 hC2.2.1 hC2_step' hC1_disj_C2
            ((hC1slots idx hidx_full hidx_nt hi').2 (by rw [hedC]; exact hu))
            ((hC2.2.2.2.2 idx hidx_full hi').1 hedU)
            (List.nodup_reverse.mpr hR1.1)
            (by rw [List.head?_reverse]; simpa using hR1.2.2.2.1)
            (by rw [List.getLast?_reverse]; simpa using hR1.2.2.1)
            (chain_reverse_adj (adj := adjAt φ (idx :: tree))
              (fun _ _ h => adjAt_symm φ (idx :: tree) h)
              (fun m hm => Or.inl (hR1.2.2.2.2.1 m hm)))
            (List.nodup_reverse.mpr hR2.1)
            (by rw [List.head?_reverse]; simpa using hR2.2.2.2.1)
            (by rw [List.getLast?_reverse]; simpa using hR2.2.2.1)
            (chain_reverse_adj (adj := adjAt φ (idx :: tree))
              (fun _ _ h => adjAt_symm φ (idx :: tree) h)
              (fun m hm => Or.inl (hR2.2.2.2.2.1 m hm)))
            (by simpa using hR1.2.1) (by simpa using hR2.2.1)
            (fun x hx => hR1_disj1 x ((mem_tail_dropLast_reverse _ x).mp hx))
            (fun x hx => hR1_disj2 x ((mem_tail_dropLast_reverse _ x).mp hx))
            (fun x hx => hR2_disj1 x ((mem_tail_dropLast_reverse _ x).mp hx))
            (fun x hx => hR2_disj2 x ((mem_tail_dropLast_reverse _ x).mp hx))
            (fun x hx1 hx2 => hR12_disj x ((mem_tail_dropLast_reverse _ x).mp hx1)
              ((mem_tail_dropLast_reverse _ x).mp hx2))
        refine ⟨M, hMnd, hM3, fun x => ?_, hMstep, fun k hkF hknt hk' => ?_⟩
        · rw [hMmem, hC1mem, mem_tail_dropLast_reverse, mem_tail_dropLast_reverse]
          simp only [List.mem_cons, exists_eq_or_imp]
          exact mem_splice_iff
        · have hkne : k ≠ idx := fun h => hknt (h ▸ List.mem_cons_self)
          have hknt' : k ∉ tree := fun h => hknt (List.mem_cons_of_mem _ h)
          have hdisj_ki := treeSlots_disj φ hidx_full hkF
          have hdisj_ik := treeSlots_disj φ hkF hidx_full
          constructor
          · intro hkU
            rcases List.mem_cons.mp hkU with hv_eq | hvis_in
            · exact hMpres2 _ _ ((hC2.2.2.2.2 k hkF hk').1 hv_eq) (hdisj_ki.2 hkne.symm).1
            · exact hMpres1 _ _ ((hC1slots k hkF hknt' hk').1 hvis_in)
                (fun h => hdisj_ik.1 (h.elim (fun p => Or.inl ⟨p.1.symm, p.2.symm⟩)
                  (fun p => Or.inr ⟨p.2.symm, p.1.symm⟩)))
          · intro hkC
            rcases List.mem_cons.mp hkC with hv_eq | hvis_in
            · exact hMpres2 _ _ ((hC2.2.2.2.2 k hkF hk').2 hv_eq) hdisj_ki.1
            · exact hMpres1 _ _ ((hC1slots k hkF hknt' hk').2 hvis_in) (hdisj_ki.2 hkne.symm).2
  have hfold := bfsSpanningTree_foldl_ind G P hbase hstep
  have hvis_all := bfsSpanningTree_vis_all G hreach hd.endpointsDeclared
  obtain ⟨C, hCnd, hC3, hCmem, hCstep, _⟩ := hfold.1.2.2 fun _ hk => hk
  have hwf := toUnitGrid_wellFormed φ
  refine (mem_UnitGridHamCycle_iff_cyclic (toUnitGrid φ)).mpr ⟨hwf.1, hwf.2, C, hCnd, hC3, ?_, ?_⟩
  · intro x
    constructor
    · intro hxC
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxC
      have hadj : adjReal φ (C[m]'hm) (C[(m + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
        (adjAt_full_iff φ).mp (hCstep m hm)
      rcases hadj with he | he
      · exact (hwf.1.2.1 _ he).1
      · exact (hwf.1.2.1 _ he).2.1
    · intro hxV
      rcases verts_mem_local_or_tree φ hsat hxV with ⟨v, hv, hxv⟩ | ⟨j, hj, hxj⟩
      · exact (hCmem x).mpr (Or.inl ⟨v, hvis_all v hv, hxv⟩)
      · exact (hCmem x).mpr (Or.inr ⟨j, hj, hxj⟩)
  · intro m hm
    have hadj := (adjAt_full_iff φ).mp (hCstep m hm)
    exact ⟨hadj.elim (fun h => (hwf.1.2.1 _ h).2.2)
      (fun h => intGridGraph.symm.symm _ _ (hwf.1.2.1 _ h).2.2), hadj⟩

end Papers.arxiv_2506_21281
