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

public import Papers.arxiv_2506_21281.GridHamGeom
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Macrocell Well-Formedness and Global `WellFormed` for `toUnitGrid`

This module proves that every compiled macrocell and the full compiled graph `toUnitGrid φ`
satisfy the `UnitGridGraph.WellFormed` maximum-degree-3 invariants, together with route triple
and consecutive-pair decomposition helpers reused by edge classification and forward/backward
soundness.

## Main results

* `Papers.arxiv_2506_21281.vertexTile_ok`: complete structural and degree-`≤ 3` invariants for
  any rotated and masked vertex macrocell.
* `Papers.arxiv_2506_21281.route_triple_info`, `Papers.arxiv_2506_21281.mem_zip_tail_elim`:
  indexed decomposition helpers for subdivided route triples and consecutive pairs.
* `Papers.arxiv_2506_21281.toUnitGrid_wellFormed`: `(toUnitGrid φ).WellFormed` and
  `3 ≤ (toUnitGrid φ).verts.length`.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

private def negRot (r : Fin 4) : Fin 4 :=
  ⟨(4 - r.1) % 4, Nat.mod_lt _ (by decide)⟩

private theorem rotCell_negRot_left (r : Fin 4) (p : ℤ × ℤ) :
    rotCell (negRot r) (rotCell r p) = p := by
  fin_cases r <;> simp [negRot]

private theorem rotCell_negRot_right (r : Fin 4) (p : ℤ × ℤ) :
    rotCell r (rotCell (negRot r) p) = p := by
  fin_cases r <;> simp [negRot]

private theorem localDeg_append_le (e1 e2 : List ((ℤ × ℤ) × (ℤ × ℤ))) (u : ℤ × ℤ) :
    localDeg (e1 ++ e2) u ≤ localDeg e1 u + localDeg e2 u := by
  simp only [localDeg_eq_filter_length]
  have hlen : ∀ (l : List (Fin 4)) (p q : Fin 4 → Bool),
      (l.filter fun k => p k || q k).length ≤ (l.filter p).length + (l.filter q).length := by
    intro l p q
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp <;> omega
  have hfn : (fun k : Fin 4 => hasUndirEdge (e1 ++ e2) u (ptAdd u (dirVec k))) =
      fun k => hasUndirEdge e1 u (ptAdd u (dirVec k)) ||
        hasUndirEdge e2 u (ptAdd u (dirVec k)) := by
    funext k
    exact Bool.eq_iff_iff.mpr (by
      simp only [hasUndirEdge_eq_true_iff, Bool.or_eq_true, List.mem_append]; tauto)
  rw [hfn]
  exact hlen _ _ _

private theorem localDeg_eq_zero_of_not_mem (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u : ℤ × ℤ)
    (h : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u) : localDeg es u = 0 := by
  simp only [localDeg_eq_filter_length]
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k _ hmem
  rw [hasUndirEdge_eq_true_iff] at hmem
  rcases hmem with h1 | h2
  · exact (h _ h1).1 rfl
  · exact (h _ h2).2 rfl

private theorem sideOuterEdges_ringDeg_ok :
    ∀ (isVar inAct inTree : Bool), (inTree = true → inAct = true) →
      ringVerts.all (fun p =>
        localDeg (sideOuterEdges isVar inAct inTree) p ==
          (if p == (18, 5) || p == (18, 18) then 1
           else if p.1 == 18 && decide (6 ≤ p.2) && decide (p.2 ≤ 17) then 2 else 0)) = true := by
  decide

private theorem ringVerts_deg_sum_ok :
    ringVerts.all (fun p =>
      (([0, 1, 2, 3] : List (Fin 4)).map fun s =>
        let q := rotCell (negRot s) p
        if q == (18, 5) || q == (18, 18) then 1
        else if q.1 == 18 && decide (6 ≤ q.2) && decide (q.2 ≤ 17) then 2 else 0).sum == 2) =
    true := by
  decide

private theorem sideBand_noCorner :
    ∀ (isVar inAct inTree : Bool), (inTree = true → inAct = true) →
      (sideBandVerts isVar inAct inTree).all (fun p =>
        decide ((([0, 1, 2, 3] : List (Fin 4)).filter fun d =>
          !inCell (ptAdd p (dirVec d))).length ≤ (if onCellBorder p then 1 else 0))) = true := by
  decide

private theorem routeTile_noCorner :
    ∀ (sIn sOut : Fin 4) (inTree : Bool), sIn ≠ sOut →
      (routeTileVerts sIn sOut inTree).all (fun p =>
        decide ((([0, 1, 2, 3] : List (Fin 4)).filter fun d =>
          !inCell (ptAdd p (dirVec d))).length ≤ (if onCellBorder p then 1 else 0))) = true := by
  intro sIn sOut inTree hne
  have hbase : ∀ (rel : Fin 4) (b : Bool), rel ≠ 2 →
      ((routeLanes b).flatMap (baseRouteLanePts rel.1)).all (fun p =>
        decide ((([0, 1, 2, 3] : List (Fin 4)).filter fun d =>
          !inCell (ptAdd p (dirVec d))).length ≤ (if onCellBorder p then 1 else 0))) = true := by
    decide
  rw [List.all_eq_true]
  intro p hp
  rw [routeTileVerts_eq_flatMap] at hp
  simp only [List.mem_flatMap, routeLanePts_eq_map, List.mem_map] at hp
  rcases hp with ⟨y, hy, q, hq, rfl⟩
  let rel : Fin 4 := ⟨(sOut.1 + 6 - sIn.1) % 4, Nat.mod_lt _ (by decide)⟩
  have hrel_ne : rel ≠ 2 := by
    intro hEq
    have hval : (sOut.1 + 6 - sIn.1) % 4 = 2 := congrArg Fin.val hEq
    exact hne (Fin.ext (by omega))
  have hb := List.all_eq_true.mp (hbase rel inTree hrel_ne) q
    (List.mem_flatMap.mpr ⟨y, hy, hq⟩)
  rw [decide_eq_true_eq] at hb ⊢
  rw [onCellBorder_rotCell]
  have hcard : ∀ s : Fin 4,
      (([0, 1, 2, 3] : List (Fin 4)).filter fun d =>
        !inCell (ptAdd (rotCell s q) (dirVec d))).length =
      (([0, 1, 2, 3] : List (Fin 4)).filter fun d => !inCell (ptAdd q (dirVec d))).length := by
    intro s
    have hperm : (([0, 1, 2, 3] : List (Fin 4)).map (addRot s)).Perm [0, 1, 2, 3] := by
      fin_cases s <;> decide
    have h1 := (hperm.filter fun d => !inCell (ptAdd (rotCell s q) (dirVec d))).length_eq
    rw [List.filter_map, List.length_map] at h1
    rw [← h1]
    congr 1
    apply List.filter_congr
    intro d _
    simp only [Function.comp_def, ← rotCell_ptAdd_dirVec, inCell_rotCell]
  rw [hcard]
  exact hb

private theorem inCell_segPts_18 : ∀ p ∈ segPts (18, 5) (18, 18), p ∈ ringVerts := by decide

/-- Complete structural invariants for any rotated/masked vertex macrocell. -/
theorem vertexTile_ok (k : CoreKind) (r : Fin 4) (act tr : Fin 4 → Bool)
    (htr : ∀ s : Fin 4, tr s = true → act s = true)
    (hcore_act : k ≠ .pureVar → ∀ s : Fin 4, act s = (k.canonSides.map (addRot r)).contains s) :
    let vs := vertexTileVerts k r act tr
    let es := vertexTileEdges k r act tr
    vs.Nodup ∧
    (∀ p ∈ vs, inCell p = true) ∧
    (∀ e ∈ es, isUnitStep e.1 e.2 = true ∧ e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    (∀ p ∈ vs, localDeg es p + (if onCellBorder p then 1 else 0) ≤ 3) ∧
    (∀ p ∈ vs,
      (([0, 1, 2, 3] : List (Fin 4)).filter fun d => !inCell (ptAdd p (dirVec d))).length ≤
        if onCellBorder p then 1 else 0) := by
  have hring := ringVerts_ok
  have hcore := core_ok k
  have hside_ok : ∀ s : Fin 4,
      let bv := (sideBandVerts k.isVar (act s) (tr s)).map (rotCell s)
      let es := (sideOuterEdges k.isVar (act s) (tr s)).map (rotEdge s)
      bv.Nodup ∧
      (∀ p ∈ bv, inCell p = true ∧ inCoreBox p = false ∧ p ∉ ringVerts) ∧
      (∀ e ∈ es, isUnitStep e.1 e.2 = true ∧ (e.1 ∈ bv ∨ e.1 ∈ ringVerts) ∧
        (e.2 ∈ bv ∨ e.2 ∈ ringVerts)) ∧
      (∀ p ∈ bv, localDeg es p + (if onCellBorder p then 1 else 0) ≤ 3) := by
    intro s
    have ho := outerSide_ok k.isVar (act s) (tr s) (htr s)
    refine ⟨nodup_map_rotCell s ho.1, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hbox := ho.2.1 q hq
      refine ⟨by rw [inCell_rotCell, inCell_eq_true_iff]; omega,
        by rw [inCoreBox_rotCell, Bool.eq_false_iff, ne_eq, inCoreBox_eq_true_iff]; omega,
        fun hrm => ?_⟩
      have hrm' : q ∈ ringVerts := by
        have hrot_ring : ∀ x : ℤ × ℤ, rotCell s x ∈ ringVerts → x ∈ ringVerts := by
          intro x hx
          have hinv : x = rotCell (negRot s) (rotCell s x) := by rw [rotCell_negRot_left]
          rw [hinv]
          have hmem_rot : ∀ (t : Fin 4) (y : ℤ × ℤ), y ∈ ringVerts → rotCell t y ∈ ringVerts := by
            intro t y hy
            have hall : ∀ t : Fin 4, ringVerts.all (fun y => ringVerts.contains (rotCell t y)) =
                true := by decide
            exact List.contains_iff_mem.mp (List.all_eq_true.mp (hall t) y hy)
          exact hmem_rot (negRot s) _ hx
        have hq_r := hrot_ring q hrm
        have hq_in : ringVerts.all (fun y => decide (y.1 ≤ 18)) = true := by decide
        have := List.all_eq_true.mp hq_in q hq_r
        simp only [decide_eq_true_eq] at this; omega
      exact absurd hrm' (by
        have hq_in : ringVerts.all (fun y => decide (y.1 ≤ 18)) = true := by decide
        intro hqr; have := List.all_eq_true.mp hq_in q hqr; simp at this; omega)
    · intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      have he0' := ho.2.2.1 e0 he0
      have hrot_ring : ∀ y ∈ segPts (18, 5) (18, 18), rotCell s y ∈ ringVerts := by
        intro y hy
        have hmem_rot : ∀ (t : Fin 4),
            ringVerts.all (fun z => ringVerts.contains (rotCell t z)) = true := by decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp (hmem_rot s) y (inCell_segPts_18 y hy))
      refine ⟨by rw [rotEdge_eq, isUnitStep_rotCell]; exact he0'.1, ?_, ?_⟩
      · rcases he0'.2.1 with h1 | h2
        · exact Or.inl (List.mem_map.mpr ⟨e0.1, h1, rfl⟩)
        · exact Or.inr (hrot_ring e0.1 h2)
      · rcases he0'.2.2 with h1 | h2
        · exact Or.inl (List.mem_map.mpr ⟨e0.2, h1, rfl⟩)
        · exact Or.inr (hrot_ring e0.2 h2)
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rw [localDeg_map_rotEdge, onCellBorder_rotCell, ho.2.2.2.1 q hq]
      exact (ho.2.2.2.2 q hq).2
  have hbands_disj : ∀ s1 s2 : Fin 4, s1 ≠ s2 →
      ∀ p ∈ (sideBandVerts k.isVar (act s1) (tr s1)).map (rotCell s1),
        p ∉ (sideBandVerts k.isVar (act s2) (tr s2)).map (rotCell s2) := by
    intro s1 s2 hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨q1, hq1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨q2, hq2, hEq⟩
    have hb1 := (outerSide_ok k.isVar (act s1) (tr s1) (htr s1)).2.1 q1 hq1
    have hb2 := (outerSide_ok k.isVar (act s2) (tr s2) (htr s2)).2.1 q2 hq2
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> decide
    rcases hfin4 s1 with rfl | rfl | rfl | rfl <;> rcases hfin4 s2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact hne rfl
      | (simp only [rotCell_zero, rotCell_one, rotCell_two, rotCell_three, Prod.ext_iff] at hEq
         omega)
  have hband_flat_nd : (([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
      (sideBandVerts k.isVar (act s) (tr s)).map (rotCell s)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => (hside_ok s).1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab p hpa hpb
    have hne : ([0, 1, 2, 3] : List (Fin 4))[a]'ha ≠ ([0, 1, 2, 3] : List (Fin 4))[b]'hb := by
      have : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
      exact fun hEq => Nat.ne_of_lt hab (congrArg Fin.val (List.nodup_iff_injective_getElem.mp
        this (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hEq))
    exact hbands_disj _ _ hne p hpa hpb
  have hvs_nd : (vertexTileVerts k r act tr).Nodup := by
    rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hring.1, hband_flat_nd, fun x hx y hy hEq => ?_⟩,
      nodup_map_rotCell r hcore.1, fun x hx y hy hEq => ?_⟩
    · subst hEq
      simp only [List.mem_flatMap] at hy
      rcases hy with ⟨s, _, hs⟩
      exact (hside_ok s).2.1 x hs |>.2.2 hx
    · subst hEq
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      have hcb : inCoreBox (rotCell r q) = true := by rw [inCoreBox_rotCell]; exact hcore.2.1 q hq
      rcases List.mem_append.mp hx with hx1 | hx2
      · have := (hring.2 _ hx1).2.1; rw [hcb] at this; exact Bool.noConfusion this
      · simp only [List.mem_flatMap] at hx2
        rcases hx2 with ⟨s, _, hs⟩
        have := (hside_ok s).2.1 _ hs |>.2.1; rw [hcb] at this; exact Bool.noConfusion this
  have hvs_inCell : ∀ p ∈ vertexTileVerts k r act tr, inCell p = true := by
    intro p hp
    simp only [vertexTileVerts_eq_append, vertexOuterVerts_eq_append, List.mem_append,
      List.mem_flatMap,
      List.mem_map] at hp
    rcases hp with (h1 | ⟨s, _, h2⟩) | ⟨q, hq, rfl⟩
    · exact (hring.2 p h1).1
    · exact ((hside_ok s).2.1 p (List.mem_map.mpr h2)).1
    · rw [inCell_rotCell]
      have := hcore.2.1 q hq
      exact inCell_of_inCoreBox this
  have hes_ok : ∀ e ∈ vertexTileEdges k r act tr,
      isUnitStep e.1 e.2 = true ∧
      e.1 ∈ vertexTileVerts k r act tr ∧ e.2 ∈ vertexTileVerts k r act tr := by
    intro e he
    simp only [vertexTileEdges_eq_append, vertexOuterEdges_eq_flatMap, List.mem_append,
      List.mem_flatMap,
      List.mem_map] at he
    rcases he with ⟨s, hs_in, hse⟩ | ⟨e0, he0, rfl⟩
    · have hse' := (hside_ok s).2.2.1 e (List.mem_map.mpr hse)
      refine ⟨hse'.1, ?_, ?_⟩
      · rcases hse'.2.1 with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs_in,
          h1⟩))
        · exact List.mem_append_left _ (List.mem_append_left _ h2)
      · rcases hse'.2.2 with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs_in,
          h1⟩))
        · exact List.mem_append_left _ (List.mem_append_left _ h2)
    · have he0' := hcore.2.2.1 e0 he0
      have hrp_ring : ∀ q ∈ coreRingPorts k, rotCell r q ∈ ringVerts := by
        intro q hq
        have hall : ∀ r0 : Fin 4,
            (coreRingPorts k).all (fun z => ringVerts.contains (rotCell r0 z)) = true := by
          cases k <;> decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp (hall r) q hq)
      refine ⟨by rw [rotEdge_eq, isUnitStep_rotCell]; exact he0'.1, ?_, ?_⟩
      · rcases he0'.2.1 with h1 | h2
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨e0.1, h1, rfl⟩)
        · exact List.mem_append_left _ (List.mem_append_left _ (hrp_ring e0.1 h2))
      · rcases he0'.2.2 with h1 | h2
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨e0.2, h1, rfl⟩)
        · exact List.mem_append_left _ (List.mem_append_left _ (hrp_ring e0.2 h2))
  have hdeg_ok : ∀ p ∈ vertexTileVerts k r act tr,
      localDeg (vertexTileEdges k r act tr) p + (if onCellBorder p then 1 else 0) ≤ 3 := by
    intro p hp
    rw [vertexTileEdges_eq_append, vertexOuterEdges_eq_flatMap]
    have hsplit_deg := localDeg_append_le
      (([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
        (sideOuterEdges k.isVar (act s) (tr s)).map (rotEdge s))
      ((coreEdges k).map (rotEdge r)) p
    have h4_le : localDeg (([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
        (sideOuterEdges k.isVar (act s) (tr s)).map (rotEdge s)) p ≤
        localDeg ((sideOuterEdges k.isVar (act 0) (tr 0)).map (rotEdge 0)) p +
        localDeg ((sideOuterEdges k.isVar (act 1) (tr 1)).map (rotEdge 1)) p +
        localDeg ((sideOuterEdges k.isVar (act 2) (tr 2)).map (rotEdge 2)) p +
        localDeg ((sideOuterEdges k.isVar (act 3) (tr 3)).map (rotEdge 3)) p := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h1 := localDeg_append_le
        ((sideOuterEdges k.isVar (act 0) (tr 0)).map (rotEdge 0))
        (((sideOuterEdges k.isVar (act 1) (tr 1)).map (rotEdge 1)) ++
         (((sideOuterEdges k.isVar (act 2) (tr 2)).map (rotEdge 2)) ++
          ((sideOuterEdges k.isVar (act 3) (tr 3)).map (rotEdge 3)))) p
      have h2 := localDeg_append_le
        ((sideOuterEdges k.isVar (act 1) (tr 1)).map (rotEdge 1))
        (((sideOuterEdges k.isVar (act 2) (tr 2)).map (rotEdge 2)) ++
         ((sideOuterEdges k.isVar (act 3) (tr 3)).map (rotEdge 3))) p
      have h3 := localDeg_append_le
        ((sideOuterEdges k.isVar (act 2) (tr 2)).map (rotEdge 2))
        ((sideOuterEdges k.isVar (act 3) (tr 3)).map (rotEdge 3)) p
      omega
    have hcore_ring_le : ∀ q ∈ ringVerts, localDeg ((coreEdges k).map (rotEdge r)) q ≤ 1 := by
      intro q hq
      have hq' : rotCell (negRot r) q ∈ ringVerts := by
        have hall : ∀ t : Fin 4, ringVerts.all (fun z => ringVerts.contains (rotCell t z)) =
            true := by decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp (hall (negRot r)) q hq)
      have hdeg := hcore.2.2.2.2 (rotCell (negRot r) q) hq'
      have hrot_eq : rotCell r (rotCell (negRot r) q) = q := rotCell_negRot_right r q
      have hld := localDeg_map_rotEdge r (coreEdges k) (rotCell (negRot r) q)
      rw [hrot_eq] at hld
      rw [hld, hdeg]; split_ifs <;> omega
    simp only [vertexTileVerts_eq_append, vertexOuterVerts_eq_append, List.mem_append,
      List.mem_flatMap,
      List.mem_map] at hp
    rcases hp with (hring_p | ⟨s, _, hband_p⟩) | ⟨q, hq, rfl⟩
    · have hnob : onCellBorder p = false := (hring.2 p hring_p).2.2
      have hside_d : ∀ t : Fin 4,
          localDeg ((sideOuterEdges k.isVar (act t) (tr t)).map (rotEdge t)) p =
            let q := rotCell (negRot t) p
            if q == (18, 5) || q == (18, 18) then 1
            else if q.1 == 18 && decide (6 ≤ q.2) && decide (q.2 ≤ 17) then 2 else 0 := by
        intro t
        have hq' : rotCell (negRot t) p ∈ ringVerts := by
          have hall : ∀ u : Fin 4, ringVerts.all (fun z => ringVerts.contains (rotCell u z)) =
              true := by decide
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (hall (negRot t)) p hring_p)
        have hld := localDeg_map_rotEdge t (sideOuterEdges k.isVar (act t) (tr t))
          (rotCell (negRot t) p)
        rw [rotCell_negRot_right] at hld
        rw [hld]
        have hok := List.all_eq_true.mp (sideOuterEdges_ringDeg_ok k.isVar (act t) (tr t) (htr t))
          (rotCell (negRot t) p) hq'
        exact beq_iff_eq.mp hok
      have hsum2 := beq_iff_eq.mp (List.all_eq_true.mp ringVerts_deg_sum_ok p hring_p)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum2
      have h0 := hside_d 0; have h1 := hside_d 1; have h2 := hside_d 2; have h3 := hside_d 3
      dsimp only at h0 h1 h2 h3
      have hc1 := hcore_ring_le p hring_p
      simp only [hnob, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hband_mem : p ∈ (sideBandVerts k.isVar (act s) (tr s)).map (rotCell s) :=
        List.mem_map.mpr hband_p
      have hcore0 : localDeg ((coreEdges k).map (rotEdge r)) p = 0 := by
        apply localDeg_eq_zero_of_not_mem
        intro e he
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        have he0' := hcore.2.2.1 e0 he0
        have hp_info := (hside_ok s).2.1 p hband_mem
        have hrp_ring : ∀ z ∈ coreRingPorts k, rotCell r z ∈ ringVerts := by
          intro z hz
          have hall : ∀ r0 : Fin 4,
              (coreRingPorts k).all (fun w => ringVerts.contains (rotCell r0 w)) = true := by
            cases k <;> decide
          exact List.contains_iff_mem.mp (List.all_eq_true.mp (hall r) z hz)
        constructor
        · rcases he0'.2.1 with h1 | h2
          · intro hEq; simp only [rotEdge_fst] at hEq
            rw [← hEq, inCoreBox_rotCell] at hp_info
            rw [hcore.2.1 e0.1 h1] at hp_info; exact Bool.noConfusion hp_info.2.1
          · intro hEq; simp only [rotEdge_fst] at hEq
            exact hp_info.2.2 (hEq ▸ hrp_ring e0.1 h2)
        · rcases he0'.2.2 with h1 | h2
          · intro hEq; simp only [rotEdge_snd] at hEq
            rw [← hEq, inCoreBox_rotCell] at hp_info
            rw [hcore.2.1 e0.2 h1] at hp_info; exact Bool.noConfusion hp_info.2.1
          · intro hEq; simp only [rotEdge_snd] at hEq
            exact hp_info.2.2 (hEq ▸ hrp_ring e0.2 h2)
      have hother0 : ∀ t : Fin 4, t ≠ s →
          localDeg ((sideOuterEdges k.isVar (act t) (tr t)).map (rotEdge t)) p = 0 := by
        intro t hts
        apply localDeg_eq_zero_of_not_mem
        intro e he
        have he' := (hside_ok t).2.2.1 e he
        have hp_info := (hside_ok s).2.1 p hband_mem
        constructor
        · rcases he'.2.1 with h1 | h2
          · intro hEq; exact hbands_disj t s hts p (hEq ▸ h1) hband_mem
          · intro hEq; exact hp_info.2.2 (hEq ▸ h2)
        · rcases he'.2.2 with h1 | h2
          · intro hEq; exact hbands_disj t s hts p (hEq ▸ h1) hband_mem
          · intro hEq; exact hp_info.2.2 (hEq ▸ h2)
      have hs_le := (hside_ok s).2.2.2 p hband_mem
      fin_cases s
      · have hs0 : localDeg ((sideOuterEdges k.isVar (act 0) (tr 0)).map (rotEdge 0)) p +
            (if onCellBorder p then 1 else 0) ≤ 3 := hs_le
        have h1 := hother0 1 (by decide); have h2 := hother0 2 (by decide)
        have h3 := hother0 3 (by decide); omega
      · have hs1 : localDeg ((sideOuterEdges k.isVar (act 1) (tr 1)).map (rotEdge 1)) p +
            (if onCellBorder p then 1 else 0) ≤ 3 := hs_le
        have h0 := hother0 0 (by decide); have h2 := hother0 2 (by decide)
        have h3 := hother0 3 (by decide); omega
      · have hs2 : localDeg ((sideOuterEdges k.isVar (act 2) (tr 2)).map (rotEdge 2)) p +
            (if onCellBorder p then 1 else 0) ≤ 3 := hs_le
        have h0 := hother0 0 (by decide); have h1 := hother0 1 (by decide)
        have h3 := hother0 3 (by decide); omega
      · have hs3 : localDeg ((sideOuterEdges k.isVar (act 3) (tr 3)).map (rotEdge 3)) p +
            (if onCellBorder p then 1 else 0) ≤ 3 := hs_le
        have h0 := hother0 0 (by decide); have h1 := hother0 1 (by decide)
        have h2 := hother0 2 (by decide); omega
    · have hcb : inCoreBox (rotCell r q) = true := by rw [inCoreBox_rotCell]; exact hcore.2.1 q hq
      have hnob : onCellBorder (rotCell r q) = false := by
        exact onCellBorder_eq_false_of_inCoreBox hcb
      have hside0 : ∀ t : Fin 4,
          localDeg ((sideOuterEdges k.isVar (act t) (tr t)).map (rotEdge t)) (rotCell r q) = 0 := by
        intro t
        apply localDeg_eq_zero_of_not_mem
        intro e he
        have he' := (hside_ok t).2.2.1 e he
        constructor
        · rcases he'.2.1 with h1 | h2
          · intro hEq; have := ((hside_ok t).2.1 _ h1).2.1
            rw [hEq, hcb] at this; exact Bool.noConfusion this
          · intro hEq; have := (hring.2 _ h2).2.1
            rw [hEq, hcb] at this; exact Bool.noConfusion this
        · rcases he'.2.2 with h1 | h2
          · intro hEq; have := ((hside_ok t).2.1 _ h1).2.1
            rw [hEq, hcb] at this; exact Bool.noConfusion this
          · intro hEq; have := (hring.2 _ h2).2.1
            rw [hEq, hcb] at this; exact Bool.noConfusion this
      have hc_le : localDeg ((coreEdges k).map (rotEdge r)) (rotCell r q) ≤ 3 := by
        rw [localDeg_map_rotEdge]; exact (hcore.2.2.2.1 q hq).2
      have h0 := hside0 0; have h1 := hside0 1; have h2 := hside0 2; have h3 := hside0 3
      simp only [hnob, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
  have hnocorner : ∀ p ∈ vertexTileVerts k r act tr,
      (([0, 1, 2, 3] : List (Fin 4)).filter fun d => !inCell (ptAdd p (dirVec d))).length ≤
        if onCellBorder p then 1 else 0 := by
    intro p hp
    simp only [vertexTileVerts_eq_append, vertexOuterVerts_eq_append, List.mem_append,
      List.mem_flatMap,
      List.mem_map] at hp
    rcases hp with (h1 | ⟨s, _, q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · have hnob := (hring.2 p h1).2.2
      have hin := (hring.2 p h1).1
      rw [inCell_eq_true_iff] at hin
      rw [onCellBorder_eq_false_iff] at hnob
      have hnil : ([0, 1, 2, 3] : List (Fin 4)).filter (fun d => !inCell (ptAdd p (dirVec d))) =
        [] := by
        rw [List.filter_eq_nil_iff]
        intro d _
        suffices inCell (ptAdd p (dirVec d)) = true by simp [this]
        have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
        rcases hd with rfl | rfl | rfl | rfl <;>
          (rw [inCell_eq_true_iff]; simp only [ptAdd_eq, dirVec_zero, dirVec_one, dirVec_two,
            dirVec_three]; omega)
      rw [hnil]; simp
    · have hb := List.all_eq_true.mp (sideBand_noCorner k.isVar (act s) (tr s) (htr s)) q hq
      rw [decide_eq_true_eq] at hb
      rw [onCellBorder_rotCell]
      have hcard : (([0, 1, 2, 3] : List (Fin 4)).filter fun d =>
            !inCell (ptAdd (rotCell s q) (dirVec d))).length =
          (([0, 1, 2, 3] : List (Fin 4)).filter fun d => !inCell (ptAdd q (dirVec d))).length := by
        have hperm : (([0, 1, 2, 3] : List (Fin 4)).map (addRot s)).Perm [0, 1, 2, 3] := by
          fin_cases s <;> decide
        have h1 := (hperm.filter fun d => !inCell (ptAdd (rotCell s q) (dirVec d))).length_eq
        rw [List.filter_map, List.length_map] at h1
        rw [← h1]
        congr 1; apply List.filter_congr; intro d _
        simp only [Function.comp_def, ← rotCell_ptAdd_dirVec, inCell_rotCell]
      rwa [hcard]
    · have hcb : inCoreBox (rotCell r q) = true := by rw [inCoreBox_rotCell]; exact hcore.2.1 q hq
      rw [inCoreBox_eq_true_iff] at hcb
      have hnil : ([0, 1, 2, 3] : List (Fin 4)).filter
          (fun d => !inCell (ptAdd (rotCell r q) (dirVec d))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d _
        suffices inCell (ptAdd (rotCell r q) (dirVec d)) = true by simp [this]
        have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
        rcases hd with rfl | rfl | rfl | rfl <;>
          (rw [inCell_eq_true_iff]; simp only [ptAdd_eq, dirVec_zero, dirVec_one, dirVec_two,
            dirVec_three]; omega)
      rw [hnil]; simp
  exact ⟨hvs_nd, hvs_inCell, hes_ok, hdeg_ok, hnocorner⟩

private theorem sideBorderPorts_sub_sideBandVerts :
    ∀ (isVar inAct inTree : Bool), (inTree = true → inAct = true) →
      (sideBorderPorts isVar inAct inTree).all
        (fun p => (sideBandVerts isVar inAct inTree).contains p) = true := by
  decide

private theorem routeLanes_mem_sideBorderPorts_var :
    ∀ (inTree : Bool), (routeLanes inTree).all (fun y =>
      (sideBorderPorts true true inTree).contains (23, y)) = true := by
  decide

private theorem routeLanes_mem_sideBorderPorts_clause :
    ∀ (inTree : Bool), (routeLanes inTree).all (fun y =>
      (sideBorderPorts false true inTree).contains (23, 23 - y)) = true := by
  decide

private theorem routeBorderPorts_sub_routeTileVerts (sIn sOut : Fin 4) (inTree : Bool)
    (hne : sIn ≠ sOut) :
    ∀ p ∈ routeBorderPorts sIn sOut inTree, p ∈ routeTileVerts sIn sOut inTree := by
  intro p hp
  rw [mem_routeBorderPorts_iff] at hp
  rcases hp with ⟨y, hy, rfl | rfl⟩
  · have hok := (routeTile_ok sIn sOut inTree hne).2.2.2.2.2 y hy
    have hmem := List.mem_of_head? hok.2.2.1
    exact List.mem_flatMap.mpr ⟨y, hy, hmem⟩
  · have hok := (routeTile_ok sIn sOut inTree hne).2.2.2.2.2 y hy
    have hmem := List.mem_of_getLast? hok.2.2.2
    exact List.mem_flatMap.mpr ⟨y, hy, hmem⟩

private theorem shiftCell_ptAdd_dirVec (c p : ℤ × ℤ) (d : Fin 4) :
    ptAdd (shiftCell c p) (dirVec d) = shiftCell c (ptAdd p (dirVec d)) := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
  rcases hd with rfl | rfl | rfl | rfl <;>
    (simp only [shiftCell_eq, ptAdd_eq, dirVec_zero, dirVec_one, dirVec_two, dirVec_three]
     exact Prod.ext (by omega) (by omega))

private theorem compiled_vertexTile_ok (φ : CNF ℕ) (v : ℕ)
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices) :
    let ψ := (toConnectedPlanarThreeSAT φ).formula
    let isVar := decide (v < ψ.distinctVars.length)
    let act := vertexActSide (compiledEdges φ) isVar v
    let tr := vertexTreeSide (compiledEdges φ) isVar v
    let pol := vertexPolSide (compiledEdges φ) isVar v
    let (k, r) := chooseCore isVar act pol
    k.isVar = isVar ∧
    (vertexTileVerts k r act tr).Nodup ∧
    (∀ p ∈ vertexTileVerts k r act tr, inCell p = true) ∧
    (∀ e ∈ vertexTileEdges k r act tr, isUnitStep e.1 e.2 = true ∧
      e.1 ∈ vertexTileVerts k r act tr ∧ e.2 ∈ vertexTileVerts k r act tr) ∧
    (∀ p ∈ vertexTileVerts k r act tr,
      localDeg (vertexTileEdges k r act tr) p + (if onCellBorder p then 1 else 0) ≤ 3) ∧
    (∀ p ∈ vertexTileVerts k r act tr,
      (([0, 1, 2, 3] : List (Fin 4)).filter fun dir => !inCell (ptAdd p (dirVec dir))).length ≤
        if onCellBorder p then 1 else 0) := by
  set ψ := (toConnectedPlanarThreeSAT φ).formula
  set numVars := ψ.distinctVars.length
  set edgeData := compiledEdges φ
  have hb := vertexActSide_bounds φ hv
  dsimp only at hb
  have hcc := chooseCore_ok (decide (v < numVars))
    (vertexActSide edgeData (decide (v < numVars)) v)
    (vertexPolSide edgeData (decide (v < numVars)) v) hb.1 hb.2.1
  rcases hkr : chooseCore (decide (v < numVars))
    (vertexActSide edgeData (decide (v < numVars)) v)
    (vertexPolSide edgeData (decide (v < numVars)) v) with ⟨k, r⟩
  dsimp only
  rw [hkr] at hcc ⊢
  have hvt := vertexTile_ok k r (vertexActSide edgeData (decide (v < numVars)) v)
    (vertexTreeSide edgeData (decide (v < numVars)) v) hb.2.2 (fun hne => (hcc.2.2 hne).1)
  exact ⟨hcc.1, hvt⟩

/-- Decompose a triple `((prev, curr), next)` of a simple unit-step route `rt` into its index `k`,
interior membership of `curr`, and distinctness of incoming and outgoing cardinal directions. -/
theorem route_triple_info {rt : List (ℤ × ℤ)} (hrt_nd : rt.Nodup)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    {t : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)}
    (ht : t ∈ (rt.zip rt.tail).zip rt.tail.tail) :
    ∃ (k : ℕ) (hk : k + 2 < rt.length),
      t = ((rt[k]'(by omega), rt[k + 1]'(by omega)), rt[k + 2]'hk) ∧
      rt[k + 1]'(by omega) ∈ rt.tail.dropLast ∧
      unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega)) ≠
        unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk) := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht
  have hk2 : k + 2 < rt.length := by simp only [List.length_zip, List.length_tail] at hk; omega
  have hget' : t = ((rt[k]'(by omega), rt[k + 1]'(by omega)), rt[k + 2]'hk2) := by
    rw [← hget]
    simp only [List.getElem_zip, List.getElem_tail]
  have hmem_int : rt[k + 1]'(by omega) ∈ rt.tail.dropLast := by
    have hk_dl : k < rt.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; omega
    have hge : rt.tail.dropLast[k]'hk_dl = rt[k + 1]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_tail]
    rw [← hge]; exact List.getElem_mem hk_dl
  have hadj1 : intGridGraph.Adj (rt[k]'(by omega)) (rt[k + 1]'(by omega)) := by
    have hmem_cp : (rt[k]'(by omega), rt[k + 1]'(by omega)) ∈ rt.consecutivePairs := by
      have hidx : k < (rt.zip rt.tail).length := by simp; omega
      have hg : (rt.zip rt.tail)[k]'hidx = (rt[k]'(by omega), rt[k + 1]'(by omega)) := by
        simp only [List.getElem_zip, List.getElem_tail]
      rw [← hg]; exact List.getElem_mem hidx
    exact hrt_unit _ hmem_cp
  have hadj2 : intGridGraph.Adj (rt[k + 1]'(by omega)) (rt[k + 2]'hk2) := by
    have hmem_cp : (rt[k + 1]'(by omega), rt[k + 2]'hk2) ∈ rt.consecutivePairs := by
      have hidx : k + 1 < (rt.zip rt.tail).length := by simp; omega
      have hg : (rt.zip rt.tail)[k + 1]'hidx = (rt[k + 1]'(by omega), rt[k + 2]'hk2) := by
        simp only [List.getElem_zip, List.getElem_tail]
      rw [← hg]; exact List.getElem_mem hidx
    exact hrt_unit _ hmem_cp
  refine ⟨k, hk2, hget', hmem_int, fun hdir => ?_⟩
  have hEq := eq_of_unitStepDir_eq (intGridGraph.symm.symm _ _ hadj1) hadj2 hdir
  have hidx_eq : k = k + 2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
    (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 2, hk2⟩) hEq)
  omega

/-- Extract the index `k` of a consecutive pair `(p, q) ∈ l.zip l.tail`. -/
theorem mem_zip_tail_elim {α : Type} {l : List α} {p q : α} (h : (p, q) ∈ l.zip l.tail) :
    ∃ (k : ℕ) (hk : k + 1 < l.length), l[k]'(by omega) = p ∧ l[k + 1]'hk = q := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
  have hk1 : k + 1 < l.length := by simp only [List.length_zip, List.length_tail] at hk; omega
  rw [List.getElem_zip, List.getElem_tail] at hget
  exact ⟨k, hk1, (Prod.mk.inj hget).1, (Prod.mk.inj hget).2⟩

private theorem emitRouteVerts_nodup (inTree : Bool) (rt : List (ℤ × ℤ)) (hrt_nd : rt.Nodup)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) :
    (emitRouteVerts inTree rt).Nodup := by
  rw [emitRouteVerts_eq_flatMap]
  rw [List.nodup_flatMap]
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨k, hk2, rfl, _, hne⟩ := route_triple_info hrt_nd hrt_unit ht
    exact nodup_map_shiftCell _ (routeTile_ok _ _ _ hne).1
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab x hxa hxb
    obtain ⟨ka, hka, hta, _, hnea⟩ := route_triple_info hrt_nd hrt_unit (List.getElem_mem ha)
    obtain ⟨kb, hkb, htb, _, hneb⟩ := route_triple_info hrt_nd hrt_unit (List.getElem_mem hb)
    have ha2 : a + 2 < rt.length := by
      simp only [List.length_zip, List.length_tail] at ha; omega
    have hb2 : b + 2 < rt.length := by
      simp only [List.length_zip, List.length_tail] at hb; omega
    have hka_eq : ka = a := by
      have hga : ((rt.zip rt.tail).zip rt.tail.tail)[a]'ha =
          ((rt[a]'(by omega), rt[a + 1]'(by omega)), rt[a + 2]'ha2) := by
        simp only [List.getElem_zip, List.getElem_tail]
      have hfst := congrArg (fun z => z.1.1) (hga.symm.trans hta)
      exact (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
        (a₁ := ⟨a, by omega⟩) (a₂ := ⟨ka, by omega⟩) hfst)).symm
    have hkb_eq : kb = b := by
      have hgb : ((rt.zip rt.tail).zip rt.tail.tail)[b]'hb =
          ((rt[b]'(by omega), rt[b + 1]'(by omega)), rt[b + 2]'hb2) := by
        simp only [List.getElem_zip, List.getElem_tail]
      have hfst := congrArg (fun z => z.1.1) (hgb.symm.trans htb)
      exact (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
        (a₁ := ⟨b, by omega⟩) (a₂ := ⟨kb, by omega⟩) hfst)).symm
    rw [hta] at hxa; rw [htb] at hxb
    rcases List.mem_map.mp hxa with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hxb with ⟨p2, hp2, hEq⟩
    have hin1 := (routeTile_ok _ _ _ hnea).2.1 p1 hp1
    have hin2 := (routeTile_ok _ _ _ hneb).2.1 p2 hp2
    have hcell_eq := (shiftCell_inj hin2 hin1 hEq).1
    have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrt_nd
      (a₁ := ⟨kb + 1, by omega⟩) (a₂ := ⟨ka + 1, by omega⟩) hcell_eq)
    dsimp only at hidx
    omega

private theorem toUnitGrid_rVerts_nodup (φ : CNF ℕ) :
    ((compiledEdges φ).flatMap fun e => emitRouteVerts e.2.2.1 e.2.2.2).Nodup := by
  have hdisj := compiled_cells_disjoint φ
  dsimp only at hdisj
  set G := SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula
  set edgeData := compiledEdges φ
  rw [List.nodup_flatMap]
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
    have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
    have hpr := compiledRoute_props φ i hi
    exact emitRouteVerts_nodup _ _ hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1
  · rw [List.pairwise_iff_getElem]
    intro i j hi' hj' hij x hxi hxj
    have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
    have hj : j < G.edges.length := by rwa [compiledEdges_length] at hj'
    have hpri := compiledRoute_props φ i hi; dsimp only at hpri
    have hprj := compiledRoute_props φ j hj; dsimp only at hprj
    generalize hrti : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rti at hpri
    generalize hrtj : ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2 = rtj at hprj
    have hxi' : x ∈ emitRouteVerts (edgeData[i]'hi').2.2.1 rti := by
      simpa only [edgeData, hrti] using hxi
    have hxj' : x ∈ emitRouteVerts (edgeData[j]'hj').2.2.1 rtj := by
      simpa only [edgeData, hrtj] using hxj
    simp only [emitRouteVerts_eq_flatMap, List.mem_flatMap, List.mem_map] at hxi' hxj'
    rcases hxi' with ⟨ti, hti, p1, hp1, rfl⟩
    rcases hxj' with ⟨tj, htj, p2, hp2, hEq⟩
    obtain ⟨ki, hki, rfl, hmi, hnei⟩ :=
      route_triple_info hpri.2.2.2.2.2.2.1 hpri.2.2.2.2.2.2.2.2.2.2.1 hti
    obtain ⟨kj, hkj, rfl, hmj, hnej⟩ :=
      route_triple_info hprj.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.2.2.2.1 htj
    have hin1 := (routeTile_ok _ _ _ hnei).2.1 p1 hp1
    have hin2 := (routeTile_ok _ _ _ hnej).2.1 p2 hp2
    have hcell_eq := (shiftCell_inj hin2 hin1 hEq).1
    dsimp only at hcell_eq
    have hmi' : rti[ki + 1]'(by omega) ∈
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
      rw [hrti]; exact hmi
    have hmj' : rti[ki + 1]'(by omega) ∈
        ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
      rw [hrtj, ← hcell_eq]; exact hmj
    exact (hdisj.2 i hi _ hmi').2 j hj (Nat.ne_of_lt hij) hmj'

private theorem toUnitGrid_verts_nodup (φ : CNF ℕ) : (toUnitGrid φ).verts.Nodup := by
  have hdisj := compiled_cells_disjoint φ
  dsimp only at hdisj
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  set numVars := ψ.distinctVars.length
  set edgeData := compiledEdges φ
  have hv_ok := compiled_vertexTile_ok φ
  have hvVerts_nd : (G.vertices.flatMap (emitVertexTileVerts G d edgeData numVars)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v hv => nodup_map_shiftCell _ (hv_ok v hv).2.1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab x hxa hxb
    have hva := List.getElem_mem ha
    have hvb := List.getElem_mem hb
    have hpos_ne : Graph.drawingPosition G d (G.vertices[a]'ha) ≠
        Graph.drawingPosition G d (G.vertices[b]'hb) := by
      have hnd : (G.vertices.map (Graph.drawingPosition G d)).Nodup := hdisj.1
      intro hEq
      have hidx : a = b := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨a, by rw [List.length_map]; exact ha⟩)
        (a₂ := ⟨b, by rw [List.length_map]; exact hb⟩)
        (by simpa only [List.getElem_map] using hEq))
      omega
    rcases List.mem_map.mp hxa with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hxb with ⟨p2, hp2, hEq⟩
    have hin1 := (hv_ok _ hva).2.2.1 p1 hp1
    have hin2 := (hv_ok _ hvb).2.2.1 p2 hp2
    exact hpos_ne (shiftCell_inj hin2 hin1 hEq).1.symm
  rw [toUnitGrid_verts_eq]
  rw [List.nodup_append]
  refine ⟨hvVerts_nd, toUnitGrid_rVerts_nodup φ, fun x hx y hy hEq => ?_⟩
  subst hEq
  simp only [List.mem_flatMap] at hx hy
  rcases hx with ⟨v, hv, hxv⟩
  rcases hy with ⟨e, he, hye⟩
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
  have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  generalize hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt at hpr
  have hye' : x ∈ emitRouteVerts (edgeData[i]'hi').2.2.1 rt := by
    simpa only [edgeData, hrt] using hye
  have hokv := hv_ok v hv
  rw [emitVertexTileVerts_eq_map] at hxv
  rcases hkr : chooseCore (decide (v < numVars))
    (vertexActSide edgeData (decide (v < numVars)) v)
    (vertexPolSide edgeData (decide (v < numVars)) v) with ⟨kv, rv⟩
  dsimp only at hokv
  rw [hkr] at hxv hokv; dsimp only at hxv hokv
  rcases List.mem_map.mp hxv with ⟨p1, hp1, rfl⟩
  simp only [emitRouteVerts_eq_flatMap, List.mem_flatMap, List.mem_map] at hye'
  rcases hye' with ⟨t, ht, p2, hp2, hEq⟩
  obtain ⟨k, hk, rfl, hmi, hne⟩ :=
    route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht
  have hin1 := hokv.2.2.1 p1 hp1
  have hin2 := (routeTile_ok _ _ _ hne).2.1 p2 hp2
  have hcell_eq := (shiftCell_inj hin2 hin1 hEq).1
  dsimp only at hcell_eq
  have hmi' : rt[k + 1]'(by omega) ∈
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
    rw [hrt]; exact hmi
  exact (hdisj.2 i hi _ hmi').1 v hv hcell_eq

private theorem toUnitGrid_edges_ok (φ : CNF ℕ) :
    ∀ e ∈ (toUnitGrid φ).edges,
      e.1 ∈ (toUnitGrid φ).verts ∧ e.2 ∈ (toUnitGrid φ).verts ∧ intGridGraph.Adj e.1 e.2 := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  let inst := toConnectedPlanarThreeSAT φ
  let ψ := inst.formula
  let G := SAT.incidenceGraph ψ
  let d := inst.drawing
  let numVars := ψ.distinctVars.length
  let edgeData := compiledEdges φ
  have hv_ok := compiled_vertexTile_ok φ
  have htriple_info := fun (i : ℕ) (hi : i < G.edges.length)
      (t : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ))
      (ht : t ∈ ((edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.zip
        (edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.tail).zip
        (edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.tail.tail) =>
    let hpr := compiledRoute_props φ i hi
    route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht
  have hedges_ok : ∀ e ∈ (toUnitGrid φ).edges,
      e.1 ∈ (toUnitGrid φ).verts ∧ e.2 ∈ (toUnitGrid φ).verts ∧ intGridGraph.Adj e.1 e.2 := by
    intro e he
    rw [toUnitGrid_edges_eq] at he; rw [toUnitGrid_verts_eq]
    simp only [List.mem_append, List.mem_flatMap] at he
    rcases he with (⟨v, hv, hev⟩ | ⟨ed, hed, her⟩) | ⟨ed, hed, hes⟩
    · rcases List.mem_map.mp hev with ⟨e0, he0, rfl⟩
      have hok := (hv_ok v hv).2.2.2.1 e0 he0
      refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨e0.1, hok.2.1,
        rfl⟩⟩),
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨e0.2, hok.2.2,
          rfl⟩⟩),
        (adj_shiftCell _).mpr ((isUnitStep_eq_true_iff _ _).mp hok.1)⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
      have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
      simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap, List.mem_map] at her
      rcases her with ⟨t, ht, e0, he0, rfl⟩
      obtain ⟨k, hk, rfl, _, hne⟩ := htriple_info i hi t ht
      have hok := (routeTile_ok _ _ _ hne).2.2.1 e0 he0
      refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi',
          List.mem_flatMap.mpr ⟨_, ht, List.mem_map.mpr ⟨e0.1, hok.2.1, rfl⟩⟩⟩),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi',
          List.mem_flatMap.mpr ⟨_, ht, List.mem_map.mpr ⟨e0.2, hok.2.2, rfl⟩⟩⟩),
        (adj_shiftCell _).mpr ((isUnitStep_eq_true_iff _ _).mp hok.1)⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
      have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
      have hpr := compiledRoute_props φ i hi
      dsimp only at hpr
      generalize hrt_def :
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt at hpr
      set ed := edgeData[i]'hi'
      have hed_rt : ed.2.2.2 = rt := hrt_def
      rw [hed_rt] at hes
      simp only [emitRouteSeams_eq_flatMap, List.mem_flatMap] at hes
      rcases hes with ⟨⟨p, q⟩, hpq, hseam⟩
      obtain ⟨k, hk1, hp_eq', hq_eq'⟩ := mem_zip_tail_elim hpq
      have hp_eq : p = rt[k]'(by omega) := hp_eq'.symm
      have hq_eq : q = rt[k + 1]'hk1 := hq_eq'.symm
      have hadj_pq : intGridGraph.Adj p q := hpr.2.2.2.2.2.2.2.2.2.2.1 (p, q) hpq
      have hq_add : q = ptAdd p (dirVec (unitStepDir p q)) := ptAdd_unitStepDir hadj_pq
      have hadj_e : intGridGraph.Adj e.1 e.2 :=
        (isUnitStep_eq_true_iff _ _).mp (seamEdges_unitStep p (unitStepDir p q) ed.2.2.1 hseam)
      rw [seamEdges_eq_map] at hseam
      rcases List.mem_map.mp hseam with ⟨y, hy, rfl⟩
      rw [← hq_add]
      have he1_mem : shiftCell p (rotCell (unitStepDir p q) (23, y)) ∈
          G.vertices.flatMap (emitVertexTileVerts G d edgeData numVars) ++
          edgeData.flatMap (fun e => emitRouteVerts e.2.2.1 e.2.2.2) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hu_lt : ed.1.1 < numVars := hpr.2.1
          have hu_mem : ed.1.1 ∈ G.vertices :=
            (hd.endpointsDeclared _ (hpr.1 ▸ List.getElem_mem hi)).1
          have hp_pos : p = Graph.drawingPosition G d ed.1.1 := by
            have hhd := hpr.2.2.2.2.2.2.2.2.1
            have hne : rt ≠ [] := by intro h; rw [h] at hhd; simp at hhd
            rw [List.head?_eq_some_head hne, List.head_eq_getElem hne] at hhd
            exact hp_eq.trans (Option.some.inj hhd)
          have hside_ed : edgeAtSide (decide (ed.1.1 < numVars)) ed.1.1 (unitStepDir p q) ed =
            true := by
            rw [decide_eq_true hu_lt]
            rcases hed_split : ed with ⟨⟨eu, ec⟩, ⟨epol, einT, ert⟩⟩
            have hert : ert = rt := by
              have h0 := congrArg (fun x => x.2.2.2) hed_split
              dsimp only at h0; exact h0.symm.trans hed_rt
            subst hert
            rw [edgeAtSide_true_iff]; dsimp only
            have hlen : 2 ≤ ert.length := hpr.2.2.2.2.2.2.2.1
            refine ⟨⟨rfl, hlen⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
              ← hp_eq, ← hq_eq]
          have hact_s : vertexActSide edgeData (decide (ed.1.1 < numVars))
              ed.1.1 (unitStepDir p q) =
              true := List.any_eq_true.mpr ⟨ed, List.getElem_mem hi', hside_ed⟩
          have htr_s : ed.2.2.1 = true →
              vertexTreeSide edgeData (decide (ed.1.1 < numVars)) ed.1.1 (unitStepDir p q) = true :=
            fun ht => List.any_eq_true.mpr ⟨ed, List.getElem_mem hi', by simp [hside_ed, ht]⟩
          have hport_in : (23, y) ∈ sideBandVerts true true
              (vertexTreeSide edgeData (decide (ed.1.1 < numVars)) ed.1.1 (unitStepDir p q)) := by
            have hbp : (23, y) ∈ sideBorderPorts true true
                (vertexTreeSide edgeData (decide (ed.1.1 < numVars)) ed.1.1 (unitStepDir p q)) := by
              cases hT : ed.2.2.1
              · rw [hT] at hy
                have hbp0 := List.contains_iff_mem.mp
                  (List.all_eq_true.mp (routeLanes_mem_sideBorderPorts_var false) y hy)
                simp only [sideBorderPorts_eq_append, ↓reduceIte, List.mem_append] at hbp0 ⊢
                exact Or.inr (by simpa [sideBorderPorts_eq_append] using hbp0)
              · rw [hT] at hy
                rw [htr_s hT]
                exact List.contains_iff_mem.mp
                  (List.all_eq_true.mp (routeLanes_mem_sideBorderPorts_var true) y hy)
            exact List.contains_iff_mem.mp (List.all_eq_true.mp
              (sideBorderPorts_sub_sideBandVerts true true _ (fun _ => rfl)) (23, y) hbp)
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨ed.1.1, hu_mem, ?_⟩
          rw [emitVertexTileVerts_eq_map]
          have hb_u := vertexActSide_bounds φ hu_mem; dsimp only at hb_u
          have hcc_u := chooseCore_ok (decide (ed.1.1 < numVars))
            (vertexActSide edgeData (decide (ed.1.1 < numVars)) ed.1.1)
            (vertexPolSide edgeData (decide (ed.1.1 < numVars)) ed.1.1) hb_u.1 hb_u.2.1
          rcases hkr_u : chooseCore (decide (ed.1.1 < numVars))
            (vertexActSide edgeData (decide (ed.1.1 < numVars)) ed.1.1)
            (vertexPolSide edgeData (decide (ed.1.1 < numVars)) ed.1.1) with ⟨ku, ru⟩
          rw [hkr_u] at hcc_u
          dsimp only at hcc_u ⊢
          rw [← hp_pos]
          refine List.mem_map.mpr ⟨rotCell (unitStepDir p q) (23, y), ?_, rfl⟩
          rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append]
          rw [hcc_u.1, decide_eq_true hu_lt]
          rw [decide_eq_true hu_lt] at hact_s hport_in
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨unitStepDir p q, by generalize unitStepDir p q = d0; fin_cases d0 <;> decide,
              List.mem_map.mpr ⟨(23, y), by rwa [hact_s], rfl⟩⟩))
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have ht_mem : ((rt[k - 1]'(by omega), p), q) ∈ (rt.zip rt.tail).zip rt.tail.tail := by
            have hidx : k - 1 < ((rt.zip rt.tail).zip rt.tail.tail).length := by
              simp only [List.length_zip, List.length_tail]; omega
            have h1 : k - 1 + 1 = k := by omega
            have hg : ((rt.zip rt.tail).zip rt.tail.tail)[k - 1]'hidx =
                ((rt[k - 1]'(by omega), p), q) := by
              simp only [List.getElem_zip, List.getElem_tail, hp_eq, hq_eq, h1]
            rw [← hg]; exact List.getElem_mem hidx
          obtain ⟨k', hk', hteq, _, hne⟩ :=
            route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht_mem
          have hne_pq : unitStepDir p (rt[k - 1]'(by omega)) ≠ unitStepDir p q := by
            obtain ⟨h1, h2⟩ := Prod.mk.inj hteq
            obtain ⟨h11, h12⟩ := Prod.mk.inj h1
            rw [h11, h12, h2]; exact hne
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨ed, List.getElem_mem hi', ?_⟩
          rw [hed_rt]
          refine List.mem_flatMap.mpr ⟨_, ht_mem, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
          exact routeBorderPorts_sub_routeTileVerts _ _ _ hne_pq _
            (List.mem_flatMap.mpr ⟨y, hy, by simp⟩)
      have he2_mem : shiftCell q (rotCell (unitStepDir p q) (0, y)) ∈
          G.vertices.flatMap (emitVertexTileVerts G d edgeData numVars) ++
          edgeData.flatMap (fun e => emitRouteVerts e.2.2.1 e.2.2.2) := by
        by_cases hkL : k + 1 = rt.length - 1
        · have hc_ge : numVars ≤ ed.1.2 := hpr.2.2.1
          have hc_not : ¬ ed.1.2 < numVars := by omega
          have hc_mem : ed.1.2 ∈ G.vertices :=
            (hd.endpointsDeclared _ (hpr.1 ▸ List.getElem_mem hi)).2
          have hq_pos : q = Graph.drawingPosition G d ed.1.2 := by
            have hlast := hpr.2.2.2.2.2.2.2.2.2.1
            have hne : rt ≠ [] := by intro h; rw [h] at hlast; simp at hlast
            rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hlast
            have hq' : q = rt[rt.length - 1]'(by omega) := by
              rw [hq_eq]; congr 1
            exact hq'.trans (Option.some.inj hlast)
          set sC := oppSide (unitStepDir p q)
          have hsC_eq : sC = unitStepDir q p := (unitStepDir_symm hadj_pq).symm
          have hside_ed : edgeAtSide (decide (ed.1.2 < numVars)) ed.1.2 sC ed = true := by
            rw [decide_eq_false hc_not]
            rcases hed_split : ed with ⟨⟨eu, ec⟩, ⟨epol, einT, ert⟩⟩
            have hert : ert = rt := by
              have h0 := congrArg (fun x => x.2.2.2) hed_split
              dsimp only at h0; exact h0.symm.trans hed_rt
            rw [hert]
            rw [edgeAtSide_false_iff]; dsimp only
            have hlen : 2 ≤ rt.length := hpr.2.2.2.2.2.2.2.1
            refine ⟨⟨rfl, hlen⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), hsC_eq]
            have h1 : rt[rt.length - 1]'(by omega) = q := by
              have hidx : rt.length - 1 = k + 1 := hkL.symm
              simp only [hidx]; exact hq_eq'
            have h2 : rt[rt.length - 2]'(by omega) = p := by
              have hidx : rt.length - 2 = k := by clear * - hkL hk1; omega
              simp only [hidx]; exact hp_eq'
            rw [h1, h2]
          have hact_s : vertexActSide edgeData (decide (ed.1.2 < numVars)) ed.1.2 sC = true :=
            List.any_eq_true.mpr ⟨ed, List.getElem_mem hi', hside_ed⟩
          have htr_s : ed.2.2.1 = true →
              vertexTreeSide edgeData (decide (ed.1.2 < numVars)) ed.1.2 sC = true :=
            fun ht => List.any_eq_true.mpr ⟨ed, List.getElem_mem hi', by simp [hside_ed, ht]⟩
          have hport_in : (23, 23 - y) ∈ sideBandVerts false true
              (vertexTreeSide edgeData (decide (ed.1.2 < numVars)) ed.1.2 sC) := by
            have hbp : (23, 23 - y) ∈ sideBorderPorts false true
                (vertexTreeSide edgeData (decide (ed.1.2 < numVars)) ed.1.2 sC) := by
              cases hT : ed.2.2.1
              · rw [hT] at hy
                have hbp0 := List.contains_iff_mem.mp
                  (List.all_eq_true.mp (routeLanes_mem_sideBorderPorts_clause false) y hy)
                simp only [sideBorderPorts_eq_append, Bool.false_eq_true, ↓reduceIte,
                  List.mem_append] at hbp0 ⊢
                exact Or.inr (by simpa [sideBorderPorts_eq_append] using hbp0)
              · rw [hT] at hy
                rw [htr_s hT]
                exact List.contains_iff_mem.mp
                  (List.all_eq_true.mp (routeLanes_mem_sideBorderPorts_clause true) y hy)
            exact List.contains_iff_mem.mp (List.all_eq_true.mp
              (sideBorderPorts_sub_sideBandVerts false true _ (fun _ => rfl)) (23, 23 - y) hbp)
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨ed.1.2, hc_mem, ?_⟩
          rw [emitVertexTileVerts_eq_map]
          have hb_c := vertexActSide_bounds φ hc_mem; dsimp only at hb_c
          have hcc_c := chooseCore_ok (decide (ed.1.2 < numVars))
            (vertexActSide edgeData (decide (ed.1.2 < numVars)) ed.1.2)
            (vertexPolSide edgeData (decide (ed.1.2 < numVars)) ed.1.2) hb_c.1 hb_c.2.1
          rcases hkr_c : chooseCore (decide (ed.1.2 < numVars))
            (vertexActSide edgeData (decide (ed.1.2 < numVars)) ed.1.2)
            (vertexPolSide edgeData (decide (ed.1.2 < numVars)) ed.1.2) with ⟨kc, rc⟩
          rw [hkr_c] at hcc_c
          dsimp only at hcc_c ⊢
          rw [← hq_pos, rotCell_opp_port]
          refine List.mem_map.mpr ⟨rotCell sC (23, 23 - y), ?_, rfl⟩
          rw [vertexTileVerts_eq_append, vertexOuterVerts_eq_append]
          rw [hcc_c.1, decide_eq_false hc_not]
          rw [decide_eq_false hc_not] at hact_s hport_in
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨sC, by generalize sC = d0; fin_cases d0 <;> decide,
              List.mem_map.mpr ⟨(23, 23 - y), by rwa [hact_s], rfl⟩⟩))
        · have hk2 : k + 2 < rt.length := by omega
          have ht_mem : ((p, q), rt[k + 2]'hk2) ∈ (rt.zip rt.tail).zip rt.tail.tail := by
            have hidx : k < ((rt.zip rt.tail).zip rt.tail.tail).length := by
              simp only [List.length_zip, List.length_tail]; omega
            have hg : ((rt.zip rt.tail).zip rt.tail.tail)[k]'hidx = ((p, q), rt[k + 2]'hk2) := by
              simp only [List.getElem_zip, List.getElem_tail, hp_eq, hq_eq]
            rw [← hg]; exact List.getElem_mem hidx
          obtain ⟨k', hk', hteq, _, hne⟩ :=
            route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht_mem
          have hne_qp : unitStepDir q p ≠ unitStepDir q (rt[k + 2]'hk2) := by
            obtain ⟨h1, h2⟩ := Prod.mk.inj hteq
            obtain ⟨h11, h12⟩ := Prod.mk.inj h1
            rw [h11, h12, h2]; exact hne
          have hopp : oppSide (unitStepDir q p) = unitStepDir p q := by
            rw [unitStepDir_symm hadj_pq]; generalize unitStepDir p q = d0; fin_cases d0 <;> decide
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨ed, List.getElem_mem hi', ?_⟩
          rw [hed_rt]
          refine List.mem_flatMap.mpr ⟨_, ht_mem, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
          rw [← hopp]
          exact routeBorderPorts_sub_routeTileVerts _ _ _ hne_qp _
            (List.mem_flatMap.mpr ⟨y, hy, by simp⟩)
      dsimp only at hadj_e ⊢
      rw [← hq_add] at hadj_e
      exact ⟨he1_mem, he2_mem, hadj_e⟩
  exact hedges_ok

private theorem toUnitGrid_deg_le3 (φ : CNF ℕ) :
    ∀ u ∈ (toUnitGrid φ).verts,
      ((toUnitGrid φ).verts.filter fun w =>
        decide ((u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)).length ≤ 3 := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  have hdisj := compiled_cells_disjoint φ
  dsimp only at hdisj
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  set numVars := ψ.distinctVars.length
  set edgeData := compiledEdges φ
  have hv_ok := compiled_vertexTile_ok φ
  have htriple_info := fun (i : ℕ) (hi : i < G.edges.length)
      (t : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ))
      (ht : t ∈ ((edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.zip
        (edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.tail).zip
        (edgeData[i]'(by rwa [compiledEdges_length])).2.2.2.tail.tail) =>
    let hpr := compiledRoute_props φ i hi
    route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht
  have hverts_nd := toUnitGrid_verts_nodup φ
  have hedges_ok := toUnitGrid_edges_ok φ
  have hdeg_le3 : ∀ u ∈ (toUnitGrid φ).verts,
      ((toUnitGrid φ).verts.filter fun w =>
        decide ((u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)).length ≤ 3 := by
    intro u hu
    have hfilt_le_localDeg :
        ((toUnitGrid φ).verts.filter fun w =>
          decide ((u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)).length ≤
        localDeg (toUnitGrid φ).edges u := by
      have hsub : ∀ w ∈ (toUnitGrid φ).verts.filter (fun w =>
            decide ((u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)),
          w ∈ (([0, 1, 2, 3] : List (Fin 4)).filter fun dir =>
            hasUndirEdge (toUnitGrid φ).edges u (ptAdd u (dirVec dir))).map
              (fun dir => ptAdd u (dirVec dir)) := by
        intro w hw
        rw [List.mem_filter, decide_eq_true_eq] at hw
        have hadj : intGridGraph.Adj u w := by
          rcases hw.2 with h1 | h2
          · exact (hedges_ok _ h1).2.2
          · exact intGridGraph.symm.symm _ _ (hedges_ok _ h2).2.2
        refine List.mem_map.mpr ⟨unitStepDir u w, List.mem_filter.mpr
          ⟨by generalize unitStepDir u w = dir; fin_cases dir <;> decide, ?_⟩,
          (ptAdd_unitStepDir hadj).symm⟩
        rw [← ptAdd_unitStepDir hadj]
        rw [hasUndirEdge_eq_true_iff]
        exact hw.2
      have hnd_f : ((toUnitGrid φ).verts.filter fun w =>
          decide ((u, w) ∈ (toUnitGrid φ).edges ∨ (w, u) ∈ (toUnitGrid φ).edges)).Nodup :=
        hverts_nd.filter _
      have h1 := (List.toFinset_card_of_nodup hnd_f).symm.le
      have h2 := Finset.card_le_card fun w hw =>
        List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
      have h3 := List.toFinset_card_le
        ((([0, 1, 2, 3] : List (Fin 4)).filter fun dir =>
          hasUndirEdge (toUnitGrid φ).edges u (ptAdd u (dirVec dir))).map
            (fun dir => ptAdd u (dirVec dir)))
      rw [List.length_map] at h3
      exact h1.trans (h2.trans h3)
    -- Any intra-cell edge incident to `shiftCell c p` (`inCell p = true`) with neighbor `shiftCell
    -- c q`
    -- (`inCell q = true`) must come from cell `c`'s own edge list.
    have hseams_cross : ∀ e ∈ edgeData.flatMap (fun ed => emitRouteSeams ed.2.2.1 ed.2.2.2),
        ∀ c p1 p2, inCell p1 = true → inCell p2 = true →
          (e = (shiftCell c p1, shiftCell c p2) ∨ e = (shiftCell c p2, shiftCell c p1)) →
          False := by
      intro e he c p1 p2 hp1 hp2 hEq
      simp only [List.mem_flatMap, emitRouteSeams_eq_flatMap] at he
      rcases he with ⟨ed, _, ⟨c0, c1⟩, _, hseam⟩
      rw [seamEdges_eq_map] at hseam
      rcases List.mem_map.mp hseam with ⟨y, hy, rfl⟩
      have hin23 : inCell (rotCell (unitStepDir c0 c1) (23, y)) = true := by
        rw [inCell_rotCell]
        have hyb : 0 ≤ y ∧ y ≤ 23 := by
          cases hT : ed.2.2.1 <;> simp [hT] at hy <;> omega
        rw [inCell_eq_true_iff]; omega
      have hin0 : inCell (rotCell (unitStepDir c0 c1) (0, y)) = true := by
        rw [inCell_rotCell]
        have hyb : 0 ≤ y ∧ y ≤ 23 := by
          cases hT : ed.2.2.1 <;> simp [hT] at hy <;> omega
        rw [inCell_eq_true_iff]; omega
      have hne_cell : c0 ≠ ptAdd c0 (dirVec (unitStepDir c0 c1)) := by
        simp only [ptAdd_eq]
        generalize unitStepDir c0 c1 = dir
        have hdir : dir = 0 ∨ dir = 1 ∨ dir = 2 ∨ dir = 3 := by fin_cases dir <;> decide
        rcases hdir with rfl | rfl | rfl | rfl <;>
          (simp only [dirVec_zero, dirVec_one, dirVec_two, dirVec_three]
           intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
           dsimp only at h1 h2; omega)
      rcases hEq with h1 | h2
      · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
        exact hne_cell ((shiftCell_inj hin23 hp1 h1a).1.trans (shiftCell_inj hin0 hp2 h1b).1.symm)
      · obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
        exact hne_cell ((shiftCell_inj hin23 hp2 h2a).1.trans (shiftCell_inj hin0 hp1 h2b).1.symm)
    have hcell_bound : ∀ (c p : ℤ × ℤ) (ownEs : List ((ℤ × ℤ) × (ℤ × ℤ))),
        u = shiftCell c p → inCell p = true →
        localDeg ownEs p + (if onCellBorder p then 1 else 0) ≤ 3 →
        (([0, 1, 2, 3] : List (Fin 4)).filter fun dir => !inCell (ptAdd p (dirVec dir))).length ≤
          (if onCellBorder p then 1 else 0) →
        (∀ q, inCell q = true → hasUndirEdge (toUnitGrid φ).edges (shiftCell c p) (shiftCell c q) =
          true → hasUndirEdge ownEs p q = true) →
        localDeg (toUnitGrid φ).edges u ≤ 3 := by
      intro c p ownEs hu_eq hp_in hown_le hborder_le hsame
      subst hu_eq
      simp only [localDeg_eq_filter_length]
      have hsplit : ∀ (l : List (Fin 4)) (f g : Fin 4 → Bool),
          (l.filter f).length ≤ (l.filter fun x => f x && g x).length +
            (l.filter fun x => !g x).length := by
        intro l f g
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases f a <;> cases g a <;> simp <;> omega
      have hsp := hsplit [0, 1, 2, 3]
        (fun dir => hasUndirEdge (toUnitGrid φ).edges (shiftCell c p)
          (ptAdd (shiftCell c p) (dirVec dir)))
        (fun dir => inCell (ptAdd p (dirVec dir)))
      have h1_le : (([0, 1, 2, 3] : List (Fin 4)).filter fun dir =>
          hasUndirEdge (toUnitGrid φ).edges (shiftCell c p) (ptAdd (shiftCell c p) (dirVec dir)) &&
          inCell (ptAdd p (dirVec dir))).length ≤ localDeg ownEs p := by
        simp only [localDeg_eq_filter_length]
        have hle : ∀ (l : List (Fin 4)) (a b : Fin 4 → Bool),
            (∀ x ∈ l, a x = true → b x = true) → (l.filter a).length ≤ (l.filter b).length := by
          intro l a b hab
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filter_cons]
            have ih' := ih fun y hy => hab y (List.mem_cons_of_mem _ hy)
            cases ha : a x
            · cases b x <;> simp <;> omega
            · have hb := hab x List.mem_cons_self ha; simp [hb]; omega
        refine hle _ _ _ fun dir _ hcond => ?_
        simp only [Bool.and_eq_true, shiftCell_ptAdd_dirVec] at hcond
        exact hsame (ptAdd p (dirVec dir)) hcond.2 hcond.1
      omega
    have hu' := hu
    rw [toUnitGrid_verts_eq] at hu'
    rcases List.mem_append.mp hu' with hv_mem | hr_mem
    · simp only [List.mem_flatMap] at hv_mem
      rcases hv_mem with ⟨v, hv, hxv⟩
      have hok := hv_ok v hv
      set isVar := decide (v < numVars)
      set act := vertexActSide edgeData isVar v
      set tr := vertexTreeSide edgeData isVar v
      set pol := vertexPolSide edgeData isVar v
      rcases hkr : chooseCore isVar act pol with ⟨kv, rv⟩
      dsimp only at hok; rw [hkr] at hok; dsimp only at hok
      rw [emitVertexTileVerts_eq_map] at hxv; rw [hkr] at hxv; dsimp only at hxv
      rcases List.mem_map.mp hxv with ⟨p, hp, rfl⟩
      refine hfilt_le_localDeg.trans (hcell_bound (Graph.drawingPosition G d v) p
        (vertexTileEdges kv rv act tr) rfl (hok.2.2.1 p hp) (hok.2.2.2.2.1 p hp)
        (hok.2.2.2.2.2 p hp) fun q hq hedge => ?_)
      rw [hasUndirEdge_eq_true_iff] at hedge ⊢
      have hunf : ∀ e, e ∈ (toUnitGrid φ).edges →
          (e = (shiftCell (Graph.drawingPosition G d v) p,
                shiftCell (Graph.drawingPosition G d v) q) ∨
           e = (shiftCell (Graph.drawingPosition G d v) q,
                shiftCell (Graph.drawingPosition G d v) p)) →
          (p, q) ∈ vertexTileEdges kv rv act tr ∨
            (q, p) ∈ vertexTileEdges kv rv act tr := by
        intro e he hEq
        rw [toUnitGrid_edges_eq] at he
        simp only [List.mem_append, List.mem_flatMap] at he
        rcases he with (⟨v', hv', hev'⟩ | ⟨ed, hed, her⟩) | ⟨ed, hed, hes⟩
        · rw [emitVertexTileEdges_eq_map] at hev'
          rcases hkr' : chooseCore (decide (v' < numVars))
            (vertexActSide edgeData (decide (v' < numVars)) v')
            (vertexPolSide edgeData (decide (v' < numVars)) v') with ⟨k', r'⟩
          rw [hkr'] at hev'; dsimp only at hev'
          rcases List.mem_map.mp hev' with ⟨⟨a0, b0⟩, he0, rfl⟩
          have hok_v' := hv_ok v' hv'
          dsimp only at hok_v'; rw [hkr'] at hok_v'
          have hok' := hok_v'.2.2.2.1 (a0, b0) he0
          have hin0 := hok_v'.2.2.1 a0 hok'.2.1
          have hv_eq : v' = v := by
            rcases hEq with h1 | h2
            · have hpos := (shiftCell_inj hin0 (hok.2.2.1 p hp) (Prod.mk.inj h1).1).1
              exact Graph.OrthogonalDrawing.drawingPosition_injOn hd hv' hv hpos
            · have hpos := (shiftCell_inj hin0 hq (Prod.mk.inj h2).1).1
              exact Graph.OrthogonalDrawing.drawingPosition_injOn hd hv' hv hpos
          subst hv_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hkr'.symm.trans hkr)
          rcases hEq with h1 | h2
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h1
            have hp1 := shiftCell_right_inj _ ha
            have hq1 := shiftCell_right_inj _ hb
            left; rwa [← hp1, ← hq1]
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
            have hq1 := shiftCell_right_inj _ ha
            have hp1 := shiftCell_right_inj _ hb
            right; rwa [← hp1, ← hq1]
        · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
          have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
          simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap, List.mem_map] at her
          rcases her with ⟨t, ht, e0, he0, rfl⟩
          obtain ⟨k, hk, rfl, hmi, hne⟩ := htriple_info i hi t ht
          have hok' := (routeTile_ok _ _ _ hne).2.2.1 e0 he0
          have hin0 := (routeTile_ok _ _ _ hne).2.1 e0.1 hok'.2.1
          exfalso
          rcases hEq with h1 | h2
          · exact (hdisj.2 i hi _ hmi).1 v hv
              (shiftCell_inj hin0 (hok.2.2.1 p hp) (Prod.mk.inj h1).1).1
          · exact (hdisj.2 i hi _ hmi).1 v hv
              (shiftCell_inj hin0 hq (Prod.mk.inj h2).1).1
        · exact False.elim (hseams_cross e (List.mem_flatMap.mpr ⟨ed, hed, hes⟩)
            _ p q (hok.2.2.1 p hp) hq hEq)
      rcases hedge with h1 | h2
      · exact hunf _ h1 (Or.inl rfl)
      · exact hunf _ h2 (Or.inr rfl)
    · simp only [List.mem_flatMap] at hr_mem
      rcases hr_mem with ⟨ed, hed, hxe⟩
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hed
      have hi : i < G.edges.length := by rwa [compiledEdges_length] at hi'
      have hpr := compiledRoute_props φ i hi; dsimp only at hpr
      generalize hrt_def :
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt at hpr
      have hxe' : u ∈ emitRouteVerts (edgeData[i]'hi').2.2.1 rt := by
        simpa only [edgeData, hrt_def] using hxe
      simp only [emitRouteVerts_eq_flatMap, List.mem_flatMap, List.mem_map] at hxe'
      rcases hxe' with ⟨t, ht, p, hp, rfl⟩
      obtain ⟨k, hk, rfl, hmi, hne⟩ :=
        route_triple_info hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 ht
      set sIn := unitStepDir (rt[k + 1]'(by omega)) (rt[k]'(by omega))
      set sOut := unitStepDir (rt[k + 1]'(by omega)) (rt[k + 2]'hk)
      set inT := (edgeData[i]'hi').2.2.1
      have hrok := routeTile_ok sIn sOut inT hne
      have hdeg_r : localDeg (routeTileEdges sIn sOut inT) p + (if onCellBorder p then 1 else 0) ≤
        3 := by
        have hd1 := hrok.2.2.2.2.1 p hp
        have hbp := hrok.2.2.2.1 p hp
        rw [hbp]; rw [hd1]; split_ifs <;> omega
      have hnc_r := decide_eq_true_eq.mp
        (List.all_eq_true.mp (routeTile_noCorner sIn sOut inT hne) p hp)
      refine hfilt_le_localDeg.trans (hcell_bound (rt[k + 1]'(by omega)) p
        (routeTileEdges sIn sOut inT) rfl (hrok.2.1 p hp) hdeg_r hnc_r fun q hq hedge => ?_)
      rw [hasUndirEdge_eq_true_iff] at hedge ⊢
      have hunf : ∀ e, e ∈ (toUnitGrid φ).edges →
          (e = (shiftCell (rt[k + 1]'(by omega)) p, shiftCell (rt[k + 1]'(by omega)) q) ∨
           e = (shiftCell (rt[k + 1]'(by omega)) q, shiftCell (rt[k + 1]'(by omega)) p)) →
          (p, q) ∈ routeTileEdges sIn sOut inT ∨ (q, p) ∈ routeTileEdges sIn sOut inT := by
        intro e he hEq
        rw [toUnitGrid_edges_eq] at he
        simp only [List.mem_append, List.mem_flatMap] at he
        rcases he with (⟨v', hv', hev'⟩ | ⟨ed', hed', her'⟩) | ⟨ed', hed', hes'⟩
        · rw [emitVertexTileEdges_eq_map] at hev'
          rcases hkr' : chooseCore (decide (v' < numVars))
            (vertexActSide edgeData (decide (v' < numVars)) v')
            (vertexPolSide edgeData (decide (v' < numVars)) v') with ⟨k', r'⟩
          rw [hkr'] at hev'; dsimp only at hev'
          rcases List.mem_map.mp hev' with ⟨e0, he0, rfl⟩
          have hok' := hv_ok v' hv'; dsimp only at hok'
          rw [hkr'] at hok'
          have hok0 := hok'.2.2.2.1 e0 he0
          have hin0 := hok'.2.2.1 e0.1 hok0.2.1
          have hmi' : rt[k + 1]'(by omega) ∈
              ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
            rw [hrt_def]; exact hmi
          exfalso
          rcases hEq with h1 | h2
          · exact (hdisj.2 i hi _ hmi').1 v' hv'
              (shiftCell_inj hin0 (hrok.2.1 p hp) (Prod.mk.inj h1).1).1.symm
          · exact (hdisj.2 i hi _ hmi').1 v' hv'
              (shiftCell_inj hin0 hq (Prod.mk.inj h2).1).1.symm
        · obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hed'
          have hj : j < G.edges.length := by rwa [compiledEdges_length] at hj'
          have hprj := compiledRoute_props φ j hj; dsimp only at hprj
          generalize hrtj_def :
              ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2 = rtj at hprj
          have her'' : e ∈ emitRouteEdges (edgeData[j]'hj').2.2.1 rtj := by
            simpa only [edgeData, hrtj_def] using her'
          simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap, List.mem_map] at her''
          rcases her'' with ⟨t', ht', e0, he0, rfl⟩
          obtain ⟨k', hk', rfl, hmj, hne'⟩ :=
            route_triple_info hprj.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.2.2.2.1 ht'
          have hok' := (routeTile_ok _ _ _ hne').2.2.1 e0 he0
          have hin0 := (routeTile_ok _ _ _ hne').2.1 e0.1 hok'.2.1
          have hcell_eq : rtj[k' + 1]'(by omega) = rt[k + 1]'(by omega) := by
            rcases hEq with h1 | h2
            · exact (shiftCell_inj hin0 (hrok.2.1 p hp) (Prod.mk.inj h1).1).1
            · exact (shiftCell_inj hin0 hq (Prod.mk.inj h2).1).1
          have hij : i = j := by
            by_contra hne_ij
            have hmi' : rt[k + 1]'(by omega) ∈
                ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
              rw [hrt_def]; exact hmi
            have hmj' : rt[k + 1]'(by omega) ∈
                ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2.tail.dropLast := by
              rw [hrtj_def, ← hcell_eq]; exact hmj
            exact (hdisj.2 i hi _ hmi').2 j hj hne_ij hmj'
          subst hij
          have hrt_eq : rtj = rt := by
            have hget_irrel : ∀ (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
                (h1 h2 : n < l.length), (l[n]'h1).2.2.2 = (l[n]'h2).2.2.2 := fun _ _ _ _ => rfl
            exact hrtj_def.symm.trans ((hget_irrel (compiledEdges φ) i _ _).trans hrt_def)
          subst hrt_eq
          have hk_eq : k' = k := by
            have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hpr.2.2.2.2.2.2.1
              (a₁ := ⟨k' + 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) hcell_eq)
            dsimp only at this
            omega
          subst hk_eq
          rcases hEq with h1 | h2
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h1
            have hp1 := shiftCell_right_inj _ ha
            have hq1 := shiftCell_right_inj _ hb
            left; rwa [← hp1, ← hq1]
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
            have hq1 := shiftCell_right_inj _ ha
            have hp1 := shiftCell_right_inj _ hb
            right; rwa [← hp1, ← hq1]
        · exact False.elim (hseams_cross e (List.mem_flatMap.mpr ⟨ed', hed', hes'⟩)
            _ p q (hrok.2.1 p hp) hq hEq)
      rcases hedge with h1 | h2
      · exact hunf _ h1 (Or.inl rfl)
      · exact hunf _ h2 (Or.inr rfl)
  exact hdeg_le3

/-- Every `toUnitGrid φ` is a well-formed max-degree-3 `UnitGridGraph` with at least `3`
vertices. -/
theorem toUnitGrid_wellFormed (φ : CNF ℕ) :
    (toUnitGrid φ).WellFormed ∧ 3 ≤ (toUnitGrid φ).verts.length := by
  have ⟨_, _, _, _, _, hge2, _⟩ := toConnectedPlanarThreeSAT_props φ
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  have hge3 : 3 ≤ (toUnitGrid φ).verts.length := by
    have hv0 : 0 ∈ G.vertices := by
      have hlen : G.vertices.length = ψ.distinctVars.length + ψ.length := by
        simp [G, SAT.incidenceGraph]
      simp only [G, SAT.incidenceGraph, List.mem_range]; omega
    have hsub : ∀ p ∈ ringVerts.map (shiftCell (Graph.drawingPosition G d 0)),
        p ∈ (toUnitGrid φ).verts := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨0, hv0, List.mem_map.mpr ⟨q, ?_, rfl⟩⟩
      exact List.mem_append_left _ (List.mem_append_left _ hq)
    have hnd_r : (ringVerts.map (shiftCell (Graph.drawingPosition G d 0))).Nodup :=
      nodup_map_shiftCell _ ringVerts_ok.1
    have hcard := (List.toFinset_card_of_nodup hnd_r).symm.le.trans
      ((Finset.card_le_card fun p hp => List.mem_toFinset.mpr
        (hsub p (List.mem_toFinset.mp hp))).trans (List.toFinset_card_le _))
    have h52 : 3 ≤ (ringVerts.map (shiftCell (Graph.drawingPosition G d 0))).length := by
      rw [List.length_map]; decide
    exact h52.trans hcard
  exact ⟨⟨toUnitGrid_verts_nodup φ, toUnitGrid_edges_ok φ, toUnitGrid_deg_le3 φ⟩, hge3⟩

end Papers.arxiv_2506_21281
