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

public import Papers.arxiv_2506_21281.GridHamForward
public import Papers.arxiv_2506_21281.GridHamBackCorridor
public import Papers.arxiv_2506_21281.GridHamIPS
public import Papers.arxiv_2506_21281.SnakeHardness
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Tactic.FinCases

/-!
# Backward Soundness and NP-Hardness of Snake on Grid Graphs (Theorem 3.7)

This module proves backward soundness `mem_of_toUnitGrid_mem` for the `ThreeSAT → UnitGridHamCycle`
compiler, combines it with `toUnitGrid_mem_of_mem`, `computableInPolyTime_toUnitGrid`,
`polyTimeReducible_UnitGridHamCycle_GridHamCycle`, and
`polyTimeReducible_GridHamCycle_GridSnake` to establish NP-hardness of both `GridHamCycle` and
`GridSnake` (Theorem 3.7 of the source paper) unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2506_21281.mem_of_toUnitGrid_mem`: backward soundness
  `toUnitGrid φ ∈ UnitGridHamCycle → φ ∈ ThreeSAT`.
* `Papers.arxiv_2506_21281.toUnitGrid_mem_UnitGridHamCycle_iff`: full reduction equivalence.
* `Papers.arxiv_2506_21281.polyTimeReducible_ThreeSAT_UnitGridHamCycle`:
  `ThreeSAT ≤ₚ UnitGridHamCycle`.
* `Papers.arxiv_2506_21281.GridHamCycle_npHard`: NP-hardness of Hamiltonian cycle on grid graphs
  (Itai–Papadimitriou–Szwarcfiter 1982).
* `Papers.arxiv_2506_21281.GridSnake_npHard`: Theorem 3.7 — NP-hardness of Snake on grid graphs.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Ring-Junction Blocking, Clause Satisfaction, Variable Consistency, and Backward
Soundness -/

private theorem outer_blocks_core (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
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
    (hkv_ne : kv ≠ .pureVar) {cs : Fin 4} (hcs : cs ∈ kv.canonSides) :
    let inst := toConnectedPlanarThreeSAT φ
    let posV := Graph.drawingPosition (SAT.incidenceGraph inst.formula) inst.drawing v
    let s := addRot rv cs
    let pt p := shiftCell posV (rotCell s p)
    let y0 : ℤ := if kv.isVar then 15 else 7
    let y1 : ℤ := if kv.isVar then 16 else 8
    hasCycleEdge L (pt (18, y0)) (pt (19, y0)) →
    hasCycleEdge L (pt (18, y1)) (pt (19, y1)) →
    ¬ hasCycleEdge L (pt (18, y0)) (pt (17, y0)) ∧
    ¬ hasCycleEdge L (pt (18, y1)) (pt (17, y1)) := by
  intro inst posV s pt y0 y1 ho0 ho1
  have hb := vertexActSide_bounds φ hv; dsimp only at hb
  set isVar := decide (v < inst.formula.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  set pol := vertexPolSide (compiledEdges φ) isVar v
  have hcc := chooseCore_ok isVar act pol hb.1 hb.2.1; rw [hkr] at hcc; dsimp only at hcc
  have hact_s : act s = true := by
    rw [(hcc.2.2 hkv_ne).1 s, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨cs, hcs, rfl⟩
  have hmemR : ∀ p ∈ ringVerts, shiftCell posV p ∈ L := fun p hp =>
    (hmem _).mpr (vTile_mem_verts φ hv hkr (List.mem_append_left _ (List.mem_append_left _ hp)))
  have hrm : ∀ q, q ∈ [(18, y0 - 1), (18, y0), (18, y1), (18, y1 + 1)] →
      pt q ∈ L ∧ inCell (rotCell s q) = true ∧ onCellBorder (rotCell s q) = false := by
    intro q hq
    have hq_r : q ∈ ringVerts ∧ inCell q = true ∧ onCellBorder q = false := by
      cases hk : kv.isVar <;>
        simp only [y0, y1, hk, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
          or_false] at hq <;>
        rcases hq with rfl | rfl | rfl | rfl <;> decide
    exact ⟨hmemR _ ((mem_ringVerts_rotCell s q).mpr hq_r.1),
      by rw [inCell_rotCell]; exact hq_r.2.1, by rw [onCellBorder_rotCell]; exact hq_r.2.2⟩
  have hsn := ring_junc_side_nbrs kv.isVar (tr s); dsimp only at hsn
  have hcn := core_ring_nbrs kv; dsimp only at hcn
  have hrot_cancel : ∀ p : ℤ × ℤ, rotCell (subRot 0 rv) (rotCell s p) = rotCell cs p := fun p => by
    rw [rotCell_add]; change rotCell (addRot (subRot 0 rv) (addRot rv cs)) p = rotCell cs p
    have : addRot (subRot 0 rv) (addRot rv cs) = cs := by fin_cases rv <;> fin_cases cs <;> decide
    rw [this]
  have hnbr : ∀ q, q ∈ [(18, y0 - 1), (18, y0), (18, y1), (18, y1 + 1)] →
      ∀ w, hasCycleEdge L (pt q) w →
        ∃ z, w = pt z ∧
          (hasUndirEdge (sideOuterEdges kv.isVar true (tr s)) q z = true ∨
            hasUndirEdge (coreEdges kv) (rotCell cs q) (rotCell cs z) = true) := by
    intro q hq w hw
    have hm := hrm q hq
    obtain ⟨q', rfl, he'⟩ := vTile_int_cycle_nbr φ hnd hL3 hstep hv hkr hm.2.1 hm.2.2 hw
    refine ⟨rotCell (subRot 0 s) q', by dsimp only [pt]; rw [rotCell_subRot_zero'], ?_⟩
    rcases hasUndirEdge_vertexTileEdges_elim kv rv act tr he' with ⟨s', hs'⟩ | hcore
    · by_cases hss : s' = s
      · subst hss
        rw [rotCell_subRot_zero, hact_s] at hs'; exact Or.inl hs'
      · exact False.elim (hsn.1 s s' (Ne.symm hss) (act s') (tr s') q hq _ hs')
    · right
      rw [hrot_cancel] at hcore
      have hq_rot : rotCell (subRot 0 rv) q' = rotCell cs (rotCell (subRot 0 s) q') := by
        rw [← hrot_cancel, rotCell_subRot_zero']
      rwa [← hq_rot]
  have h_y0m1 : hasCycleEdge L (pt (18, y0 - 1)) (pt (18, y0)) :=
    (cycle_deg2_both_edges hnd hL3 (hrm (18, y0 - 1) (by simp)).1 fun w hw => by
      obtain ⟨z, rfl, h1 | h2⟩ := hnbr (18, y0 - 1) (by simp) w hw
      · rcases hsn.2.1 z h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact False.elim (hcn.1 cs hcs _ h2)).2
  have h_y1p1 : hasCycleEdge L (pt (18, y1 + 1)) (pt (18, y1)) :=
    (cycle_deg2_both_edges hnd hL3 (hrm (18, y1 + 1) (by simp)).1 fun w hw => by
      obtain ⟨z, rfl, h1 | h2⟩ := hnbr (18, y1 + 1) (by simp) w hw
      · rcases hsn.2.2.1 z h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact False.elim (hcn.2.1 cs hcs _ h2)).2
  have hinj : Function.Injective pt := fun _ _ h => rotCell_inj s (shiftCell_right_inj posV h)
  constructor
  · have hiff := cycle_deg3_iff_not_third hnd hL3
      (a := pt (18, y0 - 1)) (b := pt (19, y0)) (c := pt (17, y0)) (hrm (18, y0) (by simp)).1
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y0, hk] at this)
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y0, hk] at this)
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y0, hk] at this)
      (fun w hw => by
        obtain ⟨z, rfl, h1 | h2⟩ := hnbr (18, y0) (by simp) w hw
        · rcases hsn.2.2.2.1 z h1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · right; right; rw [rotCell_inj cs (hcn.2.2.1 cs hcs _ h2)])
      (hasCycleEdge_symm h_y0m1)
    exact hiff.mp ho0
  · have hiff := cycle_deg3_iff_not_third hnd hL3
      (a := pt (18, y1 + 1)) (b := pt (19, y1)) (c := pt (17, y1)) (hrm (18, y1) (by simp)).1
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y1, hk] at this)
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y1, hk] at this)
      (fun h => by have := hinj h; cases hk : kv.isVar <;> simp [y1, hk] at this)
      (fun w hw => by
        obtain ⟨z, rfl, h1 | h2⟩ := hnbr (18, y1) (by simp) w hw
        · rcases hsn.2.2.2.2 z h1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · right; right; rw [rotCell_inj cs (hcn.2.2.2.1 cs hcs _ h2)])
      (hasCycleEdge_symm h_y1p1)
    exact hiff.mp ho1

private theorem core_cycle_nbr (φ : CNF ℕ) {L : List (ℤ × ℤ)}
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
    {p0 w : ℤ × ℤ} (hp0 : p0 ∈ coreVerts kv)
    (he : hasCycleEdge L (shiftCell (Graph.drawingPosition
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
      (toConnectedPlanarThreeSAT φ).drawing v) (rotCell rv p0)) w) :
    ∃ q0, w = shiftCell (Graph.drawingPosition
        (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v) (rotCell rv q0) ∧
      hasUndirEdge (coreEdges kv) p0 q0 = true := by
  have hbox : inCoreBox p0 = true := (core_ok kv).2.1 p0 hp0
  have hpin : inCell (rotCell rv p0) = true := by
    rw [inCell_rotCell]; exact inCell_of_inCoreBox hbox
  have hnb : onCellBorder (rotCell rv p0) = false := by
    rw [onCellBorder_rotCell]; exact onCellBorder_eq_false_of_inCoreBox hbox
  obtain ⟨q, rfl, hq⟩ := vTile_int_cycle_nbr φ hnd hL3 hstep hv hkr hpin hnb he
  rcases hasUndirEdge_vertexTileEdges_elim kv rv _ _ hq with ⟨s', hs'⟩ | hcore
  · exfalso
    have hc_out : ∀ (b1 b2 b3 : Bool), (sideOuterEdges b1 b2 b3).all
        (fun e => !inCoreBox e.1 && !inCoreBox e.2) = true := by decide
    rw [hasUndirEdge_eq_true_iff] at hs'
    have hnb_box : inCoreBox (rotCell (subRot 0 s') (rotCell rv p0)) = false := by
      rcases hs' with h1 | h2
      · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (hc_out _ _ _) _ h1)).1
        simp only [Bool.not_eq_true'] at this; exact this
      · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (hc_out _ _ _) _ h2)).2
        simp only [Bool.not_eq_true'] at this; exact this
    rw [inCoreBox_rotCell, inCoreBox_rotCell, hbox] at hnb_box; exact Bool.noConfusion hnb_box
  · rw [rotCell_subRot_zero] at hcore
    exact ⟨rotCell (subRot 0 rv) q, by rw [rotCell_subRot_zero'], hcore⟩

private theorem core_cut_zero_absurd (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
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
    (hkv_ne : kv ≠ .pureVar)
    (hblock : ∀ cs ∈ kv.canonSides,
      let posV := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
        (toConnectedPlanarThreeSAT φ).drawing v
      let s := addRot rv cs
      let y0 : ℤ := if kv.isVar then 15 else 7
      let y1 : ℤ := if kv.isVar then 16 else 8
      ¬ hasCycleEdge L (shiftCell posV (rotCell s (18, y0))) (shiftCell posV (rotCell s (17, y0))) ∧
      ¬ hasCycleEdge L (shiftCell posV (rotCell s (18, y1)))
          (shiftCell posV (rotCell s (17, y1)))) :
    False := by
  set posV := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
    (toConnectedPlanarThreeSAT φ).drawing v
  let f p := shiftCell posV (rotCell rv p)
  have hf_inj : Function.Injective f := fun _ _ h => rotCell_inj rv (shiftCell_right_inj posV h)
  let S := (coreVerts kv).map f
  have hne_cv : ∃ p0, p0 ∈ coreVerts kv := by
    cases kv with
    | pureVar => exact absurd rfl hkv_ne
    | c1 => exact ⟨(17, 7), by decide⟩
    | c2Adj => exact ⟨(17, 7), by decide⟩
    | c2Opp => exact ⟨(17, 7), by decide⟩
    | c3 => exact ⟨(17, 7), by decide⟩
    | vpmAdj => exact ⟨(17, 15), by decide⟩
    | vpmOpp => exact ⟨(17, 15), by decide⟩
    | vppm0 => exact ⟨(17, 15), by decide⟩
    | vppm1 => exact ⟨(17, 15), by decide⟩
    | vppm2 => exact ⟨(17, 15), by decide⟩
  rcases hne_cv with ⟨p0, hp0⟩
  have hp0_L : f p0 ∈ L := (hmem _).mpr (vTile_mem_verts φ hv hkr
    (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩)))
  have hr_L : shiftCell posV (18, 5) ∈ L := (hmem _).mpr (vTile_mem_verts φ hv hkr
    (List.mem_append_left _ (List.mem_append_left _ (by decide))))
  have hr_not_S : shiftCell posV (18, 5) ∉ S := by
    intro hm; rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
    have hbox := (core_ok kv).2.1 q hq
    have hq_eq : rotCell rv q = (18, 5) := shiftCell_right_inj posV hEq
    have hbox' : inCoreBox (18, 5) = true := by rw [← hq_eq, inCoreBox_rotCell]; exact hbox
    exact Bool.noConfusion (hbox'.symm.trans (by decide : inCoreBox (18, 5) = false))
  refine cut_zero_absurd (fun x => S.contains x)
    ⟨f p0, hp0_L, List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p0, hp0, rfl⟩)⟩
    ⟨shiftCell posV (18, 5), hr_L, by
      cases hc : S.contains (shiftCell posV (18, 5)) with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hr_not_S⟩ ?_
  intro u w huS hwS huw
  rcases List.mem_map.mp (List.contains_iff_mem.mp huS) with ⟨a, ha, rfl⟩
  obtain ⟨b, rfl, hab⟩ := core_cycle_nbr φ hnd hL3 hstep hv hkr ha huw
  have hb_not : b ∉ coreVerts kv := fun hb => by
    rw [List.contains_iff_mem.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)] at hwS
    exact Bool.noConfusion hwS
  rcases (core_ring_nbrs kv).2.2.2.2 a b ha hb_not hab with ⟨cs, hcs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hblk := (hblock cs hcs).1
    simp only [f, rotCell_add] at huw
    exact hblk (hasCycleEdge_symm huw)
  · have hblk := (hblock cs hcs).2
    simp only [f, rotCell_add] at huw
    exact hblk (hasCycleEdge_symm huw)

private theorem clause_has_active_edge (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {c : ℕ} (hc : c ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hge : (toConnectedPlanarThreeSAT φ).formula.distinctVars.length ≤ c) :
    ∃ (i : ℕ) (_ : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
      (hi' : i < (compiledEdges φ).length),
      ((compiledEdges φ)[i]'hi').1.2 = c ∧
      hasCycleEdge L
        (shiftCell (Graph.drawingPosition
            (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
            (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
          (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
            (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) (18, 15)))
        (shiftCell (Graph.drawingPosition
            (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
            (toConnectedPlanarThreeSAT φ).drawing ((compiledEdges φ)[i]'hi').1.1)
          (rotCell (unitStepDir (((compiledEdges φ)[i]'hi').2.2.2.getD 0 (0, 0))
            (((compiledEdges φ)[i]'hi').2.2.2.getD 1 (0, 0))) (19, 15))) := by
  by_contra hnone
  push Not at hnone
  have hb := vertexActSide_bounds φ hc; dsimp only at hb
  set isVarC := decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  have hisV : isVarC = false := decide_eq_false (by omega)
  rcases hkr : chooseCore isVarC (vertexActSide (compiledEdges φ) isVarC c)
    (vertexPolSide (compiledEdges φ) isVarC c) with ⟨kc, rc⟩
  have hcc := chooseCore_ok isVarC (vertexActSide (compiledEdges φ) isVarC c)
    (vertexPolSide (compiledEdges φ) isVarC c) hb.1 hb.2.1
  rw [hkr] at hcc; dsimp only at hcc
  have hkc_ne : kc ≠ .pureVar := fun h => by
    have := hcc.1; rw [h, hisV] at this; exact Bool.noConfusion this
  have hkc_var : kc.isVar = false := hcc.1.trans hisV
  refine core_cut_zero_absurd φ hnd hL3 hmem hstep hc hkr hkc_ne fun cs hcs => ?_
  set s := addRot rc cs
  have hact_s : vertexActSide (compiledEdges φ)
      (decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) c s = true := by
    rw [(hcc.2.2 hkc_ne).1 s, List.contains_iff_mem]; exact List.mem_map.mpr ⟨cs, hcs, rfl⟩
  obtain ⟨i, ⟨hi, hsidei⟩, _⟩ := existsUnique_edge_of_actSide φ hact_s
  have hi' : i < (compiledEdges φ).length := by rw [compiledEdges_length]; exact hi
  have hisV' : decide (c < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length) = false :=
    hisV
  rw [getElem_irrel' (compiledEdges φ) i _ hi', hisV', edgeAtSide_false_iff] at hsidei
  have hf := eCorridor_cut_forces_clause φ hnd hL3 hmem hstep hi hi' (hnone i hi hi' hsidei.1.1)
  dsimp only at hf; rw [hsidei.1.1, hsidei.2] at hf
  have hblk := outer_blocks_core φ hnd hL3 hmem hstep hc hkr hkc_ne hcs
  dsimp only at hblk ⊢; rw [hkc_var] at hblk ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hblk ⊢
  exact hblk hf.1 hf.2

private theorem var_no_opposite_active (φ : CNF ℕ) {L : List (ℤ × ℤ)}
    (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    (hmem : ∀ x, x ∈ L ↔ x ∈ (toUnitGrid φ).verts)
    (hstep : ∀ (i : ℕ) (hi : i < L.length),
      intGridGraph.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        ((L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ (toUnitGrid φ).edges ∨
         (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[i]'hi) ∈ (toUnitGrid φ).edges))
    {u i1 i2 : ℕ}
    (hu : u ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices)
    (hi1 : i1 < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi2 : i2 < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hi1' : i1 < (compiledEdges φ).length) (hi2' : i2 < (compiledEdges φ).length)
    (hu1 : ((compiledEdges φ)[i1]'hi1').1.1 = u) (hu2 : ((compiledEdges φ)[i2]'hi2').1.1 = u)
    (hpol_ne : ((compiledEdges φ)[i1]'hi1').2.1 ≠ ((compiledEdges φ)[i2]'hi2').2.1)
    (hact1 : hasCycleEdge L
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing u)
        (rotCell (unitStepDir (((compiledEdges φ)[i1]'hi1').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i1]'hi1').2.2.2.getD 1 (0, 0))) (18, 15)))
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing u)
        (rotCell (unitStepDir (((compiledEdges φ)[i1]'hi1').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i1]'hi1').2.2.2.getD 1 (0, 0))) (19, 15))))
    (hact2 : hasCycleEdge L
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing u)
        (rotCell (unitStepDir (((compiledEdges φ)[i2]'hi2').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i2]'hi2').2.2.2.getD 1 (0, 0))) (18, 15)))
      (shiftCell (Graph.drawingPosition
          (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
          (toConnectedPlanarThreeSAT φ).drawing u)
        (rotCell (unitStepDir (((compiledEdges φ)[i2]'hi2').2.2.2.getD 0 (0, 0))
          (((compiledEdges φ)[i2]'hi2').2.2.2.getD 1 (0, 0))) (19, 15)))) : False := by
  have hvs1 := edge_varSide_ok φ hi1 (cRoute_irrel (h1 := hi1') rfl); dsimp only at hvs1
  have hvs2 := edge_varSide_ok φ hi2 (cRoute_irrel (h1 := hi2') rfl); dsimp only at hvs2
  rw [getElem_irrel' (compiledEdges φ) i1 _ hi1'] at hvs1
  rw [getElem_irrel' (compiledEdges φ) i2 _ hi2'] at hvs2
  set s1 := unitStepDir (((compiledEdges φ)[i1]'hi1').2.2.2.getD 0 (0, 0))
    (((compiledEdges φ)[i1]'hi1').2.2.2.getD 1 (0, 0))
  set s2 := unitStepDir (((compiledEdges φ)[i2]'hi2').2.2.2.getD 0 (0, 0))
    (((compiledEdges φ)[i2]'hi2').2.2.2.getD 1 (0, 0))
  set isVarU := decide (u < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)
  have hisV : isVarU = true := by dsimp only [isVarU]; rw [← hu1]; exact hvs1.1
  have hb := vertexActSide_bounds φ hu; dsimp only at hb
  set act := vertexActSide (compiledEdges φ) isVarU u
  set pol := vertexPolSide (compiledEdges φ) isVarU u
  rcases hkr : chooseCore isVarU act pol with ⟨ku, ru⟩
  have hcc := chooseCore_ok isVarU act pol hb.1 hb.2.1; rw [hkr] at hcc; dsimp only at hcc
  have hact_s1 : act s1 = true := by
    change vertexActSide (compiledEdges φ) isVarU u s1 = true
    rw [hisV, ← hu1]; exact hvs1.2.2.1
  have hact_s2 : act s2 = true := by
    change vertexActSide (compiledEdges φ) isVarU u s2 = true
    rw [hisV, ← hu2]; exact hvs2.2.2.1
  have hpol_s1 : pol s1 = ((compiledEdges φ)[i1]'hi1').2.1 := by
    change vertexPolSide (compiledEdges φ) _ u s1 = _
    rw [hisV, ← hu1]; exact hvs1.2.2.2.2
  have hpol_s2 : pol s2 = ((compiledEdges φ)[i2]'hi2').2.1 := by
    change vertexPolSide (compiledEdges φ) _ u s2 = _
    rw [hisV, ← hu2]; exact hvs2.2.2.2.2
  have hku_ne : ku ≠ .pureVar := fun h =>
    hpol_ne (hpol_s1.symm.trans ((hcc.2.1 h s1 s2 hact_s1 hact_s2).trans hpol_s2))
  have hku_var : ku.isVar = true := hcc.1.trans hisV
  have hcs1 : subRot s1 ru ∈ ku.canonSides := by
    have hm := (hcc.2.2 hku_ne).1 s1; rw [hact_s1] at hm
    rcases List.mem_map.mp (List.contains_iff_mem.mp hm.symm) with ⟨c, hc, hEq⟩
    rw [← hEq, subRot_addRot]; exact hc
  have hcs2 : subRot s2 ru ∈ ku.canonSides := by
    have hm := (hcc.2.2 hku_ne).1 s2; rw [hact_s2] at hm
    rcases List.mem_map.mp (List.contains_iff_mem.mp hm.symm) with ⟨c, hc, hEq⟩
    rw [← hEq, subRot_addRot]; exact hc
  have hact1' := (arcs12_left_ports_eq φ hnd hL3 hmem hstep hi1 hi1').mp
    (by dsimp only; rw [hu1]; exact hact1)
  have hact2' := (arcs12_left_ports_eq φ hnd hL3 hmem hstep hi2 hi2').mp
    (by dsimp only; rw [hu2]; exact hact2)
  dsimp only at hact1' hact2'; rw [hu1] at hact1'; rw [hu2] at hact2'
  have hblk1 := outer_blocks_core φ hnd hL3 hmem hstep hu hkr hku_ne hcs1
  have hblk2 := outer_blocks_core φ hnd hL3 hmem hstep hu hkr hku_ne hcs2
  dsimp only at hblk1 hblk2
  rw [hku_var, addRot_subRot] at hblk1 hblk2; simp only [↓reduceIte] at hblk1 hblk2
  obtain ⟨hb1_15, hb1_16⟩ := hblk1 hact1 hact1'
  obtain ⟨hb2_15, hb2_16⟩ := hblk2 hact2 hact2'
  have hcs_ne : subRot s1 ru ≠ subRot s2 ru := fun h => by
    have hs_eq : s1 = s2 := by
      have := congrArg (addRot ru) h; rwa [addRot_subRot, addRot_subRot] at this
    exact hpol_ne (hpol_s1.symm.trans ((congrArg pol hs_eq).trans hpol_s2))
  set posU := Graph.drawingPosition (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula)
    (toConnectedPlanarThreeSAT φ).drawing u
  let f p := shiftCell posU (rotCell ru p)
  have hf_inj : Function.Injective f := fun _ _ h => rotCell_inj ru (shiftCell_right_inj posU h)
  have hblk_pair : ∀ cs, (cs = subRot s1 ru ∨ cs = subRot s2 ru) →
      ¬ hasCycleEdge L (f (rotCell cs (17, 15))) (f (rotCell cs (18, 15))) ∧
      ¬ hasCycleEdge L (f (rotCell cs (17, 16))) (f (rotCell cs (18, 16))) := by
    rintro cs (rfl | rfl)
    · simp only [f, rotCell_add, addRot_subRot]
      exact ⟨fun h => hb1_15 (hasCycleEdge_symm h), fun h => hb1_16 (hasCycleEdge_symm h)⟩
    · simp only [f, rotCell_add, addRot_subRot]
      exact ⟨fun h => hb2_15 (hasCycleEdge_symm h), fun h => hb2_16 (hasCycleEdge_symm h)⟩
  have hvppm_absurd : ∀ (hk : ku = .vppm0 ∨ ku = .vppm1 ∨ ku = .vppm2) (branch : Bool),
      let (_, _, _, _, _, _, sA, sB) := vppmHalfBox ku branch
      (sA = subRot s1 ru ∨ sA = subRot s2 ru) → (sB = subRot s1 ru ∨ sB = subRot s2 ru) →
      False := by
    intro hk branch
    have hhb := vppmHalfBox_ok ku branch hk
    rcases heq_hb : vppmHalfBox ku branch with ⟨wa, wb, ru0, rv0, rp0, qp0, sA, sB⟩
    rw [heq_hb] at hhb; dsimp only at hhb ⊢
    intro hsA hsB
    obtain ⟨hwa2, hwb2, hsub_cv, hwb_int, hnb_v, hnb_p, hnb_q, hne1, hne2, hne3, hbdry, hallow⟩ :=
      hhb
    have hS_mem : ∀ x ∈ wa.map f ++ wb.map f, x ∈ L := fun x hx => by
      rw [← List.map_append] at hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact (hmem _).mpr (vTile_mem_verts φ hu hkr
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hsub_cv p hp, rfl⟩)))
    have hr_not : shiftCell posU (18, 5) ∉ wa.map f ++ wb.map f := fun hm => by
      rw [← List.map_append] at hm
      rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
      have hbox := (core_ok ku).2.1 p (hsub_cv p hp)
      have hq_eq : rotCell ru p = (18, 5) := shiftCell_right_inj posU hEq
      have hbox' : inCoreBox (18, 5) = true := by rw [← hq_eq, inCoreBox_rotCell]; exact hbox
      exact Bool.noConfusion (hbox'.symm.trans (by decide : inCoreBox (18, 5) = false))
    have hnot_all : ∃ y ∈ L, y ∉ wa.map f ++ wb.map f :=
      ⟨shiftCell posU (18, 5), (hmem _).mpr (vTile_mem_verts φ hu hkr
        (List.mem_append_left _ (List.mem_append_left _ (by decide)))), hr_not⟩
    have hblk_end : ∀ pair ∈ [(wa[0]'(by omega), ru0), (wb[0]'(by omega), rv0),
        (wa[wa.length - 1]'(by omega), rp0)], ¬ hasCycleEdge L (f pair.1) (f pair.2) := by
      intro pair hp
      obtain ⟨s0, hs0, h1 | h2⟩ := hallow pair hp
      · have hs_in : s0 = subRot s1 ru ∨ s0 = subRot s2 ru := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
          rcases hs0 with rfl | rfl <;> assumption
        rw [h1]; exact (hblk_pair s0 hs_in).1
      · have hs_in : s0 = subRot s1 ru ∨ s0 = subRot s2 ru := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
          rcases hs0 with rfl | rfl <;> assumption
        rw [h2]; exact (hblk_pair s0 hs_in).2
    refine vppm_half_box_absurd hnd hL3 (wa.map f) (wb.map f)
      (by simpa using hwa2) (by simpa using hwb2)
      (f ru0) (f rv0) (f rp0) (f qp0)
      (f (wa[0]'(by omega))) (f (wb[0]'(by omega)))
      (f (wa[wa.length - 1]'(by omega))) (f (wb[wb.length - 1]'(by omega)))
      (by simp) (by simp) (by simp) (by simp)
      hS_mem hnot_all
      (fun k hk1 hk2 z hz => by
        simp only [List.length_map] at hk2; simp only [List.getElem_map] at hz ⊢
        obtain ⟨q0, rfl, hq0⟩ := core_cycle_nbr φ hnd hL3 hstep hu hkr
          (hsub_cv _ (List.mem_append_right _ (List.getElem_mem _))) hz
        rcases hwb_int k hk1 hk2 q0 hq0 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (fun z hz => by
        simp only [List.getElem_map]
        obtain ⟨q0, rfl, hq0⟩ := core_cycle_nbr φ hnd hL3 hstep hu hkr
          (hsub_cv _ (List.mem_append_right _ (List.getElem_mem _))) hz
        rcases hnb_v q0 hq0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun z hz => by
        simp only [List.length_map, List.getElem_map]
        obtain ⟨q0, rfl, hq0⟩ := core_cycle_nbr φ hnd hL3 hstep hu hkr
          (hsub_cv _ (List.mem_append_left _ (List.getElem_mem _))) hz
        rcases hnb_p q0 hq0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun z hz => by
        simp only [List.length_map, List.getElem_map]
        obtain ⟨q0, rfl, hq0⟩ := core_cycle_nbr φ hnd hL3 hstep hu hkr
          (hsub_cv _ (List.mem_append_right _ (List.getElem_mem _))) hz
        rcases hnb_q q0 hq0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun h => hne1 (hf_inj h))
      (by simp only [List.length_map, List.getElem_map]; exact fun h => hne2 (hf_inj h))
      (by simp only [List.length_map, List.getElem_map]; exact fun h => hne3 (hf_inj h))
      (hblk_end (wa[0]'(by omega), ru0) (by simp))
      (hblk_end (wb[0]'(by omega), rv0) (by simp))
      (hblk_end (wa[wa.length - 1]'(by omega), rp0) (by simp)) ?_
    intro x y hx hy hxy
    rw [← List.map_append] at hx hy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨b, rfl, hab⟩ := core_cycle_nbr φ hnd hL3 hstep hu hkr (hsub_cv a ha) hxy
    have hb_not : b ∉ wa ++ wb := fun hb => hy (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rcases hbdry a b ha hb_not hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  cases hku : ku with
  | pureVar => exact hku_ne hku
  | c1 | c2Adj | c2Opp | c3 => rw [hku] at hku_var; simp at hku_var
  | vpmAdj | vpmOpp =>
    subst hku
    refine core_cut_zero_absurd φ hnd hL3 hmem hstep hu hkr hku_ne fun cs hcs => ?_
    have hcs_eq : cs = subRot s1 ru ∨ cs = subRot s2 ru := by
      simp only [CoreKind.canonSides_vpmAdj, CoreKind.canonSides_vpmOpp, List.mem_cons,
        List.not_mem_nil, or_false] at hcs hcs1 hcs2
      rcases hcs with rfl | rfl <;> rcases hcs1 with h1 | h1 <;> rcases hcs2 with h2 | h2
      · exact Or.inl h1.symm
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
      · exact absurd (h1.trans h2.symm) hcs_ne
      · exact absurd (h1.trans h2.symm) hcs_ne
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
      · exact Or.inl h1.symm
    dsimp only; rw [hku_var]; simp only [↓reduceIte]
    have h0 := hblk_pair cs hcs_eq
    simp only [f, rotCell_add] at h0
    exact ⟨fun h => h0.1 (hasCycleEdge_symm h), fun h => h0.2 (hasCycleEdge_symm h)⟩
  | vppm0 =>
    subst hku
    obtain ⟨hp01, hp12⟩ := (hcc.2.2 hku_ne).2.2.2.1 rfl
    have hne_pol : pol (addRot ru (subRot s1 ru)) ≠ pol (addRot ru (subRot s2 ru)) := by
      rw [addRot_subRot, addRot_subRot, hpol_s1, hpol_s2]; exact hpol_ne
    simp only [CoreKind.canonSides_vppm0, List.mem_cons, List.not_mem_nil, or_false] at hcs1 hcs2
    rcases hcs1 with h1 | h1 | h1 <;> rcases hcs2 with h2 | h2 | h2
    · exact hcs_ne (h1.trans h2.symm)
    · exact hvppm_absurd (Or.inl rfl) false (Or.inl h1.symm) (Or.inr h2.symm)
    · exact hvppm_absurd (Or.inl rfl) true (Or.inl h1.symm) (Or.inr h2.symm)
    · exact hvppm_absurd (Or.inl rfl) false (Or.inr h2.symm) (Or.inl h1.symm)
    · exact hcs_ne (h1.trans h2.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp12
    · exact hvppm_absurd (Or.inl rfl) true (Or.inr h2.symm) (Or.inl h1.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp12.symm
    · exact hcs_ne (h1.trans h2.symm)
  | vppm1 =>
    subst hku
    obtain ⟨hp10, hp02⟩ := (hcc.2.2 hku_ne).2.2.2.2.1 rfl
    have hne_pol : pol (addRot ru (subRot s1 ru)) ≠ pol (addRot ru (subRot s2 ru)) := by
      rw [addRot_subRot, addRot_subRot, hpol_s1, hpol_s2]; exact hpol_ne
    simp only [CoreKind.canonSides_vppm1, List.mem_cons, List.not_mem_nil, or_false] at hcs1 hcs2
    rcases hcs1 with h1 | h1 | h1 <;> rcases hcs2 with h2 | h2 | h2
    · exact hcs_ne (h1.trans h2.symm)
    · exact hvppm_absurd (Or.inr (Or.inl rfl)) false (Or.inr h2.symm) (Or.inl h1.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp02
    · exact hvppm_absurd (Or.inr (Or.inl rfl)) false (Or.inl h1.symm) (Or.inr h2.symm)
    · exact hcs_ne (h1.trans h2.symm)
    · exact hvppm_absurd (Or.inr (Or.inl rfl)) true (Or.inl h1.symm) (Or.inr h2.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp02.symm
    · exact hvppm_absurd (Or.inr (Or.inl rfl)) true (Or.inr h2.symm) (Or.inl h1.symm)
    · exact hcs_ne (h1.trans h2.symm)
  | vppm2 =>
    subst hku
    obtain ⟨hp20, hp01⟩ := (hcc.2.2 hku_ne).2.2.2.2.2 rfl
    have hne_pol : pol (addRot ru (subRot s1 ru)) ≠ pol (addRot ru (subRot s2 ru)) := by
      rw [addRot_subRot, addRot_subRot, hpol_s1, hpol_s2]; exact hpol_ne
    simp only [CoreKind.canonSides_vppm2, List.mem_cons, List.not_mem_nil, or_false] at hcs1 hcs2
    rcases hcs1 with h1 | h1 | h1 <;> rcases hcs2 with h2 | h2 | h2
    · exact hcs_ne (h1.trans h2.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp01
    · exact hvppm_absurd (Or.inr (Or.inr rfl)) true (Or.inr h2.symm) (Or.inl h1.symm)
    · rw [h1, h2] at hne_pol; exact hne_pol hp01.symm
    · exact hcs_ne (h1.trans h2.symm)
    · exact hvppm_absurd (Or.inr (Or.inr rfl)) false (Or.inr h2.symm) (Or.inl h1.symm)
    · exact hvppm_absurd (Or.inr (Or.inr rfl)) true (Or.inl h1.symm) (Or.inr h2.symm)
    · exact hvppm_absurd (Or.inr (Or.inr rfl)) false (Or.inl h1.symm) (Or.inr h2.symm)
    · exact hcs_ne (h1.trans h2.symm)

/-- Backward soundness: if `toUnitGrid φ ∈ UnitGridHamCycle`, then `φ ∈ ThreeSAT`. -/
theorem mem_of_toUnitGrid_mem (φ : CNF ℕ) (h : toUnitGrid φ ∈ UnitGridHamCycle) :
    φ ∈ ThreeSAT := by
  classical
  have ⟨hsat_iff, _, _, _, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  obtain ⟨_, _, L, hnd, hL3, hmem, hstep⟩ := (mem_UnitGridHamCycle_iff_cyclic (toUnitGrid φ)).mp h
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  let varAct (i : ℕ) (hi' : i < (compiledEdges φ).length) : Prop :=
    let ed := (compiledEdges φ)[i]'hi'
    let posU := Graph.drawingPosition G inst.drawing ed.1.1
    let sU := unitStepDir (ed.2.2.2.getD 0 (0, 0)) (ed.2.2.2.getD 1 (0, 0))
    hasCycleEdge L (shiftCell posU (rotCell sU (18, 15))) (shiftCell posU (rotCell sU (19, 15)))
  let σ : ℕ → Bool := fun x =>
    decide (∃ (i : ℕ) (hi : i < G.edges.length) (hi' : i < (compiledEdges φ).length),
      ((compiledEdges φ)[i]'hi').1.1 = ψ.distinctVars.idxOf x ∧
      ((compiledEdges φ)[i]'hi').2.1 = true ∧ varAct i hi')
  refine hsat_iff.mp ⟨σ, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hcl
  set c := ψ.distinctVars.length + ci
  have hcG : c ∈ G.vertices := by
    simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  obtain ⟨i, hi, hi', hc_eq, hact⟩ :=
    clause_has_active_edge φ hnd hL3 hmem hstep hcG (Nat.le_add_right _ _)
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [getElem_irrel' (compiledEdges φ) i _ hi'] at hpr
  have hi_occ : i < (Cslib.Logic.PL.occurrences ψ).length := by
    simpa [G, SAT.incidenceGraph] using hi
  set o := (Cslib.Logic.PL.occurrences ψ)[i]'hi_occ
  have ho_mem : o ∈ Cslib.Logic.PL.occurrences ψ := List.getElem_mem hi_occ
  obtain ⟨_, ho_pos, ho_lit⟩ := Cslib.Logic.PL.mem_occurrences.mp ho_mem
  have hedge_o : G.edges[i]'hi =
      (ψ.distinctVars.idxOf o.lit.1, ψ.distinctVars.length + o.clause) := by
    simp [G, SAT.incidenceGraph, o]
  have hed1 : ((compiledEdges φ)[i]'hi').1 =
      (ψ.distinctVars.idxOf o.lit.1, ψ.distinctVars.length + o.clause) := hpr.1.trans hedge_o
  have hu_eq : ((compiledEdges φ)[i]'hi').1.1 = ψ.distinctVars.idxOf o.lit.1 :=
    congrArg Prod.fst hed1
  have hci_eq : o.clause = ci := by
    have h2 : ψ.distinctVars.length + o.clause = c := (congrArg Prod.snd hed1).symm.trans hc_eq
    omega
  have hpol_eq : ((compiledEdges φ)[i]'hi').2.1 = o.lit.2 := hpr.2.2.2.2.1
  have hlit_mem : o.lit ∈ ψ[ci]'hci := by
    rw [ho_lit]; subst hci_eq; exact List.getElem_mem ho_pos
  rw [Clause.eval_eq_true_iff]
  refine ⟨o.lit, hlit_mem, ?_⟩
  cases hpol : o.lit.2 with
  | true =>
    have hsig : σ o.lit.1 = true :=
      decide_eq_true ⟨i, hi, hi', hu_eq, hpol_eq.trans hpol, hact⟩
    simp [hsig]
  | false =>
    have hsig : σ o.lit.1 = false := by
      apply decide_eq_false
      rintro ⟨j, hj, hj', hju, hjpol, hjact⟩
      have he := edge_ends_mem φ hi hi'; dsimp only at he
      exact var_no_opposite_active φ hnd hL3 hmem hstep he.1 hj hi hj' hi'
        (hju.trans hu_eq.symm) rfl (by rw [hjpol, hpol_eq, hpol]; decide)
        (by dsimp only [varAct] at hjact; rwa [hju.trans hu_eq.symm] at hjact) hact
    simp [hsig]

/-! ### Section 2: Main NP-Hardness Chain (Theorem 3.7) and Concrete Non-Vacuity Witnesses -/

/-- Exact reduction equivalence: `toUnitGrid φ ∈ UnitGridHamCycle ↔ φ ∈ ThreeSAT`. -/
theorem toUnitGrid_mem_UnitGridHamCycle_iff (φ : CNF ℕ) :
    toUnitGrid φ ∈ UnitGridHamCycle ↔ φ ∈ ThreeSAT :=
  ⟨mem_of_toUnitGrid_mem φ, toUnitGrid_mem_of_mem φ⟩

/-- Polynomial-time many-one reduction `ThreeSAT ≤ₚ UnitGridHamCycle`. -/
theorem polyTimeReducible_ThreeSAT_UnitGridHamCycle :
    PolyTimeReducible encCNF encUnitGridGraph ThreeSAT UnitGridHamCycle :=
  ⟨toUnitGrid, computableInPolyTime_toUnitGrid,
    fun φ => (toUnitGrid_mem_UnitGridHamCycle_iff φ).symm⟩

/-- NP-hardness of the Hamiltonian cycle problem on finite grid graphs
(Itai–Papadimitriou–Szwarcfiter 1982). -/
theorem GridHamCycle_npHard : NPHard encGridGraphInstance GridHamCycle :=
  (ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_UnitGridHamCycle).trans
    polyTimeReducible_UnitGridHamCycle_GridHamCycle

/-- **Theorem 3.7** (Graafsma–Manthey–Skopalik): deciding whether Snake is winnable on a finite
grid graph is NP-hard. -/
theorem GridSnake_npHard : NPHard encGridGraphInstance GridSnake :=
  GridHamCycle_npHard.trans polyTimeReducible_GridHamCycle_GridSnake

/-- Concrete non-vacuity witness: the `2 × 2` grid square lies in `GridHamCycle`. -/
theorem square2x2_mem_GridHamCycle :
    ([(0, 0), (1, 0), (1, 1), (0, 1)] : GridGraphInstance) ∈ GridHamCycle := by
  rw [mem_GridHamCycle_iff_cyclic]
  refine ⟨[(0, 0), (1, 0), (1, 1), (0, 1)], by decide, by decide, fun v => ?_, fun i hi => ?_⟩
  · exact (GridGraphInstance.mem_verts_iff _).symm
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [intGridGraph_adj_iff]

/-- Concrete non-vacuity witness: `GridSnake` is nonempty (`toGridSnake` of the `2 × 2` square is a
yes-instance, while `noInstanceP3` in `SnakeHardness` is a no-instance). -/
theorem toGridSnake_square2x2_mem_GridSnake :
    toGridSnake [(0, 0), (1, 0), (1, 1), (0, 1)] ∈ GridSnake :=
  (toGridSnake_mem_GridSnake_iff _).mpr square2x2_mem_GridHamCycle

end Papers.arxiv_2506_21281
