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

public import Papers.arxiv_2506_21281.GridHamTiles
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Finite Macrocell Adjacency and Half-Box Certificates for Backward Soundness

This module provides finite decidable certificates for local neighborhoods, boundary cuts,
ring-junction degrees, route-lane isolation, and the six `V_{++-}` half-box configurations
used in the backward soundness proof of `toUnitGrid`.

## Main results

* `Papers.arxiv_2506_21281.hasUndirEdge_vertexTileEdges_elim`: decomposes any internal edge of
  `vertexTileEdges` into either a `sideOuterEdges` edge or a `coreEdges` edge.
* `Papers.arxiv_2506_21281.arcs12_side_nbrs`, `Papers.arxiv_2506_21281.clauseE_side_bdry`,
  `Papers.arxiv_2506_21281.ring_junc_side_nbrs`, `Papers.arxiv_2506_21281.core_ring_nbrs`:
  exact local neighborhoods for `arcs12`, clause E-bands, ring junctions, and cores.
* `Papers.arxiv_2506_21281.routeTile_lane_closed_and_port`: route-lane isolation and port
  uniqueness inside every route tile.
* `Papers.arxiv_2506_21281.vppmHalfBox_ok`: verified half-box tuples for all six mixed ternary
  variable configurations `(vppm0/1/2) × {false, true}`.
-/

public section

namespace Papers.arxiv_2506_21281

/-! ### Section 1: `vertexTileEdges` Decomposition and Ring-Box Containment -/

/-- Decompose any undirected edge of `vertexTileEdges k r act tr` into either a rotated
`sideOuterEdges` edge on some side `s` or a rotated `coreEdges k` edge. -/
theorem hasUndirEdge_vertexTileEdges_elim (k : CoreKind) (r : Fin 4) (act tr : Fin 4 → Bool)
    {p q : ℤ × ℤ} (h : hasUndirEdge (vertexTileEdges k r act tr) p q = true) :
    (∃ s : Fin 4, hasUndirEdge (sideOuterEdges k.isVar (act s) (tr s))
      (rotCell (subRot 0 s) p) (rotCell (subRot 0 s) q) = true) ∨
    hasUndirEdge (coreEdges k) (rotCell (subRot 0 r) p) (rotCell (subRot 0 r) q) = true := by
  simp only [vertexTileEdges_eq_append, vertexOuterEdges_eq_flatMap, hasUndirEdge_eq_true_iff,
    List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨s, _, e, he, hEq⟩ | ⟨e, he, hEq⟩) | (⟨s, _, e, he, hEq⟩ | ⟨e, he, hEq⟩)
  · left; refine ⟨s, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    have h1' : rotCell (subRot 0 s) p = e.1 := by rw [← h1, rotCell_subRot_zero]
    have h2' : rotCell (subRot 0 s) q = e.2 := by rw [← h2, rotCell_subRot_zero]
    rw [h1', h2', hasUndirEdge_eq_true_iff]
    exact Or.inl he
  · right
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    have h1' : rotCell (subRot 0 r) p = e.1 := by rw [← h1, rotCell_subRot_zero]
    have h2' : rotCell (subRot 0 r) q = e.2 := by rw [← h2, rotCell_subRot_zero]
    rw [h1', h2', hasUndirEdge_eq_true_iff]
    exact Or.inl he
  · left; refine ⟨s, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    have h1' : rotCell (subRot 0 s) q = e.1 := by rw [← h1, rotCell_subRot_zero]
    have h2' : rotCell (subRot 0 s) p = e.2 := by rw [← h2, rotCell_subRot_zero]
    rw [h1', h2', hasUndirEdge_eq_true_iff]
    exact Or.inr he
  · right
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    have h1' : rotCell (subRot 0 r) q = e.1 := by rw [← h1, rotCell_subRot_zero]
    have h2' : rotCell (subRot 0 r) p = e.2 := by rw [← h2, rotCell_subRot_zero]
    rw [h1', h2', hasUndirEdge_eq_true_iff]
    exact Or.inr he

/-- Predicate for the closed ring-plus-core box `[5..18]²`. -/
@[expose] def inRingBox (p : ℤ × ℤ) : Bool :=
  decide (5 ≤ p.1 ∧ p.1 ≤ 18 ∧ 5 ≤ p.2 ∧ p.2 ≤ 18)

/-- `rotCell s` preserves `[5..18]²`. -/
theorem inRingBox_rotCell (s : Fin 4) (p : ℤ × ℤ) : inRingBox (rotCell s p) = inRingBox p := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  rcases hs with rfl | rfl | rfl | rfl
  · rw [rotCell_zero]
  · rw [inRingBox, inRingBox, rotCell_one, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  · rw [inRingBox, inRingBox, rotCell_two, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  · rw [inRingBox, inRingBox, rotCell_three, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

/-- Every endpoint of every edge in `coreEdges k` lies inside `[5..18]²`. -/
theorem coreEdges_in_ringBox (k : CoreKind) {p q : ℤ × ℤ}
    (h : hasUndirEdge (coreEdges k) p q = true) :
    inRingBox p = true ∧ inRingBox q = true := by
  have hall : (coreEdges k).all (fun e => inRingBox e.1 && inRingBox e.2) = true := by
    cases k <;> decide
  rw [hasUndirEdge_eq_true_iff] at h
  simp only [List.all_eq_true, Bool.and_eq_true] at hall
  rcases h with h1 | h2
  · exact hall _ h1
  · exact (hall _ h2).symm

/-- Every vertex in `arcs12Verts`, `segPts (19, 7) (23, 7)`, or `segPts (19, 8) (23, 8)` lies
strictly outside `[5..18]²`. -/
theorem eBand_not_inRingBox {p : ℤ × ℤ}
    (hp : p ∈ arcs12Verts ∨ p ∈ segPts (19, 7) (23, 7) ∨ p ∈ segPts (19, 8) (23, 8)) :
    inRingBox p = false := by
  have h1 : arcs12Verts.all (fun q => !inRingBox q) = true := by decide
  have h2 : (segPts (19, 7) (23, 7)).all (fun q => !inRingBox q) = true := by decide
  have h3 : (segPts (19, 8) (23, 8)).all (fun q => !inRingBox q) = true := by decide
  simp only [List.all_eq_true, Bool.not_eq_true'] at h1 h2 h3
  rcases hp with h | h | h
  · exact h1 p h
  · exact h2 p h
  · exact h3 p h

/-! ### Section 2: Side-Band Disjointness, `arcs12`, Clause E-Band, and Ring Junctions -/

private theorem sideOuterEdges_bounds (b1 b2 b3 : Bool) {a b : ℤ × ℤ}
    (h : hasUndirEdge (sideOuterEdges b1 b2 b3) a b = true) :
    (18 ≤ a.1 ∧ a.1 ≤ 23 ∧ 5 ≤ a.2 ∧ a.2 ≤ 18) ∧
    (18 ≤ b.1 ∧ b.1 ≤ 23 ∧ 5 ≤ b.2 ∧ b.2 ≤ 18) := by
  have hall : (sideOuterEdges b1 b2 b3).all (fun e =>
      decide (18 ≤ e.1.1 ∧ e.1.1 ≤ 23 ∧ 5 ≤ e.1.2 ∧ e.1.2 ≤ 18 ∧
        18 ≤ e.2.1 ∧ e.2.1 ≤ 23 ∧ 5 ≤ e.2.2 ∧ e.2.2 ≤ 18)) = true := by
    cases b1 <;> cases b2 <;> cases b3 <;> decide
  rw [hasUndirEdge_eq_true_iff] at h
  rcases h with h1 | h2
  · have h0 := of_decide_eq_true (List.all_eq_true.mp hall _ h1)
    exact ⟨⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩, h0.2.2.2.2⟩
  · have h0 := of_decide_eq_true (List.all_eq_true.mp hall _ h2)
    exact ⟨h0.2.2.2.2, ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩⟩

private theorem rotCell_box_disj {s1 s2 : Fin 4} (hne : s1 ≠ s2) {p r : ℤ × ℤ}
    (hp : 18 ≤ p.1 ∧ p.1 ≤ 23 ∧ 6 ≤ p.2 ∧ p.2 ≤ 17)
    (hr : 18 ≤ r.1 ∧ r.1 ≤ 23 ∧ 5 ≤ r.2 ∧ r.2 ≤ 18)
    (hrot : rotCell s2 r = rotCell s1 p) : False := by
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> decide
  rcases hfin4 s1 with rfl | rfl | rfl | rfl <;> rcases hfin4 s2 with rfl | rfl | rfl | rfl
  all_goals first
    | exact hne rfl
    | (simp only [rotCell_zero, rotCell_one, rotCell_two, rotCell_three,
        Prod.ext_iff] at hrot; omega)

/-- No edge in `sideOuterEdges` on a side `s2 ≠ s1` touches any East E-band vertex on side `s1`. -/
theorem sideOuter_other_side_disj (s1 s2 : Fin 4) (hne : s1 ≠ s2) (b1 b2 b3 : Bool)
    {p q : ℤ × ℤ}
    (hp : p ∈ arcs12Verts ∨ p ∈ segPts (19, 7) (23, 7) ∨ p ∈ segPts (19, 8) (23, 8))
    (he : hasUndirEdge (sideOuterEdges b1 b2 b3)
      (rotCell (subRot 0 s2) (rotCell s1 p)) q = true) : False := by
  have h1 : arcs12Verts.all (fun x => decide (19 ≤ x.1 ∧ x.1 ≤ 23 ∧ 6 ≤ x.2 ∧ x.2 ≤ 17)) =
      true := by decide
  have h2 : (segPts (19, 7) (23, 7)).all
      (fun x => decide (19 ≤ x.1 ∧ x.1 ≤ 23 ∧ 6 ≤ x.2 ∧ x.2 ≤ 17)) = true := by decide
  have h3 : (segPts (19, 8) (23, 8)).all
      (fun x => decide (19 ≤ x.1 ∧ x.1 ≤ 23 ∧ 6 ≤ x.2 ∧ x.2 ≤ 17)) = true := by decide
  have hpb : 19 ≤ p.1 ∧ p.1 ≤ 23 ∧ 6 ≤ p.2 ∧ p.2 ≤ 17 := by
    rcases hp with h | h | h
    · exact of_decide_eq_true (List.all_eq_true.mp h1 p h)
    · exact of_decide_eq_true (List.all_eq_true.mp h2 p h)
    · exact of_decide_eq_true (List.all_eq_true.mp h3 p h)
  exact rotCell_box_disj hne ⟨by omega, hpb.2.1, hpb.2.2.1, hpb.2.2.2⟩
    (sideOuterEdges_bounds b1 b2 b3 he).1 (rotCell_subRot_zero' s2 (rotCell s1 p))

/-- Exact local neighborhoods of `(19, 14), (20, 16), (19, 15), (19, 16)` and boundary edges of
`arcs12Verts` inside `sideOuterEdges true true inT`. -/
theorem arcs12_side_nbrs (inT : Bool) :
    (∀ q, hasUndirEdge (sideOuterEdges true true inT) (19, 14) q = true →
      q = (19, 15) ∨ q = (20, 14)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges true true inT) (20, 16) q = true →
      q = (19, 16) ∨ q = (20, 15)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges true true inT) (19, 15) q = true →
      q = (19, 14) ∨ q = (18, 15) ∨ q = (19, 16)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges true true inT) (19, 16) q = true →
      q = (20, 16) ∨ q = (18, 16) ∨ q = (19, 15)) ∧
    (∀ p q, p ∈ arcs12Verts → q ∉ arcs12Verts →
      hasUndirEdge (sideOuterEdges true true inT) p q = true →
      (p = (19, 15) ∧ q = (18, 15)) ∨ (p = (19, 16) ∧ q = (18, 16))) := by
  have hc :
      (sideOuterEdges true true inT).all (fun e =>
        let ok (a b : ℤ × ℤ) : Bool :=
          (a != (19, 14) || b == (19, 15) || b == (20, 14)) &&
          (a != (20, 16) || b == (19, 16) || b == (20, 15)) &&
          (a != (19, 15) || b == (19, 14) || b == (18, 15) || b == (19, 16)) &&
          (a != (19, 16) || b == (20, 16) || b == (18, 16) || b == (19, 15)) &&
          (!(arcs12Verts.contains a && !arcs12Verts.contains b) ||
            (a == (19, 15) && b == (18, 15)) || (a == (19, 16) && b == (18, 16)))
        ok e.1 e.2 && ok e.2 e.1) = true := by
    cases inT <;> decide
  have step : ∀ a b, hasUndirEdge (sideOuterEdges true true inT) a b = true →
      (a ≠ (19, 14) ∨ b = (19, 15) ∨ b = (20, 14)) ∧
      (a ≠ (20, 16) ∨ b = (19, 16) ∨ b = (20, 15)) ∧
      (a ≠ (19, 15) ∨ b = (19, 14) ∨ b = (18, 15) ∨ b = (19, 16)) ∧
      (a ≠ (19, 16) ∨ b = (20, 16) ∨ b = (18, 16) ∨ b = (19, 15)) ∧
      (a ∈ arcs12Verts → b ∉ arcs12Verts →
        (a = (19, 15) ∧ b = (18, 15)) ∨ (a = (19, 16) ∧ b = (18, 16))) := by
    intro a b hab
    rw [hasUndirEdge_eq_true_iff] at hab
    have hok : ((a != (19, 14) || b == (19, 15) || b == (20, 14)) &&
        (a != (20, 16) || b == (19, 16) || b == (20, 15)) &&
        (a != (19, 15) || b == (19, 14) || b == (18, 15) || b == (19, 16)) &&
        (a != (19, 16) || b == (20, 16) || b == (18, 16) || b == (19, 15)) &&
        (!(arcs12Verts.contains a && !arcs12Verts.contains b) ||
          (a == (19, 15) && b == (18, 15)) || (a == (19, 16) && b == (18, 16)))) = true := by
      rcases hab with h1 | h2
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h1)).1
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h2)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem,
      or_assoc] at hok
    refine ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, fun ha hnb => ?_⟩
    rcases hok.2 with hca | hcb | h1 | h2
    · rw [List.contains_iff_mem.mpr ha] at hca; exact Bool.noConfusion hca
    · exact absurd hcb hnb
    · exact Or.inl h1
    · exact Or.inr h2
  refine ⟨fun q hq => (step _ q hq).1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.2.1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.2.2.1.resolve_left (not_not.mpr rfl),
    fun p q hp hq h => (step p q h).2.2.2.2 hp hq⟩

/-- Exact boundary edges of the clause E-band `segPts (19, 7) (23, 7) ++ segPts (19, 8) (23, 8)`
inside `sideOuterEdges false true inT`. -/
theorem clauseE_side_bdry (inT : Bool) {p q : ℤ × ℤ}
    (hp : p ∈ segPts (19, 7) (23, 7) ∨ p ∈ segPts (19, 8) (23, 8))
    (hq : q ∉ segPts (19, 7) (23, 7) ∧ q ∉ segPts (19, 8) (23, 8))
    (he : hasUndirEdge (sideOuterEdges false true inT) p q = true) :
    (p = (19, 7) ∧ q = (18, 7)) ∨ (p = (19, 8) ∧ q = (18, 8)) := by
  let ce := segPts (19, 7) (23, 7) ++ segPts (19, 8) (23, 8)
  have hc : (sideOuterEdges false true inT).all (fun e =>
      let ok (a b : ℤ × ℤ) : Bool :=
        !(ce.contains a && !ce.contains b) ||
          (a == (19, 7) && b == (18, 7)) || (a == (19, 8) && b == (18, 8))
      ok e.1 e.2 && ok e.2 e.1) = true := by
    cases inT <;> decide
  rw [hasUndirEdge_eq_true_iff] at he
  have hok : (!(ce.contains p && !ce.contains q) ||
      (p == (19, 7) && q == (18, 7)) || (p == (19, 8) && q == (18, 8))) = true := by
    rcases he with h1 | h2
    · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h1)).1
    · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h2)).2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  have hp_ce : p ∈ ce := List.mem_append.mpr hp
  have hq_ce : q ∉ ce := fun h => (List.mem_append.mp h).elim hq.1 hq.2
  rcases hok with ((h1 | h2) | h3) | h4
  · rw [List.contains_iff_mem.mpr hp_ce] at h1; exact Bool.noConfusion h1
  · exact absurd h2 hq_ce
  · exact Or.inl h3
  · exact Or.inr h4

/-- Exact local neighborhoods of ring junction vertices `(18, y0 - 1)`, `(18, y1 + 1)`,
`(18, y0)`, `(18, y1)` in `sideOuterEdges` (both on the same side and disjointness from other
sides). -/
theorem ring_junc_side_nbrs (isVar inT : Bool) :
    let y0 : ℤ := if isVar then 15 else 7
    let y1 : ℤ := if isVar then 16 else 8
    (∀ (s1 s2 : Fin 4), s1 ≠ s2 → ∀ (b2 b3 : Bool),
      ∀ p ∈ [(18, y0 - 1), (18, y0), (18, y1), (18, y1 + 1)],
        ∀ q, hasUndirEdge (sideOuterEdges isVar b2 b3)
          (rotCell (subRot 0 s2) (rotCell s1 p)) q = true → False) ∧
    (∀ q, hasUndirEdge (sideOuterEdges isVar true inT) (18, y0 - 1) q = true →
      q = (18, y0 - 2) ∨ q = (18, y0)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges isVar true inT) (18, y1 + 1) q = true →
      q = (18, y1 + 2) ∨ q = (18, y1)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges isVar true inT) (18, y0) q = true →
      q = (18, y0 - 1) ∨ q = (19, y0)) ∧
    (∀ q, hasUndirEdge (sideOuterEdges isVar true inT) (18, y1) q = true →
      q = (18, y1 + 1) ∨ q = (19, y1)) := by
  dsimp only
  set y0 : ℤ := if isVar then 15 else 7
  set y1 : ℤ := if isVar then 16 else 8
  have hc : (sideOuterEdges isVar true inT).all (fun e =>
      let ok (a b : ℤ × ℤ) : Bool :=
        (a != (18, y0 - 1) || b == (18, y0 - 2) || b == (18, y0)) &&
        (a != (18, y1 + 1) || b == (18, y1 + 2) || b == (18, y1)) &&
        (a != (18, y0) || b == (18, y0 - 1) || b == (19, y0)) &&
        (a != (18, y1) || b == (18, y1 + 1) || b == (19, y1))
      ok e.1 e.2 && ok e.2 e.1) = true := by
    cases isVar <;> cases inT <;> decide
  have step : ∀ a b, hasUndirEdge (sideOuterEdges isVar true inT) a b = true →
      (a ≠ (18, y0 - 1) ∨ b = (18, y0 - 2) ∨ b = (18, y0)) ∧
      (a ≠ (18, y1 + 1) ∨ b = (18, y1 + 2) ∨ b = (18, y1)) ∧
      (a ≠ (18, y0) ∨ b = (18, y0 - 1) ∨ b = (19, y0)) ∧
      (a ≠ (18, y1) ∨ b = (18, y1 + 1) ∨ b = (19, y1)) := by
    intro a b hab
    rw [hasUndirEdge_eq_true_iff] at hab
    have hok : ((a != (18, y0 - 1) || b == (18, y0 - 2) || b == (18, y0)) &&
        (a != (18, y1 + 1) || b == (18, y1 + 2) || b == (18, y1)) &&
        (a != (18, y0) || b == (18, y0 - 1) || b == (19, y0)) &&
        (a != (18, y1) || b == (18, y1 + 1) || b == (19, y1))) = true := by
      rcases hab with h1 | h2
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h1)).1
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc _ h2)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, or_assoc] at hok
    exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
  refine ⟨fun s1 s2 hne b2 b3 p hp q he => ?_,
    fun q hq => (step _ q hq).1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.2.1.resolve_left (not_not.mpr rfl),
    fun q hq => (step _ q hq).2.2.2.resolve_left (not_not.mpr rfl)⟩
  have hpb : p.1 = 18 ∧ 6 ≤ p.2 ∧ p.2 ≤ 17 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    cases isVar <;> rcases hp with rfl | rfl | rfl | rfl <;> simp [y0, y1]
  exact rotCell_box_disj hne ⟨by omega, by omega, hpb.2.1, hpb.2.2⟩
    (sideOuterEdges_bounds isVar b2 b3 he).1 (rotCell_subRot_zero' s2 (rotCell s1 p))

/-- Exact core-edge neighborhoods at ring junctions and boundary cut edges of `coreVerts k`. -/
theorem core_ring_nbrs (k : CoreKind) :
    let y0 : ℤ := if k.isVar then 15 else 7
    let y1 : ℤ := if k.isVar then 16 else 8
    (∀ cs ∈ k.canonSides, ∀ q,
      hasUndirEdge (coreEdges k) (rotCell cs (18, y0 - 1)) q = true → False) ∧
    (∀ cs ∈ k.canonSides, ∀ q,
      hasUndirEdge (coreEdges k) (rotCell cs (18, y1 + 1)) q = true → False) ∧
    (∀ cs ∈ k.canonSides, ∀ q,
      hasUndirEdge (coreEdges k) (rotCell cs (18, y0)) q = true → q = rotCell cs (17, y0)) ∧
    (∀ cs ∈ k.canonSides, ∀ q,
      hasUndirEdge (coreEdges k) (rotCell cs (18, y1)) q = true → q = rotCell cs (17, y1)) ∧
    (∀ p q, p ∈ coreVerts k → q ∉ coreVerts k → hasUndirEdge (coreEdges k) p q = true →
      ∃ cs ∈ k.canonSides,
        (p = rotCell cs (17, y0) ∧ q = rotCell cs (18, y0)) ∨
        (p = rotCell cs (17, y1) ∧ q = rotCell cs (18, y1))) := by
  dsimp only
  set y0 : ℤ := if k.isVar then 15 else 7
  set y1 : ℤ := if k.isVar then 16 else 8
  have h1 : k.canonSides.all (fun cs =>
      (coreEdges k).all fun e =>
        let a := rotCell cs (18, y0 - 1); let b := rotCell cs (18, y1 + 1)
        decide (e.1 ≠ a ∧ e.2 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ b)) = true := by
    cases k <;> decide
  have h2 : k.canonSides.all (fun cs =>
      (coreEdges k).all fun e =>
        let ok (u v : ℤ × ℤ) : Bool :=
          (u != rotCell cs (18, y0) || v == rotCell cs (17, y0)) &&
          (u != rotCell cs (18, y1) || v == rotCell cs (17, y1))
        ok e.1 e.2 && ok e.2 e.1) = true := by
    cases k <;> decide
  have h3 : (coreEdges k).all (fun e =>
      let ok (u v : ℤ × ℤ) : Bool :=
        !((coreVerts k).contains u && !(coreVerts k).contains v) ||
          k.canonSides.any fun cs =>
            (u == rotCell cs (17, y0) && v == rotCell cs (18, y0)) ||
            (u == rotCell cs (17, y1) && v == rotCell cs (18, y1))
      ok e.1 e.2 && ok e.2 e.1) = true := by
    cases k <;> decide
  refine ⟨fun cs hcs q he => ?_, fun cs hcs q he => ?_, fun cs hcs q he => ?_,
    fun cs hcs q he => ?_, fun p q hp hnq he => ?_⟩
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp h1 cs hcs)
    rw [hasUndirEdge_eq_true_iff] at he
    rcases he with he1 | he2
    · exact (of_decide_eq_true (ha _ he1)).1 rfl
    · exact (of_decide_eq_true (ha _ he2)).2.1 rfl
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp h1 cs hcs)
    rw [hasUndirEdge_eq_true_iff] at he
    rcases he with he1 | he2
    · exact (of_decide_eq_true (ha _ he1)).2.2.1 rfl
    · exact (of_decide_eq_true (ha _ he2)).2.2.2 rfl
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp h2 cs hcs)
    rw [hasUndirEdge_eq_true_iff] at he
    have hok : ((rotCell cs (18, y0) != rotCell cs (18, y0) || q == rotCell cs (17, y0)) &&
        (rotCell cs (18, y0) != rotCell cs (18, y1) || q == rotCell cs (17, y1))) = true := by
      rcases he with he1 | he2
      · exact (Bool.and_eq_true _ _ |>.mp (ha _ he1)).1
      · exact (Bool.and_eq_true _ _ |>.mp (ha _ he2)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or,
      beq_iff_eq] at hok
    exact hok.1
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp h2 cs hcs)
    rw [hasUndirEdge_eq_true_iff] at he
    have hok : ((rotCell cs (18, y1) != rotCell cs (18, y0) || q == rotCell cs (17, y0)) &&
        (rotCell cs (18, y1) != rotCell cs (18, y1) || q == rotCell cs (17, y1))) = true := by
      rcases he with he1 | he2
      · exact (Bool.and_eq_true _ _ |>.mp (ha _ he1)).1
      · exact (Bool.and_eq_true _ _ |>.mp (ha _ he2)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or,
      beq_iff_eq] at hok
    exact hok.2
  · rw [hasUndirEdge_eq_true_iff] at he
    have hok : (!((coreVerts k).contains p && !(coreVerts k).contains q) ||
        k.canonSides.any fun cs =>
          (p == rotCell cs (17, y0) && q == rotCell cs (18, y0)) ||
          (p == rotCell cs (17, y1) && q == rotCell cs (18, y1))) = true := by
      rcases he with he1 | he2
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h3 _ he1)).1
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h3 _ he2)).2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with (hc1 | hc2) | ⟨cs, hcs, hmatch⟩
    · rw [List.contains_iff_mem.mpr hp] at hc1; exact Bool.noConfusion hc1
    · exact absurd hc2 hnq
    · exact ⟨cs, hcs, hmatch⟩

/-! ### Section 3: Route-Lane Isolation and `arcs12`/Clause-E Border Port Identification -/

private theorem mem_pathEdges_endpoints {l : List (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ pathEdges l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [pathEdges_nil] at he
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges_singleton] at he
    | cons b r =>
      simp only [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | ht
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have ⟨h1, h2⟩ := ih ht
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- Inside any valid route tile (`sIn ≠ sOut`), every edge stays within the same lane `y`, and
incoming/outgoing border ports uniquely identify the lane `y`. -/
theorem routeTile_lane_closed_and_port (sIn sOut : Fin 4) (hne : sIn ≠ sOut) (inT : Bool) :
    (∀ y ∈ routeLanes inT, ∀ p ∈ routeLanePts sIn sOut y, ∀ q,
      hasUndirEdge (routeTileEdges sIn sOut inT) p q = true → q ∈ routeLanePts sIn sOut y) ∧
    (∀ y ∈ routeLanes inT, ∀ y' ∈ routeLanes inT,
      rotCell (oppSide sIn) (0, y') ∈ routeLanePts sIn sOut y → y' = y) ∧
    (∀ y ∈ routeLanes inT, ∀ y' ∈ routeLanes inT,
      rotCell sOut (23, y') ∈ routeLanePts sIn sOut y → y' = y) := by
  have hrt := routeTile_ok sIn sOut inT hne
  have hpair : (routeLanes inT).Pairwise fun y1 y2 =>
      List.Disjoint (routeLanePts sIn sOut y1) (routeLanePts sIn sOut y2) :=
    (List.nodup_flatMap.mp hrt.1).2
  have huniq : ∀ {y1 y2 : ℤ} {p : ℤ × ℤ}, y1 ∈ routeLanes inT → y2 ∈ routeLanes inT →
      p ∈ routeLanePts sIn sOut y1 → p ∈ routeLanePts sIn sOut y2 → y1 = y2 := by
    intro y1 y2 p hy1 hy2 hp1 hp2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy2
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hp2 ((List.pairwise_iff_getElem.mp hpair i j hi hj hij) hp1)
    · rfl
    · exact absurd hp1 ((List.pairwise_iff_getElem.mp hpair j i hj hi hji) hp2)
  refine ⟨fun y hy p hp q he => ?_, fun y hy y' hy' hm => ?_, fun y hy y' hy' hm => ?_⟩
  · simp only [hasUndirEdge_eq_true_iff, routeTileEdges_eq_flatMap, List.mem_flatMap] at he
    rcases he with ⟨y', hy', hpe⟩ | ⟨y', hy', hpe⟩
    · have ⟨h1, h2⟩ := mem_pathEdges_endpoints hpe
      have hy_eq := huniq hy hy' hp h1
      rwa [hy_eq]
    · have ⟨h1, h2⟩ := mem_pathEdges_endpoints hpe
      have hy_eq := huniq hy hy' hp h2
      rwa [hy_eq]
  · exact huniq hy' hy (List.mem_of_head? (hrt.2.2.2.2.2 y' hy').2.2.1) hm
  · exact huniq hy' hy (List.mem_of_getLast? (hrt.2.2.2.2.2 y' hy').2.2.2) hm

/-- Matching a border port on `arcs12Verts` or the clause E-band uniquely recovers the side and
lane `y ∈ {15, 16}`. -/
theorem eBand_border_port_unique :
    (∀ (s1 s2 : Fin 4) (q : ℤ × ℤ), q ∈ arcs12Verts →
      ∀ y ∈ routeLanes true, rotCell s1 q = rotCell s2 (23, y) →
        s1 = s2 ∧ (y = 15 ∨ y = 16)) ∧
    (∀ (s1 s2 : Fin 4) (q : ℤ × ℤ),
      q ∈ segPts (19, 7) (23, 7) ++ segPts (19, 8) (23, 8) →
      ∀ y ∈ routeLanes true, rotCell s1 q = rotCell s2 (23, 23 - y) →
        s1 = s2 ∧ (y = 15 ∨ y = 16)) := by
  decide

/-! ### Section 4: Six Verified `V_{++-}` Half-Box Configurations -/

/-- Explicit half-box tuple `(wa, wb, ru, rv, rp, q', sA, sB)` for each mixed ternary variable
template `vppm0/1/2` and branch (`false`/`true` selecting the first/second majority side). -/
@[expose] def vppmHalfBox (k : CoreKind) (branch : Bool) :
    List (ℤ × ℤ) × List (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × Fin 4 × Fin 4 :=
  let ws := coreWires k
  match k, branch with
  | .vppm0, false => ((ws.getD 0 []).reverse, (ws.getD 1 []).reverse,
      (8, 18), (7, 18), (18, 16), (16, 15), 0, 1)
  | .vppm0, true => ((ws.getD 3 []).reverse, (ws.getD 2 []).reverse,
      (5, 7), (5, 8), (18, 15), (16, 16), 0, 2)
  | .vppm1, false => ((ws.getD 0 []).reverse, (ws.getD 1 []).reverse,
      (18, 16), (18, 15), (8, 18), (7, 16), 1, 0)
  | .vppm1, true => ((ws.getD 2 []).reverse, (ws.getD 3 []).reverse,
      (5, 8), (5, 7), (7, 18), (8, 16), 1, 2)
  | .vppm2, false => ((ws.getD 0 []).reverse, (ws.getD 1 []).reverse,
      (7, 18), (8, 18), (5, 8), (7, 7), 2, 1)
  | .vppm2, true => ((ws.getD 3 []).reverse, (ws.getD 2 []).reverse,
      (18, 15), (18, 16), (5, 7), (7, 8), 2, 0)
  | _, _ => ([], [], (0, 0), (0, 0), (0, 0), (0, 0), 0, 0)

private def vppmHalfBoxCheck (k : CoreKind) (branch : Bool) : Bool :=
  let (wa, wb, ru, rv, rp, qp, sA, sB) := vppmHalfBox k branch
  let S := wa ++ wb
  let ce := coreEdges k
  let allowed : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
    [sA, sB].flatMap fun s =>
      [(rotCell s (17, 15), rotCell s (18, 15)), (rotCell s (17, 16), rotCell s (18, 16))]
  let u := wa.getD 0 (0, 0); let p := wa.getD (wa.length - 1) (0, 0)
  let v := wb.getD 0 (0, 0); let q := wb.getD (wb.length - 1) (0, 0)
  let wa2 := wa.getD (wa.length - 2) (0, 0)
  let wb1 := wb.getD 1 (0, 0); let wb2 := wb.getD (wb.length - 2) (0, 0)
  decide (2 ≤ wa.length ∧ 2 ≤ wb.length) &&
  S.all (fun x => (coreVerts k).contains x) &&
  (List.range wb.length).all (fun idx =>
    if 0 < idx && idx + 1 < wb.length then
      let w := wb.getD idx (0, 0)
      ce.all fun e =>
        let ok (a b : ℤ × ℤ) : Bool :=
          a != w || b == wb.getD (idx - 1) (0, 0) || b == wb.getD (idx + 1) (0, 0)
        ok e.1 e.2 && ok e.2 e.1
    else true) &&
  ce.all (fun e =>
    let ok (a b : ℤ × ℤ) : Bool :=
      (a != v || b == rv || b == u || b == wb1) &&
      (a != p || b == rp || b == q || b == wa2) &&
      (a != q || b == qp || b == p || b == wb2) &&
      (!(S.contains a && !S.contains b) ||
        (a == u && b == ru) || (a == v && b == rv) ||
        (a == p && b == rp) || (a == q && b == qp))
    ok e.1 e.2 && ok e.2 e.1) &&
  decide (qp ≠ p ∧ qp ≠ wb2 ∧ p ≠ wb2) &&
  allowed.contains (u, ru) && allowed.contains (v, rv) && allowed.contains (p, rp)

private theorem vppmHalfBoxCheck_ok (k : CoreKind) (branch : Bool)
    (hk : k = .vppm0 ∨ k = .vppm1 ∨ k = .vppm2) : vppmHalfBoxCheck k branch = true := by
  rcases hk with rfl | rfl | rfl <;> cases branch <;> decide

/-- Verified local invariants for all six `vppmHalfBox` configurations (`vppm0/1/2 × Bool`),
matching the exact hypotheses of `vppm_half_box_absurd`. -/
theorem vppmHalfBox_ok (k : CoreKind) (branch : Bool)
    (hk : k = .vppm0 ∨ k = .vppm1 ∨ k = .vppm2) :
    let (wa, wb, ru, rv, rp, qp, sA, sB) := vppmHalfBox k branch
    ∃ (hwa2 : 2 ≤ wa.length) (hwb2 : 2 ≤ wb.length),
      let u := wa[0]'(by omega); let p := wa[wa.length - 1]'(by omega)
      let v := wb[0]'(by omega); let q := wb[wb.length - 1]'(by omega)
      (∀ x ∈ wa ++ wb, x ∈ coreVerts k) ∧
      (∀ (idx : ℕ) (h1 : 0 < idx) (h2 : idx + 1 < wb.length) (z : ℤ × ℤ),
        hasUndirEdge (coreEdges k) (wb[idx]'(by omega)) z = true →
        z = wb[idx - 1]'(by omega) ∨ z = wb[idx + 1]'h2) ∧
      (∀ z, hasUndirEdge (coreEdges k) v z = true → z = rv ∨ z = u ∨ z = wb[1]'(by omega)) ∧
      (∀ z, hasUndirEdge (coreEdges k) p z = true →
        z = rp ∨ z = q ∨ z = wa[wa.length - 2]'(by omega)) ∧
      (∀ z, hasUndirEdge (coreEdges k) q z = true →
        z = qp ∨ z = p ∨ z = wb[wb.length - 2]'(by omega)) ∧
      qp ≠ p ∧ qp ≠ wb[wb.length - 2]'(by omega) ∧ p ≠ wb[wb.length - 2]'(by omega) ∧
      (∀ x y, x ∈ wa ++ wb → y ∉ wa ++ wb → hasUndirEdge (coreEdges k) x y = true →
        (x = u ∧ y = ru) ∨ (x = v ∧ y = rv) ∨ (x = p ∧ y = rp) ∨ (x = q ∧ y = qp)) ∧
      (∀ pair ∈ [(u, ru), (v, rv), (p, rp)],
        ∃ s ∈ ([sA, sB] : List (Fin 4)),
          pair = (rotCell s (17, 15), rotCell s (18, 15)) ∨
          pair = (rotCell s (17, 16), rotCell s (18, 16))) := by
  have hc := vppmHalfBoxCheck_ok k branch hk
  unfold vppmHalfBoxCheck at hc
  rcases hhb : vppmHalfBox k branch with ⟨wa, wb, ru, rv, rp, qp, sA, sB⟩
  rw [hhb] at hc; dsimp only at hc ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hwa2, hwb2⟩, hsub⟩, hint⟩, hce⟩, hne1, hne2, hne3⟩, hallow_u⟩,
    hallow_v⟩, hallow_p⟩
  have hwa0 : wa.getD 0 (0, 0) = wa[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hwaL : wa.getD (wa.length - 1) (0, 0) = wa[wa.length - 1]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  have hwa2' : wa.getD (wa.length - 2) (0, 0) = wa[wa.length - 2]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  have hwb0 : wb.getD 0 (0, 0) = wb[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hwb1 : wb.getD 1 (0, 0) = wb[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hwbL : wb.getD (wb.length - 1) (0, 0) = wb[wb.length - 1]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  have hwb2' : wb.getD (wb.length - 2) (0, 0) = wb[wb.length - 2]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  simp only [hwa0, hwaL, hwa2', hwb0, hwb1, hwbL, hwb2'] at hce hne1 hne2 hne3
  simp only [hwa0, hwaL, hwb0] at hallow_u hallow_v hallow_p
  have hce_step : ∀ a b, hasUndirEdge (coreEdges k) a b = true →
      (a ≠ wb[0]'(by omega) ∨ b = rv ∨ b = wa[0]'(by omega) ∨ b = wb[1]'(by omega)) ∧
      (a ≠ wa[wa.length - 1]'(by omega) ∨ b = rp ∨ b = wb[wb.length - 1]'(by omega) ∨
        b = wa[wa.length - 2]'(by omega)) ∧
      (a ≠ wb[wb.length - 1]'(by omega) ∨ b = qp ∨ b = wa[wa.length - 1]'(by omega) ∨
        b = wb[wb.length - 2]'(by omega)) ∧
      (a ∈ wa ++ wb → b ∉ wa ++ wb →
        (a = wa[0]'(by omega) ∧ b = ru) ∨ (a = wb[0]'(by omega) ∧ b = rv) ∨
        (a = wa[wa.length - 1]'(by omega) ∧ b = rp) ∨
        (a = wb[wb.length - 1]'(by omega) ∧ b = qp)) := by
    intro a b hab
    rw [hasUndirEdge_eq_true_iff] at hab
    have hok : ((a != wb[0]'(by omega) || b == rv || b == wa[0]'(by omega) ||
          b == wb[1]'(by omega)) &&
        (a != wa[wa.length - 1]'(by omega) || b == rp || b == wb[wb.length - 1]'(by omega) ||
          b == wa[wa.length - 2]'(by omega)) &&
        (a != wb[wb.length - 1]'(by omega) || b == qp || b == wa[wa.length - 1]'(by omega) ||
          b == wb[wb.length - 2]'(by omega)) &&
        (!((wa ++ wb).contains a && !(wa ++ wb).contains b) ||
          a == wa[0]'(by omega) && b == ru || a == wb[0]'(by omega) && b == rv ||
          a == wa[wa.length - 1]'(by omega) && b == rp ||
          a == wb[wb.length - 1]'(by omega) && b == qp)) = true := by
      rcases hab with h | h
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hce _ h)).1
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hce _ h)).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem, or_assoc] at hok
    refine ⟨hok.1.1.1, hok.1.1.2, hok.1.2, fun ha hnb => ?_⟩
    rcases hok.2 with hc1 | hc2 | h1 | h2 | h3 | h4
    · rw [List.contains_iff_mem.mpr ha] at hc1; exact Bool.noConfusion hc1
    · exact absurd hc2 hnb
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  refine ⟨hwa2, hwb2, fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp hsub x hx),
    fun idx h1 h2 z hz => ?_,
    fun z hz => (hce_step _ z hz).1.resolve_left (not_not.mpr rfl),
    fun z hz => (hce_step _ z hz).2.1.resolve_left (not_not.mpr rfl),
    fun z hz => (hce_step _ z hz).2.2.1.resolve_left (not_not.mpr rfl),
    hne1, hne2, hne3,
    fun x y hx hy hxy => (hce_step x y hxy).2.2.2 hx hy,
    fun pair hp => ?_⟩
  · have hi := List.all_eq_true.mp hint idx (List.mem_range.mpr (by omega))
    simp only [h1, h2, and_self, ↓reduceIte] at hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ h2] at hi
    rw [hasUndirEdge_eq_true_iff] at hz
    have hok : ((wb[idx]'(by omega) != wb[idx]'(by omega) ||
        z == wb[idx - 1]'(by omega) || z == wb[idx + 1]'h2)) = true := by
      rcases hz with h | h
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hi _ h)).1
      · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hi _ h)).2
    simp only [Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or, beq_iff_eq] at hok
    exact hok
  · have hall : pair ∈ ([sA, sB] : List (Fin 4)).flatMap fun s =>
        [(rotCell s (17, 15), rotCell s (18, 15)), (rotCell s (17, 16), rotCell s (18, 16))] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact List.contains_iff_mem.mp hallow_u
      · exact List.contains_iff_mem.mp hallow_v
      · exact List.contains_iff_mem.mp hallow_p
    rcases List.mem_flatMap.mp hall with ⟨s, hs, hpm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    exact ⟨s, hs, hpm⟩

end Papers.arxiv_2506_21281
