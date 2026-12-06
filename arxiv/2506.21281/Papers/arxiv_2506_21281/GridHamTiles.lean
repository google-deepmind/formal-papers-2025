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

public import Papers.arxiv_2506_21281.GridHamCyclic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Undirected 24×24 Planar Macrocells for Maximum-Degree-3 Unit Grid Graphs

This module defines the `24 × 24` undirected macrocells (24 route tiles, `arcs12` variable-clause
coupling gadget, outer perimeter ring with tree-splice slots, and inner cores for clauses
`C1`/`C2`/`C3` and mixed variables `V_{+-}`/`V_{++-}`), together with verified geometric
invariants (`Nodup`, `[0..23]²` containment, unit edges, degree bounds `≤ 3`, exact border ports,
and forward local detour covers).

## Main definitions

* `Papers.arxiv_2506_21281.rotCell`, `Papers.arxiv_2506_21281.shiftCell`: 90°-rotation and
  grid-cell translation on `[0..23]²`.
* `Papers.arxiv_2506_21281.routeTileVerts`, `Papers.arxiv_2506_21281.routeTileEdges`,
  `Papers.arxiv_2506_21281.seamEdges`: route macrocells and inter-cell seam edges.
* `Papers.arxiv_2506_21281.CoreKind`, `Papers.arxiv_2506_21281.vertexTileVerts`,
  `Papers.arxiv_2506_21281.vertexTileEdges`: variable and clause macrocells.

## Main results

* `Papers.arxiv_2506_21281.routeTile_ok`, `Papers.arxiv_2506_21281.outerSide_ok`,
  `Papers.arxiv_2506_21281.core_ok`: verified macrocell structural invariants.
* `Papers.arxiv_2506_21281.arcs12Modes_ok`, `Papers.arxiv_2506_21281.coreModeDetours_ok`:
  verified forward local detour partitions.
-/

public section

namespace Papers.arxiv_2506_21281

/-! ### Section 1: 24×24 Cell Coordinates, Rotations, and Polylines -/

/-- Side length of each planar macrocell. -/
@[expose] def cellSize : ℤ := 24

/-- Opposite cardinal direction (`0 ↔ 2`, `1 ↔ 3`). -/
@[expose] def oppSide (s : Fin 4) : Fin 4 :=
  ⟨(s.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩

@[simp] theorem oppSide_zero : oppSide 0 = 2 := rfl
@[simp] theorem oppSide_one : oppSide 1 = 3 := rfl
@[simp] theorem oppSide_two : oppSide 2 = 0 := rfl
@[simp] theorem oppSide_three : oppSide 3 = 1 := rfl

/-- Rotate a local cell coordinate `(x, y) ∈ [0..23]²` counterclockwise by `s` quarter-turns. -/
@[expose] def rotCell (s : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  match s.1 with
  | 0 => (p.1, p.2)
  | 1 => (23 - p.2, p.1)
  | 2 => (23 - p.1, 23 - p.2)
  | _ => (p.2, 23 - p.1)

@[simp] theorem rotCell_zero (p : ℤ × ℤ) : rotCell 0 p = p := rfl
@[simp] theorem rotCell_one (p : ℤ × ℤ) : rotCell 1 p = (23 - p.2, p.1) := rfl
@[simp] theorem rotCell_two (p : ℤ × ℤ) : rotCell 2 p = (23 - p.1, 23 - p.2) := rfl
@[simp] theorem rotCell_three (p : ℤ × ℤ) : rotCell 3 p = (p.2, 23 - p.1) := rfl

/-- Rotate both endpoints of a local grid edge by `s` quarter-turns. -/
@[expose] def rotEdge (s : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (rotCell s e.1, rotCell s e.2)

/-- Endpoint formula for `rotEdge`. -/
theorem rotEdge_eq (s : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    rotEdge s e = (rotCell s e.1, rotCell s e.2) := rfl

@[simp] theorem rotEdge_fst (s : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    (rotEdge s e).1 = rotCell s e.1 := rfl

@[simp] theorem rotEdge_snd (s : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    (rotEdge s e).2 = rotCell s e.2 := rfl

/-- Shift a local cell coordinate `p` into global macrocell `cell`. -/
@[expose] def shiftCell (cell p : ℤ × ℤ) : ℤ × ℤ :=
  (24 * cell.1 + p.1, 24 * cell.2 + p.2)

/-- Coordinate formula for `shiftCell`. -/
theorem shiftCell_eq (cell p : ℤ × ℤ) :
    shiftCell cell p = (24 * cell.1 + p.1, 24 * cell.2 + p.2) := rfl

/-- Shift both endpoints of a local grid edge into global macrocell `cell`. -/
@[expose] def shiftEdge (cell : ℤ × ℤ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (shiftCell cell e.1, shiftCell cell e.2)

/-- Endpoint formula for `shiftEdge`. -/
theorem shiftEdge_eq (cell : ℤ × ℤ) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    shiftEdge cell e = (shiftCell cell e.1, shiftCell cell e.2) := rfl

/-- Predicate checking whether a local coordinate lies inside `[0..23]²`. -/
@[expose] def inCell (p : ℤ × ℤ) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 < 24 ∧ 0 ≤ p.2 ∧ p.2 < 24)

/-- Characterization of `inCell p = true`. -/
theorem inCell_eq_true_iff (p : ℤ × ℤ) :
    inCell p = true ↔ 0 ≤ p.1 ∧ p.1 < 24 ∧ 0 ≤ p.2 ∧ p.2 < 24 := by
  simp [inCell]

/-- Predicate checking whether a local coordinate lies on the boundary of `[0..23]²`. -/
@[expose] def onCellBorder (p : ℤ × ℤ) : Bool :=
  p.1 == 0 || p.1 == 23 || p.2 == 0 || p.2 == 23

/-- Characterization of `onCellBorder p = true`. -/
theorem onCellBorder_eq_true_iff (p : ℤ × ℤ) :
    onCellBorder p = true ↔ p.1 = 0 ∨ p.1 = 23 ∨ p.2 = 0 ∨ p.2 = 23 := by
  simp [onCellBorder, or_assoc]

/-- Characterization of `onCellBorder p = false`. -/
theorem onCellBorder_eq_false_iff (p : ℤ × ℤ) :
    onCellBorder p = false ↔ p.1 ≠ 0 ∧ p.1 ≠ 23 ∧ p.2 ≠ 0 ∧ p.2 ≠ 23 := by
  simp [onCellBorder, and_assoc]

/-- Predicate checking whether a local coordinate lies strictly inside the core box `[6..17]²`. -/
@[expose] def inCoreBox (p : ℤ × ℤ) : Bool :=
  decide (6 ≤ p.1 ∧ p.1 ≤ 17 ∧ 6 ≤ p.2 ∧ p.2 ≤ 17)

/-- Characterization of `inCoreBox p = true`. -/
theorem inCoreBox_eq_true_iff (p : ℤ × ℤ) :
    inCoreBox p = true ↔ 6 ≤ p.1 ∧ p.1 ≤ 17 ∧ 6 ≤ p.2 ∧ p.2 ≤ 17 := by
  simp [inCoreBox]

/-- Every point in `[6..17]²` lies in `[0..23]²`. -/
theorem inCell_of_inCoreBox {p : ℤ × ℤ} (h : inCoreBox p = true) : inCell p = true := by
  rw [inCoreBox_eq_true_iff] at h; rw [inCell_eq_true_iff]; omega

/-- No point in `[6..17]²` lies on the cell border. -/
theorem onCellBorder_eq_false_of_inCoreBox {p : ℤ × ℤ} (h : inCoreBox p = true) :
    onCellBorder p = false := by
  rw [inCoreBox_eq_true_iff] at h; rw [onCellBorder_eq_false_iff]; omega

/-- Add two quarter-turn rotations modulo `4`. -/
@[expose] def addRot (a b : Fin 4) : Fin 4 :=
  ⟨(a.1 + b.1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Subtract quarter-turn rotations modulo `4`. -/
@[expose] def subRot (a b : Fin 4) : Fin 4 :=
  ⟨(a.1 + 4 - b.1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Inverse rotation `subRot 0 s` cancels `rotCell s`. -/
theorem rotCell_subRot_zero (s : Fin 4) (p : ℤ × ℤ) :
    rotCell (subRot 0 s) (rotCell s p) = p := by
  fin_cases s <;> simp [subRot, rotCell]

/-- `rotCell s` cancels `rotCell (subRot 0 s)`. -/
theorem rotCell_subRot_zero' (s : Fin 4) (p : ℤ × ℤ) :
    rotCell s (rotCell (subRot 0 s) p) = p := by
  fin_cases s <;> simp [subRot, rotCell]

/-- Rotating `(0, y)` on side `s` equals rotating `(23, 23 - y)` on `oppSide s`. -/
theorem rotCell_opp_port (s : Fin 4) (y : ℤ) :
    rotCell s (0, y) = rotCell (oppSide s) (23, 23 - y) := by
  fin_cases s <;> simp [rotCell, oppSide]

/-- `rotCell` composes additively. -/
theorem rotCell_add (a b : Fin 4) (p : ℤ × ℤ) :
    rotCell a (rotCell b p) = rotCell (addRot a b) p := by
  fin_cases a <;> fin_cases b <;> simp [rotCell, addRot]

/-- `rotCell` is injective. -/
theorem rotCell_inj (s : Fin 4) {p q : ℤ × ℤ} (h : rotCell s p = rotCell s q) : p = q := by
  fin_cases s <;> simp [rotCell, Prod.ext_iff] at h ⊢ <;> omega

/-- `rotCell` preserves `[0..23]²` containment. -/
theorem inCell_rotCell (s : Fin 4) (p : ℤ × ℤ) : inCell (rotCell s p) = inCell p := by
  fin_cases s <;> simp only [inCell, rotCell, decide_eq_decide] <;> omega

/-- `rotCell` preserves boundary membership on `[0..23]²`. -/
theorem onCellBorder_rotCell (s : Fin 4) (p : ℤ × ℤ) :
    onCellBorder (rotCell s p) = onCellBorder p := by
  apply Bool.eq_iff_iff.mpr
  fin_cases s <;> simp only [onCellBorder, rotCell, Bool.or_eq_true, beq_iff_eq] <;> omega

/-- `rotCell` preserves `[6..17]²` core-box containment. -/
theorem inCoreBox_rotCell (s : Fin 4) (p : ℤ × ℤ) : inCoreBox (rotCell s p) = inCoreBox p := by
  fin_cases s <;> simp only [inCoreBox, rotCell, decide_eq_decide] <;> omega

/-- `rotCell` preserves unit-grid steps. -/
theorem isUnitStep_rotCell (s : Fin 4) (p q : ℤ × ℤ) :
    isUnitStep (rotCell s p) (rotCell s q) = isUnitStep p q := by
  apply Bool.eq_iff_iff.mpr
  rw [isUnitStep_eq_true_iff, isUnitStep_eq_true_iff]
  fin_cases s
  · rfl
  · change ((23 - p.2 - (23 - q.2)).natAbs + (p.1 - q.1).natAbs = 1) ↔
      ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1)
    omega
  · change ((23 - p.1 - (23 - q.1)).natAbs + (23 - p.2 - (23 - q.2)).natAbs = 1) ↔
      ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1)
    omega
  · change ((p.2 - q.2).natAbs + (23 - p.1 - (23 - q.1)).natAbs = 1) ↔
      ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1)
    omega

/-- `rotCell` preserves `intGridGraph.Adj`. -/
theorem adj_rotCell (s : Fin 4) {p q : ℤ × ℤ} :
    intGridGraph.Adj (rotCell s p) (rotCell s q) ↔ intGridGraph.Adj p q := by
  rw [← isUnitStep_eq_true_iff, ← isUnitStep_eq_true_iff, isUnitStep_rotCell]

/-- `shiftCell` is injective on `cell × [0..23]²`. -/
theorem shiftCell_inj {c1 c2 p1 p2 : ℤ × ℤ}
    (hp1 : inCell p1 = true) (hp2 : inCell p2 = true)
    (heq : shiftCell c1 p1 = shiftCell c2 p2) : c1 = c2 ∧ p1 = p2 := by
  simp only [inCell, decide_eq_true_eq] at hp1 hp2
  simp only [shiftCell, Prod.mk.injEq] at heq
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- `shiftCell c` is injective in its second argument. -/
theorem shiftCell_right_inj (c : ℤ × ℤ) {p q : ℤ × ℤ}
    (h : shiftCell c p = shiftCell c q) : p = q := by
  simp only [shiftCell, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- `shiftCell c` preserves `isUnitStep`. -/
theorem isUnitStep_shiftCell (c p q : ℤ × ℤ) :
    isUnitStep (shiftCell c p) (shiftCell c q) = isUnitStep p q := by
  apply Bool.eq_iff_iff.mpr
  rw [isUnitStep_eq_true_iff, isUnitStep_eq_true_iff]
  change ((24 * c.1 + p.1) - (24 * c.1 + q.1)).natAbs +
      ((24 * c.2 + p.2) - (24 * c.2 + q.2)).natAbs = 1 ↔
    (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1
  omega

/-- `shiftCell c` preserves `intGridGraph.Adj`. -/
theorem adj_shiftCell (c : ℤ × ℤ) {p q : ℤ × ℤ} :
    intGridGraph.Adj (shiftCell c p) (shiftCell c q) ↔ intGridGraph.Adj p q := by
  rw [← isUnitStep_eq_true_iff, ← isUnitStep_eq_true_iff, isUnitStep_shiftCell]

/-- Mapping `rotCell s` preserves `Nodup`. -/
theorem nodup_map_rotCell (s : Fin 4) {l : List (ℤ × ℤ)} (h : l.Nodup) :
    (l.map (rotCell s)).Nodup :=
  h.map fun _ _ heq => rotCell_inj s heq

/-- Mapping `shiftCell c` preserves `Nodup`. -/
theorem nodup_map_shiftCell (c : ℤ × ℤ) {l : List (ℤ × ℤ)} (h : l.Nodup) :
    (l.map (shiftCell c)).Nodup :=
  h.map fun _ _ heq => shiftCell_right_inj c heq

/-- Mapping `rotCell s` preserves `isUnitChain`. -/
theorem isUnitChain_map_rotCell (s : Fin 4) {l : List (ℤ × ℤ)} (h : isUnitChain l = true) :
    isUnitChain (l.map (rotCell s)) = true := by
  rw [isUnitChain_iff] at h ⊢
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact (adj_rotCell s).mpr (h i hi)

/-- Mapping `shiftCell c` preserves `isUnitChain`. -/
theorem isUnitChain_map_shiftCell (c : ℤ × ℤ) {l : List (ℤ × ℤ)} (h : isUnitChain l = true) :
    isUnitChain (l.map (shiftCell c)) = true := by
  rw [isUnitChain_iff] at h ⊢
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact (adj_shiftCell c).mpr (h i hi)

/-- Axis-aligned unit-step walk from `a` to `b` (inclusive), for small local coordinates. -/
@[expose] def segPts (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
  let n : ℕ := (b.1 - a.1).natAbs + (b.2 - a.2).natAbs
  let dx : ℤ := if a.1 < b.1 then 1 else if b.1 < a.1 then -1 else 0
  let dy : ℤ := if a.2 < b.2 then 1 else if b.2 < a.2 then -1 else 0
  (List.range (n + 1)).map fun i => (a.1 + (i : ℤ) * dx, a.2 + (i : ℤ) * dy)

/-- `segPts a b` is always nonempty. -/
theorem segPts_ne_nil (a b : ℤ × ℤ) : segPts a b ≠ [] := by
  unfold segPts
  simp only [Int.reduceNeg, mul_ite, mul_one, mul_neg, mul_zero, List.pure_def,
    List.bind_eq_flatMap, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range,
    Order.lt_add_one_iff, List.cons_ne_self, imp_false, not_le, not_forall, not_lt]
  exact ⟨0, Nat.zero_le _⟩

/-- Concatenate axis-aligned segments along a list of corners without duplicating corners. -/
@[expose] def polyPts : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | [a] => [a]
  | a :: b :: t => (segPts a b).dropLast ++ polyPts (b :: t)

/-- Consecutive directed edges of a vertex list. -/
@[expose] def pathEdges : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pathEdges (b :: t)

@[simp] theorem pathEdges_nil : pathEdges [] = [] := rfl
@[simp] theorem pathEdges_singleton (a : ℤ × ℤ) : pathEdges [a] = [] := rfl
@[simp] theorem pathEdges_cons_cons (a b : ℤ × ℤ) (t : List (ℤ × ℤ)) :
    pathEdges (a :: b :: t) = (a, b) :: pathEdges (b :: t) := rfl

/-- Undirected edge membership in a finite edge list. -/
@[expose] def hasUndirEdge (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u v : ℤ × ℤ) : Bool :=
  es.contains (u, v) || es.contains (v, u)

/-- Characterization of `hasUndirEdge es u v = true`. -/
theorem hasUndirEdge_eq_true_iff (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u v : ℤ × ℤ) :
    hasUndirEdge es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [hasUndirEdge]

/-- Local degree of vertex `u` in an edge list (counting distinct incident vertices). -/
@[expose] def localDeg (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u : ℤ × ℤ) : ℕ :=
  (([0, 1, 2, 3] : List (Fin 4)).filter fun k => hasUndirEdge es u (ptAdd u (dirVec k))).length

/-- Filter-length formula for `localDeg`. -/
theorem localDeg_eq_filter_length (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u : ℤ × ℤ) :
    localDeg es u =
      (([0, 1, 2, 3] : List (Fin 4)).filter fun k =>
        hasUndirEdge es u (ptAdd u (dirVec k))).length :=
  rfl

/-- Check that an edge list contains no duplicate undirected edges. -/
@[expose] def undirEdgesNodup (es : List ((ℤ × ℤ) × (ℤ × ℤ))) : Bool :=
  let canon (e : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
    if e.1.1 < e.2.1 || (e.1.1 == e.2.1 && e.1.2 ≤ e.2.2) then (e.1, e.2) else (e.2, e.1)
  decide (es.map canon).Nodup

/-- Every pair `(a, b)` in `pathEdges l` satisfies `a ∈ l ∧ b ∈ l`. -/
theorem mem_of_mem_pathEdges {l : List (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ pathEdges l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [pathEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at he
    | cons b t' =>
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨by simp, by simp⟩
      · have h := ih hrest
        exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩

/-- `pathEdges` commutes with `List.map f`. -/
theorem pathEdges_map (f : ℤ × ℤ → ℤ × ℤ) (l : List (ℤ × ℤ)) :
    pathEdges (l.map f) = (pathEdges l).map fun e => (f e.1, f e.2) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [pathEdges, List.map_cons]
      rw [← List.map_cons, ih]

/-- `pathEdges` of a reversed list equals the flipped edges of the original list. -/
theorem mem_pathEdges_reverse {l : List (ℤ × ℤ)} {u v : ℤ × ℤ} :
    (u, v) ∈ pathEdges l.reverse ↔ (v, u) ∈ pathEdges l := by
  have happ : ∀ (xs : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      pathEdges (xs ++ [x, y]) = pathEdges (xs ++ [x]) ++ [(x, y)] := by
    intro xs x y
    induction xs with
    | nil => rfl
    | cons z zs ihz =>
      cases zs with
      | nil => rfl
      | cons w ws =>
        change (z, w) :: pathEdges ((w :: ws) ++ [x, y]) =
          (z, w) :: (pathEdges ((w :: ws) ++ [x]) ++ [(x, y)])
        rw [ihz]
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b t' =>
      have hrev : (a :: b :: t').reverse = t'.reverse ++ [b, a] := by simp
      have hrev2 : (b :: t').reverse = t'.reverse ++ [b] := by simp
      simp only [hrev, happ, List.mem_append, ← hrev2, ih, pathEdges, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl rfl
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr rfl
        · exact Or.inl h

/-- `hasUndirEdge` is invariant under rotating both edges and endpoints by `rotCell s`. -/
theorem hasUndirEdge_map_rotEdge (s : Fin 4) (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u v : ℤ × ℤ) :
    hasUndirEdge (es.map (rotEdge s)) (rotCell s u) (rotCell s v) = hasUndirEdge es u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem, List.mem_map, rotEdge,
    Prod.mk.injEq]
  constructor
  · rintro (⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · obtain rfl := rotCell_inj s h1; obtain rfl := rotCell_inj s h2; exact Or.inl he
    · obtain rfl := rotCell_inj s h1; obtain rfl := rotCell_inj s h2; exact Or.inr he
  · rintro (h | h)
    · exact Or.inl ⟨(u, v), h, rfl, rfl⟩
    · exact Or.inr ⟨(v, u), h, rfl, rfl⟩

/-- `rotCell s` commutes with cardinal unit steps `ptAdd · (dirVec k)` by rotating `k`. -/
theorem rotCell_ptAdd_dirVec (s k : Fin 4) (u : ℤ × ℤ) :
    rotCell s (ptAdd u (dirVec k)) = ptAdd (rotCell s u) (dirVec (addRot s k)) := by
  fin_cases s <;> fin_cases k <;> simp [rotCell, ptAdd_eq, addRot] <;> omega

/-- Rotating an edge list by `rotEdge s` preserves `localDeg`. -/
theorem localDeg_map_rotEdge (s : Fin 4) (es : List ((ℤ × ℤ) × (ℤ × ℤ))) (u : ℤ × ℤ) :
    localDeg (es.map (rotEdge s)) (rotCell s u) = localDeg es u := by
  have hcard : ∀ (f : Fin 4 → Bool),
      (([0, 1, 2, 3] : List (Fin 4)).filter fun k => f (addRot s k)).length =
      (([0, 1, 2, 3] : List (Fin 4)).filter f).length := by
    intro f
    have hperm : (([0, 1, 2, 3] : List (Fin 4)).map (addRot s)).Perm [0, 1, 2, 3] := by
      fin_cases s <;> decide
    have := hperm.filter f |>.length_eq
    rwa [List.filter_map, List.length_map] at this
  unfold localDeg
  rw [← hcard (fun k => hasUndirEdge (es.map (rotEdge s)) (rotCell s u)
    (ptAdd (rotCell s u) (dirVec k)))]
  congr 1
  apply List.filter_congr
  intro k _
  rw [← rotCell_ptAdd_dirVec s k u, hasUndirEdge_map_rotEdge]

/-! ### Section 2: Route Tiles and Seam Edges -/

/-- Lane `y`-coordinates on a route (`[7, 8, 15, 16]` for a tree edge, `[15, 16]` otherwise). -/
@[expose] def routeLanes (inTree : Bool) : List ℤ :=
  if inTree then [7, 8, 15, 16] else [15, 16]

@[simp] theorem routeLanes_true : routeLanes true = [7, 8, 15, 16] := rfl
@[simp] theorem routeLanes_false : routeLanes false = [15, 16] := rfl

/-- Unrotated base lane path entering from West (`x = 0`) with relative exit `relOut ∈ {0,1,3}`. -/
@[expose] def baseRouteLanePts (relOut : ℕ) (y : ℤ) : List (ℤ × ℤ) :=
  if relOut == 0 then segPts (0, y) (23, y)
  else if relOut == 3 then polyPts [(0, y), (y, y), (y, 0)]
  else if relOut == 1 then polyPts [(0, y), (23 - y, y), (23 - y, 23)]
  else []

/-- Unit-step path of lane `y` inside a route cell entering from side `sIn` and exiting `sOut`. -/
@[expose] def routeLanePts (sIn sOut : Fin 4) (y : ℤ) : List (ℤ × ℤ) :=
  let relOut : ℕ := (sOut.1 + 6 - sIn.1) % 4
  (baseRouteLanePts relOut y).map (rotCell (oppSide sIn))

/-- Rotated-map formula for `routeLanePts`. -/
theorem routeLanePts_eq_map (sIn sOut : Fin 4) (y : ℤ) :
    routeLanePts sIn sOut y =
      (baseRouteLanePts ((sOut.1 + 6 - sIn.1) % 4) y).map (rotCell (oppSide sIn)) := rfl

/-- Vertices of the route tile from `sIn` to `sOut`. -/
@[expose] def routeTileVerts (sIn sOut : Fin 4) (inTree : Bool) : List (ℤ × ℤ) :=
  (routeLanes inTree).flatMap (routeLanePts sIn sOut)

/-- FlatMap formula for `routeTileVerts`. -/
theorem routeTileVerts_eq_flatMap (sIn sOut : Fin 4) (inTree : Bool) :
    routeTileVerts sIn sOut inTree = (routeLanes inTree).flatMap (routeLanePts sIn sOut) := rfl

/-- Edges of the route tile from `sIn` to `sOut`. -/
@[expose] def routeTileEdges (sIn sOut : Fin 4) (inTree : Bool) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (routeLanes inTree).flatMap fun y => pathEdges (routeLanePts sIn sOut y)

/-- FlatMap formula for `routeTileEdges`. -/
theorem routeTileEdges_eq_flatMap (sIn sOut : Fin 4) (inTree : Bool) :
    routeTileEdges sIn sOut inTree =
      (routeLanes inTree).flatMap fun y => pathEdges (routeLanePts sIn sOut y) := rfl

/-- Expected border ports of the route tile from `sIn` to `sOut`. -/
@[expose] def routeBorderPorts (sIn sOut : Fin 4) (inTree : Bool) : List (ℤ × ℤ) :=
  (routeLanes inTree).flatMap fun y =>
    [rotCell (oppSide sIn) (0, y), rotCell sOut (23, y)]

/-- Membership characterization for `routeBorderPorts`. -/
theorem mem_routeBorderPorts_iff (sIn sOut : Fin 4) (inTree : Bool) {p : ℤ × ℤ} :
    p ∈ routeBorderPorts sIn sOut inTree ↔
      ∃ y ∈ routeLanes inTree,
        p = rotCell (oppSide sIn) (0, y) ∨ p = rotCell sOut (23, y) := by
  simp [routeBorderPorts]

/-- Seam edges crossing from macrocell `cell` out side `s` to `ptAdd cell (dirVec s)`. -/
@[expose] def seamEdges (cell : ℤ × ℤ) (s : Fin 4) (inTree : Bool) :
    List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let nextCell := ptAdd cell (dirVec s)
  (routeLanes inTree).map fun y =>
    (shiftCell cell (rotCell s (23, y)), shiftCell nextCell (rotCell s (0, y)))

/-- Map formula for `seamEdges`. -/
theorem seamEdges_eq_map (cell : ℤ × ℤ) (s : Fin 4) (inTree : Bool) :
    seamEdges cell s inTree =
      (routeLanes inTree).map fun y =>
        (shiftCell cell (rotCell s (23, y)),
          shiftCell (ptAdd cell (dirVec s)) (rotCell s (0, y))) := rfl

/-- Membership characterization for `seamEdges`. -/
theorem mem_seamEdges_iff (cell : ℤ × ℤ) (s : Fin 4) (inTree : Bool)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ seamEdges cell s inTree ↔
      ∃ y ∈ routeLanes inTree,
        (shiftCell cell (rotCell s (23, y)),
          shiftCell (ptAdd cell (dirVec s)) (rotCell s (0, y))) = e := by
  simp [seamEdges]

private def baseRouteVerts (relOut : ℕ) (inTree : Bool) : List (ℤ × ℤ) :=
  (routeLanes inTree).flatMap (baseRouteLanePts relOut)

private def baseRouteEdges (relOut : ℕ) (inTree : Bool) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (routeLanes inTree).flatMap fun y => pathEdges (baseRouteLanePts relOut y)

private def baseRoutePorts (relOut : Fin 4) (inTree : Bool) : List (ℤ × ℤ) :=
  (routeLanes inTree).flatMap fun y => [(0, y), rotCell relOut (23, y)]

private def baseRouteCheck (relOut : Fin 4) (inTree : Bool) : Bool :=
  let vs := baseRouteVerts relOut.1 inTree
  let es := baseRouteEdges relOut.1 inTree
  let bp := baseRoutePorts relOut inTree
  let lanes := routeLanes inTree
  decide vs.Nodup &&
  vs.all inCell &&
  es.all (fun e => isUnitStep e.1 e.2 && vs.contains e.1 && vs.contains e.2) &&
  vs.all (fun p => onCellBorder p == bp.contains p) &&
  vs.all (fun p => localDeg es p == (if bp.contains p then 1 else 2)) &&
  lanes.all (fun y =>
    let pts := baseRouteLanePts relOut.1 y
    decide pts.Nodup &&
    isUnitChain pts &&
    (pts.head? == some (0, y)) &&
    (pts.getLast? == some (rotCell relOut (23, y))))

private theorem baseRouteCheck_0_f : baseRouteCheck 0 false = true := by decide
private theorem baseRouteCheck_0_t : baseRouteCheck 0 true = true := by decide
private theorem baseRouteCheck_1_f : baseRouteCheck 1 false = true := by decide
private theorem baseRouteCheck_1_t : baseRouteCheck 1 true = true := by decide
private theorem baseRouteCheck_3_f : baseRouteCheck 3 false = true := by decide
private theorem baseRouteCheck_3_t : baseRouteCheck 3 true = true := by decide

private theorem baseRouteCheck_ok (rel : Fin 4) (inTree : Bool) (h : rel ≠ 2) :
    baseRouteCheck rel inTree = true := by
  fin_cases rel <;> cases inTree
  · exact baseRouteCheck_0_f
  · exact baseRouteCheck_0_t
  · exact baseRouteCheck_1_f
  · exact baseRouteCheck_1_t
  · exact absurd rfl h
  · exact absurd rfl h
  · exact baseRouteCheck_3_f
  · exact baseRouteCheck_3_t

/-- Verified structural invariants for all 24 route tiles (`sIn ≠ sOut`, `inTree ∈ Bool`). -/
theorem routeTile_ok (sIn sOut : Fin 4) (inTree : Bool) (hne : sIn ≠ sOut) :
    let vs := routeTileVerts sIn sOut inTree
    let es := routeTileEdges sIn sOut inTree
    let bp := routeBorderPorts sIn sOut inTree
    vs.Nodup ∧
    (∀ p ∈ vs, inCell p = true) ∧
    (∀ e ∈ es, isUnitStep e.1 e.2 = true ∧ e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    (∀ p ∈ vs, onCellBorder p = bp.contains p) ∧
    (∀ p ∈ vs, localDeg es p = if bp.contains p then 1 else 2) ∧
    (∀ y ∈ routeLanes inTree,
      let pts := routeLanePts sIn sOut y
      pts.Nodup ∧ isUnitChain pts = true ∧
      pts.head? = some (rotCell (oppSide sIn) (0, y)) ∧
      pts.getLast? = some (rotCell sOut (23, y))) := by
  let rel : Fin 4 := ⟨(sOut.1 + 6 - sIn.1) % 4, Nat.mod_lt _ (by decide)⟩
  have hrel_ne2 : rel ≠ 2 := by
    intro h; fin_cases sIn <;> fin_cases sOut <;> simp [rel] at h hne
  have hrot_add : addRot (oppSide sIn) rel = sOut := by
    fin_cases sIn <;> fin_cases sOut <;> simp [oppSide, rel, addRot]
  have hbase : baseRouteCheck rel inTree = true := baseRouteCheck_ok rel inTree hrel_ne2
  simp only [baseRouteCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.contains_iff_mem] at hbase
  rcases hbase with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hvs_eq : routeTileVerts sIn sOut inTree =
      (baseRouteVerts rel.1 inTree).map (rotCell (oppSide sIn)) := by
    simp only [routeTileVerts, baseRouteVerts, List.map_flatMap]; rfl
  have hes_eq : routeTileEdges sIn sOut inTree =
      (baseRouteEdges rel.1 inTree).map (rotEdge (oppSide sIn)) := by
    simp only [routeTileEdges, baseRouteEdges, routeLanePts, rel, pathEdges_map, List.map_flatMap]
    rfl
  have hbp_eq : routeBorderPorts sIn sOut inTree =
      (baseRoutePorts rel inTree).map (rotCell (oppSide sIn)) := by
    simp only [routeBorderPorts, baseRoutePorts, List.map_flatMap, List.map_cons, List.map_nil,
      rotCell_add, hrot_add]
  have hbp_mem : ∀ q, (routeBorderPorts sIn sOut inTree).contains (rotCell (oppSide sIn) q) =
      (baseRoutePorts rel inTree).contains q := by
    intro q
    apply Bool.eq_iff_iff.mpr
    simp only [hbp_eq, List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨r, hr, heq⟩ => rotCell_inj _ heq ▸ hr, fun hq => ⟨q, hq, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvs_eq]; exact nodup_map_rotCell _ h1
  · intro p hp
    rw [hvs_eq] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [inCell_rotCell]; exact h2 q hq
  · intro e he
    rw [hes_eq] at he
    rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    have h0 := h3 e0 he0
    rw [hvs_eq]
    exact ⟨by simpa only [rotEdge, isUnitStep_rotCell] using h0.1.1,
      List.mem_map.mpr ⟨e0.1, h0.1.2, rfl⟩, List.mem_map.mpr ⟨e0.2, h0.2, rfl⟩⟩
  · intro p hp
    rw [hvs_eq] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [onCellBorder_rotCell, hbp_mem]
    simpa only [List.contains_iff_mem] using h4 q hq
  · intro p hp
    rw [hvs_eq] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [hes_eq, localDeg_map_rotEdge, hbp_mem]
    simpa only [List.contains_iff_mem] using h5 q hq
  · intro y hy
    have h0 := h6 y hy
    refine ⟨nodup_map_rotCell _ h0.1.1.1, isUnitChain_map_rotCell _ h0.1.1.2, ?_, ?_⟩
    · simp only [routeLanePts, List.head?_map, show (sOut.1 + 6 - sIn.1) % 4 = rel.1 from rfl,
        h0.1.2, Option.map_some]
    · simp only [routeLanePts, List.getLast?_map, show (sOut.1 + 6 - sIn.1) % 4 = rel.1 from rfl,
        h0.2, Option.map_some, rotCell_add, hrot_add]

/-- Every seam edge between adjacent macrocells is a unit grid step. -/
theorem seamEdges_unitStep (cell : ℤ × ℤ) (s : Fin 4) (inTree : Bool)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ seamEdges cell s inTree) :
    isUnitStep e.1 e.2 = true := by
  simp only [seamEdges, List.mem_map] at he
  rcases he with ⟨y, hy, rfl⟩
  have hy_mem : y = 7 ∨ y = 8 ∨ y = 15 ∨ y = 16 := by
    cases inTree <;> simp [routeLanes] at hy <;> omega
  have hcheck : ∀ (k : Fin 4) (yl : ℤ), (yl = 7 ∨ yl = 8 ∨ yl = 15 ∨ yl = 16) →
      ((rotCell k (23, yl)).1 - (24 * (dirVec k).1 + (rotCell k (0, yl)).1)).natAbs +
      ((rotCell k (23, yl)).2 - (24 * (dirVec k).2 + (rotCell k (0, yl)).2)).natAbs = 1 := by
    intro k yl hyl
    rcases hyl with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide
  have h1 := hcheck s y hy_mem
  rw [isUnitStep_eq_true_iff]
  change ((24 * cell.1 + (rotCell s (23, y)).1) -
      (24 * (cell.1 + (dirVec s).1) + (rotCell s (0, y)).1)).natAbs +
    ((24 * cell.2 + (rotCell s (23, y)).2) -
      (24 * (cell.2 + (dirVec s).2) + (rotCell s (0, y)).2)).natAbs = 1
  omega

/-- The Clause border coordinate on side `oppSide s` matches the incoming route coordinate
`rotCell s (0, y)`. -/
theorem clause_border_eq_route_in (s : Fin 4) (y : ℤ) :
    rotCell (oppSide s) (23, 23 - y) = rotCell s (0, y) := by
  fin_cases s <;> simp [oppSide, rotCell]

/-! ### Section 3: `arcs12` Coupling Gadget and Outer Perimeter Ring -/

/-- The 12 interior vertices of `arcs12_UNDIR` shifted to `[19..22] × [14..16]`. -/
@[expose] def arcs12InnerVerts : List (ℤ × ℤ) :=
  ([0, 1, 2, 3] : List ℤ).flatMap fun lx =>
    ([0, 1, 2] : List ℤ).map fun ly => (19 + lx, 14 + ly)

/-- Vertices of `arcs12_UNDIR` plus its two East border ports `(23, 15), (23, 16)`. -/
@[expose] def arcs12Verts : List (ℤ × ℤ) :=
  arcs12InnerVerts ++ [(23, 15), (23, 16)]

/-- Internal edges of `arcs12_UNDIR` (`4 × 3` grid minus 3 edges), plus its 4 port edges. -/
@[expose] def arcs12Edges : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let drop (a b : ℤ × ℤ) : Bool :=
    (a == (0, 1) && b == (1, 1)) ||
    (a == (1, 2) && b == (2, 2)) ||
    (a == (2, 1) && b == (3, 1))
  let horiz := ([0, 1, 2] : List ℤ).flatMap fun lx =>
    ([0, 1, 2] : List ℤ).filterMap fun ly =>
      if drop (lx, ly) (lx + 1, ly) then none
      else some ((19 + lx, 14 + ly), (20 + lx, 14 + ly))
  let vert := ([0, 1, 2, 3] : List ℤ).flatMap fun lx =>
    ([0, 1] : List ℤ).map fun ly =>
      ((19 + lx, 14 + ly), (19 + lx, 15 + ly))
  horiz ++ vert ++
    [((18, 15), (19, 15)), ((18, 16), (19, 16)),
     ((22, 15), (23, 15)), ((22, 16), (23, 16))]

/-- Forward Mode 2 path of `arcs12` (Clause active, Variable inactive): `(23, 16) → (23, 15)`. -/
@[expose] def arcs12Mode2 : List (ℤ × ℤ) :=
  (23, 16) ::
    ([(3, 2), (2, 2), (2, 1), (1, 1), (1, 2), (0, 2),
      (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (3, 1)].map fun q => (19 + q.1, 14 + q.2)) ++
    [(23, 15)]

/-- Forward Mode 3 left U-turn of `arcs12` (Variable side): `(18, 15) → (18, 16)`. -/
@[expose] def arcs12Mode3L : List (ℤ × ℤ) :=
  (18, 15) ::
    ([(0, 1), (0, 0), (1, 0), (1, 1), (1, 2), (0, 2)].map fun q => (19 + q.1, 14 + q.2)) ++
    [(18, 16)]

/-- Forward Mode 3 right U-turn of `arcs12` (Clause side): `(23, 16) → (23, 15)`. -/
@[expose] def arcs12Mode3R : List (ℤ × ℤ) :=
  (23, 16) ::
    ([(3, 2), (2, 2), (2, 1), (2, 0), (3, 0), (3, 1)].map fun q => (19 + q.1, 14 + q.2)) ++
    [(23, 15)]

/-- Forward Mode 4 top cross-through of `arcs12`: `(18, 15) → (23, 15)`. -/
@[expose] def arcs12Mode4Top : List (ℤ × ℤ) :=
  (18, 15) ::
    ([(0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (3, 1)].map fun q => (19 + q.1, 14 + q.2)) ++
    [(23, 15)]

/-- `arcs12Mode4Top` is nonempty. -/
theorem arcs12Mode4Top_ne_nil : arcs12Mode4Top ≠ [] := by decide

/-- Forward Mode 4 bottom cross-through of `arcs12`: `(23, 16) → (18, 16)`. -/
@[expose] def arcs12Mode4Bot : List (ℤ × ℤ) :=
  (23, 16) ::
    ([(3, 2), (2, 2), (2, 1), (1, 1), (1, 2), (0, 2)].map fun q => (19 + q.1, 14 + q.2)) ++
    [(18, 16)]

/-- `arcs12Mode4Bot` is nonempty. -/
theorem arcs12Mode4Bot_ne_nil : arcs12Mode4Bot ≠ [] := by decide

private def arcs12PathOk (p : List (ℤ × ℤ)) (a b : ℤ × ℤ) : Bool :=
  decide p.Nodup && isUnitChain p && (p.head? == some a) && (p.getLast? == some b) &&
  (pathEdges p).all (fun e => hasUndirEdge arcs12Edges e.1 e.2)

private theorem arcs12PathOk_iff (p : List (ℤ × ℤ)) (a b : ℤ × ℤ) :
    arcs12PathOk p a b = true ↔
      p.Nodup ∧ isUnitChain p = true ∧ p.head? = some a ∧ p.getLast? = some b ∧
      ∀ e ∈ pathEdges p, hasUndirEdge arcs12Edges e.1 e.2 = true := by
  simp only [arcs12PathOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  tauto

/-- All forward `arcs12` modes (`Mode 2`, `Mode 3`, `Mode 4`) are valid unit chains partitioning
`arcs12Verts` with exact port endpoints. -/
theorem arcs12Modes_ok :
    (arcs12Mode2.Nodup ∧ isUnitChain arcs12Mode2 = true ∧
      arcs12Mode2.head? = some (23, 16) ∧ arcs12Mode2.getLast? = some (23, 15) ∧
      (∀ e ∈ pathEdges arcs12Mode2, hasUndirEdge arcs12Edges e.1 e.2 = true) ∧
      (∀ p, p ∈ arcs12Mode2 ↔ p ∈ arcs12Verts)) ∧
    (arcs12Mode3L.Nodup ∧ isUnitChain arcs12Mode3L = true ∧
      arcs12Mode3L.head? = some (18, 15) ∧ arcs12Mode3L.getLast? = some (18, 16) ∧
      (∀ e ∈ pathEdges arcs12Mode3L, hasUndirEdge arcs12Edges e.1 e.2 = true)) ∧
    (arcs12Mode3R.Nodup ∧ isUnitChain arcs12Mode3R = true ∧
      arcs12Mode3R.head? = some (23, 16) ∧ arcs12Mode3R.getLast? = some (23, 15) ∧
      (∀ e ∈ pathEdges arcs12Mode3R, hasUndirEdge arcs12Edges e.1 e.2 = true)) ∧
    ((arcs12Mode3L.tail.dropLast ++ arcs12Mode3R).Nodup ∧
      (∀ p, p ∈ arcs12Mode3L.tail.dropLast ++ arcs12Mode3R ↔ p ∈ arcs12Verts)) ∧
    (arcs12Mode4Top.Nodup ∧ isUnitChain arcs12Mode4Top = true ∧
      arcs12Mode4Top.head? = some (18, 15) ∧ arcs12Mode4Top.getLast? = some (23, 15) ∧
      (∀ e ∈ pathEdges arcs12Mode4Top, hasUndirEdge arcs12Edges e.1 e.2 = true)) ∧
    (arcs12Mode4Bot.Nodup ∧ isUnitChain arcs12Mode4Bot = true ∧
      arcs12Mode4Bot.head? = some (23, 16) ∧ arcs12Mode4Bot.getLast? = some (18, 16) ∧
      (∀ e ∈ pathEdges arcs12Mode4Bot, hasUndirEdge arcs12Edges e.1 e.2 = true)) ∧
    ((arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast).Nodup ∧
      (∀ p, p ∈ arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast ↔ p ∈ arcs12Verts)) := by
  have hm2 := (arcs12PathOk_iff _ _ _).mp
    (by decide : arcs12PathOk arcs12Mode2 (23, 16) (23, 15) = true)
  have hm3L := (arcs12PathOk_iff _ _ _).mp
    (by decide : arcs12PathOk arcs12Mode3L (18, 15) (18, 16) = true)
  have hm3R := (arcs12PathOk_iff _ _ _).mp
    (by decide : arcs12PathOk arcs12Mode3R (23, 16) (23, 15) = true)
  have hm4T := (arcs12PathOk_iff _ _ _).mp
    (by decide : arcs12PathOk arcs12Mode4Top (18, 15) (23, 15) = true)
  have hm4B := (arcs12PathOk_iff _ _ _).mp
    (by decide : arcs12PathOk arcs12Mode4Bot (23, 16) (18, 16) = true)
  have hcov2 : ∀ p, p ∈ arcs12Mode2 ↔ p ∈ arcs12Verts := by
    have h1 : arcs12Mode2.all (fun x => arcs12Verts.contains x) = true := by decide
    have h2 : arcs12Verts.all (fun x => arcs12Mode2.contains x) = true := by decide
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 h2
    exact fun p => ⟨h1 p, h2 p⟩
  have hcov3 : (arcs12Mode3L.tail.dropLast ++ arcs12Mode3R).Nodup ∧
      ∀ p, p ∈ arcs12Mode3L.tail.dropLast ++ arcs12Mode3R ↔ p ∈ arcs12Verts := by
    have hnd : (arcs12Mode3L.tail.dropLast ++ arcs12Mode3R).Nodup := by decide
    have h1 : (arcs12Mode3L.tail.dropLast ++ arcs12Mode3R).all
        (fun x => arcs12Verts.contains x) = true := by decide
    have h2 : arcs12Verts.all
        (fun x => (arcs12Mode3L.tail.dropLast ++ arcs12Mode3R).contains x) = true := by decide
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 h2
    exact ⟨hnd, fun p => ⟨h1 p, h2 p⟩⟩
  have hcov4 : (arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast).Nodup ∧
      ∀ p, p ∈ arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast ↔ p ∈ arcs12Verts := by
    have hnd : (arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast).Nodup := by decide
    have h1 : (arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast).all
        (fun x => arcs12Verts.contains x) = true := by decide
    have h2 : arcs12Verts.all
        (fun x => (arcs12Mode4Top.tail ++ arcs12Mode4Bot.dropLast).contains x) = true := by decide
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 h2
    exact ⟨hnd, fun p => ⟨h1 p, h2 p⟩⟩
  exact ⟨⟨hm2.1, hm2.2.1, hm2.2.2.1, hm2.2.2.2.1, hm2.2.2.2.2, hcov2⟩,
    hm3L, hm3R, hcov3, hm4T, hm4B, hcov4⟩

/-- East side of the outer perimeter ring `∂([5..18]²)`, half-open `(18, 5)..(18, 17)`. -/
@[expose] def ringSideBase : List (ℤ × ℤ) := segPts (18, 5) (18, 17)

/-- All 52 vertices of the outer perimeter ring `∂([5..18]²)` in CCW order. -/
@[expose] def ringVerts : List (ℤ × ℤ) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun s => ringSideBase.map (rotCell s)

/-- Membership characterization for `ringVerts`. -/
theorem mem_ringVerts_iff {p : ℤ × ℤ} :
    p ∈ ringVerts ↔ ∃ s ∈ ([0, 1, 2, 3] : List (Fin 4)), ∃ q ∈ ringSideBase, rotCell s q = p := by
  simp only [ringVerts, List.mem_flatMap, List.mem_map]

/-- `ringVerts` is duplicate-free, strictly inside `[0..23]²`, and disjoint from `[6..17]²`. -/
theorem ringVerts_ok :
    ringVerts.Nodup ∧
    (∀ p ∈ ringVerts, inCell p = true ∧ inCoreBox p = false ∧ onCellBorder p = false) := by
  decide

/-- Outer band vertices attached on the East side (`x ∈ [19..23]`), before rotation. -/
@[expose] def sideBandVerts (isVar inAct inTree : Bool) : List (ℤ × ℤ) :=
  let tVerts :=
    if inTree then
      let (ty0, ty1) : ℤ × ℤ := if isVar then (7, 8) else (15, 16)
      segPts (19, ty0) (23, ty0) ++ segPts (19, ty1) (23, ty1)
    else []
  let eVerts :=
    if inAct then
      if isVar then arcs12Verts
      else segPts (19, 7) (23, 7) ++ segPts (19, 8) (23, 8)
    else []
  tVerts ++ eVerts

/-- Decomposition of `sideBandVerts` into tree-band and E-band segments. -/
theorem sideBandVerts_eq_append (isVar inAct inTree : Bool) :
    sideBandVerts isVar inAct inTree =
      (if inTree then
        let (ty0, ty1) : ℤ × ℤ := if isVar then (7, 8) else (15, 16)
        segPts (19, ty0) (23, ty0) ++ segPts (19, ty1) (23, ty1)
      else []) ++
      (if inAct then
        if isVar then arcs12Verts
        else segPts (19, 7) (23, 7) ++ segPts (19, 8) (23, 8)
      else []) := rfl

/-- Outer ring + attachment edges on the East side, before rotation. -/
@[expose] def sideOuterEdges (isVar inAct inTree : Bool) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let open0 := if isVar then inTree else inAct
  let open1 := if isVar then inAct else inTree
  let rEdges :=
    pathEdges (segPts (18, 5) (18, 7)) ++
    (if open0 then [] else [((18, 7), (18, 8))]) ++
    pathEdges (segPts (18, 8) (18, 15)) ++
    (if open1 then [] else [((18, 15), (18, 16))]) ++
    pathEdges (segPts (18, 16) (18, 18))
  let tEdges :=
    if inTree then
      let (ty0, ty1) : ℤ × ℤ := if isVar then (7, 8) else (15, 16)
      pathEdges (segPts (18, ty0) (23, ty0)) ++ pathEdges (segPts (18, ty1) (23, ty1))
    else []
  let eEdges :=
    if inAct then
      if isVar then arcs12Edges
      else pathEdges (segPts (18, 7) (23, 7)) ++ pathEdges (segPts (18, 8) (23, 8)) ++
        [((19, 7), (19, 8))]
    else []
  rEdges ++ tEdges ++ eEdges

/-- Expected East border ports on side `0` (`x = 23`). -/
@[expose] def sideBorderPorts (isVar inAct inTree : Bool) : List (ℤ × ℤ) :=
  let tPorts :=
    if inTree then (if isVar then [(23, 7), (23, 8)] else [(23, 15), (23, 16)]) else []
  let ePorts :=
    if inAct then (if isVar then [(23, 15), (23, 16)] else [(23, 7), (23, 8)]) else []
  tPorts ++ ePorts

/-- Decomposition of `sideBorderPorts` into tree-band and E-band ports. -/
theorem sideBorderPorts_eq_append (isVar inAct inTree : Bool) :
    sideBorderPorts isVar inAct inTree =
      (if inTree then (if isVar then [(23, 7), (23, 8)] else [(23, 15), (23, 16)]) else []) ++
      (if inAct then (if isVar then [(23, 15), (23, 16)] else [(23, 7), (23, 8)]) else []) := rfl

/-- Outer vertices of a vertex tile (perimeter ring + side bands on all 4 sides). -/
@[expose] def vertexOuterVerts (isVar : Bool) (activeMask treeMask : Fin 4 → Bool) :
    List (ℤ × ℤ) :=
  ringVerts ++
    ([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
      (sideBandVerts isVar (activeMask s) (treeMask s)).map (rotCell s)

/-- Decomposition of `vertexOuterVerts` into perimeter ring and rotated side bands. -/
theorem vertexOuterVerts_eq_append (isVar : Bool) (activeMask treeMask : Fin 4 → Bool) :
    vertexOuterVerts isVar activeMask treeMask =
      ringVerts ++
        ([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
          (sideBandVerts isVar (activeMask s) (treeMask s)).map (rotCell s) := rfl

/-- Outer edges of a vertex tile (perimeter ring + side attachments on all 4 sides). -/
@[expose] def vertexOuterEdges (isVar : Bool) (activeMask treeMask : Fin 4 → Bool) :
    List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
    (sideOuterEdges isVar (activeMask s) (treeMask s)).map (rotEdge s)

/-- FlatMap formula for `vertexOuterEdges`. -/
theorem vertexOuterEdges_eq_flatMap (isVar : Bool) (activeMask treeMask : Fin 4 → Bool) :
    vertexOuterEdges isVar activeMask treeMask =
      ([0, 1, 2, 3] : List (Fin 4)).flatMap fun s =>
        (sideOuterEdges isVar (activeMask s) (treeMask s)).map (rotEdge s) := rfl

private def outerSideCheck (isVar inAct inTree : Bool) : Bool :=
  let bv := sideBandVerts isVar inAct inTree
  let rv := segPts (18, 5) (18, 18)
  let es := sideOuterEdges isVar inAct inTree
  let bp := sideBorderPorts isVar inAct inTree
  decide bv.Nodup &&
  bv.all (fun p => decide (19 ≤ p.1 ∧ p.1 ≤ 23 ∧ 5 ≤ p.2 ∧ p.2 ≤ 18)) &&
  es.all (fun e => isUnitStep e.1 e.2 && (bv.contains e.1 || rv.contains e.1) &&
    (bv.contains e.2 || rv.contains e.2)) &&
  bv.all (fun p => onCellBorder p == bp.contains p) &&
  bv.all (fun p =>
    let d := localDeg es p + (if bp.contains p then 1 else 0)
    decide (2 ≤ d ∧ d ≤ 3))

private theorem outerSideCheck_ok :
    ∀ (isVar inAct inTree : Bool), (inTree = true → inAct = true) →
      outerSideCheck isVar inAct inTree = true := by
  decide

/-- Verified geometric invariants for every East side band (`inTree → inAct`). -/
theorem outerSide_ok (isVar inAct inTree : Bool) (h : inTree = true → inAct = true) :
    let bv := sideBandVerts isVar inAct inTree
    let rv := segPts (18, 5) (18, 18)
    let es := sideOuterEdges isVar inAct inTree
    let bp := sideBorderPorts isVar inAct inTree
    bv.Nodup ∧
    (∀ p ∈ bv, 19 ≤ p.1 ∧ p.1 ≤ 23 ∧ 5 ≤ p.2 ∧ p.2 ≤ 18) ∧
    (∀ e ∈ es, isUnitStep e.1 e.2 = true ∧ (e.1 ∈ bv ∨ e.1 ∈ rv) ∧ (e.2 ∈ bv ∨ e.2 ∈ rv)) ∧
    (∀ p ∈ bv, onCellBorder p = bp.contains p) ∧
    (∀ p ∈ bv, 2 ≤ localDeg es p + (if bp.contains p then 1 else 0) ∧
      localDeg es p + (if bp.contains p then 1 else 0) ≤ 3) := by
  have hc := outerSideCheck_ok isVar inAct inTree h
  simp only [outerSideCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, h2, fun e he => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := h3 e he; exact ⟨this.1.1, this.1.2, this.2⟩
  · simpa only [List.contains_iff_mem] using h4 p hp
  · simpa only [List.contains_iff_mem] using h5 p hp

/-! ### Section 4: Inner Cores (`C1`, `C2`, `C3`, `Vpm`, `Vppm`) and Vertex Tiles -/

/-- Classification of the 10 canonical inner core templates for variable and clause tiles. -/
inductive CoreKind where
  /-- Pure variable (`V_1`, `V_{++}`, `V_{+++}`): empty inner core. -/
  | pureVar
  /-- Unit clause (`C_1`), canonical active side `[0]`. -/
  | c1
  /-- Binary clause (`C_2`), canonical adjacent active sides `[0, 1]`. -/
  | c2Adj
  /-- Binary clause (`C_2`), canonical opposite active sides `[0, 2]`. -/
  | c2Opp
  /-- Ternary clause (`C_3`), canonical active sides `[0, 1, 2]`. -/
  | c3
  /-- Mixed binary variable (`V_{+-}`), canonical adjacent active sides `[0, 1]`. -/
  | vpmAdj
  /-- Mixed binary variable (`V_{+-}`), canonical opposite active sides `[0, 2]`. -/
  | vpmOpp
  /-- Mixed ternary variable (`V_{++-}`), canonical sides `[0, 1, 2]`, minority at side `0`. -/
  | vppm0
  /-- Mixed ternary variable (`V_{++-}`), canonical sides `[0, 1, 2]`, minority at side `1`. -/
  | vppm1
  /-- Mixed ternary variable (`V_{++-}`), canonical sides `[0, 1, 2]`, minority at side `2`. -/
  | vppm2
  deriving DecidableEq, Repr

/-- Whether a `CoreKind` represents a variable tile (`true`) or a clause tile (`false`). -/
@[expose] def CoreKind.isVar : CoreKind → Bool
  | .pureVar | .vpmAdj | .vpmOpp | .vppm0 | .vppm1 | .vppm2 => true
  | .c1 | .c2Adj | .c2Opp | .c3 => false

@[simp] theorem CoreKind.isVar_pureVar : CoreKind.pureVar.isVar = true := rfl
@[simp] theorem CoreKind.isVar_c1 : CoreKind.c1.isVar = false := rfl
@[simp] theorem CoreKind.isVar_c2Adj : CoreKind.c2Adj.isVar = false := rfl
@[simp] theorem CoreKind.isVar_c2Opp : CoreKind.c2Opp.isVar = false := rfl
@[simp] theorem CoreKind.isVar_c3 : CoreKind.c3.isVar = false := rfl
@[simp] theorem CoreKind.isVar_vpmAdj : CoreKind.vpmAdj.isVar = true := rfl
@[simp] theorem CoreKind.isVar_vpmOpp : CoreKind.vpmOpp.isVar = true := rfl
@[simp] theorem CoreKind.isVar_vppm0 : CoreKind.vppm0.isVar = true := rfl
@[simp] theorem CoreKind.isVar_vppm1 : CoreKind.vppm1.isVar = true := rfl
@[simp] theorem CoreKind.isVar_vppm2 : CoreKind.vppm2.isVar = true := rfl

/-- Canonical active sides in the unrotated frame for each non-pure `CoreKind`. -/
@[expose] def CoreKind.canonSides : CoreKind → List (Fin 4)
  | .pureVar => []
  | .c1 => [0]
  | .c2Adj | .vpmAdj => [0, 1]
  | .c2Opp | .vpmOpp => [0, 2]
  | .c3 | .vppm0 | .vppm1 | .vppm2 => [0, 1, 2]

@[simp] theorem CoreKind.canonSides_pureVar : CoreKind.pureVar.canonSides = [] := rfl
@[simp] theorem CoreKind.canonSides_c1 : CoreKind.c1.canonSides = [0] := rfl
@[simp] theorem CoreKind.canonSides_c2Adj : CoreKind.c2Adj.canonSides = [0, 1] := rfl
@[simp] theorem CoreKind.canonSides_c2Opp : CoreKind.c2Opp.canonSides = [0, 2] := rfl
@[simp] theorem CoreKind.canonSides_c3 : CoreKind.c3.canonSides = [0, 1, 2] := rfl
@[simp] theorem CoreKind.canonSides_vpmAdj : CoreKind.vpmAdj.canonSides = [0, 1] := rfl
@[simp] theorem CoreKind.canonSides_vpmOpp : CoreKind.vpmOpp.canonSides = [0, 2] := rfl
@[simp] theorem CoreKind.canonSides_vppm0 : CoreKind.vppm0.canonSides = [0, 1, 2] := rfl
@[simp] theorem CoreKind.canonSides_vppm1 : CoreKind.vppm1.canonSides = [0, 1, 2] := rfl
@[simp] theorem CoreKind.canonSides_vppm2 : CoreKind.vppm2.canonSides = [0, 1, 2] := rfl

/-- Forced interior wire polylines inside `[6..17]²` for each `CoreKind`. -/
@[expose] def coreWires : CoreKind → List (List (ℤ × ℤ))
  | .pureVar => []
  | .c1 => [[(17, 7), (17, 8)]]
  | .c2Adj =>
    [polyPts [(17, 8), (17, 16), (16, 16), (16, 17)],
     polyPts [(17, 7), (15, 7), (15, 17)]]
  | .c2Opp =>
    [polyPts [(17, 8), (7, 8), (7, 16), (6, 16)],
     polyPts [(17, 7), (6, 7), (6, 15)]]
  | .c3 =>
    [polyPts [(17, 8), (17, 16), (16, 16), (16, 17)],
     polyPts [(15, 17), (15, 16), (6, 16)],
     polyPts [(6, 15), (6, 7), (17, 7)]]
  | .vpmAdj =>
    [polyPts [(17, 16), (8, 16), (8, 17)],
     polyPts [(17, 15), (7, 15), (7, 17)]]
  | .vpmOpp =>
    [polyPts [(17, 16), (6, 16), (6, 8)],
     polyPts [(17, 15), (7, 15), (7, 7), (6, 7)]]
  | .vppm0 =>
    [polyPts [(17, 16), (17, 17), (8, 17)],
     polyPts [(16, 16), (7, 16), (7, 17)],
     polyPts [(16, 15), (6, 15), (6, 8)],
     polyPts [(17, 15), (17, 7), (6, 7)]]
  | .vppm1 =>
    [polyPts [(8, 17), (17, 17), (17, 16)],
     polyPts [(8, 16), (8, 15), (17, 15)],
     polyPts [(7, 17), (6, 17), (6, 8)],
     polyPts [(7, 16), (7, 7), (6, 7)]]
  | .vppm2 =>
    [polyPts [(6, 8), (6, 17), (7, 17)],
     polyPts [(7, 8), (7, 16), (8, 16), (8, 17)],
     polyPts [(7, 7), (16, 7), (16, 16), (17, 16)],
     polyPts [(6, 7), (6, 6), (17, 6), (17, 15)]]

/-- Extra direct length-1 edges (ring attachments + local core edges) for each `CoreKind`. -/
@[expose] def coreExtraEdges : CoreKind → List ((ℤ × ℤ) × (ℤ × ℤ))
  | .pureVar => []
  | .c1 => [((18, 7), (17, 7)), ((18, 8), (17, 8))]
  | .c2Adj =>
    [((18, 7), (17, 7)), ((18, 8), (17, 8)), ((17, 7), (17, 8)),
     ((16, 18), (16, 17)), ((15, 18), (15, 17)), ((16, 17), (15, 17))]
  | .c2Opp =>
    [((18, 7), (17, 7)), ((18, 8), (17, 8)), ((17, 7), (17, 8)),
     ((5, 16), (6, 16)), ((5, 15), (6, 15)), ((6, 16), (6, 15))]
  | .c3 =>
    [((18, 7), (17, 7)), ((18, 8), (17, 8)), ((17, 7), (17, 8)),
     ((16, 18), (16, 17)), ((15, 18), (15, 17)), ((16, 17), (15, 17)),
     ((5, 16), (6, 16)), ((5, 15), (6, 15)), ((6, 16), (6, 15))]
  | .vpmAdj =>
    [((18, 15), (17, 15)), ((18, 16), (17, 16)), ((17, 15), (17, 16)),
     ((8, 18), (8, 17)), ((7, 18), (7, 17)), ((8, 17), (7, 17))]
  | .vpmOpp =>
    [((18, 15), (17, 15)), ((18, 16), (17, 16)), ((17, 15), (17, 16)),
     ((5, 8), (6, 8)), ((5, 7), (6, 7)), ((6, 8), (6, 7))]
  | .vppm0 =>
    [((18, 16), (17, 16)), ((18, 15), (17, 15)),
     ((17, 16), (16, 16)), ((17, 15), (16, 15)), ((16, 16), (16, 15)),
     ((8, 18), (8, 17)), ((7, 18), (7, 17)), ((8, 17), (7, 17)),
     ((5, 8), (6, 8)), ((5, 7), (6, 7)), ((6, 8), (6, 7))]
  | .vppm1 =>
    [((8, 18), (8, 17)), ((7, 18), (7, 17)),
     ((8, 17), (8, 16)), ((7, 17), (7, 16)), ((8, 16), (7, 16)),
     ((18, 16), (17, 16)), ((18, 15), (17, 15)), ((17, 16), (17, 15)),
     ((5, 8), (6, 8)), ((5, 7), (6, 7)), ((6, 8), (6, 7))]
  | .vppm2 =>
    [((5, 8), (6, 8)), ((5, 7), (6, 7)),
     ((6, 8), (7, 8)), ((6, 7), (7, 7)), ((7, 8), (7, 7)),
     ((8, 18), (8, 17)), ((7, 18), (7, 17)), ((8, 17), (7, 17)),
     ((18, 16), (17, 16)), ((18, 15), (17, 15)), ((17, 16), (17, 15))]

/-- Inner core vertices strictly inside `[6..17]²` for each `CoreKind`. -/
@[expose] def coreVerts (k : CoreKind) : List (ℤ × ℤ) :=
  (coreWires k).flatMap id

@[simp] theorem coreVerts_pureVar : coreVerts .pureVar = [] := rfl

/-- Inner core edges (wire edges + extra/attachment edges) for each `CoreKind`. -/
@[expose] def coreEdges (k : CoreKind) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (coreWires k).flatMap pathEdges ++ coreExtraEdges k

/-- Ring attachment endpoints touched by `coreEdges k` (in canonical unrotated frame). -/
@[expose] def coreRingPorts (k : CoreKind) : List (ℤ × ℤ) :=
  let (y0, y1) : ℤ × ℤ := if k.isVar then (15, 16) else (7, 8)
  k.canonSides.flatMap fun s => [rotCell s (18, y0), rotCell s (18, y1)]

/-- Full vertex list of a variable or clause macrocell. -/
@[expose] def vertexTileVerts (k : CoreKind) (baseRot : Fin 4)
    (activeMask treeMask : Fin 4 → Bool) : List (ℤ × ℤ) :=
  vertexOuterVerts k.isVar activeMask treeMask ++ (coreVerts k).map (rotCell baseRot)

/-- Decomposition of `vertexTileVerts` into outer vertices and rotated core vertices. -/
theorem vertexTileVerts_eq_append (k : CoreKind) (baseRot : Fin 4)
    (activeMask treeMask : Fin 4 → Bool) :
    vertexTileVerts k baseRot activeMask treeMask =
      vertexOuterVerts k.isVar activeMask treeMask ++ (coreVerts k).map (rotCell baseRot) := rfl

/-- Full edge list of a variable or clause macrocell. -/
@[expose] def vertexTileEdges (k : CoreKind) (baseRot : Fin 4)
    (activeMask treeMask : Fin 4 → Bool) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  vertexOuterEdges k.isVar activeMask treeMask ++ (coreEdges k).map (rotEdge baseRot)

/-- Decomposition of `vertexTileEdges` into outer edges and rotated core edges. -/
theorem vertexTileEdges_eq_append (k : CoreKind) (baseRot : Fin 4)
    (activeMask treeMask : Fin 4 → Bool) :
    vertexTileEdges k baseRot activeMask treeMask =
      vertexOuterEdges k.isVar activeMask treeMask ++ (coreEdges k).map (rotEdge baseRot) := rfl

private def coreCheck (k : CoreKind) : Bool :=
  let cv := coreVerts k
  let ce := coreEdges k
  let rp := coreRingPorts k
  decide cv.Nodup &&
  cv.all inCoreBox &&
  ce.all (fun e => isUnitStep e.1 e.2 && (cv.contains e.1 || rp.contains e.1) &&
    (cv.contains e.2 || rp.contains e.2)) &&
  cv.all (fun p => let d := localDeg ce p; decide (2 ≤ d ∧ d ≤ 3)) &&
  ringVerts.all (fun p => localDeg ce p == (if rp.contains p then 1 else 0))

private theorem coreCheck_pureVar : coreCheck .pureVar = true := by decide
private theorem coreCheck_c1 : coreCheck .c1 = true := by decide
private theorem coreCheck_c2Adj : coreCheck .c2Adj = true := by decide
private theorem coreCheck_c2Opp : coreCheck .c2Opp = true := by decide
private theorem coreCheck_c3 : coreCheck .c3 = true := by decide
private theorem coreCheck_vpmAdj : coreCheck .vpmAdj = true := by decide
private theorem coreCheck_vpmOpp : coreCheck .vpmOpp = true := by decide
private theorem coreCheck_vppm0 : coreCheck .vppm0 = true := by decide
private theorem coreCheck_vppm1 : coreCheck .vppm1 = true := by decide
private theorem coreCheck_vppm2 : coreCheck .vppm2 = true := by decide

/-- Verified structural invariants for all 10 `CoreKind` templates. -/
theorem core_ok (k : CoreKind) :
    let cv := coreVerts k
    let ce := coreEdges k
    let rp := coreRingPorts k
    cv.Nodup ∧
    (∀ p ∈ cv, inCoreBox p = true) ∧
    (∀ e ∈ ce, isUnitStep e.1 e.2 = true ∧ (e.1 ∈ cv ∨ e.1 ∈ rp) ∧ (e.2 ∈ cv ∨ e.2 ∈ rp)) ∧
    (∀ p ∈ cv, 2 ≤ localDeg ce p ∧ localDeg ce p ≤ 3) ∧
    (∀ p ∈ ringVerts, localDeg ce p = if rp.contains p then 1 else 0) := by
  have hc : coreCheck k = true := by
    cases k
    · exact coreCheck_pureVar
    · exact coreCheck_c1
    · exact coreCheck_c2Adj
    · exact coreCheck_c2Opp
    · exact coreCheck_c3
    · exact coreCheck_vpmAdj
    · exact coreCheck_vpmOpp
    · exact coreCheck_vppm0
    · exact coreCheck_vppm1
    · exact coreCheck_vppm2
  simp only [coreCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, h2, fun e he => ?_, h4, fun p hp => ?_⟩
  · have := h3 e he; exact ⟨this.1.1, this.1.2, this.2⟩
  · simpa only [List.contains_iff_mem] using h5 p hp

/-- Forward core detours `(canonSide, path)` for each `CoreKind` and mode index `m : Fin 3`. -/
@[expose] def coreModeDetours (k : CoreKind) (m : Fin 3) : List (Fin 4 × List (ℤ × ℤ)) :=
  let ws := coreWires k
  match k with
  | .pureVar => []
  | .c1 => [(0, [(18, 7), (17, 7), (17, 8), (18, 8)])]
  | .c2Adj =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    if m.1 == 0 then [(0, [(18, 7)] ++ wb ++ wa.reverse ++ [(18, 8)])]
    else [(1, [(16, 18)] ++ wa.reverse ++ wb ++ [(15, 18)])]
  | .c2Opp =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    if m.1 == 0 then [(0, [(18, 7)] ++ wb ++ wa.reverse ++ [(18, 8)])]
    else [(2, [(5, 16)] ++ wa.reverse ++ wb ++ [(5, 15)])]
  | .c3 =>
    let w1 := ws.getD 0 []; let w2 := ws.getD 1 []; let w3 := ws.getD 2 []
    if m.1 == 0 then [(0, [(18, 7)] ++ w3.reverse ++ w2.reverse ++ w1.reverse ++ [(18, 8)])]
    else if m.1 == 1 then [(1, [(16, 18)] ++ w1.reverse ++ w3.reverse ++ w2.reverse ++ [(15, 18)])]
    else [(2, [(5, 16)] ++ w2.reverse ++ w1.reverse ++ w3.reverse ++ [(5, 15)])]
  | .vpmAdj =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    if m.1 == 0 then [(0, [(18, 15)] ++ wb ++ wa.reverse ++ [(18, 16)])]
    else [(1, [(8, 18)] ++ wa.reverse ++ wb ++ [(7, 18)])]
  | .vpmOpp =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    if m.1 == 0 then [(0, [(18, 15)] ++ wb ++ wa.reverse ++ [(18, 16)])]
    else [(2, [(5, 8)] ++ wa.reverse ++ wb ++ [(5, 7)])]
  | .vppm0 =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    let wc := ws.getD 2 []; let wd := ws.getD 3 []
    if m.1 == 0 then
      [(0, [(18, 15)] ++ wd ++ wc.reverse ++ wb ++ wa.reverse ++ [(18, 16)])]
    else
      [(1, [(8, 18)] ++ wa.reverse ++ wb ++ [(7, 18)]),
       (2, [(5, 8)] ++ wc.reverse ++ wd ++ [(5, 7)])]
  | .vppm1 =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    let wc := ws.getD 2 []; let wd := ws.getD 3 []
    if m.1 == 0 then
      [(1, [(8, 18)] ++ wa ++ wb.reverse ++ wd ++ wc.reverse ++ [(7, 18)])]
    else
      [(0, [(18, 15)] ++ wb.reverse ++ wa ++ [(18, 16)]),
       (2, [(5, 8)] ++ wc.reverse ++ wd ++ [(5, 7)])]
  | .vppm2 =>
    let wa := ws.getD 0 []; let wb := ws.getD 1 []
    let wc := ws.getD 2 []; let wd := ws.getD 3 []
    if m.1 == 0 then
      [(2, [(5, 8)] ++ wa ++ wb.reverse ++ wc ++ wd.reverse ++ [(5, 7)])]
    else
      [(1, [(8, 18)] ++ wb.reverse ++ wa ++ [(7, 18)]),
       (0, [(18, 15)] ++ wd.reverse ++ wc ++ [(18, 16)])]

private def coreModeCheck (k : CoreKind) (m : Fin 3) : Bool :=
  let ds := coreModeDetours k m
  let (y0, y1) : ℤ × ℤ := if k.isVar then (15, 16) else (7, 8)
  let ce := coreEdges k
  let cv := coreVerts k
  let ints : List (ℤ × ℤ) := ds.flatMap fun d => d.2.tail.dropLast
  decide (ds.map Prod.fst).Nodup &&
  ds.all (fun d =>
    decide d.2.Nodup &&
    isUnitChain d.2 &&
    (d.2.head? == some (rotCell d.1 (18, y0))) &&
    (d.2.getLast? == some (rotCell d.1 (18, y1))) &&
    (pathEdges d.2).all (fun e => hasUndirEdge ce e.1 e.2)) &&
  decide ints.Nodup &&
  ints.all (fun p => cv.contains p) &&
  cv.all (fun p => ints.contains p)

private theorem coreModeCheck_pureVar : ∀ m : Fin 3, coreModeCheck .pureVar m = true := by decide
private theorem coreModeCheck_c1 : ∀ m : Fin 3, coreModeCheck .c1 m = true := by decide
private theorem coreModeCheck_c2Adj : ∀ m : Fin 3, coreModeCheck .c2Adj m = true := by decide
private theorem coreModeCheck_c2Opp : ∀ m : Fin 3, coreModeCheck .c2Opp m = true := by decide
private theorem coreModeCheck_c3 : ∀ m : Fin 3, coreModeCheck .c3 m = true := by decide
private theorem coreModeCheck_vpmAdj : ∀ m : Fin 3, coreModeCheck .vpmAdj m = true := by decide
private theorem coreModeCheck_vpmOpp : ∀ m : Fin 3, coreModeCheck .vpmOpp m = true := by decide
private theorem coreModeCheck_vppm0 : ∀ m : Fin 3, coreModeCheck .vppm0 m = true := by decide
private theorem coreModeCheck_vppm1 : ∀ m : Fin 3, coreModeCheck .vppm1 m = true := by decide
private theorem coreModeCheck_vppm2 : ∀ m : Fin 3, coreModeCheck .vppm2 m = true := by decide

/-- Every forward core mode detour list is a valid vertex-disjoint partition of `coreVerts k`
using only edges in `coreEdges k` and matching the ring slot endpoints. -/
theorem coreModeDetours_ok (k : CoreKind) (m : Fin 3) :
    let ds := coreModeDetours k m
    let (y0, y1) : ℤ × ℤ := if k.isVar then (15, 16) else (7, 8)
    let ints := ds.flatMap fun d => d.2.tail.dropLast
    (ds.map Prod.fst).Nodup ∧
    (∀ d ∈ ds, d.2.Nodup ∧ isUnitChain d.2 = true ∧
      d.2.head? = some (rotCell d.1 (18, y0)) ∧
      d.2.getLast? = some (rotCell d.1 (18, y1)) ∧
      ∀ e ∈ pathEdges d.2, hasUndirEdge (coreEdges k) e.1 e.2 = true) ∧
    ints.Nodup ∧
    (∀ p, p ∈ ints ↔ p ∈ coreVerts k) := by
  have hc : coreModeCheck k m = true := by
    cases k
    · exact coreModeCheck_pureVar m
    · exact coreModeCheck_c1 m
    · exact coreModeCheck_c2Adj m
    · exact coreModeCheck_c2Opp m
    · exact coreModeCheck_c3 m
    · exact coreModeCheck_vpmAdj m
    · exact coreModeCheck_vpmOpp m
    · exact coreModeCheck_vppm0 m
    · exact coreModeCheck_vppm1 m
    · exact coreModeCheck_vppm2 m
  simp only [coreModeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.contains_iff_mem] at hc
  rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, fun d hd => ?_, h3, fun p => ⟨h4 p, h5 p⟩⟩
  have := h2 d hd
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

/-- Canonical sides selected by `coreModeDetours k m` for each `CoreKind` and mode `m`. -/
@[simp] theorem coreModeDetours_pureVar_sides (m : Fin 3) :
    (coreModeDetours .pureVar m).map Prod.fst = [] := by fin_cases m <;> rfl
@[simp] theorem coreModeDetours_c1_sides (m : Fin 3) :
    (coreModeDetours .c1 m).map Prod.fst = [0] := by fin_cases m <;> rfl
@[simp] theorem coreModeDetours_c2Adj_sides (m : Fin 3) :
    (coreModeDetours .c2Adj m).map Prod.fst = if m.1 = 0 then [0] else [1] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_c2Opp_sides (m : Fin 3) :
    (coreModeDetours .c2Opp m).map Prod.fst = if m.1 = 0 then [0] else [2] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_c3_sides (m : Fin 3) :
    (coreModeDetours .c3 m).map Prod.fst =
      if m.1 = 0 then [0] else if m.1 = 1 then [1] else [2] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_vpmAdj_sides (m : Fin 3) :
    (coreModeDetours .vpmAdj m).map Prod.fst = if m.1 = 0 then [0] else [1] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_vpmOpp_sides (m : Fin 3) :
    (coreModeDetours .vpmOpp m).map Prod.fst = if m.1 = 0 then [0] else [2] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_vppm0_sides (m : Fin 3) :
    (coreModeDetours .vppm0 m).map Prod.fst = if m.1 = 0 then [0] else [1, 2] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_vppm1_sides (m : Fin 3) :
    (coreModeDetours .vppm1 m).map Prod.fst = if m.1 = 0 then [1] else [0, 2] := by
  fin_cases m <;> rfl
@[simp] theorem coreModeDetours_vppm2_sides (m : Fin 3) :
    (coreModeDetours .vppm2 m).map Prod.fst = if m.1 = 0 then [2] else [1, 0] := by
  fin_cases m <;> rfl

end Papers.arxiv_2506_21281
