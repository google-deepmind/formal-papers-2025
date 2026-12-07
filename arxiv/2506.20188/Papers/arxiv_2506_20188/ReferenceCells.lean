module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.Defs

/-!
# DefElement Reference Cells and 1D/2D Polytope Sub-Entity Numbering

This module formalizes the seven DefElement reference cell geometries (interval, triangle,
quadrilateral, tetrahedron, hexahedron, prism, and pyramid) under standard Lean axioms, together
with `CellType`, nonemptiness, convexity, geometric inclusions, the non-apex pyramid locus
`refPyramidNonApex`, and the complete `PolytopeCell` sub-entity incidence structures for the
one-dimensional interval (`intervalCell`) and two-dimensional triangle (`triangleCell`) and
quadrilateral (`quadrilateralCell`) matching the DefElement diagrams.

## Main declarations

* `Papers.arxiv_2506_20188.refHexahedron`, `Papers.arxiv_2506_20188.refPrism`,
  `Papers.arxiv_2506_20188.refPyramid`, `Papers.arxiv_2506_20188.refPyramidNonApex`:
  three-dimensional reference hexahedron, prism, pyramid, and non-apex pyramid locus `{z < 1}`,
  complementing `FiniteElement.refInterval`, `FiniteElement.refTriangle`,
  `FiniteElement.refQuadrilateral`, and `FiniteElement.refTetrahedron`.
* `Papers.arxiv_2506_20188.CellType`, `Papers.arxiv_2506_20188.CellType.topDim`,
  `Papers.arxiv_2506_20188.CellType.isSimplex`, `Papers.arxiv_2506_20188.CellType.refSet`:
  the seven DefElement reference cell types, topological dimensions, simplex predicate,
  nonemptiness, and convexity.
* `Papers.arxiv_2506_20188.IntervalEntity`, `Papers.arxiv_2506_20188.intervalCell`,
  `Papers.arxiv_2506_20188.TriangleEntity`, `Papers.arxiv_2506_20188.triangleCell`,
  `Papers.arxiv_2506_20188.QuadrilateralEntity`, `Papers.arxiv_2506_20188.quadrilateralCell`:
  `PolytopeCell` sub-entity structures for 1D and 2D reference cells.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 2.3):
  * : `refHexahedron`, `refPrism`, `refPyramid`, `CellType`,
    `CellType.topDim`, `CellType.isSimplex`, `CellType.refSet`
  * : `IntervalEntity`, `intervalCell`
  * : `TriangleEntity`, `triangleCell`, `QuadrilateralEntity`,
    `quadrilateralCell`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Reference Cell Point Sets and Geometric Properties -/

section ReferenceCellSets

/-- The reference unit hexahedron (cube) `[0, 1]³` in `Fin 3 → ℝ`. -/
@[expose] def refHexahedron : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

theorem refHexahedron_def :
    refHexahedron =
      {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} := rfl

@[simp, grind =] theorem mem_refHexahedron_iff {x : Fin 3 → ℝ} :
    x ∈ refHexahedron ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := Iff.rfl

/-- The reference triangular prism `{x | 0 ≤ x 0, 0 ≤ x 1, x 0 + x 1 ≤ 1, 0 ≤ x 2 ≤ 1}`. -/
@[expose] def refPrism : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

theorem refPrism_def :
    refPrism = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} := rfl

@[simp, grind =] theorem mem_refPrism_iff {x : Fin 3 → ℝ} :
    x ∈ refPrism ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := Iff.rfl

/-- The reference square-based pyramid
`{x | 0 ≤ x 0, 0 ≤ x 1, 0 ≤ x 2 ≤ 1, x 0 + x 2 ≤ 1, x 1 + x 2 ≤ 1}`. -/
@[expose] def refPyramid : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1 ∧ x 1 + x 2 ≤ 1}

theorem refPyramid_def :
    refPyramid =
      {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1 ∧ x 1 + x 2 ≤ 1} :=
  rfl

@[simp, grind =] theorem mem_refPyramid_iff {x : Fin 3 → ℝ} :
    x ∈ refPyramid ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1 ∧ x 1 + x 2 ≤ 1 := Iff.rfl

/-- The non-apex locus `{x ∈ refPyramid | x 2 < 1}` of the reference pyramid, on which `1 - x 2`
is strictly positive so rationomial denominators never vanish. -/
@[expose] def refPyramidNonApex : Set (Fin 3 → ℝ) :=
  {x | x ∈ refPyramid ∧ x 2 < 1}

@[simp, grind =] theorem mem_refPyramidNonApex_iff {x : Fin 3 → ℝ} :
    x ∈ refPyramidNonApex ↔ x ∈ refPyramid ∧ x 2 < 1 := Iff.rfl

/-- On `refPyramidNonApex`, the rationomial denominator factor `1 - x 2` is strictly positive. -/
theorem sub_pos_of_mem_refPyramidNonApex {x : Fin 3 → ℝ} (hx : x ∈ refPyramidNonApex) :
    0 < 1 - x 2 :=
  sub_pos.mpr hx.2

/-- On `refPyramidNonApex`, `1 - x 2 ≠ 0`. -/
theorem one_sub_ne_zero_of_mem_refPyramidNonApex {x : Fin 3 → ℝ} (hx : x ∈ refPyramidNonApex) :
    1 - x 2 ≠ 0 :=
  (sub_pos_of_mem_refPyramidNonApex hx).ne'

/-- The reference interval is nonempty (it contains the origin). -/
theorem refInterval_nonempty : refInterval.Nonempty :=
  ⟨0, by simp [mem_refInterval_iff]⟩

/-- The reference triangle is nonempty (it contains the origin). -/
theorem refTriangle_nonempty : refTriangle.Nonempty :=
  ⟨0, by simp [mem_refTriangle_iff]⟩

/-- The reference quadrilateral is nonempty (it contains the origin). -/
theorem refQuadrilateral_nonempty : refQuadrilateral.Nonempty :=
  ⟨0, by simp [mem_refQuadrilateral_iff]⟩

/-- The reference tetrahedron is nonempty (it contains the origin). -/
theorem refTetrahedron_nonempty : refTetrahedron.Nonempty :=
  ⟨0, by simp [mem_refTetrahedron_iff]⟩

/-- The reference hexahedron is nonempty (it contains the origin). -/
theorem refHexahedron_nonempty : refHexahedron.Nonempty :=
  ⟨0, by simp [mem_refHexahedron_iff]⟩

/-- The reference prism is nonempty (it contains the origin). -/
theorem refPrism_nonempty : refPrism.Nonempty :=
  ⟨0, by simp [mem_refPrism_iff]⟩

/-- The reference pyramid is nonempty (it contains the origin). -/
theorem refPyramid_nonempty : refPyramid.Nonempty :=
  ⟨0, by simp [mem_refPyramid_iff]⟩

/-- The reference interval is convex. -/
theorem convex_refInterval : Convex ℝ refInterval := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refInterval_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- The reference triangle is convex. -/
theorem convex_refTriangle : Convex ℝ refTriangle := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refTriangle_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference quadrilateral is convex. -/
theorem convex_refQuadrilateral : Convex ℝ refQuadrilateral := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refQuadrilateral_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference tetrahedron is convex. -/
theorem convex_refTetrahedron : Convex ℝ refTetrahedron := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refTetrahedron_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference hexahedron is convex. -/
theorem convex_refHexahedron : Convex ℝ refHexahedron := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refHexahedron_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference prism is convex. -/
theorem convex_refPrism : Convex ℝ refPrism := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refPrism_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference pyramid is convex. -/
theorem convex_refPyramid : Convex ℝ refPyramid := by
  intro x hx y hy a b ha hb hab
  simp only [mem_refPyramid_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The reference triangle is contained in the reference quadrilateral. -/
theorem refTriangle_subset_refQuadrilateral : refTriangle ⊆ refQuadrilateral := by
  intro x hx
  simp only [mem_refTriangle_iff, mem_refQuadrilateral_iff] at hx ⊢
  exact ⟨hx.1, by linarith, hx.2.1, by linarith⟩

/-- The reference tetrahedron is contained in the reference prism. -/
theorem refTetrahedron_subset_refPrism : refTetrahedron ⊆ refPrism := by
  intro x hx
  simp only [mem_refTetrahedron_iff, mem_refPrism_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, by linarith, hx.2.2.1, by linarith⟩

/-- The reference prism is contained in the reference hexahedron. -/
theorem refPrism_subset_refHexahedron : refPrism ⊆ refHexahedron := by
  intro x hx
  simp only [mem_refPrism_iff, mem_refHexahedron_iff] at hx ⊢
  exact ⟨hx.1, by linarith, hx.2.1, by linarith, hx.2.2.2.1, hx.2.2.2.2⟩

/-- The reference tetrahedron is contained in the reference pyramid. -/
theorem refTetrahedron_subset_refPyramid : refTetrahedron ⊆ refPyramid := by
  intro x hx
  simp only [mem_refTetrahedron_iff, mem_refPyramid_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, by linarith, by linarith, by linarith⟩

/-- The reference pyramid is contained in the reference hexahedron. -/
theorem refPyramid_subset_refHexahedron : refPyramid ⊆ refHexahedron := by
  intro x hx
  simp only [mem_refPyramid_iff, mem_refHexahedron_iff] at hx ⊢
  exact ⟨hx.1, by linarith, hx.2.1, by linarith, hx.2.2.1, hx.2.2.2.1⟩

/-- The reference tetrahedron is contained in the reference hexahedron. -/
theorem refTetrahedron_subset_refHexahedron : refTetrahedron ⊆ refHexahedron :=
  refTetrahedron_subset_refPrism.trans refPrism_subset_refHexahedron

/-- The seven DefElement reference cell types. -/
inductive CellType where
  /-- One-dimensional interval cell. -/
  | interval
  /-- Two-dimensional triangular simplex cell. -/
  | triangle
  /-- Two-dimensional quadrilateral cell. -/
  | quadrilateral
  /-- Three-dimensional tetrahedral simplex cell. -/
  | tetrahedron
  /-- Three-dimensional hexahedral (cube) cell. -/
  | hexahedron
  /-- Three-dimensional triangular prism cell. -/
  | prism
  /-- Three-dimensional square-based pyramid cell. -/
  | pyramid
  deriving DecidableEq, Repr

instance instFintypeCellType : Fintype CellType where
  elems := {.interval, .triangle, .quadrilateral, .tetrahedron, .hexahedron, .prism, .pyramid}
  complete c := by cases c <;> simp

/-- Topological dimension of each reference cell type. -/
abbrev CellType.topDim : CellType → ℕ
  | .interval => 1
  | .triangle => 2
  | .quadrilateral => 2
  | .tetrahedron => 3
  | .hexahedron => 3
  | .prism => 3
  | .pyramid => 3

theorem CellType.topDim_interval : CellType.interval.topDim = 1 := rfl
theorem CellType.topDim_triangle : CellType.triangle.topDim = 2 := rfl
theorem CellType.topDim_quadrilateral : CellType.quadrilateral.topDim = 2 := rfl
theorem CellType.topDim_tetrahedron : CellType.tetrahedron.topDim = 3 := rfl
theorem CellType.topDim_hexahedron : CellType.hexahedron.topDim = 3 := rfl
theorem CellType.topDim_prism : CellType.prism.topDim = 3 := rfl
theorem CellType.topDim_pyramid : CellType.pyramid.topDim = 3 := rfl

/-- Every DefElement cell type has positive topological dimension. -/
theorem CellType.topDim_pos (c : CellType) : 0 < c.topDim := by
  cases c <;> decide

/-- Predicate identifying the simplex cell types (interval, triangle, and tetrahedron). -/
@[expose] def CellType.isSimplex : CellType → Prop
  | .interval => True
  | .triangle => True
  | .tetrahedron => True
  | .quadrilateral => False
  | .hexahedron => False
  | .prism => False
  | .pyramid => False

@[simp, grind =] theorem CellType.isSimplex_interval : CellType.interval.isSimplex ↔ True := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_triangle : CellType.triangle.isSimplex ↔ True := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_tetrahedron :
    CellType.tetrahedron.isSimplex ↔ True := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_quadrilateral :
    CellType.quadrilateral.isSimplex ↔ False := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_hexahedron :
    CellType.hexahedron.isSimplex ↔ False := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_prism : CellType.prism.isSimplex ↔ False := Iff.rfl
@[simp, grind =] theorem CellType.isSimplex_pyramid : CellType.pyramid.isSimplex ↔ False := Iff.rfl

/-- The geometric reference cell subset of `Fin c.topDim → ℝ` associated with `c : CellType`. -/
@[expose] def CellType.refSet : (c : CellType) → Set (Fin c.topDim → ℝ)
  | .interval => refInterval
  | .triangle => refTriangle
  | .quadrilateral => refQuadrilateral
  | .tetrahedron => refTetrahedron
  | .hexahedron => refHexahedron
  | .prism => refPrism
  | .pyramid => refPyramid

@[simp, grind =] theorem CellType.refSet_interval : CellType.interval.refSet = refInterval := rfl
@[simp, grind =] theorem CellType.refSet_triangle : CellType.triangle.refSet = refTriangle := rfl
@[simp, grind =] theorem CellType.refSet_quadrilateral :
    CellType.quadrilateral.refSet = refQuadrilateral := rfl
@[simp, grind =] theorem CellType.refSet_tetrahedron :
    CellType.tetrahedron.refSet = refTetrahedron := rfl
@[simp, grind =] theorem CellType.refSet_hexahedron :
    CellType.hexahedron.refSet = refHexahedron := rfl
@[simp, grind =] theorem CellType.refSet_prism : CellType.prism.refSet = refPrism := rfl
@[simp, grind =] theorem CellType.refSet_pyramid : CellType.pyramid.refSet = refPyramid := rfl

/-- Every DefElement reference cell is nonempty. -/
theorem CellType.refSet_nonempty (c : CellType) : c.refSet.Nonempty := by
  cases c
  · exact refInterval_nonempty
  · exact refTriangle_nonempty
  · exact refQuadrilateral_nonempty
  · exact refTetrahedron_nonempty
  · exact refHexahedron_nonempty
  · exact refPrism_nonempty
  · exact refPyramid_nonempty

/-- Every DefElement reference cell is convex. -/
theorem CellType.convex_refSet (c : CellType) : Convex ℝ c.refSet := by
  cases c
  · exact convex_refInterval
  · exact convex_refTriangle
  · exact convex_refQuadrilateral
  · exact convex_refTetrahedron
  · exact convex_refHexahedron
  · exact convex_refPrism
  · exact convex_refPyramid

end ReferenceCellSets

/-! ### 2. 1D and 2D Reference `PolytopeCell` Sub-Entity Structures -/

section ReferencePolytopeCells1D2D

/-- Sub-entities of the reference interval `[0, 1]` with DefElement numbering:
vertices `v0 = {0}`, `v1 = {1}`, and the 1-cell `cell = [0, 1]`. -/
inductive IntervalEntity where
  /-- Left vertex `x = 0`. -/
  | v0
  /-- Right vertex `x = 1`. -/
  | v1
  /-- The 1-dimensional interval cell `[0, 1]`. -/
  | cell
  deriving DecidableEq, Repr

instance instFintypeIntervalEntity : Fintype IntervalEntity where
  elems := {.v0, .v1, .cell}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 1 → ℝ` for each sub-entity of the reference interval. -/
@[expose] def intervalEntitySet : IntervalEntity → Set (Fin 1 → ℝ)
  | .v0 => {x | x 0 = 0}
  | .v1 => {x | x 0 = 1}
  | .cell => refInterval

/-- Topological dimension of each sub-entity of the reference interval. -/
@[expose] def intervalEntityDim : IntervalEntity → ℕ
  | .v0 => 0
  | .v1 => 0
  | .cell => 1

/-- Closure sub-entity finset of each sub-entity of the reference interval. -/
@[expose] def intervalClosureSet : IntervalEntity → Finset IntervalEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .cell => {.v0, .v1, .cell}

/-- The reference interval `[0, 1]` as a `PolytopeCell 1`. -/
@[expose] def intervalCell : PolytopeCell 1 where
  refCell := refInterval
  Entity := IntervalEntity
  entitySet := intervalEntitySet
  entityDim := intervalEntityDim
  entitySet_subset e := by
    cases e <;> intro x hx <;> simp only [intervalEntitySet, Set.mem_ofPred_eq,
      mem_refInterval_iff] at hx ⊢
    · exact ⟨le_of_eq hx.symm, by linarith⟩
    · exact ⟨by linarith, le_of_eq hx⟩
    · exact hx
  entityDim_le e := by cases e <;> decide
  closureSet := intervalClosureSet
  mem_closureSet_self e := by cases e <;> simp [intervalClosureSet]
  closureSet_subset e e' he' := by
    cases e <;> cases e' <;> simp [intervalClosureSet] at he'
    all_goals
      intro x hx
      simp only [intervalEntitySet, Set.mem_ofPred_eq, mem_refInterval_iff] at hx ⊢
    · exact hx
    · exact hx
    · exact ⟨le_of_eq hx.symm, by linarith⟩
    · exact ⟨by linarith, le_of_eq hx⟩
    · exact hx
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e <;> cases e' <;> simp [intervalClosureSet, intervalEntityDim] at he' hne ⊢
  closureSet_trans e e' e'' h1 h2 := by
    cases e <;> cases e' <;> cases e'' <;> simp [intervalClosureSet] at h1 h2 ⊢

@[simp, grind =] theorem intervalCell_refCell : intervalCell.refCell = refInterval := rfl
@[simp, grind =] theorem intervalCell_entitySet (e : IntervalEntity) :
    intervalCell.entitySet e = intervalEntitySet e := rfl
@[simp, grind =] theorem intervalCell_entityDim (e : IntervalEntity) :
    intervalCell.entityDim e = intervalEntityDim e := rfl
@[simp, grind =] theorem intervalCell_closureSet (e : IntervalEntity) :
    intervalCell.closureSet e = intervalClosureSet e := rfl

/-- Sub-entities of the reference triangle with DefElement numbering:
vertices `v0 = (0,0)`, `v1 = (1,0)`, `v2 = (0,1)`; edges `e0 = {x + y = 1}`, `e1 = {x = 0}`,
`e2 = {y = 0}`; and 2-dimensional face `f0`. -/
inductive TriangleEntity where
  /-- Vertex `0` at `(0, 0)`. -/
  | v0
  /-- Vertex `1` at `(1, 0)`. -/
  | v1
  /-- Vertex `2` at `(0, 1)`. -/
  | v2
  /-- Edge `0` opposite `v0`: `x + y = 1`. -/
  | e0
  /-- Edge `1` opposite `v1`: `x = 0`. -/
  | e1
  /-- Edge `2` opposite `v2`: `y = 0`. -/
  | e2
  /-- Face `0`: the reference triangle itself. -/
  | f0
  deriving DecidableEq, Repr

instance instFintypeTriangleEntity : Fintype TriangleEntity where
  elems := {.v0, .v1, .v2, .e0, .e1, .e2, .f0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 2 → ℝ` for each sub-entity of the reference triangle. -/
@[expose] def triangleEntitySet : TriangleEntity → Set (Fin 2 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1}
  | .e0 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1}
  | .e1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  | .e2 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}
  | .f0 => refTriangle

theorem mem_triangleEntitySet_v0 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .v0 ↔ x 0 = 0 ∧ x 1 = 0 := Iff.rfl
theorem mem_triangleEntitySet_v1 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .v1 ↔ x 0 = 1 ∧ x 1 = 0 := Iff.rfl
theorem mem_triangleEntitySet_v2 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .v2 ↔ x 0 = 0 ∧ x 1 = 1 := Iff.rfl
theorem mem_triangleEntitySet_e0 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .e0 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := Iff.rfl
theorem mem_triangleEntitySet_e1 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .e1 ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl
theorem mem_triangleEntitySet_e2 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .e2 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 := Iff.rfl
theorem mem_triangleEntitySet_f0 {x : Fin 2 → ℝ} :
    x ∈ triangleEntitySet .f0 ↔ x ∈ refTriangle := Iff.rfl

/-- Topological dimension of each sub-entity of the reference triangle. -/
@[expose] def triangleEntityDim : TriangleEntity → ℕ
  | .v0 => 0
  | .v1 => 0
  | .v2 => 0
  | .e0 => 1
  | .e1 => 1
  | .e2 => 1
  | .f0 => 2

theorem triangleEntityDim_v0 : triangleEntityDim .v0 = 0 := rfl
theorem triangleEntityDim_v1 : triangleEntityDim .v1 = 0 := rfl
theorem triangleEntityDim_v2 : triangleEntityDim .v2 = 0 := rfl
theorem triangleEntityDim_e0 : triangleEntityDim .e0 = 1 := rfl
theorem triangleEntityDim_e1 : triangleEntityDim .e1 = 1 := rfl
theorem triangleEntityDim_e2 : triangleEntityDim .e2 = 1 := rfl
theorem triangleEntityDim_f0 : triangleEntityDim .f0 = 2 := rfl

/-- Closure sub-entity finset of each sub-entity of the reference triangle. -/
@[expose] def triangleClosureSet : TriangleEntity → Finset TriangleEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .e0 => {.v1, .v2, .e0}
  | .e1 => {.v0, .v2, .e1}
  | .e2 => {.v0, .v1, .e2}
  | .f0 => {.v0, .v1, .v2, .e0, .e1, .e2, .f0}

theorem triangleClosureSet_v0 : triangleClosureSet .v0 = {.v0} := rfl
theorem triangleClosureSet_v1 : triangleClosureSet .v1 = {.v1} := rfl
theorem triangleClosureSet_v2 : triangleClosureSet .v2 = {.v2} := rfl
theorem triangleClosureSet_e0 : triangleClosureSet .e0 = {.v1, .v2, .e0} := rfl
theorem triangleClosureSet_e1 : triangleClosureSet .e1 = {.v0, .v2, .e1} := rfl
theorem triangleClosureSet_e2 : triangleClosureSet .e2 = {.v0, .v1, .e2} := rfl
theorem triangleClosureSet_f0 :
    triangleClosureSet .f0 = {.v0, .v1, .v2, .e0, .e1, .e2, .f0} := rfl

/-- The reference triangle `{(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}` as a `PolytopeCell 2`. -/
@[expose] def triangleCell : PolytopeCell 2 where
  refCell := refTriangle
  Entity := TriangleEntity
  entitySet := triangleEntitySet
  entityDim := triangleEntityDim
  entitySet_subset e := by
    cases e <;> intro x hx <;>
      simp only [triangleEntitySet, Set.mem_ofPred_eq, mem_refTriangle_iff] at hx ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  entityDim_le e := by cases e <;> decide
  closureSet := triangleClosureSet
  mem_closureSet_self e := by cases e <;> simp [triangleClosureSet]
  closureSet_subset e e' he' := by
    cases e <;> cases e' <;> simp [triangleClosureSet] at he'
    all_goals
      intro x hx
      simp only [triangleEntitySet, Set.mem_ofPred_eq, mem_refTriangle_iff] at hx ⊢
      first | exact hx | exact ⟨by linarith, by linarith, by linarith⟩
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e <;> cases e' <;> simp [triangleClosureSet, triangleEntityDim] at he' hne ⊢
  closureSet_trans e e' e'' h1 h2 := by
    cases e <;> cases e' <;> cases e'' <;> simp [triangleClosureSet] at h1 h2 ⊢

@[simp, grind =] theorem triangleCell_refCell : triangleCell.refCell = refTriangle := rfl
@[simp, grind =] theorem triangleCell_entitySet (e : TriangleEntity) :
    triangleCell.entitySet e = triangleEntitySet e := rfl
@[simp, grind =] theorem triangleCell_entityDim (e : TriangleEntity) :
    triangleCell.entityDim e = triangleEntityDim e := rfl
@[simp, grind =] theorem triangleCell_closureSet (e : TriangleEntity) :
    triangleCell.closureSet e = triangleClosureSet e := rfl

/-- Sub-entities of the reference quadrilateral `[0, 1]²` with DefElement numbering:
vertices `v0 = (0,0)`, `v1 = (1,0)`, `v2 = (0,1)`, `v3 = (1,1)`; edges `e0 = {y = 0}`,
`e1 = {x = 0}`, `e2 = {x = 1}`, `e3 = {y = 1}`; and 2-dimensional face `f0`. -/
inductive QuadrilateralEntity where
  /-- Vertex `0` at `(0, 0)`. -/
  | v0
  /-- Vertex `1` at `(1, 0)`. -/
  | v1
  /-- Vertex `2` at `(0, 1)`. -/
  | v2
  /-- Vertex `3` at `(1, 1)`. -/
  | v3
  /-- Bottom edge `0`: `y = 0, 0 ≤ x ≤ 1`. -/
  | e0
  /-- Left edge `1`: `x = 0, 0 ≤ y ≤ 1`. -/
  | e1
  /-- Right edge `2`: `x = 1, 0 ≤ y ≤ 1`. -/
  | e2
  /-- Top edge `3`: `y = 1, 0 ≤ x ≤ 1`. -/
  | e3
  /-- Face `0`: the reference quadrilateral `[0, 1]²`. -/
  | f0
  deriving DecidableEq, Repr

instance instFintypeQuadrilateralEntity : Fintype QuadrilateralEntity where
  elems := {.v0, .v1, .v2, .v3, .e0, .e1, .e2, .e3, .f0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 2 → ℝ` for each sub-entity of the reference quadrilateral. -/
@[expose] def quadrilateralEntitySet : QuadrilateralEntity → Set (Fin 2 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1}
  | .v3 => {x | x 0 = 1 ∧ x 1 = 1}
  | .e0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}
  | .e1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  | .e2 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  | .e3 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1}
  | .f0 => refQuadrilateral

/-- Topological dimension of each sub-entity of the reference quadrilateral. -/
@[expose] def quadrilateralEntityDim : QuadrilateralEntity → ℕ
  | .v0 | .v1 | .v2 | .v3 => 0
  | .e0 | .e1 | .e2 | .e3 => 1
  | .f0 => 2

/-- Closure sub-entity finset of each sub-entity of the reference quadrilateral. -/
@[expose] def quadrilateralClosureSet : QuadrilateralEntity → Finset QuadrilateralEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .v3 => {.v3}
  | .e0 => {.v0, .v1, .e0}
  | .e1 => {.v0, .v2, .e1}
  | .e2 => {.v1, .v3, .e2}
  | .e3 => {.v2, .v3, .e3}
  | .f0 => {.v0, .v1, .v2, .v3, .e0, .e1, .e2, .e3, .f0}

/-- The reference quadrilateral `[0, 1]²` as a `PolytopeCell 2`. -/
@[expose] def quadrilateralCell : PolytopeCell 2 where
  refCell := refQuadrilateral
  Entity := QuadrilateralEntity
  entitySet := quadrilateralEntitySet
  entityDim := quadrilateralEntityDim
  entitySet_subset e := by
    cases e <;> intro x hx <;>
      simp only [quadrilateralEntitySet, Set.mem_ofPred_eq, mem_refQuadrilateral_iff] at hx ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  entityDim_le e := by cases e <;> decide
  closureSet := quadrilateralClosureSet
  mem_closureSet_self e := by cases e <;> simp [quadrilateralClosureSet]
  closureSet_subset e e' he' := by
    cases e <;> cases e' <;> simp [quadrilateralClosureSet] at he'
    all_goals
      intro x hx
      simp only [quadrilateralEntitySet, Set.mem_ofPred_eq, mem_refQuadrilateral_iff] at hx ⊢
      first
      | exact hx
      | exact ⟨by linarith, by linarith, by linarith⟩
      | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e <;> cases e' <;> simp [quadrilateralClosureSet, quadrilateralEntityDim] at he' hne ⊢
  closureSet_trans e e' e'' h1 h2 := by
    cases e <;> cases e' <;> cases e'' <;> simp [quadrilateralClosureSet] at h1 h2 ⊢

@[simp, grind =] theorem quadrilateralCell_refCell :
    quadrilateralCell.refCell = refQuadrilateral := rfl
@[simp, grind =] theorem quadrilateralCell_entitySet (e : QuadrilateralEntity) :
    quadrilateralCell.entitySet e = quadrilateralEntitySet e := rfl
@[simp, grind =] theorem quadrilateralCell_entityDim (e : QuadrilateralEntity) :
    quadrilateralCell.entityDim e = quadrilateralEntityDim e := rfl
@[simp, grind =] theorem quadrilateralCell_closureSet (e : QuadrilateralEntity) :
    quadrilateralCell.closureSet e = quadrilateralClosureSet e := rfl

end ReferencePolytopeCells1D2D

end Papers.arxiv_2506_20188
