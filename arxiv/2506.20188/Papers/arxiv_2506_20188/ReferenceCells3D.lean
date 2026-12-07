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

public import Papers.arxiv_2506_20188.ReferenceCells

/-!
# Three-Dimensional DefElement Reference Polytope Cells and Unified Cell Dispatch

This module formalizes the four three-dimensional DefElement reference `PolytopeCell 3` sub-entity
structures (tetrahedron, hexahedron, prism, and pyramid) under standard Lean axioms, with exact
sub-entity numbering, geometric subsets, topological dimensions, and closure incidence relations,
and unifies all seven DefElement reference cell types via `CellType.toPolytopeCell`.

## Main declarations

* `Papers.arxiv_2506_20188.TetrahedronEntity`, `Papers.arxiv_2506_20188.tetrahedronCell`:
  the 15 sub-entities (4 vertices, 6 edges, 4 faces, 1 volume) of `FiniteElement.refTetrahedron`.
* `Papers.arxiv_2506_20188.HexahedronEntity`, `Papers.arxiv_2506_20188.hexahedronCell`:
  the 27 sub-entities (8 vertices, 12 edges, 6 faces, 1 volume) of `refHexahedron`.
* `Papers.arxiv_2506_20188.PrismEntity`, `Papers.arxiv_2506_20188.prismCell`:
  the 21 sub-entities (6 vertices, 9 edges, 5 faces, 1 volume) of `refPrism`.
* `Papers.arxiv_2506_20188.PyramidEntity`, `Papers.arxiv_2506_20188.pyramidCell`:
  the 19 sub-entities (5 vertices, 8 edges, 5 faces, 1 volume) of `refPyramid`.
* `Papers.arxiv_2506_20188.CellType.toPolytopeCell`,
  `Papers.arxiv_2506_20188.CellType.toPolytopeCell_refCell`,
  `Papers.arxiv_2506_20188.CellType.entityCount`,
  `Papers.arxiv_2506_20188.CellType.card_toPolytopeCell_entity`:
  unified `PolytopeCell` assignment and sub-entity cardinalities (`3, 7, 9, 15, 27, 21, 19`)
  across all seven DefElement cell types.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 2.3):
  * : `CellType.toPolytopeCell`, `CellType.toPolytopeCell_refCell`
  * : `TetrahedronEntity`, `tetrahedronCell`, `HexahedronEntity`,
    `hexahedronCell`, `PrismEntity`, `prismCell`, `PyramidEntity`, `pyramidCell`,
    `CellType.entityCount`, `CellType.card_toPolytopeCell_entity`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Reference Tetrahedron `PolytopeCell 3` -/

section Tetrahedron

/-- Sub-entities of the reference tetrahedron with DefElement numbering:
4 vertices `v0..v3`, 6 edges `e0..e5`, 4 triangular faces `f0..f3`, and volume `vol0`. -/
inductive TetrahedronEntity where
  /-- Vertex `0` at `(0, 0, 0)`. -/ | v0
  /-- Vertex `1` at `(1, 0, 0)`. -/ | v1
  /-- Vertex `2` at `(0, 1, 0)`. -/ | v2
  /-- Vertex `3` at `(0, 0, 1)`. -/ | v3
  /-- Edge `0` connecting `v2` and `v3`: `x = 0, y + z = 1`. -/ | e0
  /-- Edge `1` connecting `v1` and `v3`: `y = 0, x + z = 1`. -/ | e1
  /-- Edge `2` connecting `v1` and `v2`: `z = 0, x + y = 1`. -/ | e2
  /-- Edge `3` connecting `v0` and `v3`: `x = 0, y = 0, 0 ≤ z ≤ 1`. -/ | e3
  /-- Edge `4` connecting `v0` and `v2`: `x = 0, 0 ≤ y ≤ 1, z = 0`. -/ | e4
  /-- Edge `5` connecting `v0` and `v1`: `0 ≤ x ≤ 1, y = 0, z = 0`. -/ | e5
  /-- Face `0` opposite `v0`: `x + y + z = 1`. -/ | f0
  /-- Face `1` opposite `v1`: `x = 0`. -/ | f1
  /-- Face `2` opposite `v2`: `y = 0`. -/ | f2
  /-- Face `3` opposite `v3`: `z = 0`. -/ | f3
  /-- Volume `0`: the reference tetrahedron itself. -/ | vol0
  deriving DecidableEq, Repr

instance instFintypeTetrahedronEntity : Fintype TetrahedronEntity where
  elems := {.v0, .v1, .v2, .v3, .e0, .e1, .e2, .e3, .e4, .e5, .f0, .f1, .f2, .f3, .vol0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 3 → ℝ` for each sub-entity of the reference tetrahedron. -/
@[expose] def tetrahedronEntitySet : TetrahedronEntity → Set (Fin 3 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v3 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1}
  | .e0 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 1 + x 2 = 1}
  | .e1 => {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 0 + x 2 = 1}
  | .e2 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 ∧ x 0 + x 1 = 1}
  | .e3 => {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e4 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e5 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .f0 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1}
  | .f1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 1 + x 2 ≤ 1}
  | .f2 => {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 0 + x 2 ≤ 1}
  | .f3 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 ∧ x 0 + x 1 ≤ 1}
  | .vol0 => refTetrahedron

/-- Topological dimension of each sub-entity of the reference tetrahedron. -/
@[expose] def tetrahedronEntityDim : TetrahedronEntity → ℕ
  | .v0 | .v1 | .v2 | .v3 => 0
  | .e0 | .e1 | .e2 | .e3 | .e4 | .e5 => 1
  | .f0 | .f1 | .f2 | .f3 => 2
  | .vol0 => 3

/-- Closure sub-entity finset of each sub-entity of the reference tetrahedron. -/
@[expose] def tetrahedronClosureSet : TetrahedronEntity → Finset TetrahedronEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .v3 => {.v3}
  | .e0 => {.v2, .v3, .e0}
  | .e1 => {.v1, .v3, .e1}
  | .e2 => {.v1, .v2, .e2}
  | .e3 => {.v0, .v3, .e3}
  | .e4 => {.v0, .v2, .e4}
  | .e5 => {.v0, .v1, .e5}
  | .f0 => {.v1, .v2, .v3, .e0, .e1, .e2, .f0}
  | .f1 => {.v0, .v2, .v3, .e0, .e3, .e4, .f1}
  | .f2 => {.v0, .v1, .v3, .e1, .e3, .e5, .f2}
  | .f3 => {.v0, .v1, .v2, .e2, .e4, .e5, .f3}
  | .vol0 => Finset.univ

private lemma tetrahedronEntitySet_subset (e : TetrahedronEntity) :
    tetrahedronEntitySet e ⊆ refTetrahedron := by
  cases e <;> intro x hx <;>
    simp only [tetrahedronEntitySet, Set.mem_ofPred_eq, mem_refTetrahedron_iff] at hx ⊢
  all_goals first | exact hx | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma tetrahedronClosureSet_sub (e e' : TetrahedronEntity)
    (he' : e' ∈ tetrahedronClosureSet e) :
    tetrahedronClosureSet e' ⊆ tetrahedronClosureSet e := by
  cases e
  case vol0 => exact Finset.subset_univ _
  all_goals
    simp only [tetrahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
    (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> decide

/-- The reference tetrahedron `{(x, y, z) | 0 ≤ x, 0 ≤ y, 0 ≤ z, x + y + z ≤ 1}` as a
`PolytopeCell 3`. -/
@[expose] def tetrahedronCell : PolytopeCell 3 where
  refCell := refTetrahedron
  Entity := TetrahedronEntity
  entitySet := tetrahedronEntitySet
  entityDim := tetrahedronEntityDim
  entitySet_subset e := by exact tetrahedronEntitySet_subset e
  entityDim_le e := by cases e <;> decide
  closureSet := tetrahedronClosureSet
  mem_closureSet_self e := by cases e <;> decide
  closureSet_subset e e' he' := by
    cases e
    case vol0 => exact tetrahedronEntitySet_subset e'
    all_goals
      simp only [tetrahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> first
        | exact Set.Subset.rfl
        | (intro x hx; simp only [tetrahedronEntitySet, Set.mem_ofPred_eq] at hx ⊢;
           exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e
    case vol0 => cases e' <;> first | exact absurd rfl hne | decide
    all_goals
      simp only [tetrahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;>
        first | exact absurd rfl hne | decide
  closureSet_trans e e' e'' h1 h2 := by exact tetrahedronClosureSet_sub e e' h1 h2

@[simp, grind =] theorem tetrahedronCell_refCell : tetrahedronCell.refCell = refTetrahedron := rfl
@[simp, grind =] theorem tetrahedronCell_entitySet (e : TetrahedronEntity) :
    tetrahedronCell.entitySet e = tetrahedronEntitySet e := rfl
@[simp, grind =] theorem tetrahedronCell_entityDim (e : TetrahedronEntity) :
    tetrahedronCell.entityDim e = tetrahedronEntityDim e := rfl
@[simp, grind =] theorem tetrahedronCell_closureSet (e : TetrahedronEntity) :
    tetrahedronCell.closureSet e = tetrahedronClosureSet e := rfl

/-- The reference tetrahedron has 15 sub-entities in total. -/
@[simp, grind =] theorem card_tetrahedronEntity : Fintype.card TetrahedronEntity = 15 := rfl

end Tetrahedron

/-! ### 2. Reference Hexahedron `PolytopeCell 3` -/

section Hexahedron

/-- Sub-entities of the reference hexahedron `[0, 1]³` with DefElement numbering:
8 vertices `v0..v7` (`i = x + 2y + 4z`), 12 edges `e0..e11`, 6 quadrilateral faces `f0..f5`,
and volume `vol0`. -/
inductive HexahedronEntity where
  /-- Vertex `0` at `(0, 0, 0)`. -/ | v0
  /-- Vertex `1` at `(1, 0, 0)`. -/ | v1
  /-- Vertex `2` at `(0, 1, 0)`. -/ | v2
  /-- Vertex `3` at `(1, 1, 0)`. -/ | v3
  /-- Vertex `4` at `(0, 0, 1)`. -/ | v4
  /-- Vertex `5` at `(1, 0, 1)`. -/ | v5
  /-- Vertex `6` at `(0, 1, 1)`. -/ | v6
  /-- Vertex `7` at `(1, 1, 1)`. -/ | v7
  /-- Edge `0` connecting `v0` and `v1`: `0 ≤ x ≤ 1, y = 0, z = 0`. -/ | e0
  /-- Edge `1` connecting `v0` and `v2`: `x = 0, 0 ≤ y ≤ 1, z = 0`. -/ | e1
  /-- Edge `2` connecting `v0` and `v4`: `x = 0, y = 0, 0 ≤ z ≤ 1`. -/ | e2
  /-- Edge `3` connecting `v1` and `v3`: `x = 1, 0 ≤ y ≤ 1, z = 0`. -/ | e3
  /-- Edge `4` connecting `v1` and `v5`: `x = 1, y = 0, 0 ≤ z ≤ 1`. -/ | e4
  /-- Edge `5` connecting `v2` and `v3`: `0 ≤ x ≤ 1, y = 1, z = 0`. -/ | e5
  /-- Edge `6` connecting `v2` and `v6`: `x = 0, y = 1, 0 ≤ z ≤ 1`. -/ | e6
  /-- Edge `7` connecting `v3` and `v7`: `x = 1, y = 1, 0 ≤ z ≤ 1`. -/ | e7
  /-- Edge `8` connecting `v4` and `v5`: `0 ≤ x ≤ 1, y = 0, z = 1`. -/ | e8
  /-- Edge `9` connecting `v4` and `v6`: `x = 0, 0 ≤ y ≤ 1, z = 1`. -/ | e9
  /-- Edge `10` connecting `v5` and `v7`: `x = 1, 0 ≤ y ≤ 1, z = 1`. -/ | e10
  /-- Edge `11` connecting `v6` and `v7`: `0 ≤ x ≤ 1, y = 1, z = 1`. -/ | e11
  /-- Face `0` on `{z = 0}` with vertices `v0, v1, v2, v3`. -/ | f0
  /-- Face `1` on `{y = 0}` with vertices `v0, v1, v4, v5`. -/ | f1
  /-- Face `2` on `{x = 0}` with vertices `v0, v2, v4, v6`. -/ | f2
  /-- Face `3` on `{x = 1}` with vertices `v1, v3, v5, v7`. -/ | f3
  /-- Face `4` on `{y = 1}` with vertices `v2, v3, v6, v7`. -/ | f4
  /-- Face `5` on `{z = 1}` with vertices `v4, v5, v6, v7`. -/ | f5
  /-- Volume `0`: the reference hexahedron `[0, 1]³`. -/ | vol0
  deriving DecidableEq, Repr

instance instFintypeHexahedronEntity : Fintype HexahedronEntity where
  elems := {.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7,
    .e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11,
    .f0, .f1, .f2, .f3, .f4, .f5, .vol0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 3 → ℝ` for each sub-entity of the reference hexahedron. -/
@[expose] def hexahedronEntitySet : HexahedronEntity → Set (Fin 3 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v3 => {x | x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v4 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1}
  | .v5 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1}
  | .v6 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1}
  | .v7 => {x | x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1}
  | .e0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .e1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e2 => {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e3 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e4 => {x | x 0 = 1 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e5 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1 ∧ x 2 = 0}
  | .e6 => {x | x 0 = 0 ∧ x 1 = 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e7 => {x | x 0 = 1 ∧ x 1 = 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e8 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 1}
  | .e9 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 1}
  | .e10 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 1}
  | .e11 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1 ∧ x 2 = 1}
  | .f0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .f1 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f2 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f3 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f4 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f5 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 1}
  | .vol0 => refHexahedron

/-- Topological dimension of each sub-entity of the reference hexahedron. -/
@[expose] def hexahedronEntityDim : HexahedronEntity → ℕ
  | .v0 | .v1 | .v2 | .v3 | .v4 | .v5 | .v6 | .v7 => 0
  | .e0 | .e1 | .e2 | .e3 | .e4 | .e5 | .e6 | .e7 | .e8 | .e9 | .e10 | .e11 => 1
  | .f0 | .f1 | .f2 | .f3 | .f4 | .f5 => 2
  | .vol0 => 3

/-- Closure sub-entity finset of each sub-entity of the reference hexahedron. -/
@[expose] def hexahedronClosureSet : HexahedronEntity → Finset HexahedronEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .v3 => {.v3}
  | .v4 => {.v4}
  | .v5 => {.v5}
  | .v6 => {.v6}
  | .v7 => {.v7}
  | .e0 => {.v0, .v1, .e0}
  | .e1 => {.v0, .v2, .e1}
  | .e2 => {.v0, .v4, .e2}
  | .e3 => {.v1, .v3, .e3}
  | .e4 => {.v1, .v5, .e4}
  | .e5 => {.v2, .v3, .e5}
  | .e6 => {.v2, .v6, .e6}
  | .e7 => {.v3, .v7, .e7}
  | .e8 => {.v4, .v5, .e8}
  | .e9 => {.v4, .v6, .e9}
  | .e10 => {.v5, .v7, .e10}
  | .e11 => {.v6, .v7, .e11}
  | .f0 => {.v0, .v1, .v2, .v3, .e0, .e1, .e3, .e5, .f0}
  | .f1 => {.v0, .v1, .v4, .v5, .e0, .e2, .e4, .e8, .f1}
  | .f2 => {.v0, .v2, .v4, .v6, .e1, .e2, .e6, .e9, .f2}
  | .f3 => {.v1, .v3, .v5, .v7, .e3, .e4, .e7, .e10, .f3}
  | .f4 => {.v2, .v3, .v6, .v7, .e5, .e6, .e7, .e11, .f4}
  | .f5 => {.v4, .v5, .v6, .v7, .e8, .e9, .e10, .e11, .f5}
  | .vol0 => Finset.univ

private lemma hexahedronEntitySet_subset (e : HexahedronEntity) :
    hexahedronEntitySet e ⊆ refHexahedron := by
  cases e <;> intro x hx <;>
    simp only [hexahedronEntitySet, Set.mem_ofPred_eq, mem_refHexahedron_iff] at hx ⊢
  all_goals first
    | exact hx
    | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma hexahedronClosureSet_sub (e e' : HexahedronEntity)
    (he' : e' ∈ hexahedronClosureSet e) :
    hexahedronClosureSet e' ⊆ hexahedronClosureSet e := by
  cases e
  case vol0 => exact Finset.subset_univ _
  all_goals
    simp only [hexahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
    (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> decide

/-- The reference hexahedron `[0, 1]³` as a `PolytopeCell 3`. -/
@[expose] def hexahedronCell : PolytopeCell 3 where
  refCell := refHexahedron
  Entity := HexahedronEntity
  entitySet := hexahedronEntitySet
  entityDim := hexahedronEntityDim
  entitySet_subset e := by exact hexahedronEntitySet_subset e
  entityDim_le e := by cases e <;> decide
  closureSet := hexahedronClosureSet
  mem_closureSet_self e := by cases e <;> decide
  closureSet_subset e e' he' := by
    cases e
    case vol0 => exact hexahedronEntitySet_subset e'
    all_goals
      simp only [hexahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> first
        | exact Set.Subset.rfl
        | (intro x hx; simp only [hexahedronEntitySet, Set.mem_ofPred_eq] at hx ⊢; first
           | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
           | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e
    case vol0 => cases e' <;> first | exact absurd rfl hne | decide
    all_goals
      simp only [hexahedronClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;>
        first | exact absurd rfl hne | decide
  closureSet_trans e e' e'' h1 h2 := by exact hexahedronClosureSet_sub e e' h1 h2

@[simp, grind =] theorem hexahedronCell_refCell : hexahedronCell.refCell = refHexahedron := rfl
@[simp, grind =] theorem hexahedronCell_entitySet (e : HexahedronEntity) :
    hexahedronCell.entitySet e = hexahedronEntitySet e := rfl
@[simp, grind =] theorem hexahedronCell_entityDim (e : HexahedronEntity) :
    hexahedronCell.entityDim e = hexahedronEntityDim e := rfl
@[simp, grind =] theorem hexahedronCell_closureSet (e : HexahedronEntity) :
    hexahedronCell.closureSet e = hexahedronClosureSet e := rfl

/-- The reference hexahedron has 27 sub-entities in total. -/
@[simp, grind =] theorem card_hexahedronEntity : Fintype.card HexahedronEntity = 27 := rfl

end Hexahedron

/-! ### 3. Reference Prism `PolytopeCell 3` -/

section Prism

/-- Sub-entities of the reference triangular prism with DefElement numbering:
6 vertices `v0..v5`, 9 edges `e0..e8`, 5 faces `f0..f4` (2 triangles and 3 quadrilaterals),
and volume `vol0`. -/
inductive PrismEntity where
  /-- Vertex `0` at `(0, 0, 0)`. -/ | v0
  /-- Vertex `1` at `(1, 0, 0)`. -/ | v1
  /-- Vertex `2` at `(0, 1, 0)`. -/ | v2
  /-- Vertex `3` at `(0, 0, 1)`. -/ | v3
  /-- Vertex `4` at `(1, 0, 1)`. -/ | v4
  /-- Vertex `5` at `(0, 1, 1)`. -/ | v5
  /-- Edge `0` connecting `v0` and `v1`: `0 ≤ x ≤ 1, y = 0, z = 0`. -/ | e0
  /-- Edge `1` connecting `v0` and `v2`: `x = 0, 0 ≤ y ≤ 1, z = 0`. -/ | e1
  /-- Edge `2` connecting `v0` and `v3`: `x = 0, y = 0, 0 ≤ z ≤ 1`. -/ | e2
  /-- Edge `3` connecting `v1` and `v2`: `x + y = 1, z = 0`. -/ | e3
  /-- Edge `4` connecting `v1` and `v4`: `x = 1, y = 0, 0 ≤ z ≤ 1`. -/ | e4
  /-- Edge `5` connecting `v2` and `v5`: `x = 0, y = 1, 0 ≤ z ≤ 1`. -/ | e5
  /-- Edge `6` connecting `v3` and `v4`: `0 ≤ x ≤ 1, y = 0, z = 1`. -/ | e6
  /-- Edge `7` connecting `v3` and `v5`: `x = 0, 0 ≤ y ≤ 1, z = 1`. -/ | e7
  /-- Edge `8` connecting `v4` and `v5`: `x + y = 1, z = 1`. -/ | e8
  /-- Bottom triangular face `0` on `{z = 0}` with vertices `v0, v1, v2`. -/ | f0
  /-- Quadrilateral face `1` on `{y = 0}` with vertices `v0, v1, v3, v4`. -/ | f1
  /-- Quadrilateral face `2` on `{x = 0}` with vertices `v0, v2, v3, v5`. -/ | f2
  /-- Quadrilateral face `3` on `{x + y = 1}` with vertices `v1, v2, v4, v5`. -/ | f3
  /-- Top triangular face `4` on `{z = 1}` with vertices `v3, v4, v5`. -/ | f4
  /-- Volume `0`: the reference triangular prism itself. -/ | vol0
  deriving DecidableEq, Repr

instance instFintypePrismEntity : Fintype PrismEntity where
  elems := {.v0, .v1, .v2, .v3, .v4, .v5,
    .e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8,
    .f0, .f1, .f2, .f3, .f4, .vol0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 3 → ℝ` for each sub-entity of the reference prism. -/
@[expose] def prismEntitySet : PrismEntity → Set (Fin 3 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v3 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1}
  | .v4 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1}
  | .v5 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1}
  | .e0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .e1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e2 => {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e3 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 ∧ x 2 = 0}
  | .e4 => {x | x 0 = 1 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e5 => {x | x 0 = 0 ∧ x 1 = 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e6 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 1}
  | .e7 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 1}
  | .e8 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 ∧ x 2 = 1}
  | .f0 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ x 2 = 0}
  | .f1 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f2 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f3 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .f4 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ x 2 = 1}
  | .vol0 => refPrism

/-- Topological dimension of each sub-entity of the reference prism. -/
@[expose] def prismEntityDim : PrismEntity → ℕ
  | .v0 | .v1 | .v2 | .v3 | .v4 | .v5 => 0
  | .e0 | .e1 | .e2 | .e3 | .e4 | .e5 | .e6 | .e7 | .e8 => 1
  | .f0 | .f1 | .f2 | .f3 | .f4 => 2
  | .vol0 => 3

/-- Closure sub-entity finset of each sub-entity of the reference prism. -/
@[expose] def prismClosureSet : PrismEntity → Finset PrismEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .v3 => {.v3}
  | .v4 => {.v4}
  | .v5 => {.v5}
  | .e0 => {.v0, .v1, .e0}
  | .e1 => {.v0, .v2, .e1}
  | .e2 => {.v0, .v3, .e2}
  | .e3 => {.v1, .v2, .e3}
  | .e4 => {.v1, .v4, .e4}
  | .e5 => {.v2, .v5, .e5}
  | .e6 => {.v3, .v4, .e6}
  | .e7 => {.v3, .v5, .e7}
  | .e8 => {.v4, .v5, .e8}
  | .f0 => {.v0, .v1, .v2, .e0, .e1, .e3, .f0}
  | .f1 => {.v0, .v1, .v3, .v4, .e0, .e2, .e4, .e6, .f1}
  | .f2 => {.v0, .v2, .v3, .v5, .e1, .e2, .e5, .e7, .f2}
  | .f3 => {.v1, .v2, .v4, .v5, .e3, .e4, .e5, .e8, .f3}
  | .f4 => {.v3, .v4, .v5, .e6, .e7, .e8, .f4}
  | .vol0 => Finset.univ

private lemma prismEntitySet_subset (e : PrismEntity) : prismEntitySet e ⊆ refPrism := by
  cases e <;> intro x hx <;>
    simp only [prismEntitySet, Set.mem_ofPred_eq, mem_refPrism_iff] at hx ⊢
  all_goals first
    | exact hx
    | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma prismClosureSet_sub (e e' : PrismEntity)
    (he' : e' ∈ prismClosureSet e) :
    prismClosureSet e' ⊆ prismClosureSet e := by
  cases e
  case vol0 => exact Finset.subset_univ _
  all_goals
    simp only [prismClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
    (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> decide

/-- The reference triangular prism `{(x, y, z) | 0 ≤ x, 0 ≤ y, x + y ≤ 1, 0 ≤ z ≤ 1}` as a
`PolytopeCell 3`. -/
@[expose] def prismCell : PolytopeCell 3 where
  refCell := refPrism
  Entity := PrismEntity
  entitySet := prismEntitySet
  entityDim := prismEntityDim
  entitySet_subset e := by exact prismEntitySet_subset e
  entityDim_le e := by cases e <;> decide
  closureSet := prismClosureSet
  mem_closureSet_self e := by cases e <;> decide
  closureSet_subset e e' he' := by
    cases e
    case vol0 => exact prismEntitySet_subset e'
    all_goals
      simp only [prismClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> first
        | exact Set.Subset.rfl
        | (intro x hx; simp only [prismEntitySet, Set.mem_ofPred_eq] at hx ⊢; first
           | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
           | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e
    case vol0 => cases e' <;> first | exact absurd rfl hne | decide
    all_goals
      simp only [prismClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;>
        first | exact absurd rfl hne | decide
  closureSet_trans e e' e'' h1 h2 := by exact prismClosureSet_sub e e' h1 h2

@[simp, grind =] theorem prismCell_refCell : prismCell.refCell = refPrism := rfl
@[simp, grind =] theorem prismCell_entitySet (e : PrismEntity) :
    prismCell.entitySet e = prismEntitySet e := rfl
@[simp, grind =] theorem prismCell_entityDim (e : PrismEntity) :
    prismCell.entityDim e = prismEntityDim e := rfl
@[simp, grind =] theorem prismCell_closureSet (e : PrismEntity) :
    prismCell.closureSet e = prismClosureSet e := rfl

/-- The reference prism has 21 sub-entities in total. -/
@[simp, grind =] theorem card_prismEntity : Fintype.card PrismEntity = 21 := rfl

end Prism

/-! ### 4. Reference Pyramid `PolytopeCell 3` -/

section Pyramid

/-- Sub-entities of the reference square-based pyramid with DefElement numbering:
5 vertices `v0..v4` (`v4` at the apex `(0, 0, 1)`), 8 edges `e0..e7`, 5 faces `f0..f4`
(1 quadrilateral base and 4 triangular side faces), and volume `vol0`. -/
inductive PyramidEntity where
  /-- Vertex `0` at `(0, 0, 0)`. -/ | v0
  /-- Vertex `1` at `(1, 0, 0)`. -/ | v1
  /-- Vertex `2` at `(0, 1, 0)`. -/ | v2
  /-- Vertex `3` at `(1, 1, 0)`. -/ | v3
  /-- Apex vertex `4` at `(0, 0, 1)`. -/ | v4
  /-- Base edge `0` connecting `v0` and `v1`: `0 ≤ x ≤ 1, y = 0, z = 0`. -/ | e0
  /-- Base edge `1` connecting `v0` and `v2`: `x = 0, 0 ≤ y ≤ 1, z = 0`. -/ | e1
  /-- Lateral edge `2` connecting `v0` and `v4`: `x = 0, y = 0, 0 ≤ z ≤ 1`. -/ | e2
  /-- Base edge `3` connecting `v1` and `v3`: `x = 1, 0 ≤ y ≤ 1, z = 0`. -/ | e3
  /-- Lateral edge `4` connecting `v1` and `v4`: `y = 0, x + z = 1`. -/ | e4
  /-- Base edge `5` connecting `v2` and `v3`: `0 ≤ x ≤ 1, y = 1, z = 0`. -/ | e5
  /-- Lateral edge `6` connecting `v2` and `v4`: `x = 0, y + z = 1`. -/ | e6
  /-- Lateral edge `7` connecting `v3` and `v4`: `x + z = 1, y + z = 1`. -/ | e7
  /-- Quadrilateral base face `0` on `{z = 0}` with vertices `v0, v1, v2, v3`. -/ | f0
  /-- Triangular face `1` on `{y = 0}` with vertices `v0, v1, v4`. -/ | f1
  /-- Triangular face `2` on `{x = 0}` with vertices `v0, v2, v4`. -/ | f2
  /-- Triangular face `3` on `{x + z = 1}` with vertices `v1, v3, v4`. -/ | f3
  /-- Triangular face `4` on `{y + z = 1}` with vertices `v2, v3, v4`. -/ | f4
  /-- Volume `0`: the reference square-based pyramid itself. -/ | vol0
  deriving DecidableEq, Repr

instance instFintypePyramidEntity : Fintype PyramidEntity where
  elems := {.v0, .v1, .v2, .v3, .v4,
    .e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7,
    .f0, .f1, .f2, .f3, .f4, .vol0}
  complete e := by cases e <;> simp

/-- Geometric subset of `Fin 3 → ℝ` for each sub-entity of the reference pyramid. -/
@[expose] def pyramidEntitySet : PyramidEntity → Set (Fin 3 → ℝ)
  | .v0 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v1 => {x | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .v2 => {x | x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v3 => {x | x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0}
  | .v4 => {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1}
  | .e0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 0}
  | .e1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e2 => {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | .e3 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .e4 => {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 0 + x 2 = 1}
  | .e5 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1 ∧ x 2 = 0}
  | .e6 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 1 + x 2 = 1}
  | .e7 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 2 = 1 ∧ x 1 + x 2 = 1}
  | .f0 => {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}
  | .f1 => {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 0 + x 2 ≤ 1}
  | .f2 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 1 + x 2 ≤ 1}
  | .f3 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 2 = 1 ∧ x 1 + x 2 ≤ 1}
  | .f4 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 2 ≤ 1 ∧ x 1 + x 2 = 1}
  | .vol0 => refPyramid

/-- Topological dimension of each sub-entity of the reference pyramid. -/
@[expose] def pyramidEntityDim : PyramidEntity → ℕ
  | .v0 | .v1 | .v2 | .v3 | .v4 => 0
  | .e0 | .e1 | .e2 | .e3 | .e4 | .e5 | .e6 | .e7 => 1
  | .f0 | .f1 | .f2 | .f3 | .f4 => 2
  | .vol0 => 3

/-- Closure sub-entity finset of each sub-entity of the reference pyramid. -/
@[expose] def pyramidClosureSet : PyramidEntity → Finset PyramidEntity
  | .v0 => {.v0}
  | .v1 => {.v1}
  | .v2 => {.v2}
  | .v3 => {.v3}
  | .v4 => {.v4}
  | .e0 => {.v0, .v1, .e0}
  | .e1 => {.v0, .v2, .e1}
  | .e2 => {.v0, .v4, .e2}
  | .e3 => {.v1, .v3, .e3}
  | .e4 => {.v1, .v4, .e4}
  | .e5 => {.v2, .v3, .e5}
  | .e6 => {.v2, .v4, .e6}
  | .e7 => {.v3, .v4, .e7}
  | .f0 => {.v0, .v1, .v2, .v3, .e0, .e1, .e3, .e5, .f0}
  | .f1 => {.v0, .v1, .v4, .e0, .e2, .e4, .f1}
  | .f2 => {.v0, .v2, .v4, .e1, .e2, .e6, .f2}
  | .f3 => {.v1, .v3, .v4, .e3, .e4, .e7, .f3}
  | .f4 => {.v2, .v3, .v4, .e5, .e6, .e7, .f4}
  | .vol0 => Finset.univ

private lemma pyramidEntitySet_subset (e : PyramidEntity) : pyramidEntitySet e ⊆ refPyramid := by
  cases e <;> intro x hx <;>
    simp only [pyramidEntitySet, Set.mem_ofPred_eq, mem_refPyramid_iff] at hx ⊢
  all_goals first
    | exact hx
    | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma pyramidClosureSet_sub (e e' : PyramidEntity)
    (he' : e' ∈ pyramidClosureSet e) :
    pyramidClosureSet e' ⊆ pyramidClosureSet e := by
  cases e
  case vol0 => exact Finset.subset_univ _
  all_goals
    simp only [pyramidClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
    (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> decide

/-- The reference square-based pyramid
`{(x, y, z) | 0 ≤ x, 0 ≤ y, 0 ≤ z ≤ 1, x + z ≤ 1, y + z ≤ 1}` as a `PolytopeCell 3`. -/
@[expose] def pyramidCell : PolytopeCell 3 where
  refCell := refPyramid
  Entity := PyramidEntity
  entitySet := pyramidEntitySet
  entityDim := pyramidEntityDim
  entitySet_subset e := by exact pyramidEntitySet_subset e
  entityDim_le e := by cases e <;> decide
  closureSet := pyramidClosureSet
  mem_closureSet_self e := by cases e <;> decide
  closureSet_subset e e' he' := by
    cases e
    case vol0 => exact pyramidEntitySet_subset e'
    all_goals
      simp only [pyramidClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;> first
        | exact Set.Subset.rfl
        | (intro x hx; simp only [pyramidEntitySet, Set.mem_ofPred_eq] at hx ⊢; first
           | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
           | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e
    case vol0 => cases e' <;> first | exact absurd rfl hne | decide
    all_goals
      simp only [pyramidClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      (repeat' (first | (rcases he' with rfl | he') | rcases he' with rfl)) <;>
        first | exact absurd rfl hne | decide
  closureSet_trans e e' e'' h1 h2 := by exact pyramidClosureSet_sub e e' h1 h2

@[simp, grind =] theorem pyramidCell_refCell : pyramidCell.refCell = refPyramid := rfl
@[simp, grind =] theorem pyramidCell_entitySet (e : PyramidEntity) :
    pyramidCell.entitySet e = pyramidEntitySet e := rfl
@[simp, grind =] theorem pyramidCell_entityDim (e : PyramidEntity) :
    pyramidCell.entityDim e = pyramidEntityDim e := rfl
@[simp, grind =] theorem pyramidCell_closureSet (e : PyramidEntity) :
    pyramidCell.closureSet e = pyramidClosureSet e := rfl

/-- The reference pyramid has 19 sub-entities in total. -/
@[simp, grind =] theorem card_pyramidEntity : Fintype.card PyramidEntity = 19 := rfl

end Pyramid

/-! ### 5. Unified `CellType.toPolytopeCell` Dispatch and Sub-Entity Counts -/

section UnifiedPolytopeCell

/-- The reference interval has 3 sub-entities in total. -/
@[simp, grind =] theorem card_intervalEntity : Fintype.card IntervalEntity = 3 := rfl

/-- The reference triangle has 7 sub-entities in total. -/
@[simp, grind =] theorem card_triangleEntity : Fintype.card TriangleEntity = 7 := rfl

/-- The reference quadrilateral has 9 sub-entities in total. -/
@[simp, grind =] theorem card_quadrilateralEntity : Fintype.card QuadrilateralEntity = 9 := rfl

/-- The canonical DefElement `PolytopeCell c.topDim` associated with each `c : CellType`. -/
@[expose] def CellType.toPolytopeCell : (c : CellType) → PolytopeCell c.topDim
  | .interval => intervalCell
  | .triangle => triangleCell
  | .quadrilateral => quadrilateralCell
  | .tetrahedron => tetrahedronCell
  | .hexahedron => hexahedronCell
  | .prism => prismCell
  | .pyramid => pyramidCell

@[simp, grind =] theorem CellType.toPolytopeCell_interval :
    CellType.interval.toPolytopeCell = intervalCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_triangle :
    CellType.triangle.toPolytopeCell = triangleCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_quadrilateral :
    CellType.quadrilateral.toPolytopeCell = quadrilateralCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_tetrahedron :
    CellType.tetrahedron.toPolytopeCell = tetrahedronCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_hexahedron :
    CellType.hexahedron.toPolytopeCell = hexahedronCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_prism :
    CellType.prism.toPolytopeCell = prismCell := rfl
@[simp, grind =] theorem CellType.toPolytopeCell_pyramid :
    CellType.pyramid.toPolytopeCell = pyramidCell := rfl

/-- For every `c : CellType`, the underlying point set of `c.toPolytopeCell` agrees with
`c.refSet`. -/
@[simp, grind =] theorem CellType.toPolytopeCell_refCell (c : CellType) :
    c.toPolytopeCell.refCell = c.refSet := by
  cases c <;> rfl

/-- Total number of sub-entities of all dimensions for each DefElement reference cell type. -/
@[expose] def CellType.entityCount : CellType → ℕ
  | .interval => 3
  | .triangle => 7
  | .quadrilateral => 9
  | .tetrahedron => 15
  | .hexahedron => 27
  | .prism => 21
  | .pyramid => 19

@[simp, grind =] theorem CellType.entityCount_interval : CellType.interval.entityCount = 3 := rfl
@[simp, grind =] theorem CellType.entityCount_triangle : CellType.triangle.entityCount = 7 := rfl
@[simp, grind =] theorem CellType.entityCount_quadrilateral :
    CellType.quadrilateral.entityCount = 9 := rfl
@[simp, grind =] theorem CellType.entityCount_tetrahedron :
    CellType.tetrahedron.entityCount = 15 := rfl
@[simp, grind =] theorem CellType.entityCount_hexahedron :
    CellType.hexahedron.entityCount = 27 := rfl
@[simp, grind =] theorem CellType.entityCount_prism : CellType.prism.entityCount = 21 := rfl
@[simp, grind =] theorem CellType.entityCount_pyramid : CellType.pyramid.entityCount = 19 := rfl

/-- Total sub-entity count `Fintype.card c.toPolytopeCell.Entity` for every `c : CellType`. -/
theorem CellType.card_toPolytopeCell_entity (c : CellType) :
    Fintype.card c.toPolytopeCell.Entity = c.entityCount := by
  cases c <;> rfl

/-- Explicit sub-entity counts `(3, 7, 9, 15, 27, 21, 19)` across all seven `CellType` values. -/
theorem CellType.card_toPolytopeCell_entities :
    Fintype.card CellType.interval.toPolytopeCell.Entity = 3 ∧
    Fintype.card CellType.triangle.toPolytopeCell.Entity = 7 ∧
    Fintype.card CellType.quadrilateral.toPolytopeCell.Entity = 9 ∧
    Fintype.card CellType.tetrahedron.toPolytopeCell.Entity = 15 ∧
    Fintype.card CellType.hexahedron.toPolytopeCell.Entity = 27 ∧
    Fintype.card CellType.prism.toPolytopeCell.Entity = 21 ∧
    Fintype.card CellType.pyramid.toPolytopeCell.Entity = 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end UnifiedPolytopeCell

end Papers.arxiv_2506_20188
