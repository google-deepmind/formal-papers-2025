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

public import PaperLib.NumericalAnalysis.FiniteElement.Piola
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Polytope Sub-Entities, Ciarlet Finite Elements, and Direct Finite Elements

This module formalizes the foundational finite element structures from `arXiv:2506.20188` under
standard Lean axioms: polytope reference cells and sub-entities classified by dimension and
codimension across topological dimensions `0` through `3`, embedded physical cells, value shapes
and value sizes, Ciarlet finite elements, direct finite elements, nodal basis functions, dual-space
bases, reference-cell determination of local shape functions, and canonical bridges to
`FiniteElement.IsNodalDualPair` and `Submodule.IsUnisolvent`.

## Main declarations

* `Papers.arxiv_2506_20188.PolytopeCell`, `Papers.arxiv_2506_20188.PolytopeCell.codim`,
  `Papers.arxiv_2506_20188.PolytopeCell.strictClosureSet`,
  `Papers.arxiv_2506_20188.vertexCell`, `Papers.arxiv_2506_20188.EmbeddedPolytopeCell`,
  `Papers.arxiv_2506_20188.PolytopeCell.toEmbedded`: polytope sub-entity incidence structures,
  dimension/codimension predicates (`IsVertex`, `IsEdge`, `IsFace`, `IsVolume`, `IsCell`,
  `IsFacet`, `IsRidge`, `IsPeak`), topological dimension `0..3` classification equivalences, the
  `0`-dimensional vertex cell, and embedded cells.
* `Papers.arxiv_2506_20188.valueShapeSize`: product of value-shape dimensions (`1` for scalars,
  `d` for vectors, `m * n` for matrices).
* `Papers.arxiv_2506_20188.CiarletDualBasis`, `Papers.arxiv_2506_20188.CiarletElement`,
  `Papers.arxiv_2506_20188.DirectDualBasis`, `Papers.arxiv_2506_20188.DirectElement`,
  `Papers.arxiv_2506_20188.CiarletElement.toDirect`: Ciarlet and direct finite element triples
  with sub-entity locality of degrees of freedom, evaluation equivalences, nodal basis functions
  `basisFun`, Kronecker delta duality `dofs_basisFun`, `Module.Basis` bundles, dual-basis
  constructors, reference-cell injectivity `eq_of_eqOn_refCell`, and bridges to
  `FiniteElement.IsNodalDualPair` and `Submodule.IsUnisolvent`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  and : `PolytopeCell`, `PolytopeCell.codim`,
    `PolytopeCell.IsVertex`, `PolytopeCell.IsEdge`, `PolytopeCell.IsFace`, `PolytopeCell.IsVolume`,
    `PolytopeCell.IsCell`, `PolytopeCell.IsFacet`, `PolytopeCell.IsRidge`, `PolytopeCell.IsPeak`,
    dimension `0..3` equivalences, `vertexCell`, `EmbeddedPolytopeCell`, `PolytopeCell.toEmbedded`
  * : `CiarletDualBasis`, `CiarletElement`, `CiarletDualBasis.evalEquiv`,
    `CiarletDualBasis.basisFun`, `CiarletDualBasis.dofs_basisFun`,
    `CiarletDualBasis.isNodalDualPair_basisFun`, `CiarletDualBasis.basisFunBasis`,
    `CiarletDualBasis.ofDualBasis`, `CiarletDualBasis.ofIsUnisolvent`,
    `CiarletDualBasis.eq_of_eqOn_refCell`
  *  and Section 2 (value shape and value size, lines 393–400):
    `DirectDualBasis`, `DirectElement`, `DirectDualBasis.evalEquiv`, `DirectDualBasis.basisFun`,
    `DirectDualBasis.dofs_basisFun`, `CiarletElement.toDirect`, `valueShapeSize`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement

/-! ### 1. Polytope Sub-Entities, Dimension/Codimension Table, and Embedded Cells -/

section PolytopeCells

/-- A `d`-dimensional reference polytope cell equipped with its finite family of sub-entities,
their geometric subsets of `ℝ^d`, topological dimensions, and closure incidence relation. -/
structure PolytopeCell (d : ℕ) where
  /-- The underlying point set of the reference cell in `ℝ^d`. -/
  refCell : Set (Fin d → ℝ)
  /-- The index type of sub-entities of the cell. -/
  Entity : Type
  /-- Finiteness of the set of sub-entities. -/
  [entityFintype : Fintype Entity]
  /-- Decidable equality on sub-entities. -/
  [entityDecEq : DecidableEq Entity]
  /-- The geometric subset of `ℝ^d` corresponding to each sub-entity. -/
  entitySet : Entity → Set (Fin d → ℝ)
  /-- The topological dimension of each sub-entity. -/
  entityDim : Entity → ℕ
  /-- Every sub-entity is a subset of the reference cell. -/
  entitySet_subset : ∀ e, entitySet e ⊆ refCell
  /-- Every sub-entity has topological dimension at most `d`. -/
  entityDim_le : ∀ e, entityDim e ≤ d
  /-- The finite set of sub-entities contained in the closure of `e`. -/
  closureSet : Entity → Finset Entity
  /-- Every sub-entity belongs to its own closure. -/
  mem_closureSet_self : ∀ e, e ∈ closureSet e
  /-- Closure incidence respects geometric inclusion of sub-entities. -/
  closureSet_subset : ∀ e e', e' ∈ closureSet e → entitySet e' ⊆ entitySet e
  /-- Every proper sub-entity in the closure of `e` has strictly smaller dimension than `e`. -/
  entityDim_lt_of_mem_closureSet_ne : ∀ e e', e' ∈ closureSet e → e' ≠ e →
    entityDim e' < entityDim e
  /-- Closure incidence is transitive. -/
  closureSet_trans : ∀ e e' e'', e' ∈ closureSet e → e'' ∈ closureSet e' → e'' ∈ closureSet e

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq

namespace PolytopeCell

variable {d : ℕ} (C : PolytopeCell d)

/-- The codimension `d - dim(e)` of a sub-entity `e` in a `d`-dimensional cell. -/
@[expose] def codim (e : C.Entity) : ℕ := d - C.entityDim e

theorem codim_def (e : C.Entity) : C.codim e = d - C.entityDim e := rfl

@[simp, grind =] theorem entityDim_add_codim (e : C.Entity) :
    C.entityDim e + C.codim e = d :=
  Nat.add_sub_of_le (C.entityDim_le e)

/-- A sub-entity of dimension `0` is a vertex. -/
@[expose] def IsVertex (e : C.Entity) : Prop := C.entityDim e = 0

/-- A sub-entity of dimension `1` is an edge. -/
@[expose] def IsEdge (e : C.Entity) : Prop := C.entityDim e = 1

/-- A sub-entity of dimension `2` is a face. -/
@[expose] def IsFace (e : C.Entity) : Prop := C.entityDim e = 2

/-- A sub-entity of dimension `3` is a volume. -/
@[expose] def IsVolume (e : C.Entity) : Prop := C.entityDim e = 3

/-- A sub-entity of codimension `0` is the cell itself. -/
@[expose] def IsCell (e : C.Entity) : Prop := C.codim e = 0

/-- A sub-entity of codimension `1` is a facet. -/
@[expose] def IsFacet (e : C.Entity) : Prop := C.codim e = 1

/-- A sub-entity of codimension `2` is a ridge. -/
@[expose] def IsRidge (e : C.Entity) : Prop := C.codim e = 2

/-- A sub-entity of codimension `3` is a peak. -/
@[expose] def IsPeak (e : C.Entity) : Prop := C.codim e = 3

@[simp, grind =] theorem isVertex_iff (e : C.Entity) : C.IsVertex e ↔ C.entityDim e = 0 := Iff.rfl
@[simp, grind =] theorem isEdge_iff (e : C.Entity) : C.IsEdge e ↔ C.entityDim e = 1 := Iff.rfl
@[simp, grind =] theorem isFace_iff (e : C.Entity) : C.IsFace e ↔ C.entityDim e = 2 := Iff.rfl
@[simp, grind =] theorem isVolume_iff (e : C.Entity) : C.IsVolume e ↔ C.entityDim e = 3 := Iff.rfl
@[simp, grind =] theorem isCell_iff (e : C.Entity) : C.IsCell e ↔ C.codim e = 0 := Iff.rfl
@[simp, grind =] theorem isFacet_iff (e : C.Entity) : C.IsFacet e ↔ C.codim e = 1 := Iff.rfl
@[simp, grind =] theorem isRidge_iff (e : C.Entity) : C.IsRidge e ↔ C.codim e = 2 := Iff.rfl
@[simp, grind =] theorem isPeak_iff (e : C.Entity) : C.IsPeak e ↔ C.codim e = 3 := Iff.rfl

/-- A sub-entity has codimension `0` if and only if its dimension equals `d`. -/
theorem isCell_iff_entityDim_eq (e : C.Entity) : C.IsCell e ↔ C.entityDim e = d := by
  have hle := C.entityDim_le e
  rw [isCell_iff, codim_def]
  omega

/-- In topological dimension `0` (a vertex cell), every sub-entity is both a vertex and the cell,
and no edges, faces, volumes, facets, ridges, or peaks exist. -/
theorem dim_zero_entity_table (C₀ : PolytopeCell 0) (e : C₀.Entity) :
    (C₀.IsVertex e ↔ C₀.IsCell e) ∧ C₀.IsVertex e ∧
      ¬ C₀.IsEdge e ∧ ¬ C₀.IsFace e ∧ ¬ C₀.IsVolume e ∧
      ¬ C₀.IsFacet e ∧ ¬ C₀.IsRidge e ∧ ¬ C₀.IsPeak e := by
  have hle := C₀.entityDim_le e
  simp only [isVertex_iff, isEdge_iff, isFace_iff, isVolume_iff,
    isCell_iff, isFacet_iff, isRidge_iff, isPeak_iff, codim_def]
  omega

/-- In topological dimension `1` (an interval), vertices coincide with facets and edges coincide
with the cell, with no faces, volumes, ridges, or peaks. -/
theorem dim_one_entity_table (C₁ : PolytopeCell 1) (e : C₁.Entity) :
    (C₁.IsVertex e ↔ C₁.IsFacet e) ∧ (C₁.IsEdge e ↔ C₁.IsCell e) ∧
      ¬ C₁.IsFace e ∧ ¬ C₁.IsVolume e ∧ ¬ C₁.IsRidge e ∧ ¬ C₁.IsPeak e := by
  have hle := C₁.entityDim_le e
  simp only [isVertex_iff, isEdge_iff, isFace_iff, isVolume_iff,
    isCell_iff, isFacet_iff, isRidge_iff, isPeak_iff, codim_def]
  omega

/-- In topological dimension `2` (a polygon), vertices coincide with ridges, edges coincide with
facets, and faces coincide with the cell, with no volumes or peaks. -/
theorem dim_two_entity_table (C₂ : PolytopeCell 2) (e : C₂.Entity) :
    (C₂.IsVertex e ↔ C₂.IsRidge e) ∧ (C₂.IsEdge e ↔ C₂.IsFacet e) ∧
      (C₂.IsFace e ↔ C₂.IsCell e) ∧ ¬ C₂.IsVolume e ∧ ¬ C₂.IsPeak e := by
  have hle := C₂.entityDim_le e
  simp only [isVertex_iff, isEdge_iff, isFace_iff, isVolume_iff,
    isCell_iff, isFacet_iff, isRidge_iff, isPeak_iff, codim_def]
  omega

/-- In topological dimension `3` (a polyhedron), vertices coincide with peaks, edges coincide with
ridges, faces coincide with facets, and volumes coincide with the cell. -/
theorem dim_three_entity_table (C₃ : PolytopeCell 3) (e : C₃.Entity) :
    (C₃.IsVertex e ↔ C₃.IsPeak e) ∧ (C₃.IsEdge e ↔ C₃.IsRidge e) ∧
      (C₃.IsFace e ↔ C₃.IsFacet e) ∧ (C₃.IsVolume e ↔ C₃.IsCell e) := by
  have hle := C₃.entityDim_le e
  simp only [isVertex_iff, isEdge_iff, isFace_iff, isVolume_iff,
    isCell_iff, isFacet_iff, isRidge_iff, isPeak_iff, codim_def]
  omega

/-- The sub-entities strictly contained in the closure of `e`, i.e., `closureSet e \ {e}`. -/
@[expose] def strictClosureSet (e : C.Entity) : Finset C.Entity := (C.closureSet e).erase e

theorem strictClosureSet_def (e : C.Entity) :
    C.strictClosureSet e = (C.closureSet e).erase e := rfl

@[simp, grind =] theorem mem_strictClosureSet_iff {e e' : C.Entity} :
    e' ∈ C.strictClosureSet e ↔ e' ∈ C.closureSet e ∧ e' ≠ e := by
  rw [strictClosureSet_def, Finset.mem_erase, and_comm]

/-- No sub-entity belongs to its own strict closure. -/
theorem notMem_strictClosureSet_self (e : C.Entity) : e ∉ C.strictClosureSet e := by
  simp [mem_strictClosureSet_iff]

/-- Every proper sub-entity in `C.strictClosureSet e` has strictly smaller dimension than `e`. -/
theorem entityDim_lt_of_mem_strictClosureSet {e e' : C.Entity}
    (h : e' ∈ C.strictClosureSet e) : C.entityDim e' < C.entityDim e := by
  rw [mem_strictClosureSet_iff] at h
  exact C.entityDim_lt_of_mem_closureSet_ne e e' h.1 h.2

/-- The closure of `e` is `insert e (C.strictClosureSet e)`. -/
theorem closureSet_eq_insert_strictClosureSet (e : C.Entity) :
    C.closureSet e = insert e (C.strictClosureSet e) := by
  rw [strictClosureSet_def, Finset.insert_erase (C.mem_closureSet_self e)]

/-- A vertex (`entityDim e = 0`) has empty strict closure. -/
theorem strictClosureSet_eq_empty_of_isVertex {e : C.Entity} (hv : C.IsVertex e) :
    C.strictClosureSet e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e' he'
  have hlt := C.entityDim_lt_of_mem_strictClosureSet he'
  rw [hv] at hlt
  exact Nat.not_lt_zero _ hlt

end PolytopeCell

/-- The canonical `0`-dimensional reference vertex cell in `ℝ^0`. -/
@[expose] def vertexCell : PolytopeCell 0 where
  refCell := Set.univ
  Entity := Unit
  entitySet _ := Set.univ
  entityDim _ := 0
  entitySet_subset _ := Set.Subset.rfl
  entityDim_le _ := le_rfl
  closureSet _ := {()}
  mem_closureSet_self _ := Finset.mem_singleton_self ()
  closureSet_subset _ _ _ := Set.Subset.rfl
  entityDim_lt_of_mem_closureSet_ne _ _ _ hne := absurd (Subsingleton.elim _ _) hne
  closureSet_trans _ _ _ _ _ := Finset.mem_singleton_self ()

/-- A `d`-dimensional polytope cell embedded in geometric dimension `dg` (`d ≤ dg`). -/
structure EmbeddedPolytopeCell (d dg : ℕ) where
  /-- The topological dimension does not exceed the geometric dimension. -/
  dim_le : d ≤ dg
  /-- The underlying point set of the embedded cell in `ℝ^{dg}`. -/
  refCell : Set (Fin dg → ℝ)
  /-- The index type of sub-entities of the embedded cell. -/
  Entity : Type
  /-- Finiteness of the set of sub-entities. -/
  [entityFintype : Fintype Entity]
  /-- Decidable equality on sub-entities. -/
  [entityDecEq : DecidableEq Entity]
  /-- The geometric subset of `ℝ^{dg}` corresponding to each sub-entity. -/
  entitySet : Entity → Set (Fin dg → ℝ)
  /-- The topological dimension of each sub-entity. -/
  entityDim : Entity → ℕ
  /-- Every sub-entity is a subset of the embedded cell. -/
  entitySet_subset : ∀ e, entitySet e ⊆ refCell
  /-- Every sub-entity has topological dimension at most `d`. -/
  entityDim_le : ∀ e, entityDim e ≤ d
  /-- The finite set of sub-entities contained in the closure of `e`. -/
  closureSet : Entity → Finset Entity
  /-- Every sub-entity belongs to its own closure. -/
  mem_closureSet_self : ∀ e, e ∈ closureSet e
  /-- Closure incidence respects geometric inclusion of sub-entities. -/
  closureSet_subset : ∀ e e', e' ∈ closureSet e → entitySet e' ⊆ entitySet e
  /-- Every proper sub-entity in the closure of `e` has strictly smaller dimension than `e`. -/
  entityDim_lt_of_mem_closureSet_ne : ∀ e e', e' ∈ closureSet e → e' ≠ e →
    entityDim e' < entityDim e
  /-- Closure incidence is transitive. -/
  closureSet_trans : ∀ e e' e'', e' ∈ closureSet e → e'' ∈ closureSet e' → e'' ∈ closureSet e

attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq

/-- The canonical embedding of a reference `PolytopeCell d` into `EmbeddedPolytopeCell d d`. -/
@[expose] def PolytopeCell.toEmbedded {d : ℕ} (C : PolytopeCell d) : EmbeddedPolytopeCell d d where
  dim_le := le_rfl
  refCell := C.refCell
  Entity := C.Entity
  entityFintype := C.entityFintype
  entityDecEq := C.entityDecEq
  entitySet := C.entitySet
  entityDim := C.entityDim
  entitySet_subset := C.entitySet_subset
  entityDim_le := C.entityDim_le
  closureSet := C.closureSet
  mem_closureSet_self := C.mem_closureSet_self
  closureSet_subset := C.closureSet_subset
  entityDim_lt_of_mem_closureSet_ne := C.entityDim_lt_of_mem_closureSet_ne
  closureSet_trans := C.closureSet_trans

@[simp] theorem PolytopeCell.toEmbedded_refCell {d : ℕ} (C : PolytopeCell d) :
    C.toEmbedded.refCell = C.refCell := rfl
@[simp] theorem PolytopeCell.toEmbedded_entitySet {d : ℕ} (C : PolytopeCell d) (e : C.Entity) :
    C.toEmbedded.entitySet e = C.entitySet e := rfl
@[simp] theorem PolytopeCell.toEmbedded_entityDim {d : ℕ} (C : PolytopeCell d) (e : C.Entity) :
    C.toEmbedded.entityDim e = C.entityDim e := rfl

end PolytopeCells

/-! ### 2. Value Shape and Value Size -/

section ValueShape

/-- The **value size** of a finite element with value shape `shape : List ℕ`: the product of all
entries of `shape`, equal to `1` when `shape = []` (scalar-valued elements). -/
@[expose] def valueShapeSize (shape : List ℕ) : ℕ := shape.prod

theorem valueShapeSize_def (shape : List ℕ) : valueShapeSize shape = shape.prod := rfl

@[simp, grind =] theorem valueShapeSize_scalar : valueShapeSize [] = 1 := rfl

@[simp, grind =] theorem valueShapeSize_vector (m : ℕ) : valueShapeSize [m] = m := by
  simp [valueShapeSize]

@[simp, grind =] theorem valueShapeSize_matrix (m n : ℕ) : valueShapeSize [m, n] = m * n := by
  simp [valueShapeSize]

end ValueShape

/-! ### 3. Ciarlet and Direct Finite Elements -/

/-- A dual basis `L = {l_0, ..., l_{n-1}}` of a function space `space` on a reference polytope
`cell`, where each degree of freedom `l_i` is associated with a sub-entity `entityOf i` and
depends only on function values restricted to that sub-entity. -/
structure CiarletDualBasis {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (cell : PolytopeCell d) (space : Submodule ℝ ((Fin d → ℝ) → W)) where
  /-- The number of local degrees of freedom (dimension of `space`). -/
  dim : ℕ
  /-- The indexed family of linear functionals on `space`. -/
  dofs : Fin dim → Module.Dual ℝ space
  /-- Unisolvency: the evaluation map `p ↦ (i ↦ dofs i p)` is bijective. -/
  evalBijective : Function.Bijective (fun (p : space) (i : Fin dim) ↦ dofs i p)
  /-- The sub-entity of `cell` associated with each degree of freedom. -/
  entityOf : Fin dim → cell.Entity
  /-- Sub-entity locality: `dofs i p` depends only on the restriction of `p` to `entityOf i`. -/
  dof_local : ∀ i (p q : space), Set.EqOn p.1 q.1 (cell.entitySet (entityOf i)) →
    dofs i p = dofs i q

/-- A Ciarlet finite element `(cell, space, dual)` on a `d`-dimensional reference polytope cell
with values in a real vector space `W`. -/
structure CiarletElement (d : ℕ) (W : Type*) [AddCommGroup W] [Module ℝ W] where
  /-- The reference polytope cell. -/
  cell : PolytopeCell d
  /-- The local function space on the reference cell. -/
  space : Submodule ℝ ((Fin d → ℝ) → W)
  /-- The dual basis of local degrees of freedom with sub-entity associations. -/
  dual : CiarletDualBasis cell space

/-- A dual basis of a function space on an embedded `d`-dimensional physical cell in `ℝ^{dg}`
for a direct finite element. -/
structure DirectDualBasis {d dg : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (cell : EmbeddedPolytopeCell d dg) (space : Submodule ℝ ((Fin dg → ℝ) → W)) where
  /-- The number of local degrees of freedom. -/
  dim : ℕ
  /-- The indexed family of linear functionals on `space`. -/
  dofs : Fin dim → Module.Dual ℝ space
  /-- Unisolvency: the evaluation map `p ↦ (i ↦ dofs i p)` is bijective. -/
  evalBijective : Function.Bijective (fun (p : space) (i : Fin dim) ↦ dofs i p)
  /-- The sub-entity of `cell` associated with each degree of freedom. -/
  entityOf : Fin dim → cell.Entity
  /-- Sub-entity locality of each degree of freedom. -/
  dof_local : ∀ i (p q : space), Set.EqOn p.1 q.1 (cell.entitySet (entityOf i)) →
    dofs i p = dofs i q

/-- A direct finite element `(cell, space, dual)` defined directly on a `d`-dimensional cell
embedded in `ℝ^{dg}`. -/
structure DirectElement (d dg : ℕ) (W : Type*) [AddCommGroup W] [Module ℝ W] where
  /-- The embedded physical polytope cell. -/
  cell : EmbeddedPolytopeCell d dg
  /-- The local function space on the physical cell. -/
  space : Submodule ℝ ((Fin dg → ℝ) → W)
  /-- The dual basis of degrees of freedom with sub-entity associations. -/
  dual : DirectDualBasis cell space

section CiarletAndDirectAPI

variable {d dg : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- View a Ciarlet finite element on a reference cell as a direct finite element with `dg = d`. -/
@[expose] def CiarletElement.toDirect (E : CiarletElement d W) : DirectElement d d W where
  cell := E.cell.toEmbedded
  space := E.space
  dual :=
    { dim := E.dual.dim
      dofs := E.dual.dofs
      evalBijective := E.dual.evalBijective
      entityOf := E.dual.entityOf
      dof_local := E.dual.dof_local }

namespace DirectDualBasis

variable {cell : EmbeddedPolytopeCell d dg} {space : Submodule ℝ ((Fin dg → ℝ) → W)}
  (L : DirectDualBasis cell space)

/-- Bundled linear equivalence `space ≃ₗ[ℝ] (Fin L.dim → ℝ)` for a direct finite element. -/
@[expose] noncomputable def evalEquiv : space ≃ₗ[ℝ] (Fin L.dim → ℝ) :=
  LinearEquiv.ofBijective
    { toFun := fun p i ↦ L.dofs i p
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }
    L.evalBijective

@[simp, grind =] theorem evalEquiv_apply (p : space) (i : Fin L.dim) :
    L.evalEquiv p i = L.dofs i p := rfl

/-- The `j`-th nodal basis function `φ_j ∈ space` of a direct finite element. -/
@[expose] noncomputable def basisFun (j : Fin L.dim) : space :=
  L.evalEquiv.symm (Pi.single j 1)

theorem basisFun_def (j : Fin L.dim) :
    L.basisFun j = L.evalEquiv.symm (Pi.single j 1) := rfl

/-- Kronecker delta duality `l_i(φ_j) = δ_{ij}` for a direct finite element. -/
@[simp, grind =] theorem dofs_basisFun (i j : Fin L.dim) :
    L.dofs i (L.basisFun j) = if i = j then 1 else 0 := by
  change L.evalEquiv (L.evalEquiv.symm (Pi.single j 1)) i = _
  rw [L.evalEquiv.apply_symm_apply, Pi.single_apply]

/-- The nodal basis functions of a direct finite element form a `Module.Basis`. -/
@[expose] noncomputable def basisFunBasis : Module.Basis (Fin L.dim) ℝ space :=
  Module.Basis.ofEquivFun L.evalEquiv

@[simp, grind =] theorem basisFunBasis_apply (j : Fin L.dim) :
    L.basisFunBasis j = L.basisFun j := by
  rw [basisFunBasis, Module.Basis.coe_ofEquivFun, basisFun_def]

end DirectDualBasis

namespace CiarletDualBasis

variable {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
  (L : CiarletDualBasis cell space)

/-- The bundled linear equivalence `space ≃ₗ[ℝ] (Fin L.dim → ℝ)` given by DOF evaluation. -/
@[expose] noncomputable def evalEquiv : space ≃ₗ[ℝ] (Fin L.dim → ℝ) :=
  LinearEquiv.ofBijective
    { toFun := fun p i ↦ L.dofs i p
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }
    L.evalBijective

theorem evalEquiv_def :
    L.evalEquiv = LinearEquiv.ofBijective
      { toFun := fun p i ↦ L.dofs i p
        map_add' := fun p q ↦ by ext i; simp
        map_smul' := fun c p ↦ by ext i; simp }
      L.evalBijective := rfl

@[simp, grind =] theorem evalEquiv_apply (p : space) (i : Fin L.dim) :
    L.evalEquiv p i = L.dofs i p := rfl

@[simp] theorem dofs_evalEquiv_symm (v : Fin L.dim → ℝ) (i : Fin L.dim) :
    L.dofs i (L.evalEquiv.symm v) = v i := by
  change L.evalEquiv (L.evalEquiv.symm v) i = v i
  rw [L.evalEquiv.apply_symm_apply]

/-- The `j`-th finite element nodal basis function `φ_j ∈ space`, characterized by
`L.dofs i (L.basisFun j) = δ_{ij}`. -/
@[expose] noncomputable def basisFun (j : Fin L.dim) : space :=
  L.evalEquiv.symm (Pi.single j 1)

theorem basisFun_def (j : Fin L.dim) :
    L.basisFun j = L.evalEquiv.symm (Pi.single j 1) := rfl

/-- The Kronecker delta identity `l_i(φ_j) = δ_{ij}` for the nodal basis functions. -/
@[simp, grind =] theorem dofs_basisFun (i j : Fin L.dim) :
    L.dofs i (L.basisFun j) = if i = j then 1 else 0 := by
  rw [basisFun_def, dofs_evalEquiv_symm, Pi.single_apply]

/-- The nodal basis functions and degrees of freedom form a `FiniteElement.IsNodalDualPair`. -/
theorem isNodalDualPair_basisFun : IsNodalDualPair L.basisFun L.dofs :=
  fun i j ↦ L.dofs_basisFun i j

/-- The finite element basis functions bundled as a `Module.Basis (Fin L.dim) ℝ space`. -/
@[expose] noncomputable def basisFunBasis : Module.Basis (Fin L.dim) ℝ space :=
  Module.Basis.ofEquivFun L.evalEquiv

theorem basisFunBasis_def :
    L.basisFunBasis = Module.Basis.ofEquivFun L.evalEquiv := rfl

@[simp, grind =] theorem basisFunBasis_apply (j : Fin L.dim) :
    L.basisFunBasis j = L.basisFun j := by
  rw [basisFunBasis_def, Module.Basis.coe_ofEquivFun, basisFun_def]

@[simp, grind =] theorem basisFunBasis_repr_apply (p : space) (i : Fin L.dim) :
    L.basisFunBasis.repr p i = L.dofs i p := rfl

/-- Every function `p ∈ space` expands uniquely in the nodal basis as `p = ∑ i, l_i(p) • φ_i`. -/
theorem eq_sum_basisFun (p : space) : p = ∑ i : Fin L.dim, L.dofs i p • L.basisFun i := by
  apply L.evalEquiv.injective
  ext j
  simp only [evalEquiv_apply, map_sum, map_smul, smul_eq_mul, dofs_basisFun]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [Ne.symm hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Two shape functions in `space` that agree on `cell.refCell` are equal everywhere, because
every degree of freedom is local to a sub-entity contained in `cell.refCell`. -/
theorem eq_of_eqOn_refCell (L : CiarletDualBasis cell space) {p q : space}
    (h : Set.EqOn p.1 q.1 cell.refCell) : p = q := by
  apply L.evalEquiv.injective
  ext i
  exact L.dof_local i p q (h.mono (cell.entitySet_subset (L.entityOf i)))

/-- The degrees of freedom `L.dofs` are linearly independent in `Module.Dual ℝ space`. -/
theorem dofs_linearIndependent : LinearIndependent ℝ L.dofs := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun f : Module.Dual ℝ space ↦ f (L.basisFun j)) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    dofs_basisFun, LinearMap.zero_apply] at h
  have hsum : ∑ i : Fin L.dim, c i * (if i = j then (1 : ℝ) else 0) = c j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact hsum.symm.trans h

/-- The degrees of freedom `L.dofs` span the entire dual space `Module.Dual ℝ space`. -/
theorem span_range_dofs : Submodule.span ℝ (Set.range L.dofs) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ i : Fin L.dim, f (L.basisFun i) • L.dofs i := by
    ext p
    conv_lhs => rw [L.eq_sum_basisFun p]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hf]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The degrees of freedom bundled as a basis of `Module.Dual ℝ space`. -/
@[expose] noncomputable def dofsBasis : Module.Basis (Fin L.dim) ℝ (Module.Dual ℝ space) :=
  Module.Basis.mk L.dofs_linearIndependent L.span_range_dofs.ge

@[simp, grind =] theorem dofsBasis_apply (i : Fin L.dim) : L.dofsBasis i = L.dofs i := by
  simp [dofsBasis]

/-- The local function space `space` is finite-dimensional over `ℝ`. -/
theorem finite_space (L : CiarletDualBasis cell space) : Module.Finite ℝ space :=
  Module.Finite.of_basis L.basisFunBasis

/-- The dimension of `space` equals `L.dim`. -/
theorem finrank_space : Module.finrank ℝ space = L.dim := by
  rw [Module.finrank_eq_card_basis L.basisFunBasis, Fintype.card_fin]

/-- Any two Ciarlet dual bases of the same function space have the same number of DOFs. -/
theorem dim_eq_of_same_space (L₁ L₂ : CiarletDualBasis cell space) : L₁.dim = L₂.dim := by
  rw [← L₁.finrank_space, L₂.finrank_space]

/-- Construct a `CiarletDualBasis` from a finite-dimensional space `space` and a `Module.Basis` of
its dual space `Module.Dual ℝ space` equipped with sub-entity associations. -/
@[expose] noncomputable def ofDualBasis {n : ℕ} [Module.Finite ℝ space]
    (b : Module.Basis (Fin n) ℝ (Module.Dual ℝ space))
    (entityOf : Fin n → cell.Entity)
    (dof_local : ∀ i (p q : space), Set.EqOn p.1 q.1 (cell.entitySet (entityOf i)) →
      b i p = b i q) : CiarletDualBasis cell space where
  dim := n
  dofs := b
  evalBijective := by
    let T : space →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun p i ↦ b i p
        map_add' := fun p q ↦ by ext i; simp
        map_smul' := fun c p ↦ by ext i; simp }
    let bS := Module.finBasis ℝ space
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro p hp
      have hpT : ∀ i : Fin n, b i p = 0 := fun i ↦ congrFun (LinearMap.mem_ker.mp hp) i
      have hall : ∀ f : Module.Dual ℝ space, f p = 0 := fun f ↦ by
        rw [← b.sum_repr f, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [LinearMap.smul_apply, hpT i, smul_zero]
      exact bS.repr.injective (Finsupp.ext fun idx ↦ by
        simpa using hall (bS.coord idx))
    have hli_coord : LinearIndependent ℝ (fun idx ↦ bS.coord idx) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc idx
      have h := congrArg (fun f : Module.Dual ℝ space ↦ f (bS idx)) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single idx] at h
      · simpa using h
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ idx) hj
    have hspan_coord : ⊤ ≤ Submodule.span ℝ (Set.range fun idx ↦ bS.coord idx) := by
      intro f _
      have hf : f = ∑ idx, f (bS idx) • bS.coord idx := by
        ext p
        conv_lhs => rw [← bS.sum_repr p]
        simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
          Module.Basis.coord_apply]
        refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
      rw [hf]
      exact Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
    let bDual : Module.Basis (Fin (Module.finrank ℝ space)) ℝ (Module.Dual ℝ space) :=
      Module.Basis.mk hli_coord hspan_coord
    have hdim_eq : Module.finrank ℝ space = n := by
      have h1 := Module.finrank_eq_card_basis bDual
      have h2 := Module.finrank_eq_card_basis b
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hrange_top : LinearMap.range T = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, hdim_eq, Module.finrank_fin_fun]
    exact ⟨hinj, LinearMap.range_eq_top.mp hrange_top⟩
  entityOf := entityOf
  dof_local := dof_local

/-- Construct a `CiarletDualBasis` from an ambient unisolvent family `Submodule.IsUnisolvent` with
sub-entity locality. -/
@[expose] def ofIsUnisolvent {n : ℕ}
    {σ : Fin n → (((Fin d → ℝ) → W) →ₗ[ℝ] ℝ)}
    (huni : space.IsUnisolvent σ)
    (entityOf : Fin n → cell.Entity)
    (dof_local : ∀ i (p q : space), Set.EqOn p.1 q.1 (cell.entitySet (entityOf i)) →
      σ i p.1 = σ i q.1) : CiarletDualBasis cell space where
  dim := n
  dofs i := (σ i).comp space.subtype
  evalBijective := huni
  entityOf := entityOf
  dof_local := dof_local

/-- Conversely, ambient linear functionals restricting to `L.dofs` satisfy `Submodule.IsUnisolvent`
on `space`. -/
theorem isUnisolvent_of_restrict {σ : Fin L.dim → (((Fin d → ℝ) → W) →ₗ[ℝ] ℝ)}
    (hσ : ∀ i (p : space), σ i p.1 = L.dofs i p) :
    space.IsUnisolvent σ := by
  have heq : (space.nodalEvalMap σ : space → (Fin L.dim → ℝ)) =
      (fun (p : space) (i : Fin L.dim) ↦ L.dofs i p) := by
    ext p i
    exact hσ i p
  rw [Submodule.isUnisolvent_iff, heq]
  exact L.evalBijective

end CiarletDualBasis

end CiarletAndDirectAPI

end Papers.arxiv_2506_20188
