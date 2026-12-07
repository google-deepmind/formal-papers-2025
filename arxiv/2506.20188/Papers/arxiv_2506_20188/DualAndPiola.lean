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
# Generalized Vandermonde Matrices, Entity Dual Spans, and Piola Pushforwards

This module formalizes generalized Vandermonde (dual) matrices, sub-entity degree-of-freedom index
sets and dual-space spans, affine geometric transformations, conforming and nonconforming finite
elements, and scalar `L²` and matrix-valued Piola pushforwards from `arXiv:2506.20188` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_20188.CiarletDualBasis.dualMatrix`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.dualMatrix_mul_basisFun`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.isUnit_dualMatrix`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.basisFun_eq_dualMatrix_inv_mul`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.basisFun_eq_dualMatrix_inv_mul_expand`: generalized
  Vandermonde matrix `D_{i, j} = l_j(p_i)`, invertibility, inverse expansion of nodal basis
  functions, and ambient expansion formula `φ = (D⁻¹ C) q`.
* `Papers.arxiv_2506_20188.CiarletDualBasis.entityDofIndices`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.closureDofIndices`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.strictLowerDofIndices`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.entityDofSpan`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.closureDofSpan`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.strictLowerDofSpan`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.closureDofSpan_eq_sup`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.disjoint_entityDofSpan_strictLowerDofSpan`,
  `Papers.arxiv_2506_20188.CiarletDualBasis.strictLowerDofSpan_eq_iSup_closureDofSpan`:
  sub-entity, closure, and strict-closure DOF index sets, dual spans, direct-sum decomposition,
  and dimension formulas.
* `Papers.arxiv_2506_20188.IsAffineGeometricMap`,
  `Papers.arxiv_2506_20188.IsAffineGeometricMap.exists_affineMap`,
  `Papers.arxiv_2506_20188.isAffineGeometricMap_of_affineMap_surjective`,
  `Papers.arxiv_2506_20188.isAffineGeometricMap_of_affineEquiv`,
  `Papers.arxiv_2506_20188.IsConforming`, `Papers.arxiv_2506_20188.IsNonconforming`: affine
  geometric transformations and `V`-conforming / `V`-nonconforming basis families.
* `Papers.arxiv_2506_20188.l2PiolaPushforward`,
  `Papers.arxiv_2506_20188.l2PiolaPushforward_eq_smul_idPushforward`,
  `Papers.arxiv_2506_20188.doubleContravariantPiolaPushforward`,
  `Papers.arxiv_2506_20188.dotProduct_doubleContravariantPiolaPushforward`,
  `Papers.arxiv_2506_20188.doubleCovariantPiolaPushforward`,
  `Papers.arxiv_2506_20188.dotProduct_doubleCovariantPiolaPushforward`,
  `Papers.arxiv_2506_20188.covariantContravariantPiolaPushforward`,
  `Papers.arxiv_2506_20188.dotProduct_covariantContravariantPiolaPushforward`: scalar `L²` and
  matrix-valued `H(div div)`, `H(curl curl)`, and `H(curl div)` Piola pushforwards, functoriality,
  relationship with `FiniteElement.idPushforward`, and normal/tangential component preservation.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * Section 2 and  (generalized Vandermonde / dual matrix, lines 541–586):
    `CiarletDualBasis.dualMatrix`, `CiarletDualBasis.dualMatrix_mul_basisFun`,
    `CiarletDualBasis.isUnit_dualMatrix`, `CiarletDualBasis.basisFun_eq_dualMatrix_inv_mul`,
    `CiarletDualBasis.basisFun_eq_dualMatrix_inv_mul_expand`
  * , , and  (sub-entity and closure
    DOF index sets and dual spans): `CiarletDualBasis.entityDofIndices`,
    `CiarletDualBasis.closureDofIndices`, `CiarletDualBasis.strictLowerDofIndices`,
    `CiarletDualBasis.disjoint_entityDofIndices_strictLowerDofIndices`,
    `CiarletDualBasis.closureDofIndices_eq_union`, `CiarletDualBasis.entityDofSpan`,
    `CiarletDualBasis.closureDofSpan`, `CiarletDualBasis.strictLowerDofSpan`,
    `CiarletDualBasis.closureDofSpan_eq_sup`,
    `CiarletDualBasis.apply_basisFun_eq_zero_of_mem_strictLowerDofSpan`,
    `CiarletDualBasis.disjoint_entityDofSpan_strictLowerDofSpan`,
    `CiarletDualBasis.strictLowerDofSpan_eq_iSup_closureDofSpan`,
    `CiarletDualBasis.finrank_entityDofSpan`, `CiarletDualBasis.finrank_closureDofSpan`,
    `CiarletDualBasis.card_closureDofIndices`
  * Section 2 (affine transformation, lines 411–417): `IsAffineGeometricMap`,
    `IsAffineGeometricMap.exists_affineMap`, `isAffineGeometricMap_of_affineMap_surjective`,
    `isAffineGeometricMap_of_affineEquiv`
  * Section 2 (conforming and nonconforming elements, lines 591–595): `IsConforming`,
    `IsNonconforming`
  *  (scalar `L²` Piola pushforward, lines 642–650; matrix-valued
    Piola pushforwards and component preservation, lines 755–798): `l2PiolaPushforward`,
    `l2PiolaPushforward_eq_smul_idPushforward`, `doubleContravariantPiolaPushforward`,
    `dotProduct_doubleContravariantPiolaPushforward`, `doubleCovariantPiolaPushforward`,
    `dotProduct_doubleCovariantPiolaPushforward`, `covariantContravariantPiolaPushforward`,
    `dotProduct_covariantContravariantPiolaPushforward`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
namespace CiarletDualBasis

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
  {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}
  (L : CiarletDualBasis cell space)

/-! ### 1. Generalized Vandermonde (Dual) Matrix and Ambient Basis Expansion -/

/-- The generalized Vandermonde (dual) matrix `D` with entries `D_{i, j} = l_j(p_i)` for a basis
`p` of `space`. -/
@[expose] noncomputable def dualMatrix (p : Module.Basis (Fin L.dim) ℝ space) :
    Matrix (Fin L.dim) (Fin L.dim) ℝ :=
  Matrix.of fun i j ↦ L.dofs j (p i)

theorem dualMatrix_def (p : Module.Basis (Fin L.dim) ℝ space) :
    L.dualMatrix p = Matrix.of fun i j ↦ L.dofs j (p i) := rfl

@[simp, grind =] theorem dualMatrix_apply (p : Module.Basis (Fin L.dim) ℝ space)
    (i j : Fin L.dim) : L.dualMatrix p i j = L.dofs j (p i) := rfl

/-- The matrix-vector identity `D φ = p`: `∑ j, D_{i, j} • φ_j = p_i`. -/
theorem dualMatrix_mul_basisFun (p : Module.Basis (Fin L.dim) ℝ space) (i : Fin L.dim) :
    ∑ j : Fin L.dim, L.dualMatrix p i j • L.basisFun j = p i :=
  (L.eq_sum_basisFun (p i)).symm

/-- The generalized Vandermonde (dual) matrix `L.dualMatrix p` is invertible. -/
theorem isUnit_dualMatrix (p : Module.Basis (Fin L.dim) ℝ space) : IsUnit (L.dualMatrix p) := by
  let B : Matrix (Fin L.dim) (Fin L.dim) ℝ := Matrix.of fun i j ↦ p.repr (L.basisFun i) j
  have hmul : L.dualMatrix p * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexp : p i = ∑ k : Fin L.dim, L.dualMatrix p i k • L.basisFun k :=
      (L.dualMatrix_mul_basisFun p i).symm
    have hcoord := congrArg (p.coord j) hexp
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      map_sum, map_smul, smul_eq_mul] at hcoord
    rw [hcoord]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [B]
  have hmul' : B * L.dualMatrix p = 1 := mul_eq_one_comm.mp hmul
  exact ⟨⟨L.dualMatrix p, B, hmul, hmul'⟩, rfl⟩

/-- The nodal basis functions are computed from any basis `p` via the inverse dual matrix:
`φ_i = ∑ j, (D⁻¹)_{i, j} • p_j`. -/
theorem basisFun_eq_dualMatrix_inv_mul (p : Module.Basis (Fin L.dim) ℝ space) (i : Fin L.dim) :
    L.basisFun i = ∑ j : Fin L.dim, (L.dualMatrix p)⁻¹ i j • p j := by
  have hinv : (L.dualMatrix p)⁻¹ * L.dualMatrix p = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (L.isUnit_dualMatrix p))
  calc
    L.basisFun i = ∑ k : Fin L.dim, (1 : Matrix (Fin L.dim) (Fin L.dim) ℝ) i k • L.basisFun k := by
      simp [Matrix.one_apply]
    _ = ∑ k : Fin L.dim, ((L.dualMatrix p)⁻¹ * L.dualMatrix p) i k • L.basisFun k := by
      rw [hinv]
    _ = ∑ k : Fin L.dim, (∑ j : Fin L.dim, (L.dualMatrix p)⁻¹ i j * L.dualMatrix p j k) •
        L.basisFun k := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]
    _ = ∑ j : Fin L.dim, (L.dualMatrix p)⁻¹ i j •
        (∑ k : Fin L.dim, L.dualMatrix p j k • L.basisFun k) := by
      simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    _ = ∑ j : Fin L.dim, (L.dualMatrix p)⁻¹ i j • p j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [L.dualMatrix_mul_basisFun]

/-- Ambient expansion formula `φ = (D⁻¹ C) q`: if a basis `p` of `space` expands in an ambient
family `q : Fin m → ((Fin d → ℝ) → W)` with coefficient matrix `C`, then the nodal basis functions
expand in `q` with coefficient matrix `(L.dualMatrix p)⁻¹ * C`. -/
theorem basisFun_eq_dualMatrix_inv_mul_expand {m : ℕ}
    (p : Module.Basis (Fin L.dim) ℝ space)
    (C : Matrix (Fin L.dim) (Fin m) ℝ)
    (q : Fin m → ((Fin d → ℝ) → W))
    (hp : ∀ j : Fin L.dim, (p j : (Fin d → ℝ) → W) = ∑ k : Fin m, C j k • q k)
    (i : Fin L.dim) :
    (L.basisFun i : (Fin d → ℝ) → W) =
      ∑ k : Fin m, ((L.dualMatrix p)⁻¹ * C) i k • q k := by
  have h1 := congrArg Subtype.val (L.basisFun_eq_dualMatrix_inv_mul p i)
  rw [h1, Submodule.coe_sum]
  simp_rw [SetLike.val_smul, hp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

/-! ### 2. Entity Degree-of-Freedom Index Sets and Dual Spans -/

/-- The finite set of DOF indices associated with a sub-entity `e`. -/
@[expose] def entityDofIndices (e : cell.Entity) : Finset (Fin L.dim) :=
  Finset.univ.filter fun i ↦ L.entityOf i = e

theorem entityDofIndices_def (e : cell.Entity) :
    L.entityDofIndices e = Finset.univ.filter fun i ↦ L.entityOf i = e := rfl

@[simp, grind =] theorem mem_entityDofIndices_iff {e : cell.Entity} {i : Fin L.dim} :
    i ∈ L.entityDofIndices e ↔ L.entityOf i = e := by
  simp [entityDofIndices_def]

/-- The finite set of DOF indices associated with any sub-entity in the closure of `e`. -/
@[expose] def closureDofIndices (e : cell.Entity) : Finset (Fin L.dim) :=
  Finset.univ.filter fun i ↦ L.entityOf i ∈ cell.closureSet e

theorem closureDofIndices_def (e : cell.Entity) :
    L.closureDofIndices e = Finset.univ.filter fun i ↦ L.entityOf i ∈ cell.closureSet e := rfl

@[simp, grind =] theorem mem_closureDofIndices_iff {e : cell.Entity} {i : Fin L.dim} :
    i ∈ L.closureDofIndices e ↔ L.entityOf i ∈ cell.closureSet e := by
  simp [closureDofIndices_def]

/-- The finite set of DOF indices associated with proper sub-entities in the closure of `e`. -/
@[expose] def strictLowerDofIndices (e : cell.Entity) : Finset (Fin L.dim) :=
  Finset.univ.filter fun i ↦ L.entityOf i ∈ cell.strictClosureSet e

theorem strictLowerDofIndices_def (e : cell.Entity) :
    L.strictLowerDofIndices e =
      Finset.univ.filter fun i ↦ L.entityOf i ∈ cell.strictClosureSet e := rfl

@[simp, grind =] theorem mem_strictLowerDofIndices_iff {e : cell.Entity} {i : Fin L.dim} :
    i ∈ L.strictLowerDofIndices e ↔ L.entityOf i ∈ cell.strictClosureSet e := by
  simp [strictLowerDofIndices_def]

/-- The DOF index sets on `e` and on its strict boundary are disjoint. -/
theorem disjoint_entityDofIndices_strictLowerDofIndices (e : cell.Entity) :
    Disjoint (L.entityDofIndices e) (L.strictLowerDofIndices e) := by
  rw [Finset.disjoint_left]
  intro i hi hstrict
  rw [mem_entityDofIndices_iff] at hi
  rw [mem_strictLowerDofIndices_iff, PolytopeCell.mem_strictClosureSet_iff] at hstrict
  exact hstrict.2 hi

/-- The closure DOF indices decompose as the union of the entity indices and strict-lower
indices. -/
theorem closureDofIndices_eq_union (e : cell.Entity) :
    L.closureDofIndices e = L.entityDofIndices e ∪ L.strictLowerDofIndices e := by
  ext i
  simp only [mem_closureDofIndices_iff, Finset.mem_union, mem_entityDofIndices_iff,
    mem_strictLowerDofIndices_iff, PolytopeCell.mem_strictClosureSet_iff]
  constructor
  · intro h
    by_cases heq : L.entityOf i = e
    · exact Or.inl heq
    · exact Or.inr ⟨h, heq⟩
  · rintro (rfl | ⟨h, _⟩)
    · exact cell.mem_closureSet_self _
    · exact h

/-- The span in `Module.Dual ℝ space` of the DOFs associated with sub-entity `e`. -/
@[expose] def entityDofSpan (e : cell.Entity) : Submodule ℝ (Module.Dual ℝ space) :=
  Submodule.span ℝ (L.dofs '' (L.entityDofIndices e : Set (Fin L.dim)))

theorem entityDofSpan_def (e : cell.Entity) :
    L.entityDofSpan e = Submodule.span ℝ (L.dofs '' (L.entityDofIndices e : Set (Fin L.dim))) :=
  rfl

/-- The span in `Module.Dual ℝ space` of the DOFs associated with the closure of `e`. -/
@[expose] def closureDofSpan (e : cell.Entity) : Submodule ℝ (Module.Dual ℝ space) :=
  Submodule.span ℝ (L.dofs '' (L.closureDofIndices e : Set (Fin L.dim)))

theorem closureDofSpan_def (e : cell.Entity) :
    L.closureDofSpan e = Submodule.span ℝ (L.dofs '' (L.closureDofIndices e : Set (Fin L.dim))) :=
  rfl

/-- The span in `Module.Dual ℝ space` of the DOFs associated with proper sub-entities in the
closure of `e`. -/
@[expose] def strictLowerDofSpan (e : cell.Entity) : Submodule ℝ (Module.Dual ℝ space) :=
  Submodule.span ℝ (L.dofs '' (L.strictLowerDofIndices e : Set (Fin L.dim)))

theorem strictLowerDofSpan_def (e : cell.Entity) :
    L.strictLowerDofSpan e =
      Submodule.span ℝ (L.dofs '' (L.strictLowerDofIndices e : Set (Fin L.dim))) := rfl

/-- The closure DOF span splits as the join of the entity DOF span and the strict-lower DOF
span. -/
theorem closureDofSpan_eq_sup (e : cell.Entity) :
    L.closureDofSpan e = L.entityDofSpan e ⊔ L.strictLowerDofSpan e := by
  rw [closureDofSpan_def, entityDofSpan_def, strictLowerDofSpan_def,
    L.closureDofIndices_eq_union e, Finset.coe_union, Set.image_union, Submodule.span_union]

/-- Every functional in `L.strictLowerDofSpan e` vanishes on every basis function associated with
`e`. -/
theorem apply_basisFun_eq_zero_of_mem_strictLowerDofSpan (e : cell.Entity)
    {f : Module.Dual ℝ space} (hf : f ∈ L.strictLowerDofSpan e)
    {k : Fin L.dim} (hk : k ∈ L.entityDofIndices e) :
    f (L.basisFun k) = 0 := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨i, hi, rfl⟩
    have hne : i ≠ k := fun h ↦
      Finset.disjoint_left.mp (L.disjoint_entityDofIndices_strictLowerDofIndices e) hk (h ▸ hi)
    simp [L.dofs_basisFun, hne]
  · intro g₁ g₂ _ _ hg₁ hg₂
    simp [hg₁, hg₂]
  · intro c g _ hg
    simp [hg]

/-- The entity DOF span and the strict-lower DOF span are disjoint (their sum is direct). -/
theorem disjoint_entityDofSpan_strictLowerDofSpan (e : cell.Entity) :
    Disjoint (L.entityDofSpan e) (L.strictLowerDofSpan e) := by
  rw [Submodule.disjoint_def]
  intro f hfE hfS
  have hvanish : ∀ k : Fin L.dim, f (L.basisFun k) = 0 := by
    intro k
    by_cases hk : k ∈ L.entityDofIndices e
    · exact L.apply_basisFun_eq_zero_of_mem_strictLowerDofSpan e hfS hk
    · refine Submodule.span_induction ?_ (by simp) ?_ ?_ hfE
      · rintro _ ⟨i, hi, rfl⟩
        have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
        simp [L.dofs_basisFun, hne]
      · intro g₁ g₂ _ _ hg₁ hg₂; simp [hg₁, hg₂]
      · intro c g _ hg; simp [hg]
  ext p
  rw [L.eq_sum_basisFun p, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, hvanish k, smul_zero]

/-- The strict-lower DOF span of `e` equals the supremum of the closure DOF spans of all proper
sub-entities in the closure of `e`. -/
theorem strictLowerDofSpan_eq_iSup_closureDofSpan (e : cell.Entity) :
    L.strictLowerDofSpan e = ⨆ e' ∈ cell.strictClosureSet e, L.closureDofSpan e' := by
  apply le_antisymm
  · rw [strictLowerDofSpan_def, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : L.entityOf i ∈ cell.strictClosureSet e :=
      (L.mem_strictLowerDofIndices_iff).mp hi
    refine Submodule.mem_iSup_of_mem (L.entityOf i) ?_
    refine Submodule.mem_iSup_of_mem hi' ?_
    exact Submodule.subset_span ⟨i, (L.mem_closureDofIndices_iff).mpr
      (cell.mem_closureSet_self _), rfl⟩
  · refine iSup₂_le fun e' he' ↦ ?_
    rw [closureDofSpan_def, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : L.entityOf i ∈ cell.closureSet e' := (L.mem_closureDofIndices_iff).mp hi
    have hmem : L.entityOf i ∈ cell.closureSet e :=
      cell.closureSet_trans e e' (L.entityOf i)
        (cell.mem_strictClosureSet_iff.mp he').1 hi'
    have hne : L.entityOf i ≠ e := by
      intro heq
      have hdim_le : cell.entityDim (L.entityOf i) ≤ cell.entityDim e' := by
        by_cases h' : L.entityOf i = e'
        · rw [h']
        · exact (cell.entityDim_lt_of_mem_closureSet_ne e' (L.entityOf i) hi' h').le
      have hdim_lt : cell.entityDim e' < cell.entityDim e :=
        cell.entityDim_lt_of_mem_strictClosureSet he'
      rw [heq] at hdim_le
      omega
    exact Submodule.subset_span ⟨i, (L.mem_strictLowerDofIndices_iff).mpr
      (cell.mem_strictClosureSet_iff.mpr ⟨hmem, hne⟩), rfl⟩

/-- The dimension of `L.entityDofSpan e` equals the cardinality of `L.entityDofIndices e`. -/
theorem finrank_entityDofSpan (e : cell.Entity) :
    Module.finrank ℝ (L.entityDofSpan e) = (L.entityDofIndices e).card := by
  have hind : LinearIndependent ℝ (fun i : L.entityDofIndices e ↦ L.dofs i.1) :=
    L.dofs_linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : L.entityDofIndices e ↦ L.dofs i.1) =
      L.dofs '' (L.entityDofIndices e : Set (Fin L.dim)) := by
    ext f; simp
  rw [entityDofSpan_def, ← hrange, finrank_span_eq_card hind, Fintype.card_coe]

/-- The dimension of `L.closureDofSpan e` equals the cardinality of `L.closureDofIndices e`. -/
theorem finrank_closureDofSpan (e : cell.Entity) :
    Module.finrank ℝ (L.closureDofSpan e) = (L.closureDofIndices e).card := by
  have hind : LinearIndependent ℝ (fun i : L.closureDofIndices e ↦ L.dofs i.1) :=
    L.dofs_linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : L.closureDofIndices e ↦ L.dofs i.1) =
      L.dofs '' (L.closureDofIndices e : Set (Fin L.dim)) := by
    ext f; simp
  rw [closureDofSpan_def, ← hrange, finrank_span_eq_card hind, Fintype.card_coe]

/-- The cardinality of `L.closureDofIndices e` splits as the sum of the entity and strict-lower
DOF counts. -/
theorem card_closureDofIndices (e : cell.Entity) :
    (L.closureDofIndices e).card =
      (L.entityDofIndices e).card + (L.strictLowerDofIndices e).card := by
  rw [L.closureDofIndices_eq_union e,
    Finset.card_union_of_disjoint (L.disjoint_entityDofIndices_strictLowerDofIndices e)]

end CiarletDualBasis

/-! ### 3. Affine Geometric Maps and Conforming / Nonconforming Elements -/

section AffineAndConforming

/-- A geometric map `g : ℝ^d → ℝ^{dg}` is affine on `R ⊆ ℝ^d` if it factors on `R` as a
translation `x ↦ x + t` in `ℝ^d` followed by a linear transformation `L : ℝ^d →ₗ[ℝ] ℝ^{dg}`. -/
@[expose] def IsAffineGeometricMap {d dg : ℕ} (R : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin dg → ℝ)) : Prop :=
  ∃ (t : Fin d → ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin dg → ℝ)), ∀ x ∈ R, g x = L (x + t)

theorem isAffineGeometricMap_def {d dg : ℕ} (R : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin dg → ℝ)) :
    IsAffineGeometricMap R g =
      ∃ (t : Fin d → ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin dg → ℝ)), ∀ x ∈ R, g x = L (x + t) := rfl

/-- Every `IsAffineGeometricMap` coincides on `R` with an `AffineMap ℝ (Fin d → ℝ) (Fin dg → ℝ)`. -/
theorem IsAffineGeometricMap.exists_affineMap {d dg : ℕ} {R : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → (Fin dg → ℝ)} (hg : IsAffineGeometricMap R g) :
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] (Fin dg → ℝ), Set.EqOn g f R := by
  rcases hg with ⟨t, L, hL⟩
  refine ⟨L.toAffineMap + AffineMap.const ℝ (Fin d → ℝ) (L t), fun x hx ↦ ?_⟩
  simp [hL x hx, map_add]

/-- Conversely, any `AffineMap` whose linear part is surjective satisfies `IsAffineGeometricMap`
on every domain `R`. -/
theorem isAffineGeometricMap_of_affineMap_surjective {d dg : ℕ} (R : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) →ᵃ[ℝ] (Fin dg → ℝ)) (hsurj : Function.Surjective f.linear) :
    IsAffineGeometricMap R f := by
  rcases hsurj (f 0) with ⟨t, ht⟩
  refine ⟨t, f.linear, fun x _ ↦ ?_⟩
  have hfx : f x = f.linear x + f 0 := by
    have h := f.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using h
  rw [hfx, map_add, ht]

/-- Every `AffineEquiv` on `ℝ^d` satisfies `IsAffineGeometricMap` on every domain `R`. -/
theorem isAffineGeometricMap_of_affineEquiv {d : ℕ} (R : Set (Fin d → ℝ))
    (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : IsAffineGeometricMap R e :=
  isAffineGeometricMap_of_affineMap_surjective R e.toAffineMap e.linear.surjective

/-- A basis family `φ : ι → M` is `V`-conforming if every basis function belongs to `V`. -/
@[expose] def IsConforming {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    (V : Submodule ℝ M) (φ : ι → M) : Prop :=
  ∀ i, φ i ∈ V

theorem isConforming_def {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    (V : Submodule ℝ M) (φ : ι → M) : IsConforming V φ = ∀ i, φ i ∈ V := rfl

@[simp, grind =] theorem isConforming_iff {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    {V : Submodule ℝ M} {φ : ι → M} : IsConforming V φ ↔ ∀ i, φ i ∈ V := Iff.rfl

/-- A basis family `φ : ι → M` is `V`-nonconforming if it is not `V`-conforming. -/
@[expose] def IsNonconforming {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    (V : Submodule ℝ M) (φ : ι → M) : Prop :=
  ¬ IsConforming V φ

theorem isNonconforming_def {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    (V : Submodule ℝ M) (φ : ι → M) : IsNonconforming V φ = ¬ IsConforming V φ := rfl

@[simp, grind =] theorem isNonconforming_iff {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    {V : Submodule ℝ M} {φ : ι → M} : IsNonconforming V φ ↔ ∃ i, φ i ∉ V := by
  simp [isNonconforming_def, isConforming_iff]

end AffineAndConforming

/-! ### 4. Scalar `L²` and Matrix-Valued Piola Pushforwards -/

section PiolaPushforwards

variable {K : Type*} {d : ℕ} [Field K]

private lemma toMatrix'_linear_symm_mul (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    LinearMap.toMatrix' Φ.linear.symm.toLinearMap *
      LinearMap.toMatrix' Φ.linear.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp,
    show Φ.linear.symm.toLinearMap.comp Φ.linear.toLinearMap = LinearMap.id from
      LinearMap.ext Φ.linear.symm_apply_apply,
    LinearMap.toMatrix'_id]

/-- The **`L²` Piola pushforward** for scalar-valued functions along an affine equivalence
`Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)`: `(F^{L²} φ)(y) = (det J_Φ)⁻¹ • φ(Φ⁻¹ y)`. -/
@[expose] noncomputable def l2PiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → K) →ₗ[K] ((Fin d → K) → K) where
  toFun φ y := (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ * φ (Φ.symm y)
  map_add' φ ψ := by ext y; simp [mul_add]
  map_smul' c φ := by ext y; simp; ring

theorem l2PiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) (φ : (Fin d → K) → K) :
    l2PiolaPushforward Φ φ =
      fun y ↦ (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ * φ (Φ.symm y) := rfl

@[simp, grind =] theorem l2PiolaPushforward_apply (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (φ : (Fin d → K) → K) (y : Fin d → K) :
    l2PiolaPushforward Φ φ y =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ * φ (Φ.symm y) := rfl

/-- On an affine equivalence `Φ`, the scalar `L²` Piola pushforward equals the constant Jacobian
determinant factor `(det J_Φ)⁻¹` times the identity pushforward `FiniteElement.idPushforward`. -/
theorem l2PiolaPushforward_eq_smul_idPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (φ : (Fin d → K) → K) :
    l2PiolaPushforward Φ φ =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
        FiniteElement.idPushforward (R := K) Φ.toEquiv φ := by
  ext y
  simp [l2PiolaPushforward_apply, idPushforward_apply]

@[simp] theorem l2PiolaPushforward_refl :
    l2PiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by
  ext φ y; simp

/-- Functoriality of `l2PiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem l2PiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    l2PiolaPushforward (Φ₁.trans Φ₂) =
      (l2PiolaPushforward Φ₂).comp (l2PiolaPushforward Φ₁) := by
  ext φ y
  change (LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap)).det⁻¹ *
      φ (Φ₁.symm (Φ₂.symm y)) = _
  simp only [LinearMap.comp_apply, l2PiolaPushforward_apply]
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul, mul_inv, mul_assoc]

/-- The **double contravariant Piola pushforward** (`H(div div)`-conforming) along an affine
equivalence `Φ`: `(F^{div div} M)(y) = (det J_Φ)⁻² • (J_Φ * M(Φ⁻¹ y) * J_Φᵀ)`. -/
@[expose]
noncomputable def doubleContravariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → Matrix (Fin d) (Fin d) K) →ₗ[K]
      ((Fin d → K) → Matrix (Fin d) (Fin d) K) where
  toFun M y :=
    ((LinearMap.toMatrix' Φ.linear.toLinearMap).det ^ 2)⁻¹ •
      (LinearMap.toMatrix' Φ.linear.toLinearMap * M (Φ.symm y) *
        (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ)
  map_add' M N := by ext y i j; simp [Matrix.add_mul, mul_add]
  map_smul' c M := by ext y i j; simp; ring

theorem doubleContravariantPiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) :
    doubleContravariantPiolaPushforward Φ M = fun y ↦
      ((LinearMap.toMatrix' Φ.linear.toLinearMap).det ^ 2)⁻¹ •
        (LinearMap.toMatrix' Φ.linear.toLinearMap * M (Φ.symm y) *
          (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ) := rfl

@[simp, grind =] theorem doubleContravariantPiolaPushforward_apply
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (y : Fin d → K) :
    doubleContravariantPiolaPushforward Φ M y =
      ((LinearMap.toMatrix' Φ.linear.toLinearMap).det ^ 2)⁻¹ •
        (LinearMap.toMatrix' Φ.linear.toLinearMap * M (Φ.symm y) *
          (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ) := rfl

@[simp] theorem doubleContravariantPiolaPushforward_refl :
    doubleContravariantPiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by
  ext M y i j; simp

/-- Functoriality of `doubleContravariantPiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem doubleContravariantPiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    doubleContravariantPiolaPushforward (Φ₁.trans Φ₂) =
      (doubleContravariantPiolaPushforward Φ₂).comp
        (doubleContravariantPiolaPushforward Φ₁) := by
  ext M y i j
  change (((LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap)).det ^ 2)⁻¹ •
    (LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap) *
      M (Φ₁.symm (Φ₂.symm y)) *
      (LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap))ᵀ)) i j = _
  simp only [LinearMap.comp_apply, doubleContravariantPiolaPushforward_apply]
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul, mul_pow, mul_inv, Matrix.transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- **Normal-normal component preservation** for `doubleContravariantPiolaPushforward`: pairing
`F^{div div} M (Φ x)` against the cofactor-mapped normal `(det J_Φ) • (J_Φ⁻¹)ᵀ n` on both sides
recovers `nᵀ M(x) n`. -/
theorem dotProduct_doubleContravariantPiolaPushforward
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (x n : Fin d → K) :
    ((LinearMap.toMatrix' Φ.linear.toLinearMap).det •
        (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec n) ⬝ᵥ
      (doubleContravariantPiolaPushforward Φ M (Φ x)).mulVec
        ((LinearMap.toMatrix' Φ.linear.toLinearMap).det •
          (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec n) =
      n ⬝ᵥ (M x).mulVec n := by
  set J := LinearMap.toMatrix' Φ.linear.toLinearMap
  set Jinv := LinearMap.toMatrix' Φ.linear.symm.toLinearMap
  set n' := J.det • Jinvᵀ.mulVec n
  have hdet : J.det ≠ 0 := det_toMatrix'_linear_ne_zero Φ
  have hmulT : Jᵀ * Jinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, toMatrix'_linear_symm_mul Φ, Matrix.transpose_one]
  have hJtn' : Jᵀ.mulVec n' = J.det • n := by
    dsimp only [n']
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmulT, Matrix.one_mulVec]
  rw [doubleContravariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply]
  change n' ⬝ᵥ ((J.det ^ 2)⁻¹ • (J * M x * Jᵀ)).mulVec n' = n ⬝ᵥ (M x).mulVec n
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hJtn', Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hJtn', smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [hdet]

/-- The **double covariant Piola pushforward** (`H(curl curl)`-conforming) along an affine
equivalence `Φ`: `(F^{curl curl} M)(y) = (J_Φ⁻¹)ᵀ * M(Φ⁻¹ y) * J_Φ⁻¹`. -/
@[expose] def doubleCovariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → Matrix (Fin d) (Fin d) K) →ₗ[K]
      ((Fin d → K) → Matrix (Fin d) (Fin d) K) where
  toFun M y :=
    (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
      LinearMap.toMatrix' Φ.linear.symm.toLinearMap
  map_add' M N := by ext y i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by ext y i j; simp

theorem doubleCovariantPiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) :
    doubleCovariantPiolaPushforward Φ M = fun y ↦
      (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
        LinearMap.toMatrix' Φ.linear.symm.toLinearMap := rfl

@[simp, grind =] theorem doubleCovariantPiolaPushforward_apply
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (y : Fin d → K) :
    doubleCovariantPiolaPushforward Φ M y =
      (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
        LinearMap.toMatrix' Φ.linear.symm.toLinearMap := rfl

@[simp] theorem doubleCovariantPiolaPushforward_refl :
    doubleCovariantPiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by
  ext M y i j; simp

/-- Functoriality of `doubleCovariantPiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem doubleCovariantPiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    doubleCovariantPiolaPushforward (Φ₁.trans Φ₂) =
      (doubleCovariantPiolaPushforward Φ₂).comp
        (doubleCovariantPiolaPushforward Φ₁) := by
  ext M y i j
  change ((LinearMap.toMatrix' (Φ₁.linear.symm.toLinearMap.comp Φ₂.linear.symm.toLinearMap))ᵀ *
    M (Φ₁.symm (Φ₂.symm y)) *
    LinearMap.toMatrix' (Φ₁.linear.symm.toLinearMap.comp Φ₂.linear.symm.toLinearMap)) i j = _
  simp only [LinearMap.comp_apply, doubleCovariantPiolaPushforward_apply]
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Tangent-tangent component preservation** for `doubleCovariantPiolaPushforward`:
`(J_Φ t)ᵀ (F^{curl curl} M (Φ x)) (J_Φ t) = tᵀ M(x) t`. -/
theorem dotProduct_doubleCovariantPiolaPushforward
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (x t : Fin d → K) :
    Φ.linear t ⬝ᵥ (doubleCovariantPiolaPushforward Φ M (Φ x)).mulVec (Φ.linear t) =
      t ⬝ᵥ (M x).mulVec t := by
  set Jinv := LinearMap.toMatrix' Φ.linear.symm.toLinearMap
  have hJt : Jinv.mulVec (Φ.linear t) = t := by
    rw [LinearMap.toMatrix'_mulVec]
    exact Φ.linear.symm_apply_apply t
  rw [doubleCovariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJt,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hJt]

/-- The **covariant-contravariant Piola pushforward** (`H(curl div)`-conforming) along an affine
equivalence `Φ`: `(F^{curl div} M)(y) = (det J_Φ)⁻¹ • ((J_Φ⁻¹)ᵀ * M(Φ⁻¹ y) * J_Φᵀ)`. -/
@[expose]
noncomputable def covariantContravariantPiolaPushforward (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    ((Fin d → K) → Matrix (Fin d) (Fin d) K) →ₗ[K]
      ((Fin d → K) → Matrix (Fin d) (Fin d) K) where
  toFun M y :=
    (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
      ((LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
        (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ)
  map_add' M N := by ext y i j; simp [Matrix.add_mul, mul_add]
  map_smul' c M := by ext y i j; simp; ring

theorem covariantContravariantPiolaPushforward_def (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) :
    covariantContravariantPiolaPushforward Φ M = fun y ↦
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
        ((LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
          (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ) := rfl

@[simp, grind =] theorem covariantContravariantPiolaPushforward_apply
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (y : Fin d → K) :
    covariantContravariantPiolaPushforward Φ M y =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
        ((LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ * M (Φ.symm y) *
          (LinearMap.toMatrix' Φ.linear.toLinearMap)ᵀ) := rfl

@[simp] theorem covariantContravariantPiolaPushforward_refl :
    covariantContravariantPiolaPushforward (AffineEquiv.refl K (Fin d → K)) = LinearMap.id := by
  ext M y i j; simp

/-- Functoriality of `covariantContravariantPiolaPushforward` under composition `Φ₁.trans Φ₂`. -/
theorem covariantContravariantPiolaPushforward_trans (Φ₁ Φ₂ : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    covariantContravariantPiolaPushforward (Φ₁.trans Φ₂) =
      (covariantContravariantPiolaPushforward Φ₂).comp
        (covariantContravariantPiolaPushforward Φ₁) := by
  ext M y i j
  change ((LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap)).det⁻¹ •
    ((LinearMap.toMatrix' (Φ₁.linear.symm.toLinearMap.comp Φ₂.linear.symm.toLinearMap))ᵀ *
      M (Φ₁.symm (Φ₂.symm y)) *
      (LinearMap.toMatrix' (Φ₂.linear.toLinearMap.comp Φ₁.linear.toLinearMap))ᵀ)) i j = _
  simp only [LinearMap.comp_apply, covariantContravariantPiolaPushforward_apply]
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.det_mul, mul_inv,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- **Tangent-normal component preservation** for `covariantContravariantPiolaPushforward`:
`(J_Φ t)ᵀ (F^{curl div} M (Φ x)) ((det J_Φ) (J_Φ⁻¹)ᵀ n) = tᵀ M(x) n`. -/
theorem dotProduct_covariantContravariantPiolaPushforward
    (Φ : (Fin d → K) ≃ᵃ[K] (Fin d → K))
    (M : (Fin d → K) → Matrix (Fin d) (Fin d) K) (x t n : Fin d → K) :
    Φ.linear t ⬝ᵥ (covariantContravariantPiolaPushforward Φ M (Φ x)).mulVec
      ((LinearMap.toMatrix' Φ.linear.toLinearMap).det •
        (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec n) =
      t ⬝ᵥ (M x).mulVec n := by
  set J := LinearMap.toMatrix' Φ.linear.toLinearMap
  set Jinv := LinearMap.toMatrix' Φ.linear.symm.toLinearMap
  set n' := J.det • Jinvᵀ.mulVec n
  have hdet : J.det ≠ 0 := det_toMatrix'_linear_ne_zero Φ
  have hmulT : Jᵀ * Jinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, toMatrix'_linear_symm_mul Φ, Matrix.transpose_one]
  have hJtn' : Jᵀ.mulVec n' = J.det • n := by
    dsimp only [n']
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmulT, Matrix.one_mulVec]
  have hJt : Jinv.mulVec (Φ.linear t) = t := by
    rw [LinearMap.toMatrix'_mulVec]
    exact Φ.linear.symm_apply_apply t
  rw [covariantContravariantPiolaPushforward_apply, AffineEquiv.symm_apply_apply]
  change Φ.linear t ⬝ᵥ (J.det⁻¹ • (Jinvᵀ * M x * Jᵀ)).mulVec n' = t ⬝ᵥ (M x).mulVec n
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hJtn', Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, hJt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hdet, one_mul]

end PiolaPushforwards

end Papers.arxiv_2506_20188
