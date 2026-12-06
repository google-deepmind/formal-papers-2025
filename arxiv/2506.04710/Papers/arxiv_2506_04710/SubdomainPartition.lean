module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2506_04710.EFIE

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subdomain Partitioning and Scrambled Impedance Matrix Assembly

This module formalizes under standard Lean axioms the Rao-Wilton-Glisson (RWG) triangulated
surface mesh, edge-based subdomain partitioning, intrinsic plus/minus triangle indexing,
scrambled block-partitioned impedance matrix, and upper-triangular shared-triangle quadrature
splitting from Section II.A of Åkerstedt, Hultin, and Jonsson (arXiv:2506.04710v1):

1. **RWG surface mesh**: `RWGMesh N NT`, global Method of Moments (MoM) impedance matrix
   `RWGMesh.impedanceMatrix`, and complex symmetry `RWGMesh.impedanceMatrix_transpose`.
2. **Subdomain partitioning**: `SubdomainPartition mesh P`, global-to-subdomain translation
   equivalence `SubdomainPartition.translationEquiv`, edge count sum
   `SubdomainPartition.sum_numEdges_eq`, and subdomain triangle index sets
   `SubdomainPartition.plusTriSet`, `SubdomainPartition.minusTriSet`,
   `SubdomainPartition.triSet`, `SubdomainPartition.numTris`, `SubdomainPartition.triEquiv`, and
   `SubdomainPartition.triIdx`.
3. **Intrinsic plus/minus triangle indexing**: `SubdomainPartition.computeIntrinsicPlus`,
   `SubdomainPartition.computeIntrinsicMinus`, the intrinsic triangle index identities
   `SubdomainPartition.triIdx_computeIntrinsicPlus` and
   `SubdomainPartition.triIdx_computeIntrinsicMinus`, and the iterative search loop
   `algoPlusMinusLoop` with termination theorem `algoPlusMinusLoop_eq_computeIntrinsic`.
4. **Scrambled impedance matrix**: `SubdomainPartition.submatrixBlock`,
   `SubdomainPartition.scrambledMatrix`, reindexing identities
   `SubdomainPartition.scrambledMatrix_eq_reindex` and
   `SubdomainPartition.impedanceMatrix_eq_reindex_scrambledMatrix`, and linear system equivalence
   `SubdomainPartition.mulVec_eq_iff_scrambledMatrix_mulVec`.
5. **Shared-triangle quadrature splitting and upper-triangular assembly**: `sharedTriPairBlock`,
   `regularTriPairBlock`, disjoint-subdomain vanishing `sharedTriPairBlock_eq_zero_of_disjoint`
   and `regularTriPairBlock_eq_submatrixBlock_of_disjoint`, general block splitting
   `sharedTriPairBlock_add_regularTriPairBlock`, upper-triangular block assembly
   `assembleZPartUpper`, and equivalence `assembleZPartUpper_eq_scrambledMatrix`.
6. **Concrete non-degenerate witness**: `twoSubdomainMesh` and `twoSubdomainPart`, a 2-edge,
   3-triangle RWG mesh in `ℝ^3` partitioned into `P = 2` subdomains sharing the middle
   triangle.

## Main declarations

* `Papers.«arxiv-2506.04710».RWGMesh`, `Papers.«arxiv-2506.04710».RWGMesh.impedanceMatrix`,
  `Papers.«arxiv-2506.04710».RWGMesh.impedanceMatrix_transpose`.
* `Papers.«arxiv-2506.04710».SubdomainPartition`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.translationEquiv`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.sum_numEdges_eq`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.plusTriSet`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.minusTriSet`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.triSet`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.numTris`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.triEquiv`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.triIdx`.
* `Papers.«arxiv-2506.04710».SubdomainPartition.computeIntrinsicPlus`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.computeIntrinsicMinus`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.triIdx_computeIntrinsicPlus`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.triIdx_computeIntrinsicMinus`,
  `Papers.«arxiv-2506.04710».algoPlusMinusLoop`,
  `Papers.«arxiv-2506.04710».algoPlusMinusLoop_eq_computeIntrinsic`.
* `Papers.«arxiv-2506.04710».SubdomainPartition.submatrixBlock`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.scrambledMatrix`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.scrambledMatrix_eq_reindex`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.impedanceMatrix_eq_reindex_scrambledMatrix`,
  `Papers.«arxiv-2506.04710».SubdomainPartition.mulVec_eq_iff_scrambledMatrix_mulVec`.
* `Papers.«arxiv-2506.04710».sharedTriPairBlock`,
  `Papers.«arxiv-2506.04710».regularTriPairBlock`,
  `Papers.«arxiv-2506.04710».sharedTriPairBlock_eq_zero_of_disjoint`,
  `Papers.«arxiv-2506.04710».regularTriPairBlock_eq_submatrixBlock_of_disjoint`,
  `Papers.«arxiv-2506.04710».sharedTriPairBlock_add_regularTriPairBlock`,
  `Papers.«arxiv-2506.04710».assembleZPartUpper`,
  `Papers.«arxiv-2506.04710».assembleZPartUpper_eq_scrambledMatrix`,
  `Papers.«arxiv-2506.04710».literalAlgo2SharedEdges`,
  `Papers.«arxiv-2506.04710».literalAlgo2SharedBlock`,
  `Papers.«arxiv-2506.04710».literalAlgo2RegularBlock`,
  `Papers.«arxiv-2506.04710».literalAlgo2_missing_cross_entry`.
* `Papers.«arxiv-2506.04710».twoSubdomainMesh`, `Papers.«arxiv-2506.04710».twoSubdomainPart`.

## Source correspondence

* `main.tex` (Section II.A):
  * Lines 291–295: symmetry of the global MoM impedance matrix `Z`.
  * Lines 322–340 (`eq:edgeSubset`): disjoint covering partition of internal edges
    `E_1, ..., E_P` and subdomain triangle index sets `T_i`.
  * Lines 342–369 (`eq:scrambledMatrix`): block-partitioned matrix `Z^{\mathrm{part}}` and
    translation index `P = [E_1, ..., E_P]`.
  * Lines 381–448 (`eq:partData`, `eq:intrinsicPlusMinus`, Algorithm `algo:plusminusTriangle`):
    subdomain designated data, intrinsic plus/minus triangle maps, and iterative search loop.
  * Lines 451–506 (Algorithm `algo:partitioningAlgo`): shared-triangle vs regular-triangle
    splitting `Z_{ij} = Z'_{ij} + Z''_{ij}` and upper-triangular block assembly of
    `Z^{\mathrm{part}}`.

## Formalization notes

* In `main.tex` (`arXiv:2506.04710v1`, Section II.A), the prose at lines 370–379 specifies that
  the split `Z_{ij} = Z'_{ij} + Z''_{ij}` assigns weakly singular supporting-triangle pairs to
  `Z'_{ij}` and non-shared supporting-triangle pairs to `Z''_{ij}`. By contrast, lines 10–12 of
  Algorithm 2 (`algo:partitioningAlgo`, lines 481–488) literally partition at the edge-subset level
  `(m ∈ ℐ, n ∈ 𝒥)` and `(m ∈ [1, N_i] \ ℐ, n ∈ [1, N_j] \ 𝒥)`, which omits the off-diagonal
  cross-blocks `ℐ × ([1, N_j] \ 𝒥)` and `([1, N_i] \ ℐ) × 𝒥` whenever `∅ ⊂neq ℐ ⊂neq [1, N_i]`
  or `∅ ⊂neq 𝒥 ⊂neq [1, N_j]` (proved in `literalAlgo2_missing_cross_entry` and concretely
  witnessed by `errata_algo2_literal_complement_counterexample` in `ErrataFarFieldAndWitness`).
  `sharedTriPairBlock` and `regularTriPairBlock` follow the supporting-triangle-pair split of
  lines 370–379 so `Z'_{ij} + Z''_{ij} = Z_{ij}` holds identically for all meshes and partitions.
-/

open MeasureTheory
open scoped Matrix

public section

namespace Papers.arxiv_2506_04710

/-! ### Section 1: RWG Surface Mesh and Global MoM Impedance Matrix -/

/-- Triangulated 3D surface mesh with `N` internal RWG edges and `NT` triangles. -/
@[ext]
structure RWGMesh (N NT : ℕ) where
  /-- Indexed family of `NT` triangles forming the surface triangulation. -/
  triangles : Fin NT → Tri3
  /-- Indexed family of `N` internal RWG edge basis elements. -/
  edges : Fin N → RWGElement
  /-- Global triangle index `T_m^+` of the positive triangle of edge `m`. -/
  plusTri : Fin N → Fin NT
  /-- Global triangle index `T_m^-` of the negative triangle of edge `m`. -/
  minusTri : Fin N → Fin NT
  /-- Consistency of `(edges m).triPlus` with `triangles (plusTri m)`. -/
  triPlus_eq : ∀ m, (edges m).triPlus = triangles (plusTri m)
  /-- Consistency of `(edges m).triMinus` with `triangles (minusTri m)`. -/
  triMinus_eq : ∀ m, (edges m).triMinus = triangles (minusTri m)
  /-- Distinctness of the positive and negative triangles of every internal edge. -/
  plus_ne_minus : ∀ m, plusTri m ≠ minusTri m

/-- Global triangle index `T_m^+` (`s = true`) or `T_m^-` (`s = false`) of edge `m`. -/
@[expose]
def RWGMesh.signedTriIdx {N NT : ℕ} (mesh : RWGMesh N NT) (s : Bool) (m : Fin N) : Fin NT :=
  if s then mesh.plusTri m else mesh.minusTri m

/-- Unfolding lemma for `RWGMesh.signedTriIdx`. -/
theorem RWGMesh.signedTriIdx_def {N NT : ℕ} (mesh : RWGMesh N NT) (s : Bool) (m : Fin N) :
    mesh.signedTriIdx s m = if s then mesh.plusTri m else mesh.minusTri m :=
  rfl

@[simp]
theorem RWGMesh.signedTriIdx_true {N NT : ℕ} (mesh : RWGMesh N NT) (m : Fin N) :
    mesh.signedTriIdx true m = mesh.plusTri m :=
  rfl

@[simp]
theorem RWGMesh.signedTriIdx_false {N NT : ℕ} (mesh : RWGMesh N NT) (m : Fin N) :
    mesh.signedTriIdx false m = mesh.minusTri m :=
  rfl

/-- Supporting triangle `T_m^+` (`s = true`) or `T_m^-` (`s = false`) of edge `m`. -/
@[expose]
def RWGMesh.signedTri {N NT : ℕ} (mesh : RWGMesh N NT) (s : Bool) (m : Fin N) : Tri3 :=
  mesh.triangles (mesh.signedTriIdx s m)

/-- Unfolding lemma for `RWGMesh.signedTri`. -/
theorem RWGMesh.signedTri_def {N NT : ℕ} (mesh : RWGMesh N NT) (s : Bool) (m : Fin N) :
    mesh.signedTri s m = mesh.triangles (mesh.signedTriIdx s m) :=
  rfl

@[simp]
theorem RWGMesh.signedTri_true {N NT : ℕ} (mesh : RWGMesh N NT) (m : Fin N) :
    mesh.signedTri true m = (mesh.edges m).triPlus :=
  (mesh.triPlus_eq m).symm

@[simp]
theorem RWGMesh.signedTri_false {N NT : ℕ} (mesh : RWGMesh N NT) (m : Fin N) :
    mesh.signedTri false m = (mesh.edges m).triMinus :=
  (mesh.triMinus_eq m).symm

/-- Global EFIE Method of Moments impedance matrix `Z ∈ ℂ^{N × N}` of an RWG surface mesh. -/
@[expose]
noncomputable def RWGMesh.impedanceMatrix {N NT : ℕ} (mesh : RWGMesh N NT) (k η : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ efieImpedance k η (mesh.edges m) (mesh.edges n)

/-- Unfolding lemma for `RWGMesh.impedanceMatrix`. -/
theorem RWGMesh.impedanceMatrix_def {N NT : ℕ} (mesh : RWGMesh N NT) (k η : ℝ) :
    mesh.impedanceMatrix k η =
      Matrix.of fun m n ↦ efieImpedance k η (mesh.edges m) (mesh.edges n) :=
  rfl

/-- Entry evaluation of `RWGMesh.impedanceMatrix`. -/
@[simp]
theorem RWGMesh.impedanceMatrix_apply {N NT : ℕ} (mesh : RWGMesh N NT) (k η : ℝ)
    (m n : Fin N) :
    mesh.impedanceMatrix k η m n = efieImpedance k η (mesh.edges m) (mesh.edges n) :=
  rfl

/-- Complex symmetry of the global EFIE impedance matrix: `Zᵀ = Z`. -/
theorem RWGMesh.impedanceMatrix_transpose {N NT : ℕ} (mesh : RWGMesh N NT) (k η : ℝ) :
    (mesh.impedanceMatrix k η)ᵀ = mesh.impedanceMatrix k η := by
  ext m n
  simp only [Matrix.transpose_apply, impedanceMatrix_apply]
  exact efieImpedance_symm k η (mesh.edges n) (mesh.edges m)

/-! ### Section 2: Subdomain Partitioning and Triangle Sets -/

/-- Partition of the `N` internal RWG edges of `mesh` into `P` pairwise-disjoint covering
subdomains `E_1, ..., E_P`. -/
structure SubdomainPartition {N NT : ℕ} (mesh : RWGMesh N NT) (P : ℕ) where
  /-- Number of internal RWG edges assigned to subdomain `i`. -/
  numEdges : Fin P → ℕ
  /-- Injective embedding mapping intrinsic edge indices `Fin (numEdges i)` to global edges. -/
  edgeIdx : ∀ i : Fin P, Fin (numEdges i) ↪ Fin N
  /-- Pairwise disjointness of edge sets across distinct subdomains. -/
  edge_disjoint :
    ∀ {i j : Fin P} {a : Fin (numEdges i)} {b : Fin (numEdges j)},
      edgeIdx i a = edgeIdx j b → i = j
  /-- Covering property: every global internal edge belongs to some subdomain. -/
  edge_cover :
    ∀ m : Fin N, ∃ (i : Fin P) (a : Fin (numEdges i)), edgeIdx i a = m

private theorem sigma_eq_of_edgeIdx_eq {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) {i j : Fin P}
    {a : Fin (part.numEdges i)} {b : Fin (part.numEdges j)}
    (h : part.edgeIdx i a = part.edgeIdx j b) :
    (⟨i, a⟩ : Σ k : Fin P, Fin (part.numEdges k)) = ⟨j, b⟩ := by
  obtain rfl : i = j := part.edge_disjoint h
  obtain rfl : a = b := (part.edgeIdx i).injective h
  rfl

/-- Translation-index equivalence `P : (Σ i, Fin (numEdges i)) ≃ Fin N` mapping intrinsic
subdomain-edge pairs `(i, a)` to global edge indices `E_i(a)`. -/
@[expose]
noncomputable def SubdomainPartition.translationEquiv {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) :
    (Σ i : Fin P, Fin (part.numEdges i)) ≃ Fin N where
  toFun p := part.edgeIdx p.1 p.2
  invFun m :=
    ⟨Classical.choose (part.edge_cover m),
      Classical.choose (Classical.choose_spec (part.edge_cover m))⟩
  left_inv p := by
    rcases p with ⟨i, a⟩
    exact sigma_eq_of_edgeIdx_eq part
      (Classical.choose_spec (Classical.choose_spec (part.edge_cover (part.edgeIdx i a))))
  right_inv m := Classical.choose_spec (Classical.choose_spec (part.edge_cover m))

/-- Unfolding lemma for `SubdomainPartition.translationEquiv`. -/
theorem SubdomainPartition.translationEquiv_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) :
    part.translationEquiv =
      { toFun := fun p ↦ part.edgeIdx p.1 p.2
        invFun := fun m ↦
          ⟨Classical.choose (part.edge_cover m),
            Classical.choose (Classical.choose_spec (part.edge_cover m))⟩
        left_inv := part.translationEquiv.left_inv
        right_inv := part.translationEquiv.right_inv } :=
  rfl

/-- Evaluation of `SubdomainPartition.translationEquiv` on `(i, a)`. -/
@[simp]
theorem SubdomainPartition.translationEquiv_apply {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (p : Σ i : Fin P, Fin (part.numEdges i)) :
    part.translationEquiv p = part.edgeIdx p.1 p.2 :=
  rfl

/-- Applying `part.edgeIdx` to `part.translationEquiv.symm m` recovers `m`. -/
@[simp]
theorem SubdomainPartition.edgeIdx_translationEquiv_symm {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (m : Fin N) :
    part.edgeIdx (part.translationEquiv.symm m).1 (part.translationEquiv.symm m).2 = m :=
  part.translationEquiv.apply_symm_apply m

/-- Total number of edges across all `P` subdomains equals the global edge count `N`. -/
theorem SubdomainPartition.sum_numEdges_eq {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) :
    ∑ i : Fin P, part.numEdges i = N := by
  have hcard := Fintype.card_congr part.translationEquiv
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

/-- Global plus-triangle index set `T_i^+` of subdomain `i`. -/
@[expose]
def SubdomainPartition.plusTriSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) : Finset (Fin NT) :=
  Finset.univ.image (fun a : Fin (part.numEdges i) ↦ mesh.plusTri (part.edgeIdx i a))

/-- Unfolding lemma for `SubdomainPartition.plusTriSet`. -/
theorem SubdomainPartition.plusTriSet_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.plusTriSet i =
      Finset.univ.image (fun a : Fin (part.numEdges i) ↦ mesh.plusTri (part.edgeIdx i a)) :=
  rfl

/-- Global minus-triangle index set `T_i^-` of subdomain `i`. -/
@[expose]
def SubdomainPartition.minusTriSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) : Finset (Fin NT) :=
  Finset.univ.image (fun a : Fin (part.numEdges i) ↦ mesh.minusTri (part.edgeIdx i a))

/-- Unfolding lemma for `SubdomainPartition.minusTriSet`. -/
theorem SubdomainPartition.minusTriSet_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.minusTriSet i =
      Finset.univ.image (fun a : Fin (part.numEdges i) ↦ mesh.minusTri (part.edgeIdx i a)) :=
  rfl

/-- Global supporting-triangle index set `T_i = T_i^+ ∪ T_i^-` of subdomain `i`. -/
@[expose]
def SubdomainPartition.triSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) : Finset (Fin NT) :=
  part.plusTriSet i ∪ part.minusTriSet i

/-- Unfolding lemma for `SubdomainPartition.triSet`. -/
theorem SubdomainPartition.triSet_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.triSet i = part.plusTriSet i ∪ part.minusTriSet i :=
  rfl

/-- Number of supporting triangles `N_i^T` in subdomain `i`. -/
@[expose]
def SubdomainPartition.numTris {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) : ℕ :=
  (part.triSet i).card

/-- Unfolding lemma for `SubdomainPartition.numTris`. -/
theorem SubdomainPartition.numTris_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.numTris i = (part.triSet i).card :=
  rfl

/-- Equivalence between intrinsic triangle indices `Fin (numTris i)` and `{ t // t ∈ triSet i }`. -/
@[expose]
noncomputable def SubdomainPartition.triEquiv {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    Fin (part.numTris i) ≃ { t : Fin NT // t ∈ part.triSet i } :=
  (part.triSet i).equivFin.symm

/-- Unfolding lemma for `SubdomainPartition.triEquiv`. -/
theorem SubdomainPartition.triEquiv_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.triEquiv i = (part.triSet i).equivFin.symm :=
  rfl

/-- Embedding `T_i(ℓ) : Fin (numTris i) ↪ Fin NT` mapping intrinsic triangle indices of
subdomain `i` to global triangle indices. -/
@[expose]
noncomputable def SubdomainPartition.triIdx {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    Fin (part.numTris i) ↪ Fin NT :=
  (part.triEquiv i).toEmbedding.trans (Function.Embedding.subtype _)

/-- Unfolding lemma for `SubdomainPartition.triIdx`. -/
theorem SubdomainPartition.triIdx_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    part.triIdx i = (part.triEquiv i).toEmbedding.trans (Function.Embedding.subtype _) :=
  rfl

/-- Evaluation of `SubdomainPartition.triIdx`. -/
theorem SubdomainPartition.triIdx_apply {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (ℓ : Fin (part.numTris i)) :
    part.triIdx i ℓ = (part.triEquiv i ℓ).1 :=
  rfl

/-- Every intrinsic triangle index of subdomain `i` maps into `part.triSet i`. -/
theorem SubdomainPartition.triIdx_mem_triSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (ℓ : Fin (part.numTris i)) :
    part.triIdx i ℓ ∈ part.triSet i :=
  (part.triEquiv i ℓ).2

/-- The global plus triangle of edge `k` in subdomain `i` belongs to `part.triSet i`. -/
theorem SubdomainPartition.plusTri_mem_triSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    mesh.plusTri (part.edgeIdx i k) ∈ part.triSet i := by
  rw [part.triSet_def]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- The global minus triangle of edge `k` in subdomain `i` belongs to `part.triSet i`. -/
theorem SubdomainPartition.minusTri_mem_triSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    mesh.minusTri (part.edgeIdx i k) ∈ part.triSet i := by
  rw [part.triSet_def]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- The signed supporting triangle index of edge `k` in subdomain `i` belongs to `part.triSet i`. -/
theorem SubdomainPartition.signedTriIdx_mem_triSet {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (s : Bool) (k : Fin (part.numEdges i)) :
    mesh.signedTriIdx s (part.edgeIdx i k) ∈ part.triSet i := by
  cases s
  · exact part.minusTri_mem_triSet i k
  · exact part.plusTri_mem_triSet i k

/-! ### Section 3: Intrinsic Plus/Minus Triangle Indexing and Iterative Loop -/

/-- Intrinsic plus-triangle index `T̂_i^+(k) ∈ Fin (numTris i)` for intrinsic edge `k` of
subdomain `i`. -/
@[expose]
noncomputable def SubdomainPartition.computeIntrinsicPlus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    Fin (part.numTris i) :=
  (part.triEquiv i).symm ⟨mesh.plusTri (part.edgeIdx i k), part.plusTri_mem_triSet i k⟩

/-- Unfolding lemma for `SubdomainPartition.computeIntrinsicPlus`. -/
theorem SubdomainPartition.computeIntrinsicPlus_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    part.computeIntrinsicPlus i k =
      (part.triEquiv i).symm ⟨mesh.plusTri (part.edgeIdx i k), part.plusTri_mem_triSet i k⟩ :=
  rfl

/-- Intrinsic minus-triangle index `T̂_i^-(k) ∈ Fin (numTris i)` for intrinsic edge `k` of
subdomain `i`. -/
@[expose]
noncomputable def SubdomainPartition.computeIntrinsicMinus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    Fin (part.numTris i) :=
  (part.triEquiv i).symm ⟨mesh.minusTri (part.edgeIdx i k), part.minusTri_mem_triSet i k⟩

/-- Unfolding lemma for `SubdomainPartition.computeIntrinsicMinus`. -/
theorem SubdomainPartition.computeIntrinsicMinus_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    part.computeIntrinsicMinus i k =
      (part.triEquiv i).symm ⟨mesh.minusTri (part.edgeIdx i k), part.minusTri_mem_triSet i k⟩ :=
  rfl

/-- **Intrinsic Plus Triangle Index Identity**: composing `part.triIdx i` with
`part.computeIntrinsicPlus i k` recovers the global plus triangle
`mesh.plusTri (part.edgeIdx i k)`. -/
@[simp]
theorem SubdomainPartition.triIdx_computeIntrinsicPlus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    part.triIdx i (part.computeIntrinsicPlus i k) = mesh.plusTri (part.edgeIdx i k) := by
  rw [part.triIdx_apply, part.computeIntrinsicPlus_def, Equiv.apply_symm_apply]

/-- **Intrinsic Minus Triangle Index Identity**: composing `part.triIdx i` with
`part.computeIntrinsicMinus i k` recovers the global minus triangle
`mesh.minusTri (part.edgeIdx i k)`. -/
@[simp]
theorem SubdomainPartition.triIdx_computeIntrinsicMinus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    part.triIdx i (part.computeIntrinsicMinus i k) = mesh.minusTri (part.edgeIdx i k) := by
  rw [part.triIdx_apply, part.computeIntrinsicMinus_def, Equiv.apply_symm_apply]

/-- Distinctness of intrinsic plus and minus triangle indices for every edge in subdomain `i`. -/
theorem SubdomainPartition.computeIntrinsicPlus_ne_computeIntrinsicMinus
    {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) (k : Fin (part.numEdges i)) :
    part.computeIntrinsicPlus i k ≠ part.computeIntrinsicMinus i k := by
  intro h
  have htri := congrArg (part.triIdx i) h
  rw [part.triIdx_computeIntrinsicPlus, part.triIdx_computeIntrinsicMinus] at htri
  exact mesh.plus_ne_minus (part.edgeIdx i k) htri

/-- One step of the iterative intrinsic triangle index search loop: for subdomain triangle index
`j`, update every edge `k` whose target global triangle equals `part.triIdx i j` to `j`. -/
@[expose]
noncomputable def algoPlusMinusStep {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (acc : Fin (part.numEdges i) → Fin (part.numTris i))
    (j : Fin (part.numTris i)) : Fin (part.numEdges i) → Fin (part.numTris i) :=
  fun k ↦ if target k = part.triIdx i j then j else acc k

/-- Unfolding lemma for `algoPlusMinusStep`. -/
theorem algoPlusMinusStep_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (acc : Fin (part.numEdges i) → Fin (part.numTris i))
    (j : Fin (part.numTris i)) :
    algoPlusMinusStep part i target acc j =
      fun k ↦ if target k = part.triIdx i j then j else acc k :=
  rfl

/-- Explicit iterative loop computing intrinsic plus or minus triangle indices of subdomain `i`
by folding over `j = 0, ..., numTris i - 1`. -/
@[expose]
noncomputable def algoPlusMinusLoop {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (hmem : ∀ k : Fin (part.numEdges i), target k ∈ part.triSet i) :
    Fin (part.numEdges i) → Fin (part.numTris i) :=
  (List.finRange (part.numTris i)).foldl
    (algoPlusMinusStep part i target)
    (fun k ↦ ⟨0, Finset.card_pos.mpr ⟨target k, hmem k⟩⟩)

/-- Unfolding lemma for `algoPlusMinusLoop`. -/
theorem algoPlusMinusLoop_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (hmem : ∀ k : Fin (part.numEdges i), target k ∈ part.triSet i) :
    algoPlusMinusLoop part i target hmem =
      (List.finRange (part.numTris i)).foldl
        (algoPlusMinusStep part i target)
        (fun k ↦ ⟨0, Finset.card_pos.mpr ⟨target k, hmem k⟩⟩) :=
  rfl

private theorem foldl_algoPlusMinusStep_of_notMem {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (k : Fin (part.numEdges i)) (j₀ : Fin (part.numTris i))
    (hj₀ : part.triIdx i j₀ = target k) :
    ∀ (l : List (Fin (part.numTris i)))
      (acc : Fin (part.numEdges i) → Fin (part.numTris i)),
      j₀ ∉ l → (l.foldl (algoPlusMinusStep part i target) acc) k = acc k
  | [], _, _ => rfl
  | j :: js, acc, hnot => by
      have hj_ne : j ≠ j₀ := fun h ↦ hnot (List.mem_cons.mpr (Or.inl h.symm))
      have hjs : j₀ ∉ js := fun h ↦ hnot (List.mem_cons.mpr (Or.inr h))
      rw [List.foldl_cons, foldl_algoPlusMinusStep_of_notMem part i target k j₀ hj₀ js _ hjs,
        algoPlusMinusStep_def]
      dsimp only
      split_ifs with h
      · exact False.elim (hj_ne ((part.triIdx i).injective (hj₀.trans h)).symm)
      · rfl

private theorem foldl_algoPlusMinusStep_of_mem {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (k : Fin (part.numEdges i)) (j₀ : Fin (part.numTris i))
    (hj₀ : part.triIdx i j₀ = target k) :
    ∀ (l : List (Fin (part.numTris i)))
      (acc : Fin (part.numEdges i) → Fin (part.numTris i)),
      j₀ ∈ l → (l.foldl (algoPlusMinusStep part i target) acc) k = j₀
  | [], _, hmem => False.elim (List.not_mem_nil hmem)
  | j :: js, acc, hmem => by
      rw [List.foldl_cons]
      by_cases hjs : j₀ ∈ js
      · exact foldl_algoPlusMinusStep_of_mem part i target k j₀ hj₀ js _ hjs
      · obtain rfl : j₀ = j := (List.mem_cons.mp hmem).resolve_right hjs
        rw [foldl_algoPlusMinusStep_of_notMem part i target k j₀ hj₀ js _ hjs,
          algoPlusMinusStep_def]
        dsimp only
        split_ifs with h
        · rfl
        · exact False.elim (h hj₀.symm)

/-- General termination identity for `algoPlusMinusLoop` on any target triangle map into
`part.triSet i`. -/
theorem algoPlusMinusLoop_eq {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P)
    (target : Fin (part.numEdges i) → Fin NT)
    (hmem : ∀ k : Fin (part.numEdges i), target k ∈ part.triSet i)
    (k : Fin (part.numEdges i)) :
    algoPlusMinusLoop part i target hmem k = (part.triEquiv i).symm ⟨target k, hmem k⟩ := by
  let j₀ : Fin (part.numTris i) := (part.triEquiv i).symm ⟨target k, hmem k⟩
  have hj₀ : part.triIdx i j₀ = target k := by
    rw [part.triIdx_apply, Equiv.apply_symm_apply]
  exact foldl_algoPlusMinusStep_of_mem part i target k j₀ hj₀
    (List.finRange (part.numTris i)) _ (List.mem_finRange j₀)

/-- `algoPlusMinusLoop` on global plus triangles equals `part.computeIntrinsicPlus i`. -/
theorem algoPlusMinusLoop_eq_computeIntrinsicPlus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    algoPlusMinusLoop part i (fun k ↦ mesh.plusTri (part.edgeIdx i k))
      (part.plusTri_mem_triSet i) = part.computeIntrinsicPlus i := by
  ext k
  exact congrArg Fin.val (algoPlusMinusLoop_eq part i _ (part.plusTri_mem_triSet i) k)

/-- `algoPlusMinusLoop` on global minus triangles equals `part.computeIntrinsicMinus i`. -/
theorem algoPlusMinusLoop_eq_computeIntrinsicMinus {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    algoPlusMinusLoop part i (fun k ↦ mesh.minusTri (part.edgeIdx i k))
      (part.minusTri_mem_triSet i) = part.computeIntrinsicMinus i := by
  ext k
  exact congrArg Fin.val (algoPlusMinusLoop_eq part i _ (part.minusTri_mem_triSet i) k)

/-- **Termination of the Intrinsic Triangle Index Loop**: the iterative loop `algoPlusMinusLoop`
terminates with the exact intrinsic plus and minus triangle maps `computeIntrinsicPlus` and
`computeIntrinsicMinus`. -/
theorem algoPlusMinusLoop_eq_computeIntrinsic {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i : Fin P) :
    algoPlusMinusLoop part i (fun k ↦ mesh.plusTri (part.edgeIdx i k))
        (part.plusTri_mem_triSet i) = part.computeIntrinsicPlus i ∧
      algoPlusMinusLoop part i (fun k ↦ mesh.minusTri (part.edgeIdx i k))
        (part.minusTri_mem_triSet i) = part.computeIntrinsicMinus i :=
  ⟨algoPlusMinusLoop_eq_computeIntrinsicPlus part i,
    algoPlusMinusLoop_eq_computeIntrinsicMinus part i⟩

/-! ### Section 4: Scrambled / Partitioned Impedance Matrix -/

/-- Inter-subdomain impedance submatrix `Z_{ij} ∈ ℂ^{N_i × N_j}` extracted from `Z` along
subdomain edge index sets `E_i` and `E_j`. -/
@[expose]
noncomputable def SubdomainPartition.submatrixBlock {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  Z.submatrix (part.edgeIdx i) (part.edgeIdx j)

/-- Unfolding lemma for `SubdomainPartition.submatrixBlock`. -/
theorem SubdomainPartition.submatrixBlock_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) (i j : Fin P) :
    part.submatrixBlock Z i j = Z.submatrix (part.edgeIdx i) (part.edgeIdx j) :=
  rfl

/-- Entry evaluation of `SubdomainPartition.submatrixBlock`. -/
@[simp]
theorem SubdomainPartition.submatrixBlock_apply {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) (i j : Fin P)
    (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)) :
    part.submatrixBlock Z i j a b = Z (part.edgeIdx i a) (part.edgeIdx j b) :=
  rfl

/-- Block-partitioned (scrambled) impedance matrix `Z^{\mathrm{part}}` indexed by subdomain-edge
pairs `(i, a) : Σ i, Fin (numEdges i)`. -/
@[expose]
noncomputable def SubdomainPartition.scrambledMatrix {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) :
    Matrix (Σ i : Fin P, Fin (part.numEdges i)) (Σ i : Fin P, Fin (part.numEdges i)) ℂ :=
  Matrix.of fun p q ↦ part.submatrixBlock Z p.1 q.1 p.2 q.2

/-- Unfolding lemma for `SubdomainPartition.scrambledMatrix`. -/
theorem SubdomainPartition.scrambledMatrix_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) :
    part.scrambledMatrix Z =
      Matrix.of fun p q ↦ part.submatrixBlock Z p.1 q.1 p.2 q.2 :=
  rfl

/-- Entry evaluation of `SubdomainPartition.scrambledMatrix`. -/
@[simp]
theorem SubdomainPartition.scrambledMatrix_apply {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P)
    (p q : Σ i : Fin P, Fin (part.numEdges i)) :
    part.scrambledMatrix Z p q = Z (part.edgeIdx p.1 p.2) (part.edgeIdx q.1 q.2) :=
  rfl

/-- `Z^{\mathrm{part}}` equals the reindexing of `Z` by `part.translationEquiv.symm`. -/
theorem SubdomainPartition.scrambledMatrix_eq_reindex {N NT P : ℕ} {mesh : RWGMesh N NT}
    (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) :
    part.scrambledMatrix Z =
      Z.reindex part.translationEquiv.symm part.translationEquiv.symm := by
  ext p q
  exact part.scrambledMatrix_apply Z p q

/-- Global impedance matrix `Z` recovered by reindexing `Z^{\mathrm{part}}` by
`part.translationEquiv`: `Z_{P(m), P(n)} = Z^{\mathrm{part}}_{mn}`. -/
theorem SubdomainPartition.impedanceMatrix_eq_reindex_scrambledMatrix {N NT P : ℕ}
    {mesh : RWGMesh N NT} (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P) :
    Z = (part.scrambledMatrix Z).reindex part.translationEquiv part.translationEquiv := by
  ext m n
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, part.scrambledMatrix_apply]
  simp

/-- Equivalence of the global MoM linear system `Z *ᵥ I = V` and the subdomain-partitioned
system `Z^{\mathrm{part}} *ᵥ (I ∘ P) = V ∘ P`. -/
theorem SubdomainPartition.mulVec_eq_iff_scrambledMatrix_mulVec {N NT P : ℕ}
    {mesh : RWGMesh N NT} (Z : Matrix (Fin N) (Fin N) ℂ) (part : SubdomainPartition mesh P)
    (I V : Fin N → ℂ) :
    Z *ᵥ I = V ↔
      part.scrambledMatrix Z *ᵥ (I ∘ part.translationEquiv) = V ∘ part.translationEquiv := by
  constructor
  · intro h
    ext p
    have hp : (Z *ᵥ I) (part.translationEquiv p) = V (part.translationEquiv p) :=
      congrFun h (part.translationEquiv p)
    have hsum :
        (∑ q : Σ i : Fin P, Fin (part.numEdges i),
          (part.scrambledMatrix Z) p q * (I ∘ part.translationEquiv) q) =
        (∑ n : Fin N, Z (part.translationEquiv p) n * I n) :=
      Fintype.sum_equiv part.translationEquiv
        (fun q ↦ (part.scrambledMatrix Z) p q * (I ∘ part.translationEquiv) q)
        (fun n ↦ Z (part.translationEquiv p) n * I n)
        (fun q ↦ by simp)
    change (∑ q : Σ i : Fin P, Fin (part.numEdges i),
      (part.scrambledMatrix Z) p q * (I ∘ part.translationEquiv) q) = V (part.translationEquiv p)
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using hp
  · intro h
    ext m
    have hm := congrFun h (part.translationEquiv.symm m)
    have hsum :
        (∑ q : Σ i : Fin P, Fin (part.numEdges i),
          (part.scrambledMatrix Z) (part.translationEquiv.symm m) q *
            (I ∘ part.translationEquiv) q) =
        (∑ n : Fin N, Z m n * I n) :=
      Fintype.sum_equiv part.translationEquiv
        (fun q ↦ (part.scrambledMatrix Z) (part.translationEquiv.symm m) q *
          (I ∘ part.translationEquiv) q)
        (fun n ↦ Z m n * I n)
        (fun q ↦ by simp)
    change (∑ n : Fin N, Z m n * I n) = V m
    rw [← hsum]
    simpa [Matrix.mulVec, dotProduct] using hm

export SubdomainPartition
  (submatrixBlock submatrixBlock_def submatrixBlock_apply
   scrambledMatrix scrambledMatrix_def scrambledMatrix_apply
   scrambledMatrix_eq_reindex impedanceMatrix_eq_reindex_scrambledMatrix
   mulVec_eq_iff_scrambledMatrix_mulVec)

/-! ### Section 5: Shared-Triangle Quadrature Splitting and Upper-Triangular Assembly -/

/-- Shared-triangle contribution `Z'_{ij}` to the inter-subdomain impedance block `(i, j)`,
summing over all sign pairs `(s, t) ∈ {+, -}²` whose global supporting triangles coincide. -/
@[expose]
noncomputable def sharedTriPairBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  Matrix.of fun a b ↦
    ∑ s : Bool, ∑ t : Bool,
      if mesh.signedTriIdx s (part.edgeIdx i a) = mesh.signedTriIdx t (part.edgeIdx j b) then
        triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
          (mesh.signedTri s (part.edgeIdx i a)).closedInterior
          (mesh.signedTri t (part.edgeIdx j b)).closedInterior
      else 0

/-- Unfolding lemma for `sharedTriPairBlock`. -/
theorem sharedTriPairBlock_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    sharedTriPairBlock mesh part k η i j =
      Matrix.of fun a b ↦
        ∑ s : Bool, ∑ t : Bool,
          if mesh.signedTriIdx s (part.edgeIdx i a) = mesh.signedTriIdx t (part.edgeIdx j b) then
            triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
              (mesh.signedTri s (part.edgeIdx i a)).closedInterior
              (mesh.signedTri t (part.edgeIdx j b)).closedInterior
          else 0 :=
  rfl

/-- Entry evaluation of `sharedTriPairBlock`. -/
@[simp]
theorem sharedTriPairBlock_apply {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)) :
    sharedTriPairBlock mesh part k η i j a b =
      ∑ s : Bool, ∑ t : Bool,
        if mesh.signedTriIdx s (part.edgeIdx i a) = mesh.signedTriIdx t (part.edgeIdx j b) then
          triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
            (mesh.signedTri s (part.edgeIdx i a)).closedInterior
            (mesh.signedTri t (part.edgeIdx j b)).closedInterior
        else 0 :=
  rfl

/-- Regular (non-shared) triangle-pair contribution `Z''_{ij}` to the inter-subdomain impedance
block `(i, j)`, summing over all sign pairs `(s, t) ∈ {+, -}²` whose global supporting
triangles differ. -/
@[expose]
noncomputable def regularTriPairBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  Matrix.of fun a b ↦
    ∑ s : Bool, ∑ t : Bool,
      if mesh.signedTriIdx s (part.edgeIdx i a) ≠ mesh.signedTriIdx t (part.edgeIdx j b) then
        triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
          (mesh.signedTri s (part.edgeIdx i a)).closedInterior
          (mesh.signedTri t (part.edgeIdx j b)).closedInterior
      else 0

/-- Unfolding lemma for `regularTriPairBlock`. -/
theorem regularTriPairBlock_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    regularTriPairBlock mesh part k η i j =
      Matrix.of fun a b ↦
        ∑ s : Bool, ∑ t : Bool,
          if mesh.signedTriIdx s (part.edgeIdx i a) ≠ mesh.signedTriIdx t (part.edgeIdx j b) then
            triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
              (mesh.signedTri s (part.edgeIdx i a)).closedInterior
              (mesh.signedTri t (part.edgeIdx j b)).closedInterior
          else 0 :=
  rfl

/-- Entry evaluation of `regularTriPairBlock`. -/
@[simp]
theorem regularTriPairBlock_apply {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)) :
    regularTriPairBlock mesh part k η i j a b =
      ∑ s : Bool, ∑ t : Bool,
        if mesh.signedTriIdx s (part.edgeIdx i a) ≠ mesh.signedTriIdx t (part.edgeIdx j b) then
          triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
            (mesh.signedTri s (part.edgeIdx i a)).closedInterior
            (mesh.signedTri t (part.edgeIdx j b)).closedInterior
        else 0 :=
  rfl

/-- When subdomains `i` and `j` share no triangles (`Disjoint (part.triSet i) (part.triSet j)`),
the shared-triangle block `Z'_{ij}` vanishes identically. -/
theorem sharedTriPairBlock_eq_zero_of_disjoint {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (hdisj : Disjoint (part.triSet i) (part.triSet j)) :
    sharedTriPairBlock mesh part k η i j = 0 := by
  ext a b
  simp only [sharedTriPairBlock_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  have hne : mesh.signedTriIdx s (part.edgeIdx i a) ≠ mesh.signedTriIdx t (part.edgeIdx j b) :=
    fun h ↦ Finset.disjoint_left.mp hdisj
      (part.signedTriIdx_mem_triSet i s a) (h ▸ part.signedTriIdx_mem_triSet j t b)
  split_ifs with h
  · exact False.elim (hne h)
  · rfl

/-- **Shared/Regular Quadrature Splitting (`Z_{ij} = Z'_{ij} + Z''_{ij}`)**: the sum of
`sharedTriPairBlock` and `regularTriPairBlock` equals
`part.submatrixBlock (mesh.impedanceMatrix k η) i j` unconditionally. -/
theorem sharedTriPairBlock_add_regularTriPairBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    sharedTriPairBlock mesh part k η i j + regularTriPairBlock mesh part k η i j =
      part.submatrixBlock (mesh.impedanceMatrix k η) i j := by
  ext a b
  simp only [Matrix.add_apply, sharedTriPairBlock_apply, regularTriPairBlock_apply,
    SubdomainPartition.submatrixBlock_apply, RWGMesh.impedanceMatrix_apply]
  rw [← Finset.sum_add_distrib]
  have hsplit :
      (∑ s : Bool,
        ((∑ t : Bool,
          if mesh.signedTriIdx s (part.edgeIdx i a) = mesh.signedTriIdx t (part.edgeIdx j b) then
            triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
              (mesh.signedTri s (part.edgeIdx i a)).closedInterior
              (mesh.signedTri t (part.edgeIdx j b)).closedInterior
          else 0) +
        (∑ t : Bool,
          if mesh.signedTriIdx s (part.edgeIdx i a) ≠ mesh.signedTriIdx t (part.edgeIdx j b) then
            triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
              (mesh.signedTri s (part.edgeIdx i a)).closedInterior
              (mesh.signedTri t (part.edgeIdx j b)).closedInterior
          else 0))) =
      ∑ s : Bool, ∑ t : Bool,
        triPairImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
          (mesh.signedTri s (part.edgeIdx i a)).closedInterior
          (mesh.signedTri t (part.edgeIdx j b)).closedInterior := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h :
        mesh.signedTriIdx s (part.edgeIdx i a) = mesh.signedTriIdx t (part.edgeIdx j b) <;>
      simp [h]
  rw [hsplit, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [RWGMesh.signedTri_true, RWGMesh.signedTri_false]
  rw [efieImpedance_eq_sum_triPairs k η
    (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))]
  ring

/-- When subdomains `i` and `j` share no triangles (`Disjoint (part.triSet i) (part.triSet j)`),
`regularTriPairBlock` equals `part.submatrixBlock (mesh.impedanceMatrix k η) i j`. -/
theorem regularTriPairBlock_eq_submatrixBlock_of_disjoint {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (hdisj : Disjoint (part.triSet i) (part.triSet j)) :
    regularTriPairBlock mesh part k η i j =
      part.submatrixBlock (mesh.impedanceMatrix k η) i j := by
  rw [← zero_add (regularTriPairBlock mesh part k η i j),
    ← sharedTriPairBlock_eq_zero_of_disjoint mesh part k η i j hdisj,
    sharedTriPairBlock_add_regularTriPairBlock mesh part k η i j]

/-- When subdomains `i` and `j` share no triangles and edge supports are pairwise disjoint,
`regularTriPairBlock` equals `part.submatrixBlock (mesh.impedanceMatrix k η) i j`. -/
theorem regularTriPairBlock_eq_submatrixBlock_of_disjoint_support {N NT P : ℕ}
    (mesh : RWGMesh N NT) (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (hdisj : Disjoint (part.triSet i) (part.triSet j))
    (_hsupp : ∀ (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)),
      Disjoint (mesh.edges (part.edgeIdx i a)).support
        (mesh.edges (part.edgeIdx j b)).support) :
    regularTriPairBlock mesh part k η i j =
      part.submatrixBlock (mesh.impedanceMatrix k η) i j :=
  regularTriPairBlock_eq_submatrixBlock_of_disjoint mesh part k η i j hdisj

/-- Upper-triangular block evaluation `Z_{ij}` using `submatrixBlock` directly when
`Disjoint (part.triSet i) (part.triSet j)` and `Z'_{ij} + Z''_{ij}` otherwise. -/
@[expose]
noncomputable def upperSubmatrixBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  if Disjoint (part.triSet i) (part.triSet j) then
    part.submatrixBlock (mesh.impedanceMatrix k η) i j
  else
    sharedTriPairBlock mesh part k η i j + regularTriPairBlock mesh part k η i j

/-- Unfolding lemma for `upperSubmatrixBlock`. -/
theorem upperSubmatrixBlock_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    upperSubmatrixBlock mesh part k η i j =
      if Disjoint (part.triSet i) (part.triSet j) then
        part.submatrixBlock (mesh.impedanceMatrix k η) i j
      else
        sharedTriPairBlock mesh part k η i j + regularTriPairBlock mesh part k η i j :=
  rfl

/-- `upperSubmatrixBlock` equals `part.submatrixBlock (mesh.impedanceMatrix k η) i j`
unconditionally. -/
theorem upperSubmatrixBlock_eq_submatrixBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    upperSubmatrixBlock mesh part k η i j =
      part.submatrixBlock (mesh.impedanceMatrix k η) i j := by
  rw [upperSubmatrixBlock_def]
  split_ifs
  · rfl
  · exact sharedTriPairBlock_add_regularTriPairBlock mesh part k η i j

/-- Upper-triangular partitioned impedance matrix assembly: computes `Z_{ij}` only for
`(i : ℕ) ≤ (j : ℕ)` (splitting shared and regular triangle contributions when
`¬ Disjoint (part.triSet i) (part.triSet j)`) and fills `Z_{ji} = Z_{ij}ᵀ` for `j < i`. -/
@[expose]
noncomputable def assembleZPartUpper {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) :
    Matrix (Σ i, Fin (part.numEdges i)) (Σ i, Fin (part.numEdges i)) ℂ :=
  Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
    if (r : ℕ) ≤ (c : ℕ) then
      upperSubmatrixBlock mesh part k η r c a b
    else
      upperSubmatrixBlock mesh part k η c r b a

/-- Unfolding lemma for `assembleZPartUpper`. -/
theorem assembleZPartUpper_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) :
    assembleZPartUpper mesh part k η =
      Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
        if (r : ℕ) ≤ (c : ℕ) then
          upperSubmatrixBlock mesh part k η r c a b
        else
          upperSubmatrixBlock mesh part k η c r b a :=
  rfl

/-- Entry evaluation of `assembleZPartUpper`. -/
@[simp]
theorem assembleZPartUpper_apply {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ)
    (r : Fin P) (a : Fin (part.numEdges r)) (c : Fin P) (b : Fin (part.numEdges c)) :
    assembleZPartUpper mesh part k η ⟨r, a⟩ ⟨c, b⟩ =
      if (r : ℕ) ≤ (c : ℕ) then
        upperSubmatrixBlock mesh part k η r c a b
      else
        upperSubmatrixBlock mesh part k η c r b a :=
  rfl

/-- Upper-triangular block evaluation of `assembleZPartUpper` when `(r : ℕ) ≤ (c : ℕ)`. -/
theorem assembleZPartUpper_of_le {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ)
    {r c : Fin P} (h : (r : ℕ) ≤ (c : ℕ))
    (a : Fin (part.numEdges r)) (b : Fin (part.numEdges c)) :
    assembleZPartUpper mesh part k η ⟨r, a⟩ ⟨c, b⟩ =
      upperSubmatrixBlock mesh part k η r c a b := by
  rw [assembleZPartUpper_apply mesh part]
  simp [h]

/-- Lower-triangular transpose fill of `assembleZPartUpper` when `(c : ℕ) < (r : ℕ)`. -/
theorem assembleZPartUpper_of_lt {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ)
    {r c : Fin P} (h : (c : ℕ) < (r : ℕ))
    (a : Fin (part.numEdges r)) (b : Fin (part.numEdges c)) :
    assembleZPartUpper mesh part k η ⟨r, a⟩ ⟨c, b⟩ =
      (upperSubmatrixBlock mesh part k η c r)ᵀ a b := by
  have hnot : ¬ ((r : ℕ) ≤ (c : ℕ)) := Nat.not_le_of_gt h
  rw [assembleZPartUpper_apply mesh part]
  simp [hnot]

/-- **Correctness of Upper-Triangular Partitioned Assembly**: `assembleZPartUpper mesh part k η`
equals `part.scrambledMatrix (mesh.impedanceMatrix k η)` unconditionally. -/
theorem assembleZPartUpper_eq_scrambledMatrix {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) :
    assembleZPartUpper mesh part k η =
      part.scrambledMatrix (mesh.impedanceMatrix k η) := by
  ext ⟨r, a⟩ ⟨c, b⟩
  simp only [assembleZPartUpper_apply, SubdomainPartition.scrambledMatrix_apply,
    RWGMesh.impedanceMatrix_apply]
  split_ifs
  · rw [upperSubmatrixBlock_eq_submatrixBlock mesh part k η r c]
    rfl
  · rw [upperSubmatrixBlock_eq_submatrixBlock mesh part k η c r]
    simp only [SubdomainPartition.submatrixBlock_apply, RWGMesh.impedanceMatrix_apply]
    exact efieImpedance_symm k η
      (mesh.edges (part.edgeIdx c b)) (mesh.edges (part.edgeIdx r a))

/-- Intrinsic edge indices `ℐ` in subdomain `i` whose positive or negative triangle lies in the
shared triangle set `part.triSet i ∩ part.triSet j` (Algorithm 2, line 9 of
`algo:partitioningAlgo`). -/
@[expose]
def literalAlgo2SharedEdges {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i j : Fin P) : Finset (Fin (part.numEdges i)) :=
  Finset.univ.filter fun a ↦
    mesh.plusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j ∨
      mesh.minusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j

/-- Unfolding lemma for `literalAlgo2SharedEdges`. -/
theorem literalAlgo2SharedEdges_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i j : Fin P) :
    literalAlgo2SharedEdges part i j =
      Finset.univ.filter fun a ↦
        mesh.plusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j ∨
          mesh.minusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j :=
  rfl

/-- Membership characterization for `literalAlgo2SharedEdges`. -/
theorem mem_literalAlgo2SharedEdges {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (i j : Fin P) (a : Fin (part.numEdges i)) :
    a ∈ literalAlgo2SharedEdges part i j ↔
      mesh.plusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j ∨
        mesh.minusTri (part.edgeIdx i a) ∈ part.triSet i ∩ part.triSet j := by
  simp [literalAlgo2SharedEdges_def part]

/-- Literal edge-level shared block `Z'_{ij}` from Algorithm 2 line 10 (`m ∈ ℐ, n ∈ 𝒥`). -/
@[expose]
noncomputable def literalAlgo2SharedBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  Matrix.of fun a b ↦
    if a ∈ literalAlgo2SharedEdges part i j ∧ b ∈ literalAlgo2SharedEdges part j i then
      efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
    else 0

/-- Unfolding lemma for `literalAlgo2SharedBlock`. -/
theorem literalAlgo2SharedBlock_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    literalAlgo2SharedBlock mesh part k η i j =
      Matrix.of fun a b ↦
        if a ∈ literalAlgo2SharedEdges part i j ∧ b ∈ literalAlgo2SharedEdges part j i then
          efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
        else 0 :=
  rfl

/-- Entry evaluation of `literalAlgo2SharedBlock`. -/
@[simp]
theorem literalAlgo2SharedBlock_apply {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)) :
    literalAlgo2SharedBlock mesh part k η i j a b =
      if a ∈ literalAlgo2SharedEdges part i j ∧ b ∈ literalAlgo2SharedEdges part j i then
        efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
      else 0 :=
  rfl

/-- Literal edge-complement regular block `Z''_{ij}` from Algorithm 2 line 11
(`m ∈ [1, N_i] \ ℐ, n ∈ [1, N_j] \ 𝒥`). -/
@[expose]
noncomputable def literalAlgo2RegularBlock {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    Matrix (Fin (part.numEdges i)) (Fin (part.numEdges j)) ℂ :=
  Matrix.of fun a b ↦
    if a ∉ literalAlgo2SharedEdges part i j ∧ b ∉ literalAlgo2SharedEdges part j i then
      efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
    else 0

/-- Unfolding lemma for `literalAlgo2RegularBlock`. -/
theorem literalAlgo2RegularBlock_def {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P) :
    literalAlgo2RegularBlock mesh part k η i j =
      Matrix.of fun a b ↦
        if a ∉ literalAlgo2SharedEdges part i j ∧ b ∉ literalAlgo2SharedEdges part j i then
          efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
        else 0 :=
  rfl

/-- Entry evaluation of `literalAlgo2RegularBlock`. -/
@[simp]
theorem literalAlgo2RegularBlock_apply {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    (a : Fin (part.numEdges i)) (b : Fin (part.numEdges j)) :
    literalAlgo2RegularBlock mesh part k η i j a b =
      if a ∉ literalAlgo2SharedEdges part i j ∧ b ∉ literalAlgo2SharedEdges part j i then
        efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b))
      else 0 :=
  rfl

/-- **Algorithm 2 Literal-Complement Cross-Term Omission**: whenever `a ∉ ℐ` and `b ∈ 𝒥` (or
conversely `a ∈ ℐ` and `b ∉ 𝒥`), the literal edge-complement sum
`literalAlgo2SharedBlock + literalAlgo2RegularBlock` vanishes at `(a, b)` even though
`submatrixBlock` has entry `efieImpedance k η (mesh.edges (part.edgeIdx i a))
(mesh.edges (part.edgeIdx j b))`. -/
theorem literalAlgo2_missing_cross_entry {N NT P : ℕ} (mesh : RWGMesh N NT)
    (part : SubdomainPartition mesh P) (k η : ℝ) (i j : Fin P)
    {a : Fin (part.numEdges i)} {b : Fin (part.numEdges j)}
    (hcross :
      (a ∉ literalAlgo2SharedEdges part i j ∧ b ∈ literalAlgo2SharedEdges part j i) ∨
        (a ∈ literalAlgo2SharedEdges part i j ∧ b ∉ literalAlgo2SharedEdges part j i)) :
    (literalAlgo2SharedBlock mesh part k η i j + literalAlgo2RegularBlock mesh part k η i j) a b =
        0 ∧
      (efieImpedance k η (mesh.edges (part.edgeIdx i a)) (mesh.edges (part.edgeIdx j b)) ≠ 0 →
        literalAlgo2SharedBlock mesh part k η i j + literalAlgo2RegularBlock mesh part k η i j ≠
          part.submatrixBlock (mesh.impedanceMatrix k η) i j) := by
  have hzero :
      (literalAlgo2SharedBlock mesh part k η i j + literalAlgo2RegularBlock mesh part k η i j)
        a b = 0 := by
    simp only [Matrix.add_apply, literalAlgo2SharedBlock_apply, literalAlgo2RegularBlock_apply]
    rcases hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  refine ⟨hzero, fun hne hEq ↦ hne ?_⟩
  have h := congrArg (fun M ↦ M a b) hEq
  rw [hzero] at h
  exact h.symm

end Papers.arxiv_2506_04710

end

/-! ### Section 6: Concrete Non-Degenerate Witness -/

public section

namespace Papers.arxiv_2506_04710

private theorem witness_affineIndependent_of_coords {p0 p1 p2 : Point3}
    (c1 c2 : Fin 3)
    (h01_c1 : (p1 -ᵥ p0) c1 ≠ 0) (h01_c2 : (p1 -ᵥ p0) c2 = 0)
    (h02_c2 : (p2 -ᵥ p0) c2 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  have h1 := congrArg (· c1) hg
  have h2 := congrArg (· c2) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h1 h2
  rw [h01_c2, mul_zero, zero_add] at h2
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h2).resolve_right h02_c2
  rw [hg2, zero_mul, add_zero] at h1
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h01_c1
  fin_cases i
  · exact hg1
  · exact hg2

private theorem witness_inter_measure_zero (tp tm : Tri3) (c : Fin 3)
    (htp0_c : (tp.points 0) c ≤ 0)
    (htp1_c : (tp.points 1) c = 0)
    (htp2_c : (tp.points 2) c = 0)
    (htm0_c : 0 < (tm.points 0) c)
    (htm1_c : (tm.points 1) c = 0)
    (htm2_c : (tm.points 2) c = 0)
    (htm1 : tm.points 1 = !₂[(0 : ℝ), 0, 0] ∨ tm.points 1 = !₂[(0 : ℝ), 1, 0])
    (htm2 : tm.points 2 = !₂[(0 : ℝ), 0, 0] ∨ tm.points 2 = !₂[(0 : ℝ), 1, 0])
    (htm12 : tm.points 1 ≠ tm.points 2) :
    μHE[2] (tp.closedInterior ∩ tm.closedInterior) = 0 := by
  let f : ℝ → Point3 := fun t ↦ !₂[0, t, 0]
  have hf : Isometry f := by
    refine isometry_iff_dist_eq.mpr fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖f t₁ - f t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
    nlinarith [norm_nonneg (f t₁ - f t₂), abs_nonneg (t₁ - t₂)]
  have hsub : tp.closedInterior ∩ tm.closedInterior ⊆ f '' Set.Icc 0 1 := by
    rintro x ⟨hxp, hxm⟩
    obtain ⟨wp, hwp1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tp.closedInterior_subset_affineSpan hxp)
    have hwp := (tp.affineCombination_mem_closedInterior_iff hwp1).mp hxp
    obtain ⟨wm, hwm1, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tm.closedInterior_subset_affineSpan hxm)
    have hwm := (tm.affineCombination_mem_closedInterior_iff hwm1).mp (heq ▸ hxm)
    have hcoord := congrArg (· c) heq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1,
      Finset.affineCombination_eq_linear_combination _ _ _ hwm1] at hcoord
    change (∑ i : Fin 3, (wp i • tp.points i) c) = (∑ i : Fin 3, (wm i • tm.points i) c)
      at hcoord
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul, htp1_c, htp2_c, htm1_c, htm2_c,
      mul_zero, add_zero] at hcoord
    have htp_nonpos : wp 0 * (tp.points 0) c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hwp 0).1 htp0_c
    have htm_nonneg : 0 ≤ wm 0 * (tm.points 0) c :=
      mul_nonneg (hwm 0).1 htm0_c.le
    have hmul_zero : wm 0 * (tm.points 0) c = 0 := by linarith
    have hwm0 : wm 0 = 0 := (mul_eq_zero.mp hmul_zero).resolve_right htm0_c.ne'
    rcases htm1 with h1 | h1 <;> rcases htm2 with h2 | h2
    · exact False.elim (htm12 (h1.trans h2.symm))
    · refine ⟨wm 2, hwm 2, ?_⟩
      rw [heq, Finset.affineCombination_eq_linear_combination _ _ _ hwm1]
      ext i
      change (f (wm 2)) i = (∑ j : Fin 3, (wm j • tm.points j) i)
      fin_cases i <;> simp [f, hwm0, Fin.sum_univ_three, h1, h2]
    · refine ⟨wm 1, hwm 1, ?_⟩
      rw [heq, Finset.affineCombination_eq_linear_combination _ _ _ hwm1]
      ext i
      change (f (wm 1)) i = (∑ j : Fin 3, (wm j • tm.points j) i)
      fin_cases i <;> simp [f, hwm0, Fin.sum_univ_three, h1, h2]
    · exact False.elim (htm12 (h1.trans h2.symm))
  have h1_lt : μHE[1] (f '' Set.Icc 0 1) < ⊤ := by
    rw [hf.euclideanHausdorffMeasure_image,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 1 < 2) (f '' Set.Icc 0 1) with
    h0 | htop
  · exact measure_mono_null hsub h0
  · exact False.elim (h1_lt.ne htop)

/-- First supporting triangle `T_0` of the 2-edge witness. -/
noncomputable def witnessTri0 : Tri3 :=
  ⟨![!₂[(-1 : ℝ), 0, 0], !₂[(0 : ℝ), 0, 0], !₂[(0 : ℝ), 1, 0]],
    witness_affineIndependent_of_coords 0 1
      (by simp) (by simp) (by simp)⟩

/-- Middle shared supporting triangle `T_1` of the 2-edge witness. -/
noncomputable def witnessTri1 : Tri3 :=
  ⟨![!₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 0]],
    witness_affineIndependent_of_coords 0 1
      (by simp) (by simp) (by simp)⟩

/-- Third supporting triangle `T_2` of the 2-edge witness. -/
noncomputable def witnessTri2 : Tri3 :=
  ⟨![!₂[(0 : ℝ), 0, 1], !₂[(0 : ℝ), 0, 0], !₂[(0 : ℝ), 1, 0]],
    witness_affineIndependent_of_coords 2 1
      (by simp) (by simp) (by simp)⟩

/-- First RWG edge element of the 2-edge witness, supported on `witnessTri0` and `witnessTri1`. -/
noncomputable def witnessEdge0 : RWGElement where
  triPlus := witnessTri0
  triMinus := witnessTri1
  edgeVert0 := !₂[(0 : ℝ), 0, 0]
  edgeVert1 := !₂[(0 : ℝ), 1, 0]
  freePlus := !₂[(-1 : ℝ), 0, 0]
  freeMinus := !₂[(1 : ℝ), 1, 0]
  triPlus_eq := rfl
  triMinus_eq := rfl
  edge_ne := by
    intro h
    have h1 := congrArg (· (1 : Fin 3)) h
    simp at h1
  areaPlus_pos := Affine.Simplex.volume_pos witnessTri0
  areaMinus_pos := Affine.Simplex.volume_pos witnessTri1
  inter_measure_zero :=
    witness_inter_measure_zero witnessTri0 witnessTri1 0
      (by simp [witnessTri0]) (by simp [witnessTri0]) (by simp [witnessTri0])
      (by simp [witnessTri1]) (by simp [witnessTri1]) (by simp [witnessTri1])
      (Or.inr rfl) (Or.inl rfl)
      (by intro h; have h1 := congrArg (· (1 : Fin 3)) h; simp [witnessTri1] at h1)

/-- Second RWG edge element of the 2-edge witness, supported on `witnessTri1` and `witnessTri2`. -/
noncomputable def witnessEdge1 : RWGElement where
  triPlus := witnessTri1
  triMinus := witnessTri2
  edgeVert0 := !₂[(0 : ℝ), 1, 0]
  edgeVert1 := !₂[(0 : ℝ), 0, 0]
  freePlus := !₂[(1 : ℝ), 1, 0]
  freeMinus := !₂[(0 : ℝ), 0, 1]
  triPlus_eq := rfl
  triMinus_eq := rfl
  edge_ne := by
    intro h
    have h1 := congrArg (· (1 : Fin 3)) h
    simp at h1
  areaPlus_pos := Affine.Simplex.volume_pos witnessTri1
  areaMinus_pos := Affine.Simplex.volume_pos witnessTri2
  inter_measure_zero :=
    witness_inter_measure_zero witnessTri1 witnessTri2 2
      (by simp [witnessTri1]) (by simp [witnessTri1]) (by simp [witnessTri1])
      (by simp [witnessTri2]) (by simp [witnessTri2]) (by simp [witnessTri2])
      (Or.inl rfl) (Or.inr rfl)
      (by intro h; have h1 := congrArg (· (1 : Fin 3)) h; simp [witnessTri2] at h1)

/-- Concrete non-degenerate 2-edge, 3-triangle RWG surface mesh in `ℝ^3`, where edge `0`
connects triangles `0` and `1` and edge `1` connects triangles `1` and `2`, so both edges share
the middle triangle `1`. -/
@[expose]
noncomputable def twoSubdomainMesh : RWGMesh 2 3 where
  triangles := ![witnessTri0, witnessTri1, witnessTri2]
  edges := ![witnessEdge0, witnessEdge1]
  plusTri := ![0, 1]
  minusTri := ![1, 2]
  triPlus_eq m := by fin_cases m <;> rfl
  triMinus_eq m := by fin_cases m <;> rfl
  plus_ne_minus m := by fin_cases m <;> decide

/-- Global plus-triangle map of `twoSubdomainMesh`. -/
@[simp]
theorem twoSubdomainMesh_plusTri (m : Fin 2) :
    twoSubdomainMesh.plusTri m = ![0, 1] m := by
  rw [twoSubdomainMesh]

/-- Global minus-triangle map of `twoSubdomainMesh`. -/
@[simp]
theorem twoSubdomainMesh_minusTri (m : Fin 2) :
    twoSubdomainMesh.minusTri m = ![1, 2] m := by
  rw [twoSubdomainMesh]

end Papers.arxiv_2506_04710

end

public section

namespace Papers.arxiv_2506_04710

/-- Concrete `P = 2` subdomain partition of `twoSubdomainMesh`: subdomain `0` contains edge `0`
(triangles `{0, 1}`) and subdomain `1` contains edge `1` (triangles `{1, 2}`), sharing the
middle triangle `1`. -/
@[expose]
def twoSubdomainPart : SubdomainPartition twoSubdomainMesh 2 where
  numEdges := fun _ ↦ 1
  edgeIdx i := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  edge_disjoint h := h
  edge_cover m := ⟨m, 0, rfl⟩

instance (i : Fin 2) : NeZero (twoSubdomainPart.numEdges i) :=
  ⟨by fin_cases i <;> decide⟩

/-- Unfolding lemma for `twoSubdomainPart`. -/
theorem twoSubdomainPart_def :
    twoSubdomainPart =
      { numEdges := fun _ ↦ 1
        edgeIdx := fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
        edge_disjoint := fun h ↦ h
        edge_cover := fun m ↦ ⟨m, 0, rfl⟩ } :=
  rfl

/-- Verification of `translationEquiv` on `twoSubdomainPart` for subdomain `0`. -/
theorem twoSubdomainPart_translationEquiv_zero :
    twoSubdomainPart.translationEquiv ⟨0, 0⟩ = 0 :=
  rfl

/-- Verification of `translationEquiv` on `twoSubdomainPart` for subdomain `1`. -/
theorem twoSubdomainPart_translationEquiv_one :
    twoSubdomainPart.translationEquiv ⟨1, 0⟩ = 1 :=
  rfl

/-- Verification of `sum_numEdges_eq` on `twoSubdomainPart`. -/
theorem twoSubdomainPart_sum_numEdges :
    ∑ i : Fin 2, twoSubdomainPart.numEdges i = 2 :=
  twoSubdomainPart.sum_numEdges_eq

/-- Verification of `computeIntrinsicPlus` on `twoSubdomainPart` for subdomain `0`. -/
theorem twoSubdomainPart_computeIntrinsicPlus_zero :
    twoSubdomainPart.triIdx 0 (twoSubdomainPart.computeIntrinsicPlus 0 0) = 0 := by
  rw [twoSubdomainPart.triIdx_computeIntrinsicPlus]
  simp only [twoSubdomainPart, twoSubdomainMesh_plusTri]
  rfl

/-- Verification of `computeIntrinsicPlus` on `twoSubdomainPart` for subdomain `1`. -/
theorem twoSubdomainPart_computeIntrinsicPlus_one :
    twoSubdomainPart.triIdx 1 (twoSubdomainPart.computeIntrinsicPlus 1 0) = 1 := by
  rw [twoSubdomainPart.triIdx_computeIntrinsicPlus]
  simp only [twoSubdomainPart, twoSubdomainMesh_plusTri]
  rfl

/-- Verification of `computeIntrinsicMinus` on `twoSubdomainPart` for subdomain `0`. -/
theorem twoSubdomainPart_computeIntrinsicMinus_zero :
    twoSubdomainPart.triIdx 0 (twoSubdomainPart.computeIntrinsicMinus 0 0) = 1 := by
  rw [twoSubdomainPart.triIdx_computeIntrinsicMinus]
  simp only [twoSubdomainPart, twoSubdomainMesh_minusTri]
  rfl

/-- Verification of `computeIntrinsicMinus` on `twoSubdomainPart` for subdomain `1`. -/
theorem twoSubdomainPart_computeIntrinsicMinus_one :
    twoSubdomainPart.triIdx 1 (twoSubdomainPart.computeIntrinsicMinus 1 0) = 2 := by
  rw [twoSubdomainPart.triIdx_computeIntrinsicMinus]
  simp only [twoSubdomainPart, twoSubdomainMesh_minusTri]
  rfl

/-- Verification that the two subdomains of `twoSubdomainPart` share the middle triangle `1`. -/
theorem twoSubdomainPart_triSet_inter :
    twoSubdomainPart.triSet 0 ∩ twoSubdomainPart.triSet 1 = {1} := by
  ext t
  simp only [Finset.mem_inter, SubdomainPartition.triSet_def,
    SubdomainPartition.plusTriSet_def, SubdomainPartition.minusTriSet_def,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton, twoSubdomainPart, twoSubdomainMesh_plusTri,
    twoSubdomainMesh_minusTri]
  fin_cases t <;> decide

/-- Unconditional verification of `assembleZPartUpper_eq_scrambledMatrix` on `twoSubdomainMesh` and
`twoSubdomainPart`. -/
theorem twoSubdomainPart_assembleZPartUpper_eq_scrambledMatrix (k η : ℝ) :
    assembleZPartUpper twoSubdomainMesh twoSubdomainPart k η =
      twoSubdomainPart.scrambledMatrix (twoSubdomainMesh.impedanceMatrix k η) :=
  assembleZPartUpper_eq_scrambledMatrix twoSubdomainMesh twoSubdomainPart k η

end Papers.arxiv_2506_04710

end
