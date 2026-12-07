module

/- Source paper attribution (adapted work):
   Title: Generative Models for Parameter Space Reduction applied to Reduced Order Modelling
   Creators: Guglielmo Padula, Gianluigi Rozza
   Source: arXiv:2506.09721 (v1, 2025-06-11), https://arxiv.org/abs/2506.09721
   Copyright: Copyright © 2025 Guglielmo Padula, Gianluigi Rozza
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Interleaved Point-Cloud Coordinates, Multilinear Constraints, and Repaired Algorithm 2.1

Formalization of Section 2.1 geometry and Algorithm 2.1 of Guglielmo Padula and
Gianluigi Rozza, *Generative Models for Parameter Space Reduction applied to Reduced Order
Modelling* (`arXiv:2506.09721v1`, `authorsample.tex`, lines 311–384
and 414–418), proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Interleaved 3D point-cloud coordinates**: `ReducedOrder.pointCloudX`,
  `ReducedOrder.pointCloudY`, `ReducedOrder.pointCloudZ`, `ReducedOrder.reassemblePointCloud`,
  `ReducedOrder.pointCloudPoint`, `ReducedOrder.pointCloudX_reassemblePointCloud`,
  `ReducedOrder.pointCloudY_reassemblePointCloud`,
  `ReducedOrder.pointCloudZ_reassemblePointCloud`,
  `ReducedOrder.reassemblePointCloud_pointCloudXYZ`, `ReducedOrder.pointCloudCoordEquiv`,
  `ReducedOrder.norm_sq_reassemblePointCloud`,
  `ReducedOrder.norm_sq_eq_sum_norm_sq_pointCloudPoint`.
- **Component-wise multilinear / tri-affine functions & polynomial equivalence**:
  `ReducedOrder.IsTriAffineScalar`, `ReducedOrder.IsPointCloudMultilinear`,
  `ReducedOrder.isTriAffineScalar_iff_affineMap`,
  `ReducedOrder.isTriAffineScalar_iff_exists_mvPolynomial`.
- **Benchmark and geometric examples**: `ReducedOrder.paperExampleMap`,
  `ReducedOrder.isPointCloudMultilinear_paperExample`,
  `ReducedOrder.not_isTriAffineScalar_mul_x0_x1`,
  `ReducedOrder.not_isPointCloudMultilinear_mul_x0_x1`, `ReducedOrder.meshSignedVolume`,
  `ReducedOrder.meshSignedVolumeConstraint`, `ReducedOrder.meshSignedVolume_summand_eq_det`,
  `ReducedOrder.meshSignedVolume_eq_sixth_sum_det`,
  `ReducedOrder.isTriAffineScalar_meshSignedVolume`,
  `ReducedOrder.isPointCloudMultilinear_meshSignedVolume`, `ReducedOrder.pointCloudBarycenter`,
  `ReducedOrder.pointCloudCentroid`, `ReducedOrder.isPointCloudMultilinear_pointCloudBarycenter`,
  `ReducedOrder.isPointCloudMultilinear_pointCloudCentroid`.
- **Restricted Jacobians, errata, repaired step, and exact enforcement**:
  `ReducedOrder.restrictMatrixX`, `ReducedOrder.restrictMatrixY`, `ReducedOrder.restrictMatrixZ`,
  `ReducedOrder.pointCloud_eq_restrictMatrixX_mulVec_add`, `ReducedOrder.pointCloud_add_x_eq`,
  `ReducedOrder.pointCloud_add_y_eq`, `ReducedOrder.pointCloud_add_z_eq`,
  `ReducedOrder.errata_alg21_gramCol_det_eq_zero_of_lt`,
  `ReducedOrder.errata_alg21_not_isUnit_gramCol`,
  `ReducedOrder.errata_alg21_printedFormula_fails_square_nonsymm`, `ReducedOrder.minNormRightStep`,
  `ReducedOrder.mulVec_minNormRightStep`, `ReducedOrder.sum_sq_eq_sum_sq_minNormRightStep_add`,
  `ReducedOrder.sum_sq_minNormRightStep_le`, `ReducedOrder.sum_sq_minNormRightStep_lt`,
  `ReducedOrder.enforceStepX`, `ReducedOrder.enforceStepY`, `ReducedOrder.enforceStepZ`,
  `ReducedOrder.enforceMultilinearConstraint`,
  `ReducedOrder.enforceMultilinearConstraint_eq_target`, `ReducedOrder.tetrahedronTriangles`,
  `ReducedOrder.tetrahedronVertices`, `ReducedOrder.tetrahedronMesh_enforceVolume_eq_one`,
  `ReducedOrder.exists_tetrahedronMesh_enforceVolume_witness`.

## Source correspondence

- `authorsample.tex`, lines 313–320: `pointCloudX`, `pointCloudY`, `pointCloudZ`,
  `reassemblePointCloud`, `pointCloudPoint`, `pointCloudCoordEquiv`, `norm_sq_reassemblePointCloud`.
- `authorsample.tex`, lines 321–327: `IsTriAffineScalar`, `IsPointCloudMultilinear`,
  `isTriAffineScalar_iff_exists_mvPolynomial`.
- `authorsample.tex`, lines 330–333: `isPointCloudMultilinear_paperExample`,
  `not_isTriAffineScalar_mul_x0_x1`.
- `authorsample.tex`, lines 336–339 (eq. (338)): `meshSignedVolume`,
  `meshSignedVolume_summand_eq_det`, `isTriAffineScalar_meshSignedVolume`,
  `isPointCloudMultilinear_meshSignedVolume`.
- `authorsample.tex`, lines 414–418 (eq. (416)): `pointCloudBarycenter`, `pointCloudCentroid`,
  `isPointCloudMultilinear_pointCloudBarycenter`.
- `authorsample.tex`, lines 345–378 (Algorithm 2.1): `restrictMatrixX`,
  `restrictMatrixY`, `restrictMatrixZ`, `minNormRightStep`, `enforceMultilinearConstraint`,
  `enforceMultilinearConstraint_eq_target`, `exists_tetrahedronMesh_enforceVolume_witness`.

## Formalization Notes

In `arXiv:2506.09721v1` (`authorsample.tex`), Algorithm 2.1 (lines 345–378):
1. Equations (361), (367), and (373) write `(A^T A)^{-1} A (\delta c / 3)` for the minimum-norm
   constraint update (`A` of shape `l × N` with `N = n / 3`). Whenever `l < N` (e.g. `l = 1` mesh
   volume or `l = 3` barycenter on a multi-point cloud), `A^T * A` is necessarily singular
   (`ReducedOrder.errata_alg21_gramCol_det_eq_zero_of_lt`) and `A (\delta c / 3)` is
   dimensionally mismatched; even for square invertible nonsymmetric `2 × 2` matrices, the
   printed expression fails to satisfy `A δx = rhs`
   (`ReducedOrder.errata_alg21_printedFormula_fails_square_nonsymm`). The minimum-norm problem
   in eqs. (353)–(358) is solved by `A^T (A A^T)^{-1} (\delta c / 3)`
   (`ReducedOrder.minNormRightStep`, `ReducedOrder.mulVec_minNormRightStep`,
   `ReducedOrder.sum_sq_minNormRightStep_lt`), yielding exact one-pass enforcement
   (`ReducedOrder.enforceMultilinearConstraint_eq_target`).
2. Minor notation notes: Step 6 (line 364) prints `b_{yz}` in
   `A_{xz} \tilde{y} + b_{yz} = b(\tilde{a})` for `b_{xz}`; eq. (338) prints `N_T` on the
   left-hand side for the signed volume `V`; and eq. (416) scales each coordinate sum by
   `1 / n = 1 / (3 N)` (one-third of the `N`-point centroid `1 / N`).
-/

public section

namespace Papers.arxiv_2506_09721

/-! ### 1. Interleaved 3D Point-Cloud Coordinates -/

section PointCloudCoords

private def interleaveEquiv (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
    ext <;> dsimp
    · rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hr, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  right_inv j := by ext; dsimp; omega

/-- Extract the `x`-coordinates (`j mod 3 = 0`) of an interleaved 3D point cloud. -/
def pointCloudX {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  fun i ↦ a ⟨3 * i.val, by omega⟩

/-- Extract the `y`-coordinates (`j mod 3 = 1`) of an interleaved 3D point cloud. -/
def pointCloudY {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  fun i ↦ a ⟨3 * i.val + 1, by omega⟩

/-- Extract the `z`-coordinates (`j mod 3 = 2`) of an interleaved 3D point cloud. -/
def pointCloudZ {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  fun i ↦ a ⟨3 * i.val + 2, by omega⟩

/-- Reassemble `x, y, z : Fin N → ℝ` into an interleaved 3D point cloud in
`EuclideanSpace ℝ (Fin (3 * N))` with `(x i, y i, z i)` at indices `3*i, 3*i+1, 3*i+2`. -/
def reassemblePointCloud {N : ℕ} (x y z : Fin N → ℝ) : EuclideanSpace ℝ (Fin (3 * N)) :=
  WithLp.toLp 2 (fun j : Fin (3 * N) ↦
    if j.val % 3 = 0 then x ⟨j.val / 3, by omega⟩
    else if j.val % 3 = 1 then y ⟨j.val / 3, by omega⟩
    else z ⟨j.val / 3, by omega⟩)

/-- The `i`-th 3D point `(x i, y i, z i) ∈ ℝ^3` of the point cloud `a`. -/
def pointCloudPoint {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![pointCloudX a i, pointCloudY a i, pointCloudZ a i]

theorem pointCloudX_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudX a = fun i ↦ a ⟨3 * i.val, by omega⟩ := by rfl
theorem pointCloudY_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudY a = fun i ↦ a ⟨3 * i.val + 1, by omega⟩ := by rfl
theorem pointCloudZ_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudZ a = fun i ↦ a ⟨3 * i.val + 2, by omega⟩ := by rfl
theorem reassemblePointCloud_def {N : ℕ} (x y z : Fin N → ℝ) :
    reassemblePointCloud x y z = WithLp.toLp 2 (fun j : Fin (3 * N) ↦
      if j.val % 3 = 0 then x ⟨j.val / 3, by omega⟩
      else if j.val % 3 = 1 then y ⟨j.val / 3, by omega⟩
      else z ⟨j.val / 3, by omega⟩) := by rfl
theorem pointCloudPoint_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    pointCloudPoint a i = WithLp.toLp 2 ![pointCloudX a i, pointCloudY a i, pointCloudZ a i] := by
  rfl
theorem pointCloudX_apply {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    pointCloudX a i = a ⟨3 * i.val, by omega⟩ := by rfl
theorem pointCloudY_apply {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    pointCloudY a i = a ⟨3 * i.val + 1, by omega⟩ := by rfl
theorem pointCloudZ_apply {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    pointCloudZ a i = a ⟨3 * i.val + 2, by omega⟩ := by rfl

@[simp, grind =]
theorem pointCloudX_reassemblePointCloud {N : ℕ} (x y z : Fin N → ℝ) :
    pointCloudX (reassemblePointCloud x y z) = x := by
  ext i
  have hm : (3 * i.val) % 3 = 0 := by omega
  have hd : (3 * i.val) / 3 = i.val := by omega
  simp [pointCloudX, reassemblePointCloud, hm, hd]

@[simp, grind =]
theorem pointCloudY_reassemblePointCloud {N : ℕ} (x y z : Fin N → ℝ) :
    pointCloudY (reassemblePointCloud x y z) = y := by
  ext i
  have hm : (3 * i.val + 1) % 3 = 1 := by omega
  have hd : (3 * i.val + 1) / 3 = i.val := by omega
  simp [pointCloudY, reassemblePointCloud, hm, hd]

@[simp, grind =]
theorem pointCloudZ_reassemblePointCloud {N : ℕ} (x y z : Fin N → ℝ) :
    pointCloudZ (reassemblePointCloud x y z) = z := by
  ext i
  have hd : (3 * i.val + 2) / 3 = i.val := by omega
  simp [pointCloudZ, reassemblePointCloud, hd]

@[simp, grind =]
theorem reassemblePointCloud_pointCloudXYZ {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    reassemblePointCloud (pointCloudX a) (pointCloudY a) (pointCloudZ a) = a := by
  ext j
  simp only [reassemblePointCloud, pointCloudX, pointCloudY, pointCloudZ]
  have hdiv := Nat.div_add_mod j.val 3
  have hmod := Nat.mod_lt j.val (by omega : 0 < 3)
  split_ifs with h0 h1
  · exact congrArg a (Fin.ext (by dsimp; omega))
  · exact congrArg a (Fin.ext (by dsimp; omega))
  · exact congrArg a (Fin.ext (by dsimp; omega))

@[simp, grind =] theorem pointCloudX_zero (N : ℕ) :
    pointCloudX (0 : EuclideanSpace ℝ (Fin (3 * N))) = 0 := by rfl
@[simp, grind =] theorem pointCloudY_zero (N : ℕ) :
    pointCloudY (0 : EuclideanSpace ℝ (Fin (3 * N))) = 0 := by rfl
@[simp, grind =] theorem pointCloudZ_zero (N : ℕ) :
    pointCloudZ (0 : EuclideanSpace ℝ (Fin (3 * N))) = 0 := by rfl
@[simp, grind =] theorem pointCloudX_add {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudX (a + b) = pointCloudX a + pointCloudX b := by rfl
@[simp, grind =] theorem pointCloudY_add {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudY (a + b) = pointCloudY a + pointCloudY b := by rfl
@[simp, grind =] theorem pointCloudZ_add {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudZ (a + b) = pointCloudZ a + pointCloudZ b := by rfl
@[simp, grind =] theorem pointCloudX_sub {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudX (a - b) = pointCloudX a - pointCloudX b := by rfl
@[simp, grind =] theorem pointCloudY_sub {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudY (a - b) = pointCloudY a - pointCloudY b := by rfl
@[simp, grind =] theorem pointCloudZ_sub {N : ℕ} (a b : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudZ (a - b) = pointCloudZ a - pointCloudZ b := by rfl
@[simp, grind =] theorem pointCloudX_smul {N : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudX (c • a) = c • pointCloudX a := by rfl
@[simp, grind =] theorem pointCloudY_smul {N : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudY (c • a) = c • pointCloudY a := by rfl
@[simp, grind =] theorem pointCloudZ_smul {N : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudZ (c • a) = c • pointCloudZ a := by rfl

@[simp, grind =] theorem reassemblePointCloud_zero (N : ℕ) :
    reassemblePointCloud (0 : Fin N → ℝ) 0 0 = 0 := by
  ext j; simp [reassemblePointCloud]
@[simp, grind =] theorem reassemblePointCloud_add {N : ℕ} (x₁ y₁ z₁ x₂ y₂ z₂ : Fin N → ℝ) :
    reassemblePointCloud (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) =
      reassemblePointCloud x₁ y₁ z₁ + reassemblePointCloud x₂ y₂ z₂ := by
  ext j; simp only [reassemblePointCloud, PiLp.add_apply, Pi.add_apply]; split_ifs <;> rfl
@[simp, grind =] theorem reassemblePointCloud_sub {N : ℕ} (x₁ y₁ z₁ x₂ y₂ z₂ : Fin N → ℝ) :
    reassemblePointCloud (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) =
      reassemblePointCloud x₁ y₁ z₁ - reassemblePointCloud x₂ y₂ z₂ := by
  ext j; simp only [reassemblePointCloud, PiLp.sub_apply, Pi.sub_apply]; split_ifs <;> rfl
@[simp, grind =] theorem reassemblePointCloud_smul {N : ℕ} (c : ℝ) (x y z : Fin N → ℝ) :
    reassemblePointCloud (c • x) (c • y) (c • z) = c • reassemblePointCloud x y z := by
  ext j; simp only [reassemblePointCloud, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

@[grind =]
theorem reassemblePointCloud_eq_iff {N : ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ : Fin N → ℝ} :
    reassemblePointCloud x₁ y₁ z₁ = reassemblePointCloud x₂ y₂ z₂ ↔
      x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [pointCloudX_reassemblePointCloud] using congrArg pointCloudX h
    · simpa only [pointCloudY_reassemblePointCloud] using congrArg pointCloudY h
    · simpa only [pointCloudZ_reassemblePointCloud] using congrArg pointCloudZ h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Linear equivalence between an interleaved 3D point cloud in `EuclideanSpace ℝ (Fin (3 * N))`
and its triple of coordinate vectors `(x, y, z) : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)`. -/
def pointCloudCoordEquiv (N : ℕ) :
    EuclideanSpace ℝ (Fin (3 * N)) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) where
  toFun a := (pointCloudX a, pointCloudY a, pointCloudZ a)
  map_add' a b := by ext i <;> simp [pointCloudX, pointCloudY, pointCloudZ]
  map_smul' c a := by ext i <;> simp [pointCloudX, pointCloudY, pointCloudZ]
  invFun p := reassemblePointCloud p.1 p.2.1 p.2.2
  left_inv a := reassemblePointCloud_pointCloudXYZ a
  right_inv p := by rcases p with ⟨x, y, z⟩; simp

theorem pointCloudCoordEquiv_def (N : ℕ) :
    (pointCloudCoordEquiv N : EuclideanSpace ℝ (Fin (3 * N)) →
        (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) =
      fun a ↦ (pointCloudX a, pointCloudY a, pointCloudZ a) := by rfl
@[simp, grind =] theorem pointCloudCoordEquiv_apply (N : ℕ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudCoordEquiv N a = (pointCloudX a, pointCloudY a, pointCloudZ a) := by rfl
@[simp, grind =] theorem pointCloudCoordEquiv_symm_apply (N : ℕ)
    (p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (pointCloudCoordEquiv N).symm p = reassemblePointCloud p.1 p.2.1 p.2.2 := by rfl

private theorem sum_fin_three_mul {N : ℕ} (f : Fin (3 * N) → ℝ) :
    (∑ j : Fin (3 * N), f j) =
      ∑ i : Fin N, (f ⟨3 * i.val, by omega⟩ + f ⟨3 * i.val + 1, by omega⟩ +
        f ⟨3 * i.val + 2, by omega⟩) := by
  rw [← (interleaveEquiv N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [interleaveEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]

/-- Pythagorean Euclidean squared-norm decomposition of a reassembled 3D point cloud into its
`x`, `y`, and `z` coordinate blocks. -/
theorem norm_sq_reassemblePointCloud {N : ℕ} (x y z : Fin N → ℝ) :
    ‖reassemblePointCloud x y z‖ ^ 2 =
      (∑ i : Fin N, x i ^ 2) + (∑ i : Fin N, y i ^ 2) + (∑ i : Fin N, z i ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_three_mul]
  have hterm : ∀ i : Fin N,
      (reassemblePointCloud x y z ⟨3 * i.val, by omega⟩) ^ 2 +
        (reassemblePointCloud x y z ⟨3 * i.val + 1, by omega⟩) ^ 2 +
        (reassemblePointCloud x y z ⟨3 * i.val + 2, by omega⟩) ^ 2 =
      x i ^ 2 + y i ^ 2 + z i ^ 2 := by
    intro i
    change (pointCloudX (reassemblePointCloud x y z) i) ^ 2 +
        (pointCloudY (reassemblePointCloud x y z) i) ^ 2 +
        (pointCloudZ (reassemblePointCloud x y z) i) ^ 2 = x i ^ 2 + y i ^ 2 + z i ^ 2
    rw [pointCloudX_reassemblePointCloud, pointCloudY_reassemblePointCloud,
      pointCloudZ_reassemblePointCloud]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Euclidean squared norm of `a` expressed via its extracted `x`, `y`, `z` components. -/
theorem norm_sq_eq_sum_pointCloudXYZ {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    ‖a‖ ^ 2 = (∑ i : Fin N, pointCloudX a i ^ 2) +
      (∑ i : Fin N, pointCloudY a i ^ 2) + (∑ i : Fin N, pointCloudZ a i ^ 2) := by
  simpa only [reassemblePointCloud_pointCloudXYZ] using
    norm_sq_reassemblePointCloud (pointCloudX a) (pointCloudY a) (pointCloudZ a)

/-- Euclidean squared norm of `a` equals the sum of squared Euclidean norms of its `N` points in
`ℝ^3`. -/
theorem norm_sq_eq_sum_norm_sq_pointCloudPoint {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    ‖a‖ ^ 2 = ∑ i : Fin N, ‖pointCloudPoint a i‖ ^ 2 := by
  rw [norm_sq_eq_sum_pointCloudXYZ]
  have hpt : ∀ i : Fin N, ‖pointCloudPoint a i‖ ^ 2 =
      pointCloudX a i ^ 2 + pointCloudY a i ^ 2 + pointCloudZ a i ^ 2 := by
    intro i
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [pointCloudPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp_rw [hpt, Finset.sum_add_distrib]

end PointCloudCoords

/-! ### 2. Component-wise Multilinear / Tri-Affine Functions & Polynomial Characterization -/

section TriAffineDefs

/-- A scalar function `f (x, y, z)` on three `N`-vectors is *tri-affine* (component-wise
multilinear) if it is affine in each block `x`, `y`, `z` when the other two are held fixed. -/
def IsTriAffineScalar {N : ℕ} (f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  (∀ y z, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ x, f x y z = (∑ i, w i * x i) + c) ∧
  (∀ x z, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ y, f x y z = (∑ i, w i * y i) + c) ∧
  (∀ x y, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ z, f x y z = (∑ i, w i * z i) + c)

theorem isTriAffineScalar_def {N : ℕ}
    (f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    IsTriAffineScalar f ↔
      (∀ y z, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ x, f x y z = (∑ i, w i * x i) + c) ∧
      (∀ x z, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ y, f x y z = (∑ i, w i * y i) + c) ∧
      (∀ x y, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ z, f x y z = (∑ i, w i * z i) + c) :=
  Iff.rfl

private theorem exists_sum_mul_add_iff_exists_affineMap {N : ℕ} (g : (Fin N → ℝ) → ℝ) :
    (∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g u = (∑ i, w i * u i) + c) ↔
      ∃ φ : (Fin N → ℝ) →ᵃ[ℝ] ℝ, ∀ u, g u = φ u := by
  classical
  constructor
  · rintro ⟨w, c, hg⟩
    let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ i, w i * u i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    refine ⟨AffineMap.mk (fun u ↦ L u + c) L (fun p v ↦ by
      simp only [vadd_eq_add, map_add, add_assoc]), fun u ↦ hg u⟩
  · rintro ⟨φ, hg⟩
    refine ⟨fun i ↦ φ.linear (Pi.single i 1), φ 0, fun u ↦ ?_⟩
    rw [hg u]
    have hu : u = ∑ i : Fin N, u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hphi : φ u = φ.linear u + φ 0 := by
      simpa [vadd_eq_add] using φ.map_vadd (0 : Fin N → ℝ) u
    rw [hphi]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equivalence between `IsTriAffineScalar f` and `AffineMap` affineness in each coordinate
block `x`, `y`, `z`. -/
theorem isTriAffineScalar_iff_affineMap {N : ℕ}
    (f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    IsTriAffineScalar f ↔
      (∀ y z, ∃ φ : (Fin N → ℝ) →ᵃ[ℝ] ℝ, ∀ x, f x y z = φ x) ∧
      (∀ x z, ∃ φ : (Fin N → ℝ) →ᵃ[ℝ] ℝ, ∀ y, f x y z = φ y) ∧
      (∀ x y, ∃ φ : (Fin N → ℝ) →ᵃ[ℝ] ℝ, ∀ z, f x y z = φ z) := by
  simp only [isTriAffineScalar_def, exists_sum_mul_add_iff_exists_affineMap]

/-- A point-cloud function `b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)` is *multilinear*
(tri-affine) if each component `j : Fin l` is tri-affine in `(x, y, z)`. -/
def IsPointCloudMultilinear {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) : Prop :=
  ∀ j : Fin l, IsTriAffineScalar (fun x y z ↦ b (reassemblePointCloud x y z) j)

theorem isPointCloudMultilinear_def {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) :
    IsPointCloudMultilinear b ↔
      ∀ j : Fin l, IsTriAffineScalar (fun x y z ↦ b (reassemblePointCloud x y z) j) := by rfl

@[simp, grind =]
theorem isPointCloudMultilinear_iff {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) :
    IsPointCloudMultilinear b ↔
      ∀ j : Fin l, IsTriAffineScalar (fun x y z ↦ b (reassemblePointCloud x y z) j) := by rfl

end TriAffineDefs

section TriAffineAlgebra

private lemma isAffineVec_add {N : ℕ} {g₁ g₂ : (Fin N → ℝ) → ℝ}
    (h₁ : ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g₁ u = (∑ i, w i * u i) + c)
    (h₂ : ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g₂ u = (∑ i, w i * u i) + c) :
    ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g₁ u + g₂ u = (∑ i, w i * u i) + c := by
  obtain ⟨w₁, c₁, hw₁⟩ := h₁; obtain ⟨w₂, c₂, hw₂⟩ := h₂
  refine ⟨w₁ + w₂, c₁ + c₂, fun u ↦ ?_⟩
  simp only [hw₁ u, hw₂ u, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

private lemma isAffineVec_smul {N : ℕ} (r : ℝ) {g : (Fin N → ℝ) → ℝ}
    (h : ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g u = (∑ i, w i * u i) + c) :
    ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, r * g u = (∑ i, w i * u i) + c := by
  obtain ⟨w, c, hw⟩ := h
  refine ⟨r • w, r * c, fun u ↦ ?_⟩
  simp only [hw u, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_single_mul {N : ℕ} (i : Fin N) (a : ℝ) (u : Fin N → ℝ) :
    (∑ m : Fin N, (Pi.single i a : Fin N → ℝ) m * u m) + 0 = a * u i := by
  classical
  simp [Pi.single_apply]

/-- Constant functions are tri-affine. -/
theorem isTriAffineScalar_const {N : ℕ} (c : ℝ) :
    IsTriAffineScalar (fun (_ _ _ : Fin N → ℝ) ↦ c) :=
  ⟨fun _ _ ↦ ⟨0, c, fun _ ↦ by simp⟩,
   fun _ _ ↦ ⟨0, c, fun _ ↦ by simp⟩,
   fun _ _ ↦ ⟨0, c, fun _ ↦ by simp⟩⟩

/-- Sum of two tri-affine scalar functions is tri-affine. -/
theorem IsTriAffineScalar.add {N : ℕ}
    {f g : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hf : IsTriAffineScalar f) (hg : IsTriAffineScalar g) :
    IsTriAffineScalar (fun x y z ↦ f x y z + g x y z) :=
  ⟨fun y z ↦ isAffineVec_add (hf.1 y z) (hg.1 y z),
   fun x z ↦ isAffineVec_add (hf.2.1 x z) (hg.2.1 x z),
   fun x y ↦ isAffineVec_add (hf.2.2 x y) (hg.2.2 x y)⟩

/-- Scalar multiple of a tri-affine scalar function is tri-affine. -/
theorem IsTriAffineScalar.smul {N : ℕ} (r : ℝ)
    {f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ} (hf : IsTriAffineScalar f) :
    IsTriAffineScalar (fun x y z ↦ r * f x y z) :=
  ⟨fun y z ↦ isAffineVec_smul r (hf.1 y z),
   fun x z ↦ isAffineVec_smul r (hf.2.1 x z),
   fun x y ↦ isAffineVec_smul r (hf.2.2 x y)⟩

/-- Negation of a tri-affine scalar function is tri-affine. -/
theorem IsTriAffineScalar.neg {N : ℕ}
    {f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ} (hf : IsTriAffineScalar f) :
    IsTriAffineScalar (fun x y z ↦ -f x y z) := by simpa using hf.smul (-1)

/-- Difference of two tri-affine scalar functions is tri-affine. -/
theorem IsTriAffineScalar.sub {N : ℕ}
    {f g : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hf : IsTriAffineScalar f) (hg : IsTriAffineScalar g) :
    IsTriAffineScalar (fun x y z ↦ f x y z - g x y z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sum of tri-affine scalar functions is tri-affine. -/
theorem isTriAffineScalar_sum {N ι : ℕ}
    (F : Fin ι → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hF : ∀ h : Fin ι, IsTriAffineScalar (F h)) :
    IsTriAffineScalar (fun x y z ↦ ∑ h : Fin ι, F h x y z) := by
  classical
  have hgen : ∀ s : Finset (Fin ι), (∀ h ∈ s, IsTriAffineScalar (F h)) →
      IsTriAffineScalar (fun x y z ↦ ∑ h ∈ s, F h x y z) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simpa using isTriAffineScalar_const (0 : ℝ)
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun h hh ↦ hs h (Finset.mem_insert_of_mem hh))
  exact hgen Finset.univ fun h _ ↦ hF h

/-- Coordinate projection `x i` is tri-affine. -/
theorem isTriAffineScalar_coordX {N : ℕ} (i : Fin N) :
    IsTriAffineScalar (fun (x _ _ : Fin N → ℝ) ↦ x i) :=
  ⟨fun _ _ ↦ ⟨Pi.single i 1, 0, fun x ↦ by simpa using (sum_single_mul i 1 x).symm⟩,
   fun x _ ↦ ⟨0, x i, fun _ ↦ by simp⟩, fun x _ ↦ ⟨0, x i, fun _ ↦ by simp⟩⟩

/-- Coordinate projection `y j` is tri-affine. -/
theorem isTriAffineScalar_coordY {N : ℕ} (j : Fin N) :
    IsTriAffineScalar (fun (_ y _ : Fin N → ℝ) ↦ y j) :=
  ⟨fun y _ ↦ ⟨0, y j, fun _ ↦ by simp⟩,
   fun _ _ ↦ ⟨Pi.single j 1, 0, fun y ↦ by simpa using (sum_single_mul j 1 y).symm⟩,
   fun _ y ↦ ⟨0, y j, fun _ ↦ by simp⟩⟩

/-- Coordinate projection `z k` is tri-affine. -/
theorem isTriAffineScalar_coordZ {N : ℕ} (k : Fin N) :
    IsTriAffineScalar (fun (_ _ z : Fin N → ℝ) ↦ z k) :=
  ⟨fun _ z ↦ ⟨0, z k, fun _ ↦ by simp⟩, fun _ z ↦ ⟨0, z k, fun _ ↦ by simp⟩,
   fun _ _ ↦ ⟨Pi.single k 1, 0, fun z ↦ by simpa using (sum_single_mul k 1 z).symm⟩⟩

/-- Bilinear product `x i * y j` across distinct coordinate blocks is tri-affine. -/
theorem isTriAffineScalar_mul_coordX_coordY {N : ℕ} (i j : Fin N) :
    IsTriAffineScalar (fun (x y _ : Fin N → ℝ) ↦ x i * y j) :=
  ⟨fun y _ ↦ ⟨Pi.single i (y j), 0, fun x ↦ by rw [sum_single_mul]; ring⟩,
   fun x _ ↦ ⟨Pi.single j (x i), 0, fun y ↦ by rw [sum_single_mul]⟩,
   fun x y ↦ ⟨0, x i * y j, fun _ ↦ by simp⟩⟩

/-- Trilinear product `x i * y j * z k` across distinct coordinate blocks is tri-affine. -/
theorem isTriAffineScalar_mul_coordX_coordY_coordZ {N : ℕ} (i j k : Fin N) :
    IsTriAffineScalar (fun (x y z : Fin N → ℝ) ↦ x i * y j * z k) :=
  ⟨fun y z ↦ ⟨Pi.single i (y j * z k), 0, fun x ↦ by rw [sum_single_mul]; ring⟩,
   fun x z ↦ ⟨Pi.single j (x i * z k), 0, fun y ↦ by rw [sum_single_mul]; ring⟩,
   fun x y ↦ ⟨Pi.single k (x i * y j), 0, fun z ↦ by rw [sum_single_mul]⟩⟩

end TriAffineAlgebra

/-! ### 2b. Equivalence with Bounded Block-Degree Multivariate Polynomials -/

section MvPolynomialEquiv

private def evalTriple {N : ℕ} (x y z : Fin N → ℝ) : Fin 3 × Fin N → ℝ :=
  fun p ↦ match p.1 with | 0 => x p.2 | 1 => y p.2 | 2 => z p.2

private def blockSum {N : ℕ} (d : (Fin 3 × Fin N) →₀ ℕ) (r : Fin 3) : ℕ :=
  ∑ i : Fin N, d (r, i)

private lemma blockSum_single_add {N : ℕ} (r₀ r : Fin 3) (i₀ : Fin N)
    (d : (Fin 3 × Fin N) →₀ ℕ) :
    blockSum (Finsupp.single (r₀, i₀) 1 + d) r =
      (if r₀ = r then 1 else 0) + blockSum d r := by
  classical
  simp only [blockSum, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Finset.sum_add_distrib]
  congr 1
  by_cases h : r₀ = r
  · subst h; simp
  · simp [h]

private lemma prod_block_eq_of_sum_le_one {N : ℕ} {e : Fin N → ℕ}
    (he : (∑ i : Fin N, e i) ≤ 1) :
    ∃ (w : Fin N → ℝ) (c : ℝ),
      ∀ u : Fin N → ℝ, (∏ i : Fin N, u i ^ e i) = (∑ i, w i * u i) + c := by
  classical
  by_cases hz : (∑ i : Fin N, e i) = 0
  · have hzero : ∀ i : Fin N, e i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hz.le)
    exact ⟨0, 1, fun u ↦ by simp [hzero]⟩
  · have h1 : (∑ i : Fin N, e i) = 1 := by omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, e i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun i _ ↦ hall i)
    have he_i₀ : e i₀ = 1 := by
      have hle : e i₀ ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)).trans h1.le
      omega
    have he_other : ∀ i : Fin N, i ≠ i₀ → e i = 0 := by
      intro i hi
      have hsub : ({i, i₀} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := e) hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hi] at hs; omega
    refine ⟨Pi.single i₀ 1, 0, fun u ↦ ?_⟩
    rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by rw [he_other i hi, pow_zero])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi), he_i₀, pow_one, sum_single_mul, one_mul]

private lemma isTriAffineScalar_monomial {N : ℕ} (d : (Fin 3 × Fin N) →₀ ℕ) (a : ℝ)
    (hd : ∀ r : Fin 3, blockSum d r ≤ 1) :
    IsTriAffineScalar (fun (x y z : Fin N → ℝ) ↦
      a * ∏ p : Fin 3 × Fin N, evalTriple x y z p ^ d p) := by
  have hx := prod_block_eq_of_sum_le_one (hd 0)
  have hy := prod_block_eq_of_sum_le_one (hd 1)
  have hz := prod_block_eq_of_sum_le_one (hd 2)
  have hprod : ∀ x y z : Fin N → ℝ, (∏ p : Fin 3 × Fin N, evalTriple x y z p ^ d p) =
      (∏ i : Fin N, x i ^ d (0, i)) * (∏ i : Fin N, y i ^ d (1, i)) *
        (∏ i : Fin N, z i ^ d (2, i)) := by
    intro x y z; rw [Fintype.prod_prod_type, Fin.prod_univ_three]; rfl
  simp_rw [hprod]
  refine ⟨fun y z ↦ ?_, fun x z ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨w, c, hw⟩ := isAffineVec_smul (a * ((∏ i, y i ^ d (1, i)) * (∏ i, z i ^ d (2, i)))) hx
    exact ⟨w, c, fun x ↦ by dsimp only; rw [← hw x]; ring⟩
  · obtain ⟨w, c, hw⟩ := isAffineVec_smul (a * ((∏ i, x i ^ d (0, i)) * (∏ i, z i ^ d (2, i)))) hy
    exact ⟨w, c, fun y ↦ by dsimp only; rw [← hw y]; ring⟩
  · obtain ⟨w, c, hw⟩ := isAffineVec_smul (a * ((∏ i, x i ^ d (0, i)) * (∏ i, y i ^ d (1, i)))) hz
    exact ⟨w, c, fun z ↦ by dsimp only; rw [← hw z]; ring⟩

private lemma isTriAffineScalar_of_mvPolynomial {N : ℕ}
    (P : MvPolynomial (Fin 3 × Fin N) ℝ)
    (hdeg : ∀ d ∈ P.support, ∀ r : Fin 3, (∑ i : Fin N, d (r, i)) ≤ 1) :
    IsTriAffineScalar (fun x y z ↦ MvPolynomial.eval (evalTriple x y z) P) := by
  classical
  have hsum_fn : ∀ x y z : Fin N → ℝ, MvPolynomial.eval (evalTriple x y z) P =
      ∑ d ∈ P.support, P.coeff d * ∏ p : Fin 3 × Fin N, evalTriple x y z p ^ d p :=
    fun x y z ↦ MvPolynomial.eval_eq' _ P
  simp_rw [hsum_fn]
  have hgen : ∀ s : Finset ((Fin 3 × Fin N) →₀ ℕ), (∀ d ∈ s, ∀ r : Fin 3, blockSum d r ≤ 1) →
      IsTriAffineScalar (fun x y z ↦
        ∑ d ∈ s, P.coeff d * ∏ p : Fin 3 × Fin N, evalTriple x y z p ^ d p) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simpa using isTriAffineScalar_const (0 : ℝ)
    | @insert d s hd ih =>
      simp only [Finset.sum_insert hd]
      exact (isTriAffineScalar_monomial d (P.coeff d) (hs d (Finset.mem_insert_self d s))).add
        (ih fun d' hd' ↦ hs d' (Finset.mem_insert_of_mem hd'))
  exact hgen P.support fun d hd r ↦ hdeg d hd r

private lemma affine_expansion {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : ∃ (w : Fin N → ℝ) (c : ℝ), ∀ u, g u = (∑ i, w i * u i) + c) (u : Fin N → ℝ) :
    g u = g 0 + ∑ i : Fin N, (g (Pi.single i 1) - g 0) * u i := by
  classical
  obtain ⟨w, c, hw⟩ := hg
  have hc : g 0 = c := by simp [hw 0]
  have hwi : ∀ i, g (Pi.single i 1) - g 0 = w i := fun i ↦ by
    rw [hw (Pi.single i 1), hc]; simp [Pi.single_apply]
  rw [hw u, hc, add_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hc, hwi i]

private lemma sum_X_mul_totalDegree_le {N k : ℕ} (r₀ : Fin 3)
    (Q₀ : MvPolynomial (Fin 3 × Fin N) ℝ) (hQ₀ : Q₀.totalDegree ≤ k + 1)
    (Q₁ : Fin N → MvPolynomial (Fin 3 × Fin N) ℝ) (hQ₁ : ∀ i, (Q₁ i).totalDegree ≤ k) :
    (Q₀ + ∑ i : Fin N, MvPolynomial.X (r₀, i) * Q₁ i).totalDegree ≤ k + 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ₀ ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hX : (MvPolynomial.X (R := ℝ) (r₀, i)).totalDegree = 1 := MvPolynomial.totalDegree_X _
  have hi := hQ₁ i; rw [hX]; omega

private lemma sum_X_mul_support_bound {N : ℕ} (r₀ : Fin 3)
    (Q₀ : MvPolynomial (Fin 3 × Fin N) ℝ) (Q₁ : Fin N → MvPolynomial (Fin 3 × Fin N) ℝ)
    (bound : Fin 3 → ℕ)
    (hQ₀ : ∀ d ∈ Q₀.support, ∀ r : Fin 3, blockSum d r ≤ bound r)
    (hQ₁ : ∀ i, ∀ d ∈ (Q₁ i).support, blockSum d r₀ = 0 ∧ ∀ r : Fin 3, blockSum d r ≤ bound r)
    (hbr₀ : 1 ≤ bound r₀) :
    ∀ d ∈ (Q₀ + ∑ i : Fin N, MvPolynomial.X (r₀, i) * Q₁ i).support,
      ∀ r : Fin 3, blockSum d r ≤ bound r := by
  classical
  intro d hd r
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h0 | hS
  · exact hQ₀ d h0 r
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hS)
    obtain ⟨d₁, hd₁, d₂, hd₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hi)
    have hd₁s : d₁ = Finsupp.single (r₀, i) 1 := by
      rw [MvPolynomial.support_X] at hd₁; exact Finset.mem_singleton.mp hd₁
    obtain ⟨h0r, hball⟩ := hQ₁ i d₂ hd₂
    rw [← hadd, hd₁s, blockSum_single_add]
    split_ifs with heq
    · subst heq; simp [h0r, hbr₀]
    · exact (Nat.zero_add _).trans_le (hball r)

private lemma exists_poly_z {N : ℕ} (g : (Fin N → ℝ) → ℝ)
    (hg : ∃ (w : Fin N → ℝ) (c : ℝ), ∀ z, g z = (∑ k, w k * z k) + c) :
    ∃ P : MvPolynomial (Fin 3 × Fin N) ℝ, P.totalDegree ≤ 1 ∧
      (∀ d ∈ P.support, blockSum d 0 = 0 ∧ blockSum d 1 = 0 ∧ blockSum d 2 ≤ 1) ∧
      ∀ (x y z : Fin N → ℝ), MvPolynomial.eval (evalTriple x y z) P = g z := by
  classical
  let P : MvPolynomial (Fin 3 × Fin N) ℝ :=
    MvPolynomial.C (g 0) +
      ∑ k : Fin N, MvPolynomial.C (g (Pi.single k 1) - g 0) * MvPolynomial.X (2, k)
  refine ⟨P, ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · intro d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hC | hS
    · have h0 : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
      subst h0; simp [blockSum]
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hS)
      obtain ⟨d₁, hd₁, d₂, hd₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hk)
      have hd₁0 : d₁ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₁)
      have hd₂s : d₂ = Finsupp.single (2, k) 1 := by
        rw [MvPolynomial.support_X] at hd₂; exact Finset.mem_singleton.mp hd₂
      rw [← hadd, hd₁0, zero_add, hd₂s, ← add_zero (Finsupp.single ((2 : Fin 3), k) 1)]
      simp_rw [blockSum_single_add]; simp [blockSum]
  · intro x y z
    rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, evalTriple]
    exact (affine_expansion hg z).symm

private lemma exists_poly_yz {N : ℕ} (h : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hy : ∀ z, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ y, h y z = (∑ j, w j * y j) + c)
    (hz : ∀ y, ∃ (w : Fin N → ℝ) (c : ℝ), ∀ z, h y z = (∑ k, w k * z k) + c) :
    ∃ P : MvPolynomial (Fin 3 × Fin N) ℝ, P.totalDegree ≤ 2 ∧
      (∀ d ∈ P.support, blockSum d 0 = 0 ∧ blockSum d 1 ≤ 1 ∧ blockSum d 2 ≤ 1) ∧
      ∀ (x y z : Fin N → ℝ), MvPolynomial.eval (evalTriple x y z) P = h y z := by
  classical
  obtain ⟨Q₀, hQ₀deg, hQ₀sup, hQ₀ev⟩ := exists_poly_z (fun z ↦ h 0 z) (hz 0)
  have hdiff : ∀ j : Fin N, ∃ Q : MvPolynomial (Fin 3 × Fin N) ℝ, Q.totalDegree ≤ 1 ∧
      (∀ d ∈ Q.support, blockSum d 0 = 0 ∧ blockSum d 1 = 0 ∧ blockSum d 2 ≤ 1) ∧
      ∀ (x y z : Fin N → ℝ), MvPolynomial.eval (evalTriple x y z) Q =
        h (Pi.single j 1) z - h 0 z := fun j ↦ by
    refine exists_poly_z (fun z ↦ h (Pi.single j 1) z - h 0 z) ?_
    simpa [sub_eq_add_neg] using
      isAffineVec_add (hz (Pi.single j 1)) (isAffineVec_smul (-1) (hz 0))
  choose Q₁ hQ₁deg hQ₁sup hQ₁ev using hdiff
  let P : MvPolynomial (Fin 3 × Fin N) ℝ := Q₀ + ∑ j : Fin N, MvPolynomial.X (1, j) * Q₁ j
  refine ⟨P, sum_X_mul_totalDegree_le 1 Q₀ (hQ₀deg.trans (by omega)) Q₁ hQ₁deg, ?_, ?_⟩
  · have hbound := sum_X_mul_support_bound 1 Q₀ Q₁ ![0, 1, 1]
      (fun d hd r ↦ by
        obtain ⟨a0, a1, a2⟩ := hQ₀sup d hd; fin_cases r <;> simp [a0, a1, a2])
      (fun j d hd ↦ by
        obtain ⟨a0, a1, a2⟩ := hQ₁sup j d hd
        exact ⟨a1, fun r ↦ by fin_cases r <;> simp [a0, a1, a2]⟩) (by decide)
    intro d hd
    have h0 := hbound d hd 0; have h1 := hbound d hd 1; have h2 := hbound d hd 2
    exact ⟨Nat.eq_zero_of_le_zero h0, h1, h2⟩
  · intro x y z
    rw [MvPolynomial.eval_add, hQ₀ev x y z, MvPolynomial.eval_sum]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, evalTriple]
    simp_rw [hQ₁ev]
    simpa [mul_comm] using (affine_expansion (hy z) y).symm

/-- Equivalence with the polynomial characterization (`authorsample.tex`, lines 322–327):
`IsTriAffineScalar f` holds iff `f` is the evaluation of a multivariate polynomial
`P : MvPolynomial (Fin 3 × Fin N) ℝ` of total degree `≤ 3` and block-degree `≤ 1` in each of the
`x`-, `y`-, and `z`-variable blocks. -/
theorem isTriAffineScalar_iff_exists_mvPolynomial {N : ℕ}
    (f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    IsTriAffineScalar f ↔
      ∃ P : MvPolynomial (Fin 3 × Fin N) ℝ,
        P.totalDegree ≤ 3 ∧
        (∀ d ∈ P.support, ∀ r : Fin 3, (∑ i : Fin N, d (r, i)) ≤ 1) ∧
        ∀ (x y z : Fin N → ℝ), f x y z = MvPolynomial.eval
          (fun p ↦ match p.1 with | 0 => x p.2 | 1 => y p.2 | 2 => z p.2) P := by
  classical
  constructor
  · intro hf
    obtain ⟨R₀, hR₀deg, hR₀sup, hR₀ev⟩ :=
      exists_poly_yz (fun y z ↦ f 0 y z) (fun z ↦ hf.2.1 0 z) (fun y ↦ hf.2.2 0 y)
    have hdiff : ∀ i : Fin N, ∃ R : MvPolynomial (Fin 3 × Fin N) ℝ, R.totalDegree ≤ 2 ∧
        (∀ d ∈ R.support, blockSum d 0 = 0 ∧ blockSum d 1 ≤ 1 ∧ blockSum d 2 ≤ 1) ∧
        ∀ (x y z : Fin N → ℝ), MvPolynomial.eval (evalTriple x y z) R =
          f (Pi.single i 1) y z - f 0 y z := fun i ↦
      exists_poly_yz _
        (fun z ↦ by simpa [sub_eq_add_neg] using
          isAffineVec_add (hf.2.1 (Pi.single i 1) z) (isAffineVec_smul (-1) (hf.2.1 0 z)))
        (fun y ↦ by simpa [sub_eq_add_neg] using
          isAffineVec_add (hf.2.2 (Pi.single i 1) y) (isAffineVec_smul (-1) (hf.2.2 0 y)))
    choose R₁ hR₁deg hR₁sup hR₁ev using hdiff
    let P : MvPolynomial (Fin 3 × Fin N) ℝ := R₀ + ∑ i : Fin N, MvPolynomial.X (0, i) * R₁ i
    refine ⟨P, sum_X_mul_totalDegree_le 0 R₀ (hR₀deg.trans (by omega)) R₁ hR₁deg, ?_, ?_⟩
    · exact sum_X_mul_support_bound 0 R₀ R₁ (fun _ ↦ 1)
        (fun d hd r ↦ by
          obtain ⟨a0, a1, a2⟩ := hR₀sup d hd; fin_cases r <;> simp [a0, a1, a2])
        (fun i d hd ↦ by
          obtain ⟨a0, a1, a2⟩ := hR₁sup i d hd
          exact ⟨a0, fun r ↦ by fin_cases r <;> simp [a0, a1, a2]⟩) le_rfl
    · intro x y z
      change f x y z = MvPolynomial.eval (evalTriple x y z) P
      rw [MvPolynomial.eval_add, hR₀ev x y z, MvPolynomial.eval_sum]
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, evalTriple]
      simp_rw [hR₁ev]
      simpa [mul_comm] using affine_expansion (hf.1 y z) x
  · rintro ⟨P, _, hdeg, heval⟩
    have hf_eq : f = fun x y z ↦ MvPolynomial.eval (evalTriple x y z) P := by
      funext x y z; exact heval x y z
    rw [hf_eq]
    exact isTriAffineScalar_of_mvPolynomial P hdeg

end MvPolynomialEquiv

/-! ### 2c. Benchmark & Geometric Examples -/

section Examples

/-- The two-dimensional multilinear benchmark map from `authorsample.tex` (line 331),
`(x₁ y₂ z₅ + x₂ y₃ + y₅ + 1, x₁ + z₁)` in 0-based indices (`0, 1, 2, 4` for `1, 2, 3, 5`). -/
noncomputable def paperExampleMap (a : EuclideanSpace ℝ (Fin (3 * 5))) : Fin 2 → ℝ :=
  ![pointCloudX a 0 * pointCloudY a 1 * pointCloudZ a 4 +
      pointCloudX a 1 * pointCloudY a 2 + pointCloudY a 4 + 1,
    pointCloudX a 0 + pointCloudZ a 0]

theorem paperExampleMap_def (a : EuclideanSpace ℝ (Fin (3 * 5))) :
    paperExampleMap a =
      ![pointCloudX a 0 * pointCloudY a 1 * pointCloudZ a 4 +
          pointCloudX a 1 * pointCloudY a 2 + pointCloudY a 4 + 1,
        pointCloudX a 0 + pointCloudZ a 0] := by rfl

/-- Positive benchmark example (`authorsample.tex`, line 331): `paperExampleMap` satisfies
`IsPointCloudMultilinear`. -/
theorem isPointCloudMultilinear_paperExample :
    IsPointCloudMultilinear paperExampleMap := by
  intro j
  fin_cases j
  · simp only [paperExampleMap, pointCloudX_reassemblePointCloud,
      pointCloudY_reassemblePointCloud, pointCloudZ_reassemblePointCloud]
    exact (((isTriAffineScalar_mul_coordX_coordY_coordZ (0 : Fin 5) 1 4).add
      (isTriAffineScalar_mul_coordX_coordY (1 : Fin 5) 2)).add
      (isTriAffineScalar_coordY (4 : Fin 5))).add (isTriAffineScalar_const 1)
  · simp only [paperExampleMap, pointCloudX_reassemblePointCloud,
      pointCloudZ_reassemblePointCloud]
    exact (isTriAffineScalar_coordX (0 : Fin 5)).add (isTriAffineScalar_coordZ 0)

/-- Negative benchmark example (`authorsample.tex`, line 332): for `N ≥ 2`, `x₀ * x₁` is not
tri-affine. -/
theorem not_isTriAffineScalar_mul_x0_x1 {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsTriAffineScalar (fun (x _ _ : Fin N → ℝ) ↦ x ⟨0, by omega⟩ * x ⟨1, by omega⟩) := by
  classical
  intro hf
  obtain ⟨w, c, hw⟩ := hf.1 0 0
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hc : c = 0 := by simpa using (hw 0).symm
  have hw0 : w i0 = 0 := by
    have h := hw (Pi.single i0 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, hc, add_zero] at h
    simpa [i0, i1, h01.symm] using h.symm
  have hw1 : w i1 = 0 := by
    have h := hw (Pi.single i1 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, hc, add_zero] at h
    simpa [i0, i1, h01] using h.symm
  let v : Fin N → ℝ := Pi.single i0 1 + Pi.single i1 1
  have hboth := hw v
  dsimp only at hboth
  change v i0 * v i1 = (∑ i : Fin N, w i * v i) + c at hboth
  have hsum : (∑ i : Fin N, w i * v i) + c = 0 := by
    simp [v, mul_add, Finset.sum_add_distrib, Pi.single_apply, hw0, hw1, hc]
  have hlhs : v i0 * v i1 = 1 := by simp [v, h01, h01.symm]
  rw [hlhs, hsum] at hboth
  norm_num at hboth

/-- Point-cloud form of the negative benchmark example (`authorsample.tex`, line 332): for
`N ≥ 2`, `a ↦ ![pointCloudX a 0 * pointCloudX a 1]` is not multilinear. -/
theorem not_isPointCloudMultilinear_mul_x0_x1 {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsPointCloudMultilinear (fun (a : EuclideanSpace ℝ (Fin (3 * N))) (_ : Fin 1) ↦
      pointCloudX a ⟨0, by omega⟩ * pointCloudX a ⟨1, by omega⟩) := by
  intro hm
  have h0 := hm 0
  simp only [pointCloudX_reassemblePointCloud] at h0
  exact not_isTriAffineScalar_mul_x0_x1 hN h0

/-- Signed volume of a closed oriented triangular surface mesh with `N_T` triangles
`triangles : Fin N_T → Fin N × Fin N × Fin N` (`authorsample.tex`, eq. (338)). -/
noncomputable def meshSignedVolume {N N_T : ℕ} (triangles : Fin N_T → Fin N × Fin N × Fin N)
    (x y z : Fin N → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ h : Fin N_T,
    (- x (triangles h).2.2 * y (triangles h).2.1 * z (triangles h).1
     + x (triangles h).2.1 * y (triangles h).2.2 * z (triangles h).1
     + x (triangles h).2.2 * y (triangles h).1 * z (triangles h).2.1
     - x (triangles h).1 * y (triangles h).2.2 * z (triangles h).2.1
     - x (triangles h).2.1 * y (triangles h).1 * z (triangles h).2.2
     + x (triangles h).1 * y (triangles h).2.1 * z (triangles h).2.2)

theorem meshSignedVolume_def {N N_T : ℕ} (triangles : Fin N_T → Fin N × Fin N × Fin N)
    (x y z : Fin N → ℝ) :
    meshSignedVolume triangles x y z =
      (1 / 6 : ℝ) * ∑ h : Fin N_T,
        (- x (triangles h).2.2 * y (triangles h).2.1 * z (triangles h).1
         + x (triangles h).2.1 * y (triangles h).2.2 * z (triangles h).1
         + x (triangles h).2.2 * y (triangles h).1 * z (triangles h).2.1
         - x (triangles h).1 * y (triangles h).2.2 * z (triangles h).2.1
         - x (triangles h).2.1 * y (triangles h).1 * z (triangles h).2.2
         + x (triangles h).1 * y (triangles h).2.1 * z (triangles h).2.2) := by rfl

/-- Each triangle summand in eq. (338) equals the `3 × 3` determinant of the three vertex
row vectors `(x i, y i, z i)`, `(x j, y j, z j)`, `(x k, y k, z k)`. -/
theorem meshSignedVolume_summand_eq_det {N : ℕ} (x y z : Fin N → ℝ) (i j k : Fin N) :
    - x k * y j * z i + x j * y k * z i + x k * y i * z j -
        x i * y k * z j - x j * y i * z k + x i * y j * z k =
      (Matrix.of ![![x i, y i, z i], ![x j, y j, z j], ![x k, y k, z k]]).det := by
  rw [Matrix.det_fin_three]; simp; ring

/-- `meshSignedVolume` equals `(1 / 6)` times the sum of vertex-triple `3 × 3` determinants. -/
theorem meshSignedVolume_eq_sixth_sum_det {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N) (x y z : Fin N → ℝ) :
    meshSignedVolume triangles x y z = (1 / 6 : ℝ) * ∑ h : Fin N_T,
      (Matrix.of ![
        ![x (triangles h).1, y (triangles h).1, z (triangles h).1],
        ![x (triangles h).2.1, y (triangles h).2.1, z (triangles h).2.1],
        ![x (triangles h).2.2, y (triangles h).2.2, z (triangles h).2.2]]).det := by
  rw [meshSignedVolume_def]; congr 1
  exact Finset.sum_congr rfl fun h _ ↦
    meshSignedVolume_summand_eq_det x y z (triangles h).1 (triangles h).2.1 (triangles h).2.2

/-- The triangulated surface mesh signed volume is tri-affine in `(x, y, z)`. -/
theorem isTriAffineScalar_meshSignedVolume {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N) :
    IsTriAffineScalar (meshSignedVolume triangles) := by
  have hneg : ∀ i j k : Fin N,
      IsTriAffineScalar (fun (x y z : Fin N → ℝ) ↦ - x i * y j * z k) := fun i j k ↦ by
    simpa [neg_mul] using (isTriAffineScalar_mul_coordX_coordY_coordZ i j k).neg
  refine (isTriAffineScalar_sum (fun h x y z ↦
    - x (triangles h).2.2 * y (triangles h).2.1 * z (triangles h).1
    + x (triangles h).2.1 * y (triangles h).2.2 * z (triangles h).1
    + x (triangles h).2.2 * y (triangles h).1 * z (triangles h).2.1
    - x (triangles h).1 * y (triangles h).2.2 * z (triangles h).2.1
    - x (triangles h).2.1 * y (triangles h).1 * z (triangles h).2.2
    + x (triangles h).1 * y (triangles h).2.1 * z (triangles h).2.2) fun h ↦ ?_).smul (1 / 6)
  exact ((((((hneg (triangles h).2.2 (triangles h).2.1 (triangles h).1).add
    (isTriAffineScalar_mul_coordX_coordY_coordZ
      (triangles h).2.1 (triangles h).2.2 (triangles h).1)).add
    (isTriAffineScalar_mul_coordX_coordY_coordZ
      (triangles h).2.2 (triangles h).1 (triangles h).2.1)).sub
    (isTriAffineScalar_mul_coordX_coordY_coordZ
      (triangles h).1 (triangles h).2.2 (triangles h).2.1)).sub
    (isTriAffineScalar_mul_coordX_coordY_coordZ
      (triangles h).2.1 (triangles h).1 (triangles h).2.2)).add
    (isTriAffineScalar_mul_coordX_coordY_coordZ
      (triangles h).1 (triangles h).2.1 (triangles h).2.2))

/-- Signed mesh volume packaged as a 1-component constraint map on
`EuclideanSpace ℝ (Fin (3 * N))`. -/
noncomputable def meshSignedVolumeConstraint {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N)
    (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin 1 → ℝ :=
  fun _ ↦ meshSignedVolume triangles (pointCloudX a) (pointCloudY a) (pointCloudZ a)

theorem meshSignedVolumeConstraint_def {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N)
    (a : EuclideanSpace ℝ (Fin (3 * N))) :
    meshSignedVolumeConstraint triangles a =
      fun _ ↦ meshSignedVolume triangles (pointCloudX a) (pointCloudY a) (pointCloudZ a) := by rfl

@[simp, grind =]
theorem meshSignedVolumeConstraint_apply {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N)
    (a : EuclideanSpace ℝ (Fin (3 * N))) (j : Fin 1) :
    meshSignedVolumeConstraint triangles a j =
      meshSignedVolume triangles (pointCloudX a) (pointCloudY a) (pointCloudZ a) := by rfl

/-- The surface mesh volume constraint `meshSignedVolumeConstraint triangles` satisfies
`IsPointCloudMultilinear`. -/
theorem isPointCloudMultilinear_meshSignedVolume {N N_T : ℕ}
    (triangles : Fin N_T → Fin N × Fin N × Fin N) :
    IsPointCloudMultilinear (meshSignedVolumeConstraint triangles) := by
  intro _
  simpa only [meshSignedVolumeConstraint_apply, pointCloudX_reassemblePointCloud,
    pointCloudY_reassemblePointCloud, pointCloudZ_reassemblePointCloud] using
    isTriAffineScalar_meshSignedVolume triangles

/-- The barycenter expression from `authorsample.tex`, eq. (416):
`((1 / (3 * N)) ∑ xᵢ, (1 / (3 * N)) ∑ yᵢ, (1 / (3 * N)) ∑ zᵢ)`. -/
noncomputable def pointCloudBarycenter {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin 3 → ℝ :=
  ![(1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudX a i,
    (1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudY a i,
    (1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudZ a i]

theorem pointCloudBarycenter_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudBarycenter a =
      ![(1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudX a i,
        (1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudY a i,
        (1 / (3 * N : ℝ)) * ∑ i : Fin N, pointCloudZ a i] := by rfl

/-- The standard `N`-point centroid `((1 / N) ∑ xᵢ, (1 / N) ∑ yᵢ, (1 / N) ∑ zᵢ)`. -/
noncomputable def pointCloudCentroid {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin 3 → ℝ :=
  ![(1 / (N : ℝ)) * ∑ i : Fin N, pointCloudX a i,
    (1 / (N : ℝ)) * ∑ i : Fin N, pointCloudY a i,
    (1 / (N : ℝ)) * ∑ i : Fin N, pointCloudZ a i]

theorem pointCloudCentroid_def {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudCentroid a =
      ![(1 / (N : ℝ)) * ∑ i : Fin N, pointCloudX a i,
        (1 / (N : ℝ)) * ∑ i : Fin N, pointCloudY a i,
        (1 / (N : ℝ)) * ∑ i : Fin N, pointCloudZ a i] := by rfl

/-- The eq. (416) barycenter equals one-third of the `N`-point centroid. -/
theorem pointCloudBarycenter_eq_smul_centroid {N : ℕ} (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudBarycenter a = (1 / 3 : ℝ) • pointCloudCentroid a := by
  ext j; fin_cases j <;> simp [pointCloudBarycenter, pointCloudCentroid] <;> ring

/-- The eq. (416) barycenter map satisfies `IsPointCloudMultilinear`. -/
theorem isPointCloudMultilinear_pointCloudBarycenter (N : ℕ) :
    IsPointCloudMultilinear (pointCloudBarycenter (N := N)) := by
  intro j; fin_cases j
  · simp only [pointCloudBarycenter, pointCloudX_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordX i).smul (1 / (3 * N : ℝ))
  · simp only [pointCloudBarycenter, pointCloudY_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordY i).smul (1 / (3 * N : ℝ))
  · simp only [pointCloudBarycenter, pointCloudZ_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordZ i).smul (1 / (3 * N : ℝ))

/-- The standard `N`-point centroid satisfies `IsPointCloudMultilinear`. -/
theorem isPointCloudMultilinear_pointCloudCentroid (N : ℕ) :
    IsPointCloudMultilinear (pointCloudCentroid (N := N)) := by
  intro j; fin_cases j
  · simp only [pointCloudCentroid, pointCloudX_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordX i).smul (1 / (N : ℝ))
  · simp only [pointCloudCentroid, pointCloudY_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordY i).smul (1 / (N : ℝ))
  · simp only [pointCloudCentroid, pointCloudZ_reassemblePointCloud]
    exact (isTriAffineScalar_sum _ fun i ↦ isTriAffineScalar_coordZ i).smul (1 / (N : ℝ))

end Examples

/-! ### 3. Algorithm 2.1: Restricted Jacobians, Errata, Repair, Exactness & 3D Mesh Witness -/

section RestrictedMatrices

/-- Restricted Jacobian matrix `A_{yz} ∈ ℝ^{l × N}` of `b` with respect to `x` at fixed
`(y, z)` (`authorsample.tex`, Step 3 of Algorithm 2.1). -/
noncomputable def restrictMatrixX {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (y z : Fin N → ℝ) : Matrix (Fin l) (Fin N) ℝ :=
  Matrix.of fun j i ↦
    b (reassemblePointCloud (Pi.single i 1) y z) j - b (reassemblePointCloud 0 y z) j

/-- Restricted Jacobian matrix `A_{xz} ∈ ℝ^{l × N}` of `b` with respect to `y` at fixed
`(x, z)` (`authorsample.tex`, Step 6 of Algorithm 2.1). -/
noncomputable def restrictMatrixY {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (x z : Fin N → ℝ) : Matrix (Fin l) (Fin N) ℝ :=
  Matrix.of fun j i ↦
    b (reassemblePointCloud x (Pi.single i 1) z) j - b (reassemblePointCloud x 0 z) j

/-- Restricted Jacobian matrix `A_{xy} ∈ ℝ^{l × N}` of `b` with respect to `z` at fixed
`(x, y)` (`authorsample.tex`, Step 9 of Algorithm 2.1). -/
noncomputable def restrictMatrixZ {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (x y : Fin N → ℝ) : Matrix (Fin l) (Fin N) ℝ :=
  Matrix.of fun j i ↦
    b (reassemblePointCloud x y (Pi.single i 1)) j - b (reassemblePointCloud x y 0) j

theorem restrictMatrixX_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (y z : Fin N → ℝ) :
    restrictMatrixX b y z = Matrix.of fun j i ↦
      b (reassemblePointCloud (Pi.single i 1) y z) j - b (reassemblePointCloud 0 y z) j := by rfl
theorem restrictMatrixY_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (x z : Fin N → ℝ) :
    restrictMatrixY b x z = Matrix.of fun j i ↦
      b (reassemblePointCloud x (Pi.single i 1) z) j - b (reassemblePointCloud x 0 z) j := by rfl
theorem restrictMatrixZ_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (x y : Fin N → ℝ) :
    restrictMatrixZ b x y = Matrix.of fun j i ↦
      b (reassemblePointCloud x y (Pi.single i 1)) j - b (reassemblePointCloud x y 0) j := by rfl

@[simp, grind =] theorem restrictMatrixX_apply {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) (y z : Fin N → ℝ) (j : Fin l) (i : Fin N) :
    restrictMatrixX b y z j i =
      b (reassemblePointCloud (Pi.single i 1) y z) j - b (reassemblePointCloud 0 y z) j := by rfl
@[simp, grind =] theorem restrictMatrixY_apply {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) (x z : Fin N → ℝ) (j : Fin l) (i : Fin N) :
    restrictMatrixY b x z j i =
      b (reassemblePointCloud x (Pi.single i 1) z) j - b (reassemblePointCloud x 0 z) j := by rfl
@[simp, grind =] theorem restrictMatrixZ_apply {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) (x y : Fin N → ℝ) (j : Fin l) (i : Fin N) :
    restrictMatrixZ b x y j i =
      b (reassemblePointCloud x y (Pi.single i 1)) j - b (reassemblePointCloud x y 0) j := by rfl

/-- Affine representation of `b` in the `x`-block via `restrictMatrixX`. -/
theorem pointCloud_eq_restrictMatrixX_mulVec_add {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x y z : Fin N → ℝ) :
    b (reassemblePointCloud x y z) =
      (restrictMatrixX b y z).mulVec x + b (reassemblePointCloud 0 y z) := by
  ext j; simpa [Matrix.mulVec, dotProduct, add_comm] using affine_expansion ((hb j).1 y z) x

/-- Affine representation of `b` in the `y`-block via `restrictMatrixY`. -/
theorem pointCloud_eq_restrictMatrixY_mulVec_add {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x y z : Fin N → ℝ) :
    b (reassemblePointCloud x y z) =
      (restrictMatrixY b x z).mulVec y + b (reassemblePointCloud x 0 z) := by
  ext j; simpa [Matrix.mulVec, dotProduct, add_comm] using affine_expansion ((hb j).2.1 x z) y

/-- Affine representation of `b` in the `z`-block via `restrictMatrixZ`. -/
theorem pointCloud_eq_restrictMatrixZ_mulVec_add {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x y z : Fin N → ℝ) :
    b (reassemblePointCloud x y z) =
      (restrictMatrixZ b x y).mulVec z + b (reassemblePointCloud x y 0) := by
  ext j; simpa [Matrix.mulVec, dotProduct, add_comm] using affine_expansion ((hb j).2.2 x y) z

/-- Exact increment formula for `b` under a perturbation `δx` of the `x`-block. -/
theorem pointCloud_add_x_eq {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x δx y z : Fin N → ℝ) :
    b (reassemblePointCloud (x + δx) y z) =
      b (reassemblePointCloud x y z) + (restrictMatrixX b y z).mulVec δx := by
  rw [pointCloud_eq_restrictMatrixX_mulVec_add hb (x + δx) y z,
    pointCloud_eq_restrictMatrixX_mulVec_add hb x y z, Matrix.mulVec_add]
  abel

/-- Exact increment formula for `b` under a perturbation `δy` of the `y`-block. -/
theorem pointCloud_add_y_eq {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x y δy z : Fin N → ℝ) :
    b (reassemblePointCloud x (y + δy) z) =
      b (reassemblePointCloud x y z) + (restrictMatrixY b x z).mulVec δy := by
  rw [pointCloud_eq_restrictMatrixY_mulVec_add hb x (y + δy) z,
    pointCloud_eq_restrictMatrixY_mulVec_add hb x y z, Matrix.mulVec_add]
  abel

/-- Exact increment formula for `b` under a perturbation `δz` of the `z`-block. -/
theorem pointCloud_add_z_eq {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (x y z δz : Fin N → ℝ) :
    b (reassemblePointCloud x y (z + δz)) =
      b (reassemblePointCloud x y z) + (restrictMatrixZ b x y).mulVec δz := by
  rw [pointCloud_eq_restrictMatrixZ_mulVec_add hb x y (z + δz),
    pointCloud_eq_restrictMatrixZ_mulVec_add hb x y z, Matrix.mulVec_add]
  abel

end RestrictedMatrices

section ErrataCounterexamples

/-- **Algorithm 2.1 Erratum 1 (`authorsample.tex`, eqs. (361), (367), (373))**: whenever `l < N`,
the column-Gram matrix `Aᵀ * A : Matrix (Fin N) (Fin N) ℝ` is singular (`det (Aᵀ * A) = 0`), so
`(Aᵀ * A)⁻¹` does not exist. -/
theorem errata_alg21_gramCol_det_eq_zero_of_lt {l N : ℕ} (h : l < N)
    (A : Matrix (Fin l) (Fin N) ℝ) :
    (A.transpose * A).det = 0 := by
  have hnot_inj : ¬ Function.Injective (Matrix.toLin' A) := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 : Module.finrank ℝ (LinearMap.range (Matrix.toLin' A)) ≤
        Module.finrank ℝ (Fin l → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at h1 h2; omega
  have hker : ∃ v : Fin N → ℝ, v ≠ 0 ∧ Matrix.toLin' A v = 0 := by
    by_contra hnone; push Not at hnone
    exact hnot_inj ((injective_iff_map_eq_zero (Matrix.toLin' A)).mpr fun v hv ↦ by
      by_contra hv0; exact hnone v hv0 hv)
  obtain ⟨v, hv0, hv⟩ := hker
  have hmul : A.mulVec v = 0 := by simpa [Matrix.toLin'_apply] using hv
  refine (Matrix.exists_mulVec_eq_zero_iff (M := A.transpose * A)).mp ⟨v, hv0, ?_⟩
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]

/-- Corollary of `errata_alg21_gramCol_det_eq_zero_of_lt`: `Aᵀ * A` is never a unit when `l < N`. -/
theorem errata_alg21_not_isUnit_gramCol {l N : ℕ} (h : l < N)
    (A : Matrix (Fin l) (Fin N) ℝ) :
    ¬ IsUnit (A.transpose * A) := by
  rw [Matrix.isUnit_iff_isUnit_det, errata_alg21_gramCol_det_eq_zero_of_lt h A]
  exact not_isUnit_zero

/-- **Algorithm 2.1 Erratum 2 (`authorsample.tex`, eqs. (361), (367), (373))**: even for a square
invertible `2 × 2` nonsymmetric matrix `A` (where `A.transpose * A` is also invertible), the
printed formula `(Aᵀ * A)⁻¹ *ᵥ (A *ᵥ rhs)` fails to satisfy `A *ᵥ δx = rhs`. -/
theorem errata_alg21_printedFormula_fails_square_nonsymm :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let rhs : Fin 2 → ℝ := ![(1 : ℝ), 0]
    IsUnit A.det ∧ IsUnit (A.transpose * A).det ∧
      A.mulVec ((A.transpose * A)⁻¹.mulVec (A.mulVec rhs)) ≠ rhs := by
  intro A rhs
  have hdetA : A.det = 1 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hAtA : A.transpose * A = Matrix.of ![![(1 : ℝ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdetAtA : (A.transpose * A).det = 1 := by rw [hAtA, Matrix.det_fin_two]; norm_num
  have hinvAtA : (A.transpose * A)⁻¹ = Matrix.of ![![(2 : ℝ), -1], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [hAtA]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨by rw [hdetA]; exact isUnit_one, by rw [hdetAtA]; exact isUnit_one, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  rw [hinvAtA] at h1
  simp only [A, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  norm_num at h1

end ErrataCounterexamples

section RepairedAlgorithm

/-- Repaired minimum-norm right-pseudoinverse step `δu = Aᵀ (A Aᵀ)⁻¹ rhs` solving
`min ‖δu‖²` subject to `A δu = rhs` (`authorsample.tex`, Algorithm 2.1, eqs. (353)–(358)). -/
noncomputable def minNormRightStep {l N : ℕ} (A : Matrix (Fin l) (Fin N) ℝ)
    (rhs : Fin l → ℝ) : Fin N → ℝ :=
  A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec rhs)

theorem minNormRightStep_def {l N : ℕ} (A : Matrix (Fin l) (Fin N) ℝ) (rhs : Fin l → ℝ) :
    minNormRightStep A rhs = A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec rhs) := by rfl
@[simp, grind =] theorem minNormRightStep_zero {l N : ℕ} (A : Matrix (Fin l) (Fin N) ℝ) :
    minNormRightStep A 0 = 0 := by simp [minNormRightStep]
theorem minNormRightStep_add {l N : ℕ} (A : Matrix (Fin l) (Fin N) ℝ) (r₁ r₂ : Fin l → ℝ) :
    minNormRightStep A (r₁ + r₂) = minNormRightStep A r₁ + minNormRightStep A r₂ := by
  simp [minNormRightStep, Matrix.mulVec_add]
theorem minNormRightStep_smul {l N : ℕ} (A : Matrix (Fin l) (Fin N) ℝ) (s : ℝ)
    (rhs : Fin l → ℝ) :
    minNormRightStep A (s • rhs) = s • minNormRightStep A rhs := by
  simp [minNormRightStep, Matrix.mulVec_smul]

/-- When `A * Aᵀ` is invertible (`IsUnit (A * A.transpose).det`), `minNormRightStep A rhs`
satisfies `A *ᵥ (minNormRightStep A rhs) = rhs`. -/
theorem mulVec_minNormRightStep {l N : ℕ} {A : Matrix (Fin l) (Fin N) ℝ}
    (hA : IsUnit (A * A.transpose).det) (rhs : Fin l → ℝ) :
    A.mulVec (minNormRightStep A rhs) = rhs := by
  rw [minNormRightStep_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

/-- Pythagorean squared-norm splitting for `minNormRightStep`: any feasible `w` satisfying
`A *ᵥ w = rhs` obeys `∑ i, w i ^ 2 = ∑ i, minNormRightStep A rhs i ^ 2 + ∑ i, (w - u) i ^ 2`. -/
theorem sum_sq_eq_sum_sq_minNormRightStep_add {l N : ℕ} {A : Matrix (Fin l) (Fin N) ℝ}
    (hA : IsUnit (A * A.transpose).det) {rhs : Fin l → ℝ} {w : Fin N → ℝ}
    (hw : A.mulVec w = rhs) :
    (∑ i : Fin N, w i ^ 2) =
      (∑ i : Fin N, minNormRightStep A rhs i ^ 2) +
        (∑ i : Fin N, (w i - minNormRightStep A rhs i) ^ 2) := by
  let u := minNormRightStep A rhs
  let y := (A * A.transpose)⁻¹.mulVec rhs
  have hu_eq : u = A.transpose.mulVec y := by rfl
  have hdiff_null : A.mulVec (w - u) = 0 := by
    rw [Matrix.mulVec_sub, hw, mulVec_minNormRightStep hA rhs, sub_self]
  have horth : (∑ i : Fin N, u i * (w i - u i)) = 0 := by
    have hdot : u ⬝ᵥ (w - u) = 0 := by
      calc u ⬝ᵥ (w - u)
          = (w - u) ⬝ᵥ (A.transpose.mulVec y) := by rw [dotProduct_comm, hu_eq]
        _ = (A.mulVec (w - u)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = 0 := by rw [hdiff_null, zero_dotProduct]
    simpa [dotProduct] using hdot
  have hsq : ∀ i : Fin N, w i ^ 2 = u i ^ 2 + (w i - u i) ^ 2 + 2 * (u i * (w i - u i)) :=
    fun i ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  rfl

/-- Minimum-norm optimality (`≤`) of `minNormRightStep A rhs` among all feasible `w` satisfying
`A *ᵥ w = rhs`. -/
theorem sum_sq_minNormRightStep_le {l N : ℕ} {A : Matrix (Fin l) (Fin N) ℝ}
    (hA : IsUnit (A * A.transpose).det) {rhs : Fin l → ℝ} {w : Fin N → ℝ}
    (hw : A.mulVec w = rhs) :
    (∑ i : Fin N, minNormRightStep A rhs i ^ 2) ≤ ∑ i : Fin N, w i ^ 2 := by
  rw [sum_sq_eq_sum_sq_minNormRightStep_add hA hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict minimum-norm uniqueness (`<`) of `minNormRightStep A rhs`: every feasible `w` distinct
from `minNormRightStep A rhs` has strictly larger squared Euclidean norm. -/
theorem sum_sq_minNormRightStep_lt {l N : ℕ} {A : Matrix (Fin l) (Fin N) ℝ}
    (hA : IsUnit (A * A.transpose).det) {rhs : Fin l → ℝ} {w : Fin N → ℝ}
    (hw : A.mulVec w = rhs) (hne : w ≠ minNormRightStep A rhs) :
    (∑ i : Fin N, minNormRightStep A rhs i ^ 2) < ∑ i : Fin N, w i ^ 2 := by
  rw [sum_sq_eq_sum_sq_minNormRightStep_add hA hw]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, w i₀ ≠ minNormRightStep A rhs i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hpos : 0 < ∑ i : Fin N, (w i - minNormRightStep A rhs i) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  linarith

/-- Updated `x`-coordinates after Steps 1–5 of Algorithm 2.1. -/
noncomputable def enforceStepX {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  pointCloudX a + minNormRightStep (restrictMatrixX b (pointCloudY a) (pointCloudZ a))
    ((1 / 3 : ℝ) • (c - b a))

/-- Updated `y`-coordinates after Steps 6–8 of Algorithm 2.1. -/
noncomputable def enforceStepY {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  pointCloudY a + minNormRightStep (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a))
    ((1 / 3 : ℝ) • (c - b a))

/-- Updated `z`-coordinates after Steps 9–11 of Algorithm 2.1. -/
noncomputable def enforceStepZ {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) : Fin N → ℝ :=
  pointCloudZ a +
    minNormRightStep (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a))
      ((1 / 3 : ℝ) • (c - b a))

/-- Repaired Algorithm 2.1 (`authorsample.tex`, Steps 1–13) enforcing the
multilinear constraint `b ã = c` in one sequential pass over the `x`, `y`, and `z` coordinate
blocks via `minNormRightStep`. -/
noncomputable def enforceMultilinearConstraint {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  reassemblePointCloud (enforceStepX b c a) (enforceStepY b c a) (enforceStepZ b c a)

theorem enforceStepX_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    enforceStepX b c a = pointCloudX a +
      minNormRightStep (restrictMatrixX b (pointCloudY a) (pointCloudZ a))
        ((1 / 3 : ℝ) • (c - b a)) := by rfl
theorem enforceStepY_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    enforceStepY b c a = pointCloudY a +
      minNormRightStep (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a))
        ((1 / 3 : ℝ) • (c - b a)) := by rfl
theorem enforceStepZ_def {N l : ℕ} (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    enforceStepZ b c a = pointCloudZ a +
      minNormRightStep (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a))
        ((1 / 3 : ℝ) • (c - b a)) := by rfl
theorem enforceMultilinearConstraint_def {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    enforceMultilinearConstraint b c a =
      reassemblePointCloud (enforceStepX b c a) (enforceStepY b c a) (enforceStepZ b c a) := by rfl

@[simp, grind =] theorem pointCloudX_enforceMultilinearConstraint {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudX (enforceMultilinearConstraint b c a) = enforceStepX b c a := by
  simp [enforceMultilinearConstraint]
@[simp, grind =] theorem pointCloudY_enforceMultilinearConstraint {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudY (enforceMultilinearConstraint b c a) = enforceStepY b c a := by
  simp [enforceMultilinearConstraint]
@[simp, grind =] theorem pointCloudZ_enforceMultilinearConstraint {N l : ℕ}
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ))
    (c : Fin l → ℝ) (a : EuclideanSpace ℝ (Fin (3 * N))) :
    pointCloudZ (enforceMultilinearConstraint b c a) = enforceStepZ b c a := by
  simp [enforceMultilinearConstraint]

/-- After the `x`-update, `b` advances by `(1 / 3) • (c - b a)`. -/
theorem enforceMultilinearConstraint_eval_stepX {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (c : Fin l → ℝ)
    (a : EuclideanSpace ℝ (Fin (3 * N)))
    (hx : IsUnit (restrictMatrixX b (pointCloudY a) (pointCloudZ a) *
      (restrictMatrixX b (pointCloudY a) (pointCloudZ a)).transpose).det) :
    b (reassemblePointCloud (enforceStepX b c a) (pointCloudY a) (pointCloudZ a)) =
      b a + (1 / 3 : ℝ) • (c - b a) := by
  rw [enforceStepX_def, pointCloud_add_x_eq hb, mulVec_minNormRightStep hx,
    reassemblePointCloud_pointCloudXYZ]

/-- After the `y`-update, `b` advances by `(2 / 3) • (c - b a)`. -/
theorem enforceMultilinearConstraint_eval_stepY {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (c : Fin l → ℝ)
    (a : EuclideanSpace ℝ (Fin (3 * N)))
    (hx : IsUnit (restrictMatrixX b (pointCloudY a) (pointCloudZ a) *
      (restrictMatrixX b (pointCloudY a) (pointCloudZ a)).transpose).det)
    (hy : IsUnit (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a) *
      (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a)).transpose).det) :
    b (reassemblePointCloud (enforceStepX b c a) (enforceStepY b c a) (pointCloudZ a)) =
      b a + (2 / 3 : ℝ) • (c - b a) := by
  rw [enforceStepY_def, pointCloud_add_y_eq hb, mulVec_minNormRightStep hy,
    enforceMultilinearConstraint_eval_stepX hb c a hx]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Exact One-Pass Constraint Enforcement Theorem (Repaired Algorithm 2.1)**: if `b` is
component-wise multilinear (`IsPointCloudMultilinear b`) and the three sequential row-Gram matrices
`A_yz * A_yzᵀ`, `A_xz * A_xzᵀ`, `A_xy * A_xyᵀ` are nonsingular, then one pass of
`enforceMultilinearConstraint b c a` satisfies `b (enforceMultilinearConstraint b c a) = c`
exactly. -/
theorem enforceMultilinearConstraint_eq_target {N l : ℕ}
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)}
    (hb : IsPointCloudMultilinear b) (c : Fin l → ℝ)
    (a : EuclideanSpace ℝ (Fin (3 * N)))
    (hx : IsUnit (restrictMatrixX b (pointCloudY a) (pointCloudZ a) *
      (restrictMatrixX b (pointCloudY a) (pointCloudZ a)).transpose).det)
    (hy : IsUnit (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a) *
      (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a)).transpose).det)
    (hz : IsUnit (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a) *
      (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a)).transpose).det) :
    b (enforceMultilinearConstraint b c a) = c := by
  rw [enforceMultilinearConstraint_def, enforceStepZ_def, pointCloud_add_z_eq hb,
    mulVec_minNormRightStep hz, enforceMultilinearConstraint_eval_stepY hb c a hx hy]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

end RepairedAlgorithm

/-! ### 4. Concrete Non-Degenerate 3D Tetrahedron Surface Mesh Witness -/

section TetrahedronWitness

/-- Outwardly oriented triangular faces of the standard 4-vertex tetrahedron in `ℝ^3` with
vertices `(0,0,0), (1,0,0), (0,1,0), (0,0,1)`. -/
def tetrahedronTriangles : Fin 4 → Fin 4 × Fin 4 × Fin 4 :=
  ![(1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1)]

/-- Initial vertex point cloud `[(0,0,0), (1,0,0), (0,1,0), (0,0,1)]` in `ℝ^{3·4}`. -/
noncomputable def tetrahedronVertices : EuclideanSpace ℝ (Fin (3 * 4)) :=
  reassemblePointCloud ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]

private lemma tetrahedron_vol_eval (x y z : Fin 4 → ℝ) :
    meshSignedVolume tetrahedronTriangles x y z =
      (1 / 6 : ℝ) * (
        (x 1 - x 0) * ((y 2 - y 0) * (z 3 - z 0) - (y 3 - y 0) * (z 2 - z 0)) +
        (x 2 - x 0) * ((y 3 - y 0) * (z 1 - z 0) - (y 1 - y 0) * (z 3 - z 0)) +
        (x 3 - x 0) * ((y 1 - y 0) * (z 2 - z 0) - (y 2 - y 0) * (z 1 - z 0))) := by
  simp [meshSignedVolume_def, tetrahedronTriangles, Fin.sum_univ_four]
  ring

/-- The standard unit tetrahedron has signed volume `1 / 6`. -/
theorem tetrahedronVertices_signedVolume :
    meshSignedVolume tetrahedronTriangles (pointCloudX tetrahedronVertices)
      (pointCloudY tetrahedronVertices) (pointCloudZ tetrahedronVertices) = 1 / 6 := by
  rw [tetrahedron_vol_eval]; simp [tetrahedronVertices]

private lemma isUnit_fin_one_gram_of_entry_ne_zero {N : ℕ}
    (A : Matrix (Fin 1) (Fin N) ℝ) (i₀ : Fin N) (hi₀ : A 0 i₀ ≠ 0) :
    IsUnit (A * A.transpose).det := by
  rw [Matrix.det_fin_one, Matrix.mul_apply]
  have hsum : ∑ k : Fin N, A 0 k * A.transpose k 0 = ∑ k : Fin N, (A 0 k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.transpose_apply, sq]
  rw [hsum]
  exact Ne.isUnit (ne_of_gt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩))

private lemma minNormRightStep_fin_one {N : ℕ} (A : Matrix (Fin 1) (Fin N) ℝ) {r : ℝ}
    (hr : r ≠ 0) (hdot : ∑ k : Fin N, A 0 k * A 0 k = r) (rhs : Fin 1 → ℝ) :
    minNormRightStep A rhs = fun k ↦ (rhs 0 / r) * A 0 k := by
  have hAA : A * A.transpose = Matrix.of ![![r]] := by
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdot
  have hinv : (A * A.transpose)⁻¹ = Matrix.of ![![r⁻¹]] := by
    rw [hAA]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hr]
  ext k
  rw [minNormRightStep_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.transpose_apply, hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  simp [div_eq_mul_inv]
  ring

/-- Concrete non-degenerate 3D tetrahedron witness: all three sequential `1 × 4` row-Gram
matrices are nonsingular, and one pass of `enforceMultilinearConstraint` enforces exact target
signed volume `1`. -/
theorem tetrahedronMesh_enforceVolume_eq_one :
    let b := meshSignedVolumeConstraint tetrahedronTriangles
    let a := tetrahedronVertices
    let c : Fin 1 → ℝ := ![1]
    IsPointCloudMultilinear b ∧
    b a = ![1 / 6] ∧
    IsUnit (restrictMatrixX b (pointCloudY a) (pointCloudZ a) *
      (restrictMatrixX b (pointCloudY a) (pointCloudZ a)).transpose).det ∧
    IsUnit (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a) *
      (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a)).transpose).det ∧
    IsUnit (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a) *
      (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a)).transpose).det ∧
    b (enforceMultilinearConstraint b c a) = c := by
  intro b a c
  have hmult : IsPointCloudMultilinear b := isPointCloudMultilinear_meshSignedVolume _
  have hba : b a = ![1 / 6] := by
    ext j; fin_cases j
    simpa [b, a, meshSignedVolumeConstraint_apply] using tetrahedronVertices_signedVolume
  have hb_eval : ∀ x y z : Fin 4 → ℝ, b (reassemblePointCloud x y z) 0 =
      (1 / 6 : ℝ) * (
        (x 1 - x 0) * ((y 2 - y 0) * (z 3 - z 0) - (y 3 - y 0) * (z 2 - z 0)) +
        (x 2 - x 0) * ((y 3 - y 0) * (z 1 - z 0) - (y 1 - y 0) * (z 3 - z 0)) +
        (x 3 - x 0) * ((y 1 - y 0) * (z 2 - z 0) - (y 2 - y 0) * (z 1 - z 0))) := by
    intro x y z; simp [b, meshSignedVolumeConstraint_apply, tetrahedron_vol_eval]
  have hx0 : pointCloudX a = ![0, 1, 0, 0] := by simp [a, tetrahedronVertices]
  have hy0 : pointCloudY a = ![0, 0, 1, 0] := by simp [a, tetrahedronVertices]
  have hz0 : pointCloudZ a = ![0, 0, 0, 1] := by simp [a, tetrahedronVertices]
  let Ayz := restrictMatrixX b (pointCloudY a) (pointCloudZ a)
  have hAyz : Ayz 0 = ![-1 / 6, 1 / 6, 0, 0] := by
    ext k; fin_cases k <;> simp [Ayz, restrictMatrixX_apply, hb_eval, hy0, hz0]; norm_num
  have hx : IsUnit (Ayz * Ayz.transpose).det :=
    isUnit_fin_one_gram_of_entry_ne_zero Ayz 1 (by rw [hAyz]; norm_num)
  have hx1 : enforceStepX b c a = ![-5 / 6, 11 / 6, 0, 0] := by
    have hstep := minNormRightStep_fin_one Ayz (r := (1 / 18 : ℝ)) (by norm_num)
      (by simp [Fin.sum_univ_four, hAyz]; norm_num) ((1 / 3 : ℝ) • (c - b a))
    ext k
    change pointCloudX a k + minNormRightStep Ayz ((1 / 3 : ℝ) • (c - b a)) k = _
    rw [hstep]
    fin_cases k <;> simp [hx0, c, hba, show Ayz 0 = ![-1 / 6, 1 / 6, 0, 0] from hAyz] <;> norm_num
  let Axz := restrictMatrixY b (enforceStepX b c a) (pointCloudZ a)
  have hAxz : Axz 0 = ![-11 / 36, -5 / 36, 4 / 9, 0] := by
    ext k; fin_cases k <;> simp [Axz, restrictMatrixY_apply, hb_eval, hx1, hz0] <;> norm_num
  have hy : IsUnit (Axz * Axz.transpose).det :=
    isUnit_fin_one_gram_of_entry_ne_zero Axz 2 (by rw [hAxz]; norm_num)
  have hy1 : enforceStepY b c a = ![-55 / 201, -25 / 201, 281 / 201, 0] := by
    have hstep := minNormRightStep_fin_one Axz (r := (67 / 216 : ℝ)) (by norm_num)
      (by simp [Fin.sum_univ_four, hAxz]; norm_num) ((1 / 3 : ℝ) • (c - b a))
    ext k
    change pointCloudY a k + minNormRightStep Axz ((1 / 3 : ℝ) • (c - b a)) k = _
    rw [hstep]
    fin_cases k <;> simp [hy0, c, hba, show Axz 0 = ![-11 / 36, -5 / 36, 4 / 9, 0] from hAxz] <;>
      norm_num
  let Axy := restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a)
  have hAxy3 : Axy 0 3 = 871 / 1206 := by
    simp [Axy, restrictMatrixZ_apply, hb_eval, hx1, hy1]; norm_num
  have hz : IsUnit (Axy * Axy.transpose).det :=
    isUnit_fin_one_gram_of_entry_ne_zero Axy 3 (by rw [hAxy3]; norm_num)
  exact ⟨hmult, hba, hx, hy, hz, enforceMultilinearConstraint_eq_target hmult c a hx hy hz⟩

/-- Existential witness form of `tetrahedronMesh_enforceVolume_eq_one` demonstrating joint
inhabitation and exactness of `enforceMultilinearConstraint` on a non-degenerate 4-vertex
tetrahedron mesh in `ℝ^3`. -/
theorem exists_tetrahedronMesh_enforceVolume_witness :
    ∃ (triangles : Fin 4 → Fin 4 × Fin 4 × Fin 4)
      (a : EuclideanSpace ℝ (Fin (3 * 4))) (c : Fin 1 → ℝ),
      let b := meshSignedVolumeConstraint triangles
      IsPointCloudMultilinear b ∧
      b a = ![1 / 6] ∧
      c = ![1] ∧
      IsUnit (restrictMatrixX b (pointCloudY a) (pointCloudZ a) *
        (restrictMatrixX b (pointCloudY a) (pointCloudZ a)).transpose).det ∧
      IsUnit (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a) *
        (restrictMatrixY b (enforceStepX b c a) (pointCloudZ a)).transpose).det ∧
      IsUnit (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a) *
        (restrictMatrixZ b (enforceStepX b c a) (enforceStepY b c a)).transpose).det ∧
      b (enforceMultilinearConstraint b c a) = c := by
  obtain ⟨hmult, hba, hx, hy, hz, heq⟩ := tetrahedronMesh_enforceVolume_eq_one
  exact ⟨tetrahedronTriangles, tetrahedronVertices, ![1], hmult, hba, rfl, hx, hy, hz, heq⟩

end TetrahedronWitness

end Papers.arxiv_2506_09721
