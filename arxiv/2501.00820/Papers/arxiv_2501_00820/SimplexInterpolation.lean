module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simplicial Piecewise Linear Interpolation, Hessian Error, and Section 4 Lipschitz Analysis

Formalizes Sections 3 and 4 of `arXiv:2501.00820` (`ms.tex`, lines 165–337):
- Barycentric coordinates, volume/determinant ratios, and affine interpolation `Lin_{h,i}` on an
  arbitrary nondegenerate `n`-simplex in `EuclideanSpace ℝ (Fin n)`.
- Second-order Taylor Hessian error bound `(1 / 2) * ‖∇²f(ξ)‖ * (diam C)^2` and uniform
  convergence over shrinking simplicial partitions.
- Section 4 Lipschitz analysis: exact `|a| ≤ L` and global `L_pwl ≤ L` in dimension `n = 1`,
  compiling smooth globally `1`-Lipschitz counterexample for every `n ≥ 2` on
  `Affine.Simplex.stdEuclideanSimplex n` (showing `‖a‖ > L`), and sharp aspect-ratio bounds
  `‖a‖ ≤ L * s.aspectRatio` and `‖a - ∇f(c)‖ = O(AR(s) * diam(s))`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_00820

/-! ### Section 3: Barycentric Coordinates and Affine Simplicial Interpolation -/

section SimplicialInterpolation

variable {n : ℕ}

/-- Barycentric coordinate weights `λ : Fin (n + 1) → ℝ` of `y ∈ ℝ^n` with respect to an
`n`-simplex `s` in `EuclideanSpace ℝ (Fin n)`. -/
def barycentricWeights (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (y : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Affine.Simplex.coordBarycentric (s.coordLinearEquiv.symm (y - s.points 0))

@[simp]
theorem barycentricWeights_coordMap (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (α : EuclideanSpace ℝ (Fin n)) :
    barycentricWeights s (s.coordMap α) = Affine.Simplex.coordBarycentric α := by
  rw [barycentricWeights, Affine.Simplex.coordMap_eq_add_coordLinear]
  change Affine.Simplex.coordBarycentric
    (s.coordLinearEquiv.symm ((s.points 0 + s.coordLinearEquiv α) - s.points 0)) =
    Affine.Simplex.coordBarycentric α
  rw [add_sub_cancel_left, s.coordLinearEquiv.symm_apply_apply]

@[simp]
theorem sum_barycentricWeights (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), barycentricWeights s y j = 1 :=
  Affine.Simplex.sum_coordBarycentric _

theorem barycentricWeights_combination (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), barycentricWeights s y j • s.points j = y := by
  let α : EuclideanSpace ℝ (Fin n) := s.coordLinearEquiv.symm (y - s.points 0)
  have hmap : s.coordMap α = y := by
    rw [Affine.Simplex.coordMap_eq_add_coordLinear]
    change s.points 0 + s.coordLinearEquiv (s.coordLinearEquiv.symm (y - s.points 0)) = y
    rw [s.coordLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [← hmap, barycentricWeights_coordMap, ← Affine.Simplex.coordMap_eq_sum_coordBarycentric]

theorem mem_closedSimplex_iff_barycentricWeights_nonneg
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ s.closedSimplex ↔ ∀ j : Fin (n + 1), 0 ≤ barycentricWeights s y j := by
  let α : EuclideanSpace ℝ (Fin n) := s.coordLinearEquiv.symm (y - s.points 0)
  have hmap : s.coordMap α = y := by
    rw [Affine.Simplex.coordMap_eq_add_coordLinear]
    change s.points 0 + s.coordLinearEquiv (s.coordLinearEquiv.symm (y - s.points 0)) = y
    rw [s.coordLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [← hmap, barycentricWeights_coordMap, s.coordMap_mem_closedSimplex_iff,
    Affine.Simplex.coordBarycentric_nonneg_iff]

theorem barycentricWeights_point (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (k j : Fin (n + 1)) :
    barycentricWeights s (s.points k) j = if j = k then 1 else 0 := by
  cases k using Fin.cases with
  | zero =>
    rw [← s.coordMap_zero, barycentricWeights_coordMap]
    cases j using Fin.cases with
    | zero => simp
    | succ m => simp
  | succ i =>
    rw [← s.coordMap_single_one i, barycentricWeights_coordMap]
    cases j using Fin.cases with
    | zero =>
      have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [hne]
    | succ m =>
      simp only [Affine.Simplex.coordBarycentric_succ, PiLp.single_apply, Fin.succ_inj, eq_comm]

/-- Homogeneous vertex matrix of `s` (row `0` all `1`, rows `i.succ` equal to vertex
coordinates), whose determinant equals `n! * signedVol(s)` (`ms.tex` lines 155–164). -/
def simplexVertexMatrix (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦ Fin.cases (1 : ℝ) (fun i ↦ v c i) r

/-- Vertex-replacement matrix `C^(j)` obtained by replacing vertex `j` of `s` with `y`. -/
def subSimplexMatrix (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  simplexVertexMatrix (Function.update s.points j y)

theorem simplexVertexMatrix_det_eq_orientationDet
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (simplexVertexMatrix s.points).det = s.orientationDet := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := simplexVertexMatrix s.points
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦ if c = 0 then M r 0 else M r c - M r 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a b ↦ (if a = b then (1 : ℝ) else 0) + (if b ≠ 0 ∧ a = 0 then -1 else 0)
  have hmul : M * B = M' := by
    ext r c
    rw [Matrix.mul_apply]
    dsimp only [M', B]
    simp only [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin (n + 1), M r k * (if k = c then (1 : ℝ) else 0) = M r c := by
      simp
    have h2 : ∑ k : Fin (n + 1), M r k * (if c ≠ 0 ∧ k = 0 then (-1 : ℝ) else 0) =
        if c = 0 then 0 else -M r 0 := by
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro k _ hk; simp [hk]
        · simp
    rw [h1, h2]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [hc, sub_eq_add_neg]
  have hB_upper : B.IsUpperTriangular := by
    intro a b hab
    have hlt : b < a := hab
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le b) hlt)
    have hne : a ≠ b := hlt.ne'
    dsimp only [B]
    simp [Matrix.of_apply, hne, ha0]
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hB_upper]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [B]
    simp only [Matrix.of_apply, ↓reduceIte, ne_eq]
    by_cases hi : i = 0 <;> simp [hi]
  have hM'_det : M'.det = (M'.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero M', Finset.sum_eq_single (0 : Fin (n + 1))]
    · have h00 : M' 0 0 = 1 := by
        dsimp only [M', M, simplexVertexMatrix]
        simp
      have hsub : M'.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
          M'.submatrix Fin.succ Fin.succ := rfl
      rw [h00, hsub]; simp
    · intro j _ hj
      have hj0 : M' 0 j = 0 := by
        dsimp only [M', M, simplexVertexMatrix]
        simp [hj]
      rw [hj0]; ring
    · simp
  have hsub_eq : M'.submatrix Fin.succ Fin.succ =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis s.coordLinear := by
    ext i m
    simp only [M', M, simplexVertexMatrix, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Affine.Simplex.coordLinear_single, one_smul, PiLp.sub_apply]
  have hdet_eq : M.det = M'.det := by
    calc M.det = M.det * B.det := by rw [hB_det, mul_one]
      _ = (M * B).det := (Matrix.det_mul M B).symm
      _ = M'.det := by rw [hmul]
  rw [show simplexVertexMatrix s.points = M from rfl, hdet_eq, hM'_det, hsub_eq,
    LinearMap.det_toMatrix, Affine.Simplex.orientationDet_def]

/-- **Barycentric volume/determinant ratio formula** (`ms.tex` lines 155–164):
`(subSimplexMatrix s y j).det = barycentricWeights s y j * (simplexVertexMatrix s.points).det`,
so when `y ∈ s.closedSimplex` and `(simplexVertexMatrix s.points).det ≠ 0`,
`λ_j = |(subSimplexMatrix s y j).det| / |(simplexVertexMatrix s.points).det|`. -/
theorem det_subSimplexMatrix_eq (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
    (subSimplexMatrix s y j).det =
      barycentricWeights s y j * (simplexVertexMatrix s.points).det := by
  let w := barycentricWeights s y
  have hcol : ∀ r : Fin (n + 1),
      subSimplexMatrix s y j r j = ∑ k : Fin (n + 1), w k * simplexVertexMatrix s.points r k := by
    intro r
    cases r using Fin.cases with
    | zero =>
      simp only [subSimplexMatrix, simplexVertexMatrix, Matrix.of_apply, Function.update_self,
        Fin.cases_zero, mul_one, sum_barycentricWeights, w]
    | succ i =>
      have hy := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (barycentricWeights_combination s y)
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hy
      simpa only [subSimplexMatrix, simplexVertexMatrix, Matrix.of_apply, Function.update_self,
        Fin.cases_succ, w] using hy.symm
  have hupd_col : (subSimplexMatrix s y j)ᵀ =
      Matrix.updateRow (simplexVertexMatrix s.points)ᵀ j
        (∑ k : Fin (n + 1), w k • (simplexVertexMatrix s.points)ᵀ k) := by
    ext c r
    by_cases hcj : c = j
    · subst hcj
      simp [Matrix.updateRow_self, hcol r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · simp [Matrix.updateRow_ne hcj, subSimplexMatrix, simplexVertexMatrix,
        Function.update_of_ne hcj]
  rw [← Matrix.det_transpose (subSimplexMatrix s y j), hupd_col, Matrix.det_updateRow_sum,
    smul_eq_mul, Matrix.det_transpose]

/-- Exact affine interpolant `Lin_{h,i}(y) = ∑ j, λ_j(y) f(P_j)` on an `n`-simplex `s`
(`ms.tex`, Equation (1)). -/
@[expose] def simplexAffineInterp (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin (n + 1), barycentricWeights s y j * f (s.points j)

theorem simplexAffineInterp_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    simplexAffineInterp s f y = ∑ j : Fin (n + 1), barycentricWeights s y j * f (s.points j) := rfl

@[simp]
theorem simplexAffineInterp_point (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin (n + 1)) :
    simplexAffineInterp s f (s.points k) = f (s.points k) := by
  simp [simplexAffineInterp, barycentricWeights_point]

/-- Linear-part functional of `simplexAffineInterp s f`, i.e., `y ↦ Lin(y) - Lin(0)`. -/
def simplexInterpLin (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n,
        (s.coordLinearEquiv.symm v i) * (f (s.points i.succ) - f (s.points 0))
      map_add' := fun u v ↦ by
        simp only [map_add, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          Finset.mul_sum] }
  φ.toContinuousLinearMap

/-- Gradient vector `a_{h,i} ∈ ℝ^n` of `simplexAffineInterp s f` via Riesz duality
(`ms.tex` eq. `Lin_{h,i}(y) = a_{h,i} · y + b_{h,i}`). -/
def simplexInterpGrad (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (simplexInterpLin s f)

/-- Affine offset `b_{h,i} ∈ ℝ` of `simplexAffineInterp s f`. -/
def simplexInterpOffset (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  simplexAffineInterp s f 0

theorem simplexAffineInterp_eq_inner_add (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    simplexAffineInterp s f y =
      ⟪simplexInterpGrad s f, y⟫ + simplexInterpOffset s f := by
  have hinner : ⟪simplexInterpGrad s f, y⟫ = simplexInterpLin s f y := by
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (simplexInterpLin s f))) y =
      simplexInterpLin s f y
    simp
  have hsum : ∀ x : EuclideanSpace ℝ (Fin n),
      simplexAffineInterp s f x =
        f (s.points 0) + simplexInterpLin s f (x - s.points 0) := fun x ↦ by
    rw [simplexAffineInterp_def, barycentricWeights, Fin.sum_univ_succ]
    simp only [Affine.Simplex.coordBarycentric_zero, Affine.Simplex.coordBarycentric_succ,
      sub_mul, one_mul, Finset.sum_mul]
    have hlin : simplexInterpLin s f (x - s.points 0) =
        ∑ i : Fin n, s.coordLinearEquiv.symm (x - s.points 0) i *
          (f (s.points i.succ) - f (s.points 0)) := rfl
    rw [hlin]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum y, simplexInterpOffset, hsum 0, hinner]
  have hmap : simplexInterpLin s f (y - s.points 0) - simplexInterpLin s f (0 - s.points 0) =
      simplexInterpLin s f y := by
    rw [← map_sub]; congr 1; abel
  linarith

/-- **Hessian Error Estimate on an `n`-Simplex** (`ms.tex` lines 184–187):
for `f ∈ C²(ℝ^n, ℝ)` with `‖D²f(z)‖ ≤ M` on `s.closedSimplex`,
`|f(y) - simplexAffineInterp s f y| ≤ (1 / 2) * M * (diam s.closedSimplex)^2`
for every `y ∈ s.closedSimplex`. -/
theorem abs_sub_simplexAffineInterp_le (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ z ∈ s.closedSimplex, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ s.closedSimplex) :
    |f y - simplexAffineInterp s f y| ≤ (1 / 2 : ℝ) * M * (Metric.diam s.closedSimplex) ^ 2 := by
  have hw0 : ∀ j : Fin (n + 1), 0 ≤ barycentricWeights s y j :=
    (mem_closedSimplex_iff_barycentricWeights_nonneg s y).mp hy
  have hw1 : ∑ j : Fin (n + 1), barycentricWeights s y j = 1 := sum_barycentricWeights s y
  have hcomb : ∑ j : Fin (n + 1), barycentricWeights s y j • (s.points j - y) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, barycentricWeights_combination s y,
      ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hDf_zero : ∑ j : Fin (n + 1), barycentricWeights s y j *
      fderiv ℝ f y (s.points j - y) = 0 := by
    have := congrArg (fderiv ℝ f y) hcomb
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  have hrem_eq : simplexAffineInterp s f y - f y =
      ∑ j : Fin (n + 1), barycentricWeights s y j *
        Convex.taylorRemainder f (s.points j) y := by
    simp only [simplexAffineInterp_def, Convex.taylorRemainder_def]
    have h1 : f y = ∑ j : Fin (n + 1), barycentricWeights s y j * f y := by
      rw [← Finset.sum_mul, hw1, one_mul]
    calc ∑ j : Fin (n + 1), barycentricWeights s y j * f (s.points j) - f y
        = ∑ j : Fin (n + 1), barycentricWeights s y j * (f (s.points j) - f y) := by
            conv_lhs => rw [h1]
            simp only [mul_sub, Finset.sum_sub_distrib]
      _ = ∑ j : Fin (n + 1), barycentricWeights s y j *
            (f (s.points j) - f y - fderiv ℝ f y (s.points j - y)) := by
            simp only [mul_sub, Finset.sum_sub_distrib, hDf_zero, sub_zero]
  have hvert : ∀ j : Fin (n + 1),
      |Convex.taylorRemainder f (s.points j) y| ≤
        (1 / 2 : ℝ) * M * (Metric.diam s.closedSimplex) ^ 2 := fun j ↦ by
    have hseg : segment ℝ y (s.points j) ⊆ s.closedSimplex :=
      s.convex_closedSimplex.segment_subset hy (s.point_mem_closedSimplex j)
    have hint := Convex.taylorRemainder_eq_integral_fderiv_fderiv (x := s.points j) (y := y)
      isOpen_univ hf.contDiffOn (subset_univ _)
    have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(1 - t) • fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))
            (s.points j - y) (s.points j - y)‖ ≤
          (1 - t) * (M * (Metric.diam s.closedSimplex) ^ 2) := fun t ht ↦ by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hmem : y + t • (s.points j - y) ∈ s.closedSimplex :=
        hseg ⟨1 - t, t, h1t, ht.1.le, sub_add_cancel 1 t, by module⟩
      have hD : ‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))‖ ≤ M := hM _ hmem
      have hdist : ‖s.points j - y‖ ≤ Metric.diam s.closedSimplex := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem s.isCompact_closedSimplex.isBounded
          (s.point_mem_closedSimplex j) hy
      have hbilin : ‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))
          (s.points j - y) (s.points j - y)‖ ≤
          M * (Metric.diam s.closedSimplex) ^ 2 := by
        have hb1 := (fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y)) (s.points j - y)).le_opNorm
          (s.points j - y)
        have hb2 := (fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))).le_opNorm (s.points j - y)
        have hsq : ‖s.points j - y‖ ^ 2 ≤ (Metric.diam s.closedSimplex) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
        have hstep1 : ‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))
              (s.points j - y) (s.points j - y)‖ ≤
            (‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))‖ * ‖s.points j - y‖) *
              ‖s.points j - y‖ :=
          hb1.trans (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
        calc ‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y)) (s.points j - y) (s.points j - y)‖
            ≤ (‖fderiv ℝ (fderiv ℝ f) (y + t • (s.points j - y))‖ * ‖s.points j - y‖) *
                ‖s.points j - y‖ := hstep1
          _ ≤ (M * ‖s.points j - y‖) * ‖s.points j - y‖ := by gcongr
          _ = M * ‖s.points j - y‖ ^ 2 := by ring
          _ ≤ M * (Metric.diam s.closedSimplex) ^ 2 := mul_le_mul_of_nonneg_left hsq hM_nn
      rw [norm_smul, Real.norm_of_nonneg h1t]
      exact mul_le_mul_of_nonneg_left hbilin h1t
    rw [← Real.norm_eq_abs, hint]
    have hcont_lin : Continuous fun t : ℝ ↦ (1 - t) * (M * (Metric.diam s.closedSimplex) ^ 2) := by
      fun_prop
    have hunit : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have hid : ∫ t in (0 : ℝ)..1, t = (1 ^ 2 - 0 ^ 2) / 2 := integral_id
      have hsub := intervalIntegral.integral_sub
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t) (μ := volume)
        (continuous_const.intervalIntegrable (μ := volume) 0 1)
        (continuous_id.intervalIntegrable (μ := volume) 0 1)
      rw [hsub, intervalIntegral.integral_const, hid]
      norm_num
    calc ‖∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f)
            (y + t • (s.points j - y)) (s.points j - y) (s.points j - y)‖
        ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * (Metric.diam s.closedSimplex) ^ 2) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hle)
            (hcont_lin.intervalIntegrable 0 1)
      _ = (1 / 2 : ℝ) * M * (Metric.diam s.closedSimplex) ^ 2 := by
          rw [intervalIntegral.integral_mul_const, hunit]; ring
  rw [abs_sub_comm, hrem_eq]
  calc |∑ j : Fin (n + 1), barycentricWeights s y j * Convex.taylorRemainder f (s.points j) y|
      ≤ ∑ j : Fin (n + 1),
          |barycentricWeights s y j * Convex.taylorRemainder f (s.points j) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (n + 1),
          barycentricWeights s y j * |Convex.taylorRemainder f (s.points j) y| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw0 j)]
    _ ≤ ∑ j : Fin (n + 1),
          barycentricWeights s y j * ((1 / 2 : ℝ) * M * (Metric.diam s.closedSimplex) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hw0 j)
    _ = (1 / 2 : ℝ) * M * (Metric.diam s.closedSimplex) ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]

/-- Pointwise Hessian attainment form (`ms.tex` line 185): there exists `ξ ∈ s.closedSimplex`
such that `|f(y) - Lin_s(y)| ≤ (1 / 2) * ‖D²f(ξ)‖ * (diam C)^2` for all `y ∈ s.closedSimplex`. -/
theorem exists_hessian_point_bound_on_simplex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ ξ ∈ s.closedSimplex, ∀ y ∈ s.closedSimplex,
      |f y - simplexAffineInterp s f y| ≤
        (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ f) ξ‖ * (Metric.diam s.closedSimplex) ^ 2 := by
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) s.closedSimplex :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.norm.continuousOn
  obtain ⟨ξ, hξ_mem, hξ_max⟩ :=
    s.isCompact_closedSimplex.exists_isMaxOn s.closedSimplex_nonempty hcont
  exact ⟨ξ, hξ_mem, fun y hy ↦
    abs_sub_simplexAffineInterp_le s hf (fun z hz ↦ hξ_max hz) hy⟩

/-- Global Hessian error bound and uniform convergence on a finite simplicial cover (`ms.tex`
lines 174–191). -/
theorem exists_hessian_point_bound_on_cover {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (C : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Lin : EuclideanSpace ℝ (Fin n) → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hcov : D ⊆ ⋃ i ∈ I, (C i).closedSimplex)
    (hmatch : ∀ i ∈ I, ∀ y ∈ (C i).closedSimplex, Lin y = simplexAffineInterp (C i) f y) :
    ∃ ξ ∈ ⋃ i ∈ I, (C i).closedSimplex,
      ∀ y ∈ D, |f y - Lin y| ≤
        (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ f) ξ‖ *
          (I.sup' hI fun i ↦ Metric.diam (C i).closedSimplex) ^ 2 := by
  have hcomp : IsCompact (⋃ i ∈ I, (C i).closedSimplex) :=
    I.isCompact_biUnion fun i _ ↦ (C i).isCompact_closedSimplex
  have hne : (⋃ i ∈ I, (C i).closedSimplex).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hI
    obtain ⟨x₀, hx₀⟩ := (C i₀).closedSimplex_nonempty
    exact ⟨x₀, mem_biUnion hi₀ hx₀⟩
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖)
      (⋃ i ∈ I, (C i).closedSimplex) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.norm.continuousOn
  obtain ⟨ξ, hξ_mem, hξ_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨ξ, hξ_mem, fun y hy ↦ ?_⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov hy)
  rw [hmatch i hi y hyi]
  have hle := abs_sub_simplexAffineInterp_le (C i) hf
    (fun z hz ↦ hξ_max (mem_biUnion hi hz)) hyi
  have hdiam_le : Metric.diam (C i).closedSimplex ≤
      I.sup' hI (fun j ↦ Metric.diam (C j).closedSimplex) :=
    Finset.le_sup' (fun j ↦ Metric.diam (C j).closedSimplex) hi
  refine hle.trans ?_
  gcongr

/-- Jacobian operator-norm bound implies global Lipschitz continuity (`ms.tex` lines 205–209). -/
theorem lipschitzWith_of_norm_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hg : Differentiable ℝ g) (hbdd : ∀ y : E, ‖fderiv ℝ g y‖ ≤ M) :
    ∀ x y : E, ‖g x - g y‖ ≤ M * ‖x - y‖ := by
  have hlip : LipschitzWith M.toNNReal g :=
    lipschitzWith_of_nnNorm_fderiv_le hg fun y ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
      exact hbdd y
  intro x y
  simpa only [dist_eq_norm, Real.coe_toNNReal M hM] using hlip.dist_le_mul x y

end SimplicialInterpolation

/-! ### Section 4: Lipschitz Analysis of `Lin_h` and Erratum Counterexample -/

section Section4Lipschitz

/-- **1D Section 4 validity**: in dimension `n = 1`, exact affine interpolation on any `1`-simplex
of an `L`-Lipschitz function has gradient norm `≤ L`. -/
theorem norm_simplexInterpGrad_le_of_one
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {L : ℝ}
    (hf : ∀ x y : EuclideanSpace ℝ (Fin 1), |f x - f y| ≤ L * ‖x - y‖) :
    ‖simplexInterpGrad s f‖ ≤ L := by
  have hne : s.points 1 ≠ s.points 0 :=
    s.independent.injective.ne (by decide : (1 : Fin 2) ≠ 0)
  have hdist : 0 < ‖s.points 1 - s.points 0‖ := norm_sub_pos_iff.mpr hne
  have hd : simplexAffineInterp s f (s.points 1) - simplexAffineInterp s f (s.points 0) =
      ⟪simplexInterpGrad s f, s.points 1 - s.points 0⟫ := by
    rw [simplexAffineInterp_eq_inner_add, simplexAffineInterp_eq_inner_add]
    rw [inner_sub_right]; ring
  rw [simplexAffineInterp_point, simplexAffineInterp_point] at hd
  have hcol : ‖simplexInterpGrad s f‖ * ‖s.points 1 - s.points 0‖ =
      |⟪simplexInterpGrad s f, s.points 1 - s.points 0⟫| := by
    let a := simplexInterpGrad s f
    let v := s.points 1 - s.points 0
    have ha : ‖a‖ = |a 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hv : ‖v‖ = |v 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hin : ⟪a, v⟫ = a 0 * v 0 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [ha, hv, hin, abs_mul]
  have hbound : ‖simplexInterpGrad s f‖ * ‖s.points 1 - s.points 0‖ ≤
      L * ‖s.points 1 - s.points 0‖ := by
    rw [hcol, ← hd]
    exact hf (s.points 1) (s.points 0)
  exact le_of_mul_le_mul_right hbound hdist

/-- **1D Global PWL Lipschitz preservation**: gluing continuous affine pieces over a finite closed
cover of a convex domain `D ⊆ ℝ^1`, each with slope `≤ L`, yields a globally `L`-Lipschitz
function on `D`. -/
theorem lipschitzOn_pwl_one_of_finite_cover {ι : Type*} (I : Finset ι)
    (C : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1)
    {D : Set (EuclideanSpace ℝ (Fin 1))} (hD : Convex ℝ D)
    (hcov : D ⊆ ⋃ i ∈ I, (C i).closedSimplex)
    {f Lin : EuclideanSpace ℝ (Fin 1) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : EuclideanSpace ℝ (Fin 1), |f x - f y| ≤ L * ‖x - y‖)
    (hmatch : ∀ i ∈ I, ∀ y ∈ (C i).closedSimplex, Lin y = simplexAffineInterp (C i) f y) :
    ∀ x ∈ D, ∀ y ∈ D, |Lin x - Lin y| ≤ L * ‖x - y‖ := by
  intro x hx y hy
  rw [← Real.norm_eq_abs]
  refine FiniteElement.norm_sub_le_of_finite_closed_cover hD I (fun i ↦ (C i).closedSimplex)
    Lin hL (fun i _ ↦ (C i).isClosed_closedSimplex) hcov ?_ hy hx
  intro i hi a ha b hb
  rw [hmatch i hi a ha.2, hmatch i hi b hb.2,
    simplexAffineInterp_eq_inner_add, simplexAffineInterp_eq_inner_add]
  have hdiff : (⟪simplexInterpGrad (C i) f, b⟫ + simplexInterpOffset (C i) f) -
      (⟪simplexInterpGrad (C i) f, a⟫ + simplexInterpOffset (C i) f) =
      ⟪simplexInterpGrad (C i) f, b - a⟫ := by
    rw [inner_sub_right]; ring
  rw [Real.norm_eq_abs, hdiff]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_simplexInterpGrad_le_of_one (C i) hf) (norm_nonneg _))

/-- **Section 4 Erratum Counterexample (`ms.tex` lines 327–334)** for every `n ≥ 2`:
taking `f(y) = √(1/100 + ‖y‖^2)` (which is `C^∞` and globally `1`-Lipschitz on `ℝ^n`) and
the canonical standard simplex `s = stdEuclideanSimplex n`, the exact affine interpolant's
gradient norm satisfies `1 < ‖simplexInterpGrad s f‖`, refuting `|a_{h,i}| ≤ L` for `n ≥ 2`. -/
theorem erratum_sec4_simplex_slope_gt_lipschitz (n : ℕ) (hn : 2 ≤ n) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.sqrt (1 / 100 + ‖y‖ ^ 2)
    let s := Affine.Simplex.stdEuclideanSimplex n
    ContDiff ℝ 2 f ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ 1 * ‖x - y‖) ∧
      1 < ‖simplexInterpGrad s f‖ := by
  intro f s
  have hpos : ∀ y : EuclideanSpace ℝ (Fin n), 0 < 1 / 100 + ‖y‖ ^ 2 := fun y ↦ by positivity
  have hcd : ContDiff ℝ 2 f := by
    have hnorm2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) :=
      contDiff_norm_sq ℝ
    exact (contDiff_const.add hnorm2).sqrt (fun y ↦ (hpos y).ne')
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ 1 * ‖x - y‖ := by
    intro x y
    rw [one_mul, abs_le]
    have hsq_diff : ∀ a b : EuclideanSpace ℝ (Fin n), f a ≤ f b + ‖a - b‖ := by
      intro a b
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      have hna : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
        simpa [sub_add_cancel] using norm_add_le b (a - b)
      have hna2 : ‖a‖ ^ 2 ≤ (‖b‖ + ‖a - b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hna 2
      have hsq_le : ‖b‖ ^ 2 ≤ 1 / 100 + ‖b‖ ^ 2 := by linarith
      have hle_sqrt : ‖b‖ ≤ Real.sqrt (1 / 100 + ‖b‖ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg b)]
        exact Real.sqrt_le_sqrt hsq_le
      have hcs : ‖b‖ * ‖a - b‖ ≤ Real.sqrt (1 / 100 + ‖b‖ ^ 2) * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right hle_sqrt (norm_nonneg _)
      nlinarith [Real.mul_self_sqrt (hpos b).le]
    exact ⟨by linarith [hsq_diff y x, norm_sub_rev x y], by linarith [hsq_diff x y]⟩
  refine ⟨hcd, hlip, ?_⟩
  have hgrad_inner : ∀ k : Fin n,
      ⟪simplexInterpGrad s f, EuclideanSpace.single k (1 : ℝ)⟫ =
        Real.sqrt (101 / 100) - 1 / 10 := by
    intro k
    have hp0 : s.points 0 = 0 := Affine.Simplex.stdEuclideanSimplex_points_zero n
    have hpk : s.points k.succ = EuclideanSpace.single k (1 : ℝ) :=
      Affine.Simplex.stdEuclideanSimplex_points_succ n k
    have hdiff : simplexAffineInterp s f (s.points k.succ) -
        simplexAffineInterp s f (s.points 0) =
        ⟪simplexInterpGrad s f, EuclideanSpace.single k (1 : ℝ)⟫ := by
      rw [simplexAffineInterp_eq_inner_add, simplexAffineInterp_eq_inner_add, hp0, hpk]
      simp
    rw [simplexAffineInterp_point, simplexAffineInterp_point, hp0, hpk] at hdiff
    have hf0 : f 0 = 1 / 10 := by
      simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfk : f (EuclideanSpace.single k (1 : ℝ)) = Real.sqrt (101 / 100) := by
      have hn1 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
      simp only [f, hn1]
      norm_num
    linarith
  have hgrad_coord : ∀ k : Fin n, simplexInterpGrad s f k = Real.sqrt (101 / 100) - 1 / 10 := by
    intro k
    have hk := hgrad_inner k
    simpa [EuclideanSpace.inner_single_right] using hk
  have hc_gt : (9 / 10 : ℝ) < Real.sqrt (101 / 100) - 1 / 10 := by
    have h1 : (1 : ℝ) < Real.sqrt (101 / 100) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnorm_sq : 1 < ‖simplexInterpGrad s f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin n, (81 / 100 : ℝ) ≤ ‖simplexInterpGrad s f k‖ ^ 2 := fun k ↦ by
      rw [hgrad_coord k, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum : (n : ℝ) * (81 / 100) ≤ ∑ k : Fin n, ‖simplexInterpGrad s f k‖ ^ 2 := by
      calc (n : ℝ) * (81 / 100) = ∑ _k : Fin n, (81 / 100 : ℝ) := by simp
        _ ≤ ∑ k : Fin n, ‖simplexInterpGrad s f k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    linarith
  nlinarith [norm_nonneg (simplexInterpGrad s f)]

/-- **Repaired Section 4 Lipschitz Bound (General Dimension `n ≥ 1`)**:
on any Euclidean `n`-simplex `s`, the gradient norm of `simplexAffineInterp s f` satisfies
`‖a‖ ≤ L * s.aspectRatio` for every globally `L`-Lipschitz function `f`. -/
theorem norm_simplexInterpGrad_le_aspectRatio {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : EuclideanSpace ℝ (Fin n), |f x - f y| ≤ L * ‖x - y‖) :
    ‖simplexInterpGrad s f‖ ≤ L * s.aspectRatio := by
  by_cases ha : simplexInterpGrad s f = 0
  · rw [ha, norm_zero]
    exact mul_nonneg hL (div_nonneg s.maxEdgeLength_nonneg s.insphereDiam_nonneg)
  obtain ⟨c, _, hball⟩ := s.exists_ball_subset_openSimplex_insphereDiam
  have hρ : 0 < s.insphereDiam := s.insphereDiam_pos
  let u : EuclideanSpace ℝ (Fin n) := ‖simplexInterpGrad s f‖⁻¹ • simplexInterpGrad s f
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hconv_diff : ∀ x y : EuclideanSpace ℝ (Fin n),
      x ∈ s.closedSimplex → y ∈ s.closedSimplex →
      |simplexAffineInterp s f x - simplexAffineInterp s f y| ≤ L * s.maxEdgeLength := by
    intro x y hx hy
    have hwx0 := (mem_closedSimplex_iff_barycentricWeights_nonneg s x).mp hx
    have hwy0 := (mem_closedSimplex_iff_barycentricWeights_nonneg s y).mp hy
    have hwx1 := sum_barycentricWeights s x
    have hwy1 := sum_barycentricWeights s y
    have hrew : simplexAffineInterp s f x - simplexAffineInterp s f y =
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (barycentricWeights s x j * barycentricWeights s y k) *
            (f (s.points j) - f (s.points k)) := by
      simp only [simplexAffineInterp_def]
      calc ∑ j : Fin (n + 1), barycentricWeights s x j * f (s.points j) -
              ∑ k : Fin (n + 1), barycentricWeights s y k * f (s.points k)
          = (∑ j : Fin (n + 1), barycentricWeights s x j * f (s.points j)) *
              (∑ k : Fin (n + 1), barycentricWeights s y k) -
              (∑ j : Fin (n + 1), barycentricWeights s x j) *
              (∑ k : Fin (n + 1), barycentricWeights s y k * f (s.points k)) := by
              rw [hwx1, hwy1, mul_one, one_mul]
        _ = (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
                barycentricWeights s x j * f (s.points j) * barycentricWeights s y k) -
              (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
                barycentricWeights s x j * (barycentricWeights s y k * f (s.points k))) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm
        _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              (barycentricWeights s x j * barycentricWeights s y k) *
                (f (s.points j) - f (s.points k)) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    calc |∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            (barycentricWeights s x j * barycentricWeights s y k) *
              (f (s.points j) - f (s.points k))|
        ≤ ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            |(barycentricWeights s x j * barycentricWeights s y k) *
              (f (s.points j) - f (s.points k))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            (barycentricWeights s x j * barycentricWeights s y k) * (L * s.maxEdgeLength) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hwx0 j) (hwy0 k))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hwx0 j) (hwy0 k))
          have hfk := hf (s.points j) (s.points k)
          have hdk := s.dist_points_le_maxEdgeLength j k
          rw [dist_eq_norm] at hdk
          exact hfk.trans (mul_le_mul_of_nonneg_left hdk hL)
      _ = L * s.maxEdgeLength := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hwx1, hwy1, mul_one, one_mul]
  have hradius : ∀ r : ℝ, 0 < r → r < s.insphereDiam / 2 →
      2 * r * ‖simplexInterpGrad s f‖ ≤ L * s.maxEdgeLength := by
    intro r hr0 hr
    have hx_mem : c + r • u ∈ s.closedSimplex := s.openSimplex_subset_closedSimplex <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr0.le]; exact hr
    have hy_mem : c - r • u ∈ s.closedSimplex := s.openSimplex_subset_closedSimplex <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr0.le]; exact hr
    have hdiff_eq : simplexAffineInterp s f (c + r • u) - simplexAffineInterp s f (c - r • u) =
        2 * r * ‖simplexInterpGrad s f‖ := by
      rw [simplexAffineInterp_eq_inner_add, simplexAffineInterp_eq_inner_add]
      have hlin : ⟪simplexInterpGrad s f, c + r • u⟫ - ⟪simplexInterpGrad s f, c - r • u⟫ =
          (2 * r) * ⟪simplexInterpGrad s f, u⟫ := by
        rw [inner_add_right, inner_sub_right, inner_smul_right]; ring
      have hin_u : ⟪simplexInterpGrad s f, u⟫ = ‖simplexInterpGrad s f‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
        have hne : ‖simplexInterpGrad s f‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        field_simp [hne]
      rw [show (⟪simplexInterpGrad s f, c + r • u⟫ + simplexInterpOffset s f) -
          (⟪simplexInterpGrad s f, c - r • u⟫ + simplexInterpOffset s f) =
          ⟪simplexInterpGrad s f, c + r • u⟫ - ⟪simplexInterpGrad s f, c - r • u⟫ by ring,
        hlin, hin_u]
    have hle := hconv_diff (c + r • u) (c - r • u) hx_mem hy_mem
    rw [hdiff_eq, abs_of_nonneg (by positivity)] at hle
    exact hle
  rw [s.aspectRatio_def, mul_div_assoc', le_div_iff₀ hρ]
  have hle_lim : ∀ ε : ℝ, 0 < ε →
      (s.insphereDiam - ε) * ‖simplexInterpGrad s f‖ ≤ L * s.maxEdgeLength := by
    intro ε hε
    by_cases hle0 : s.insphereDiam - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hle0 (norm_nonneg _)).trans
        (mul_nonneg hL s.maxEdgeLength_nonneg)
    · push Not at hle0
      have hr := hradius ((s.insphereDiam - ε) / 2) (by linarith) (by linarith)
      linarith
  by_contra hgt
  push Not at hgt
  set δ := (s.insphereDiam * ‖simplexInterpGrad s f‖ - L * s.maxEdgeLength) /
    (2 * ‖simplexInterpGrad s f‖)
  have hnorm_pos : 0 < ‖simplexInterpGrad s f‖ := norm_pos_iff.mpr ha
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hcontra := hle_lim δ hδ
  have hcalc : (s.insphereDiam - δ) * ‖simplexInterpGrad s f‖ =
      (s.insphereDiam * ‖simplexInterpGrad s f‖ + L * s.maxEdgeLength) / 2 := by
    simp only [δ]; field_simp [hnorm_pos.ne']; ring
  linarith

/-- **Repaired Section 4 Gradient Convergence** (`ms.tex` lines 335–337):
for `f ∈ C²(ℝ^n, ℝ)` with `‖D²f‖ ≤ M` on `s.closedSimplex` and inball center `c`,
`‖a - ∇f(c)‖ ≤ (3 / 2) * M * s.aspectRatio * s.maxEdgeLength`. -/
theorem norm_simplexInterpGrad_sub_grad_le {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ z ∈ s.closedSimplex, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    ∃ c ∈ s.closedSimplex,
      ‖simplexInterpGrad s f -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f c)‖ ≤
        (3 / 2 : ℝ) * M * s.aspectRatio * s.maxEdgeLength := by
  obtain ⟨c, hc, hball⟩ := s.exists_ball_subset_openSimplex_insphereDiam
  refine ⟨c, hc, ?_⟩
  let gradf : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f c)
  let d : EuclideanSpace ℝ (Fin n) := simplexInterpGrad s f - gradf
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
  by_cases hd0 : d = 0
  · change ‖d‖ ≤ _
    rw [hd0, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn)
      (div_nonneg s.maxEdgeLength_nonneg s.insphereDiam_nonneg)) s.maxEdgeLength_nonneg
  have hρ : 0 < s.insphereDiam := s.insphereDiam_pos
  let u : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0)]
  have hdiam_eq := s.diam_closedSimplex_eq_maxEdgeLength
  have hstep : ∀ r : ℝ, 0 < r → r < s.insphereDiam / 2 →
      2 * r * ‖d‖ ≤ (3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 := by
    intro r hr0 hr
    have h2r_le : 2 * r ≤ s.maxEdgeLength := by
      have := s.insphereDiam_le_maxEdgeLength
      linarith
    have hx_mem : c + r • u ∈ s.closedSimplex := s.openSimplex_subset_closedSimplex <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr0.le]; exact hr
    have hy_mem : c - r • u ∈ s.closedSimplex := s.openSimplex_subset_closedSimplex <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr0.le]; exact hr
    have hex_lin : simplexAffineInterp s f (c + r • u) - simplexAffineInterp s f (c - r • u) -
        2 * r * ⟪gradf, u⟫ = 2 * r * ‖d‖ := by
      rw [simplexAffineInterp_eq_inner_add, simplexAffineInterp_eq_inner_add]
      have h1 : ⟪simplexInterpGrad s f, c + r • u⟫ - ⟪simplexInterpGrad s f, c - r • u⟫ =
          2 * r * ⟪simplexInterpGrad s f, u⟫ := by
        rw [inner_add_right, inner_sub_right, inner_smul_right]; ring
      have h2 : ⟪simplexInterpGrad s f, u⟫ - ⟪gradf, u⟫ = ⟪d, u⟫ := by
        simp [d, inner_sub_left]
      have h3 : ⟪d, u⟫ = ‖d‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [(norm_pos_iff.mpr hd0).ne']
      calc ⟪simplexInterpGrad s f, c + r • u⟫ + simplexInterpOffset s f -
              (⟪simplexInterpGrad s f, c - r • u⟫ + simplexInterpOffset s f) -
              2 * r * ⟪gradf, u⟫
          = (⟪simplexInterpGrad s f, c + r • u⟫ - ⟪simplexInterpGrad s f, c - r • u⟫) -
              2 * r * ⟪gradf, u⟫ := by ring
        _ = 2 * r * (⟪simplexInterpGrad s f, u⟫ - ⟪gradf, u⟫) := by rw [h1]; ring
        _ = 2 * r * ‖d‖ := by rw [h2, h3]
    have herr_x : |f (c + r • u) - simplexAffineInterp s f (c + r • u)| ≤
        (1 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 := by
      simpa [hdiam_eq] using abs_sub_simplexAffineInterp_le s hf hM hx_mem
    have herr_y : |f (c - r • u) - simplexAffineInterp s f (c - r • u)| ≤
        (1 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 := by
      simpa [hdiam_eq] using abs_sub_simplexAffineInterp_le s hf hM hy_mem
    have htay_ball : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ r →
        |f (c + v) - f c - fderiv ℝ f c v| ≤ (1 / 2 : ℝ) * M * r ^ 2 := fun v hv ↦ by
      have hint := Convex.taylorRemainder_eq_integral_fderiv_fderiv (x := c + v) (y := c)
        isOpen_univ hf.contDiffOn (subset_univ _)
      rw [add_sub_cancel_left] at hint
      have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖(1 - t) • fderiv ℝ (fderiv ℝ f) (c + t • v) v v‖ ≤ (1 - t) * (M * r ^ 2) :=
        fun t ht ↦ by
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have hmem : c + t • v ∈ s.closedSimplex := by
            by_cases hv0 : v = 0
            · simpa [hv0] using hc
            · refine s.openSimplex_subset_closedSimplex (hball ?_)
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg ht.1.le]
              have htv : t * ‖v‖ ≤ 1 * r := mul_le_mul ht.2 hv (norm_nonneg _) zero_le_one
              linarith
          have hD : ‖fderiv ℝ (fderiv ℝ f) (c + t • v)‖ ≤ M := hM _ hmem
          have hbilin : ‖fderiv ℝ (fderiv ℝ f) (c + t • v) v v‖ ≤ M * r ^ 2 := by
            have hb1 := (fderiv ℝ (fderiv ℝ f) (c + t • v) v).le_opNorm v
            have hb2 := (fderiv ℝ (fderiv ℝ f) (c + t • v)).le_opNorm v
            have hsq : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
            have hstep1 : ‖fderiv ℝ (fderiv ℝ f) (c + t • v) v v‖ ≤
                (‖fderiv ℝ (fderiv ℝ f) (c + t • v)‖ * ‖v‖) * ‖v‖ :=
              hb1.trans (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
            calc ‖fderiv ℝ (fderiv ℝ f) (c + t • v) v v‖
                ≤ (‖fderiv ℝ (fderiv ℝ f) (c + t • v)‖ * ‖v‖) * ‖v‖ := hstep1
              _ ≤ (M * ‖v‖) * ‖v‖ := by gcongr
              _ = M * ‖v‖ ^ 2 := by ring
              _ ≤ M * r ^ 2 := mul_le_mul_of_nonneg_left hsq hM_nn
          rw [norm_smul, Real.norm_of_nonneg h1t]
          exact mul_le_mul_of_nonneg_left hbilin h1t
      have hrem_eq : f (c + v) - f c - fderiv ℝ f c v = Convex.taylorRemainder f (c + v) c := by
        rw [Convex.taylorRemainder_def, add_sub_cancel_left]
      rw [hrem_eq, ← Real.norm_eq_abs, hint]
      have hcont_lin : Continuous fun t : ℝ ↦ (1 - t) * (M * r ^ 2) := by fun_prop
      have hunit : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
        have hid : ∫ t in (0 : ℝ)..1, t = (1 ^ 2 - 0 ^ 2) / 2 := integral_id
        have hsub := intervalIntegral.integral_sub
          (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t) (μ := volume)
          (continuous_const.intervalIntegrable (μ := volume) 0 1)
          (continuous_id.intervalIntegrable (μ := volume) 0 1)
        rw [hsub, intervalIntegral.integral_const, hid]
        norm_num
      calc ‖∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) (c + t • v) v v‖
          ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * r ^ 2) :=
            intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hle)
              (hcont_lin.intervalIntegrable 0 1)
        _ = (1 / 2 : ℝ) * M * r ^ 2 := by
            rw [intervalIntegral.integral_mul_const, hunit]; ring
    have htay_x : |f (c + r • u) - f c - fderiv ℝ f c (r • u)| ≤
        (1 / 2 : ℝ) * M * r ^ 2 := htay_ball (r • u) (by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one])
    have htay_y : |f (c - r • u) - f c - fderiv ℝ f c (-(r • u))| ≤
        (1 / 2 : ℝ) * M * r ^ 2 := by
      simpa [sub_eq_add_neg] using htay_ball (-(r • u)) (by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one])
    have hgrad_ru : fderiv ℝ f c (r • u) = r * ⟪gradf, u⟫ := by
      have hdual : fderiv ℝ f c u = ⟪gradf, u⟫ := by
        change fderiv ℝ f c u =
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) gradf) u
        simp [gradf]
      rw [map_smul, smul_eq_mul, hdual]
    have hr_sq_le : r ^ 2 ≤ (1 / 2 : ℝ) * s.maxEdgeLength ^ 2 := by
      have : r ^ 2 ≤ (s.maxEdgeLength / 2) ^ 2 :=
        pow_le_pow_left₀ hr0.le (by linarith) 2
      nlinarith [sq_nonneg s.maxEdgeLength]
    have hcomb_eq : (simplexAffineInterp s f (c + r • u) - simplexAffineInterp s f (c - r • u) -
          2 * r * ⟪gradf, u⟫) =
        (simplexAffineInterp s f (c + r • u) - f (c + r • u)) +
        (f (c - r • u) - simplexAffineInterp s f (c - r • u)) +
        (f (c + r • u) - f c - fderiv ℝ f c (r • u)) -
        (f (c - r • u) - f c - fderiv ℝ f c (-(r • u))) := by
      rw [map_neg, hgrad_ru]; ring
    rw [← hex_lin, hcomb_eq]
    refine (le_abs_self _).trans ?_
    have htri : |simplexAffineInterp s f (c + r • u) - f (c + r • u) +
          (f (c - r • u) - simplexAffineInterp s f (c - r • u)) +
          (f (c + r • u) - f c - fderiv ℝ f c (r • u)) -
          (f (c - r • u) - f c - fderiv ℝ f c (-(r • u)))| ≤
        |simplexAffineInterp s f (c + r • u) - f (c + r • u)| +
          |f (c - r • u) - simplexAffineInterp s f (c - r • u)| +
          |f (c + r • u) - f c - fderiv ℝ f c (r • u)| +
          |f (c - r • u) - f c - fderiv ℝ f c (-(r • u))| := by
      have h1 := abs_sub
        ((simplexAffineInterp s f (c + r • u) - f (c + r • u)) +
          (f (c - r • u) - simplexAffineInterp s f (c - r • u)) +
          (f (c + r • u) - f c - fderiv ℝ f c (r • u)))
        (f (c - r • u) - f c - fderiv ℝ f c (-(r • u)))
      have h2 := abs_add_le
        ((simplexAffineInterp s f (c + r • u) - f (c + r • u)) +
          (f (c - r • u) - simplexAffineInterp s f (c - r • u)))
        (f (c + r • u) - f c - fderiv ℝ f c (r • u))
      have h3 := abs_add_le
        (simplexAffineInterp s f (c + r • u) - f (c + r • u))
        (f (c - r • u) - simplexAffineInterp s f (c - r • u))
      linarith
    calc |simplexAffineInterp s f (c + r • u) - f (c + r • u) +
            (f (c - r • u) - simplexAffineInterp s f (c - r • u)) +
            (f (c + r • u) - f c - fderiv ℝ f c (r • u)) -
            (f (c - r • u) - f c - fderiv ℝ f c (-(r • u)))|
        ≤ |simplexAffineInterp s f (c + r • u) - f (c + r • u)| +
            |f (c - r • u) - simplexAffineInterp s f (c - r • u)| +
            |f (c + r • u) - f c - fderiv ℝ f c (r • u)| +
            |f (c - r • u) - f c - fderiv ℝ f c (-(r • u))| := htri
      _ ≤ (1 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 + (1 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 +
            (1 / 2 : ℝ) * M * r ^ 2 + (1 / 2 : ℝ) * M * r ^ 2 := by
          rw [abs_sub_comm (simplexAffineInterp s f (c + r • u)) (f (c + r • u))]
          linarith
      _ = M * s.maxEdgeLength ^ 2 + M * r ^ 2 := by ring
      _ ≤ M * s.maxEdgeLength ^ 2 + M * ((1 / 2 : ℝ) * s.maxEdgeLength ^ 2) := by
          gcongr
      _ = (3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 := by ring
  change ‖d‖ ≤ _
  rw [s.aspectRatio_def, show (3 / 2 : ℝ) * M * (s.maxEdgeLength / s.insphereDiam) *
      s.maxEdgeLength = ((3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2) / s.insphereDiam by ring,
    le_div_iff₀ hρ]
  have hle_lim : ∀ ε : ℝ, 0 < ε →
      (s.insphereDiam - ε) * ‖d‖ ≤ (3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2 := by
    intro ε hε
    by_cases hle0 : s.insphereDiam - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hle0 (norm_nonneg _)).trans (by positivity)
    · push Not at hle0
      have hr := hstep ((s.insphereDiam - ε) / 2) (by linarith) (by linarith)
      linarith
  by_contra hgt
  push Not at hgt
  set δ := (s.insphereDiam * ‖d‖ - (3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2) / (2 * ‖d‖)
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hcontra := hle_lim δ hδ
  have hcalc : (s.insphereDiam - δ) * ‖d‖ =
      (s.insphereDiam * ‖d‖ + (3 / 2 : ℝ) * M * s.maxEdgeLength ^ 2) / 2 := by
    simp only [δ]; field_simp [hnorm_pos.ne']; ring
  linarith

end Section4Lipschitz

end Papers.arxiv_2501_00820

end
