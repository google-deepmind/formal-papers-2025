module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Fred Vermolen,
   Cornelis Vuik, "On the Inversion of Polynomials of Discrete Laplace Matrices",
   arXiv:2511.19724 (arXiv:2511.19724v2), https://arxiv.org/abs/2511.19724, DOI:
   https://doi.org/10.1016/j.rinam.2026.100686. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2511_19724.Dirichlet1D

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Higher-Dimensional Finite-Difference Dirichlet Laplacian on a Unit Hypercube

This module formalizes Section 4.3 (`Higher dimensional Laplace matrix on a (hyper) cube`,
lines 539–585) of `Manuscript.tex` (`arXiv:2511.19724v2`) inside `Papers.arxiv_2511_19724`:

1. **Continuous `d`-dimensional Dirichlet eigenproblem on `(0, 1)^d`** (`L540–562`): tensor-product
   sine modes `dirichletMDSineFun` (`2^(d/2)` sine product), eigenvalues `dirichletMDContEig`,
   `C^∞` smoothness, Laplacian identity `-Δ φ̂_j(x) = dirichletMDContEig d j * φ̂_j(x)`, and
   boundary vanishing `(∃ p, x p = 0 ∨ x p = 1) → dirichletMDSineFun d j x = 0`.
2. **`d`-dimensional finite-difference Dirichlet Laplacian and modes** (`L563–574`): grid matrix
   `dirichletMDGridMat`, 1D specialization via `Equiv.funUnique`, discrete eigenvalues
   `dirichletMDEig` (`0 < λ_k < 4 d / h²`), projected and Euclidean-normalized tensor modes,
   eigenpair identities, `((N + 1)^d)`-weighted and Euclidean orthonormality, and `PosDef`.
3. **Base-`N` multi-index flattening and polynomial inversion** (`L575–585`): canonical bijection
   `finFunctionFinEquiv : (Fin d → Fin N) ≃ Fin (N ^ d)`, flattened matrix `dirichletMDMat`,
   1-based flattening identities, flattened eigenpairs, and closed-form solution and entrywise
   inverse for `Polynomial.aeval (dirichletMDMat d N h) P`.
4. **Non-vacuity witness** on `d = 3`, `N = 2`, `h = 1 / 3` (`Fin 3 → Fin 2` and `Fin 8`).

## Main declarations

* `dirichletMDSineFun`, `dirichletMDContEig`, `dirichletMDSineFun_eq_rpow_mul_prod_sin`,
  `dirichletMDContEig_eq_pi_sq_mul_sum`, `contDiff_dirichletMDSineFun`,
  `laplacian_dirichletMDSineFun`, `neg_laplacian_dirichletMDSineFun`,
  `neg_laplacian_dirichletMDSineFun_eq_sum`, `dirichletMDSineFun_eq_zero_of_coord_zero_or_one`.
* `dirichletMDGridMat`, `isSymm_dirichletMDGridMat`, `submatrix_dirichletMDGridMat_one`,
  `dirichletMDEig`, `dirichletMDEig_eq_four_div_sq_mul_sum_sin_sq`, `dirichletMDEig_pos_and_lt`,
  `dirichletMDProjectedMode`, `dirichletMDProjectedMode_eq_rpow_mul_prod_sin`,
  `dirichletMDNormalizedMode`, `mulVec_dirichletMDGridMat_projectedMode`,
  `weightedDot_dirichletMDProjectedMode_self`, `pairwise_weightedDot_dirichletMDProjectedMode`,
  `posDef_dirichletMDGridMat`.
* `dirichletMDMat`, `posDef_dirichletMDMat`, `finFunctionFinEquiv_val_add_one_eq_sum_succ`,
  `finFunctionFinEquiv_val_add_one_intCast_eq`, `dirichletMDFlatMode`,
  `mulVec_dirichletMDMat_flatMode`, `dirichletMDMat_aeval_solve_iff`,
  `dirichletMDMat_aeval_inv_apply`, `dirichletMDMat_solve_iff`, `dirichletMDMat_inv_apply`,
  `dirichletMD_dim3_fin2_witness`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.3, `L539–585`):
  * Continuous hypercube eigenproblem (`L540–562`): `dirichletMDSineFun`, `dirichletMDContEig`,
    `dirichletMDSineFun_eq_rpow_mul_prod_sin`, `dirichletMDContEig_eq_pi_sq_mul_sum`,
    `neg_laplacian_dirichletMDSineFun`, `neg_laplacian_dirichletMDSineFun_eq_sum`,
    `dirichletMDSineFun_eq_zero_of_coord_zero_or_one`.
  * Multi-dimensional finite-difference eigenpairs (`L563–574`): `dirichletMDGridMat`,
    `dirichletMDEig`, `dirichletMDEig_eq_four_div_sq_mul_sum_sin_sq`, `dirichletMDEig_pos_and_lt`,
    `dirichletMDProjectedMode`, `dirichletMDProjectedMode_eq_rpow_mul_prod_sin`,
    `mulVec_dirichletMDGridMat_projectedMode`, `weightedDot_dirichletMDProjectedMode_self`,
    `pairwise_weightedDot_dirichletMDProjectedMode`, `posDef_dirichletMDGridMat`.
  * Base-`N` vectorization and polynomial inversion (`L575–585`): `dirichletMDMat`,
    `posDef_dirichletMDMat`, `finFunctionFinEquiv_val_add_one_eq_sum_succ`,
    `finFunctionFinEquiv_val_add_one_intCast_eq`, `dirichletMDFlatMode`,
    `mulVec_dirichletMDMat_flatMode`, `dirichletMDMat_aeval_solve_iff`,
    `dirichletMDMat_aeval_inv_apply`, `dirichletMDMat_solve_iff`, `dirichletMDMat_inv_apply`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped ContDiff Laplacian

namespace Papers.arxiv_2511_19724

/-! ### 1. Continuous `d`-Dimensional Dirichlet Eigenproblem on `(0, 1)^d` -/

section ContinuousHypercube

/-- Continuous `d`-dimensional Dirichlet sine eigenmode `∏ p, φ_{j_p}(x_p)` on `ℝ^d`. -/
noncomputable def dirichletMDSineFun (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ p : Fin d, MeasureTheory.dirichletSineFun (j p) (x p)

/-- Definitional unfolding of `dirichletMDSineFun`. -/
theorem dirichletMDSineFun_def (d : ℕ) (j : Fin d → ℕ) :
    dirichletMDSineFun d j = fun x ↦ ∏ p : Fin d, MeasureTheory.dirichletSineFun (j p) (x p) := by
  rfl

/-- Pointwise product evaluation of `dirichletMDSineFun`. -/
@[simp, grind =]
theorem dirichletMDSineFun_apply (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dirichletMDSineFun d j x = ∏ p : Fin d, MeasureTheory.dirichletSineFun (j p) (x p) := by rfl

/-- Explicit `2^(d/2)` sine-product representation of `dirichletMDSineFun`. -/
theorem dirichletMDSineFun_eq_rpow_mul_prod_sin (d : ℕ) (j : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletMDSineFun d j x =
      (2 : ℝ) ^ ((d : ℝ) / 2) * ∏ p : Fin d, Real.sin (Real.pi * ((j p : ℝ) + 1) * x p) := by
  rw [dirichletMDSineFun_apply, show (∏ p : Fin d, MeasureTheory.dirichletSineFun (j p) (x p)) =
      ∏ p : Fin d, (Real.sqrt 2 * Real.sin (Real.pi * ((j p : ℝ) + 1) * x p)) from
    Finset.prod_congr rfl fun p _ ↦ by rw [MeasureTheory.dirichletSineFun_def]; congr 2; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring

/-- Continuous `d`-dimensional Dirichlet eigenvalue `∑ p : Fin d, dirichletEigenvalue (k p)`. -/
noncomputable def dirichletMDContEig (d : ℕ) (k : Fin d → ℕ) : ℝ :=
  ∑ p : Fin d, MeasureTheory.dirichletEigenvalue (k p)

/-- Definitional unfolding of `dirichletMDContEig`. -/
theorem dirichletMDContEig_def (d : ℕ) (k : Fin d → ℕ) :
    dirichletMDContEig d k = ∑ p : Fin d, MeasureTheory.dirichletEigenvalue (k p) := by rfl

/-- Evaluation formula for `dirichletMDContEig`. -/
@[simp, grind =]
theorem dirichletMDContEig_apply (d : ℕ) (k : Fin d → ℕ) :
    dirichletMDContEig d k = ∑ p : Fin d, MeasureTheory.dirichletEigenvalue (k p) := by rfl

/-- Explicit sum-of-squares formula `dirichletMDContEig d k = π² ∑ p : Fin d, (k_p + 1)²`. -/
theorem dirichletMDContEig_eq_pi_sq_mul_sum (d : ℕ) (k : Fin d → ℕ) :
    dirichletMDContEig d k = Real.pi ^ 2 * ∑ p : Fin d, ((k p : ℝ) + 1) ^ 2 := by
  rw [dirichletMDContEig_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MeasureTheory.dirichletEigenvalue_def]; ring

/-- Strict positivity of `dirichletMDContEig d k` in positive dimension `[NeZero d]`. -/
theorem dirichletMDContEig_pos (d : ℕ) [NeZero d] (k : Fin d → ℕ) :
    0 < dirichletMDContEig d k := by
  rw [dirichletMDContEig_eq_pi_sq_mul_sum]
  exact mul_pos (sq_pos_of_pos Real.pi_pos)
    (Finset.sum_pos (fun p _ ↦ by positivity) Finset.univ_nonempty)

private lemma coord_contDiff (d : ℕ) (p : Fin d) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) :=
  ((ContinuousLinearMap.proj p : (Fin d → ℝ) →L[ℝ] ℝ).contDiff).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff

/-- Every `d`-dimensional Dirichlet sine eigenmode `dirichletMDSineFun d j` is `C^∞` smooth. -/
theorem contDiff_dirichletMDSineFun (d : ℕ) (j : Fin d → ℕ) :
    ContDiff ℝ ∞ (dirichletMDSineFun d j) := by
  rw [dirichletMDSineFun_def]
  exact contDiff_prod fun p _ ↦ (contDiff_dirichletSineFun (j p)).comp (coord_contDiff d p)

private lemma coord_add_smul_basisFun (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (p q : Fin d)
    (t : ℝ) :
    (y + t • EuclideanSpace.basisFun (Fin d) ℝ p) q = y q + (if q = p then t else 0) := by
  simp [EuclideanSpace.basisFun_apply, eq_comm]

private lemma fderiv_along_basisFun_of_sep {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (p : Fin d) (hG : DifferentiableAt ℝ G y)
    {g : ℝ → ℝ} {g' : ℝ} (C : ℝ) (hg : HasDerivAt g g' (y p))
    (hsep : ∀ t : ℝ, G (y + t • EuclideanSpace.basisFun (Fin d) ℝ p) = g (y p + t) * C) :
    fderiv ℝ G y (EuclideanSpace.basisFun (Fin d) ℝ p) = g' * C := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ p
  have hcurve : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
    convert (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id' (0 : ℝ)).smul_const e) using 1; simp
  have hG0 : HasFDerivAt G (fderiv ℝ G y) (y + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ G (y + t • e)) (fderiv ℝ G y e) 0 :=
    hG0.comp_hasDerivAt (0 : ℝ) hcurve
  have hshift : HasDerivAt (fun t : ℝ ↦ y p + t) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (y p)).add (hasDerivAt_id' (0 : ℝ)) using 1; simp
  have hg0 : HasDerivAt g g' (y p + 0) := by simpa only [add_zero] using hg
  have h1d : HasDerivAt (fun t : ℝ ↦ g (y p + t) * C) (g' * C) 0 := by
    convert (hg0.comp (0 : ℝ) hshift).mul_const C using 1
    · ext t; dsimp
    · ring
  rw [funext hsep] at hcomp; exact hcomp.unique h1d

private lemma contDiff_two_dirichletMDSineFun (d : ℕ) (j : Fin d → ℕ) :
    ContDiff ℝ 2 (dirichletMDSineFun d j) :=
  (contDiff_dirichletMDSineFun d j).of_le (by norm_cast)

private lemma fderiv_dirichletMDSineFun_basisFun (d : ℕ) (j : Fin d → ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    fderiv ℝ (dirichletMDSineFun d j) y (EuclideanSpace.basisFun (Fin d) ℝ p) =
      deriv (MeasureTheory.dirichletSineFun (j p)) (y p) *
        ∏ q ∈ Finset.univ.erase p, MeasureTheory.dirichletSineFun (j q) (y q) := by
  have hdiff : DifferentiableAt ℝ (dirichletMDSineFun d j) y :=
    ((contDiff_two_dirichletMDSineFun d j).differentiable (by decide)).differentiableAt
  have hg : HasDerivAt (MeasureTheory.dirichletSineFun (j p))
      (deriv (MeasureTheory.dirichletSineFun (j p)) (y p)) (y p) := by
    rw [deriv_dirichletSineFun]; exact hasDerivAt_dirichletSineFun (j p) (y p)
  refine fderiv_along_basisFun_of_sep p hdiff _ hg fun t ↦ ?_
  rw [dirichletMDSineFun_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  congr 1
  · have hc := coord_add_smul_basisFun d y p p t; simp only [↓reduceIte] at hc; rw [hc]
  · refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hc := coord_add_smul_basisFun d y p q t
    simp only [Finset.ne_of_mem_erase hq, ↓reduceIte, add_zero] at hc; rw [hc]

private lemma fderiv_fderiv_dirichletMDSineFun_basisFun (d : ℕ) (j : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    fderiv ℝ (fun y ↦ fderiv ℝ (dirichletMDSineFun d j) y (EuclideanSpace.basisFun (Fin d) ℝ p))
        x (EuclideanSpace.basisFun (Fin d) ℝ p) =
      -(MeasureTheory.dirichletEigenvalue (j p) * dirichletMDSineFun d j x) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ p
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (dirichletMDSineFun d j)) :=
    (contDiff_two_dirichletMDSineFun d j).fderiv_right (m := 1) le_rfl
  have hg_smooth : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (dirichletMDSineFun d j) y e) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.of_le (by norm_cast)).comp hf1
  have hg_diff := (hg_smooth.differentiable one_ne_zero).differentiableAt (x := x)
  let C : ℝ := ∏ q ∈ Finset.univ.erase p, MeasureTheory.dirichletSineFun (j q) (x q)
  have hval := fderiv_along_basisFun_of_sep p hg_diff C
    (hasDerivAt_deriv_dirichletSineFun (j p) (x p)) fun t ↦ by
      rw [fderiv_dirichletMDSineFun_basisFun]; congr 1
      · have hc := coord_add_smul_basisFun d x p p t; simp only [↓reduceIte] at hc; rw [hc]
      · refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hc := coord_add_smul_basisFun d x p q t
        simp only [Finset.ne_of_mem_erase hq, ↓reduceIte, add_zero] at hc; rw [hc]
  have hprod : MeasureTheory.dirichletSineFun (j p) (x p) * C = dirichletMDSineFun d j x := by
    rw [dirichletMDSineFun_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  rw [hval, show -(MeasureTheory.dirichletEigenvalue (j p) *
      MeasureTheory.dirichletSineFun (j p) (x p)) * C =
    -(MeasureTheory.dirichletEigenvalue (j p) *
      (MeasureTheory.dirichletSineFun (j p) (x p) * C)) by ring, hprod]

/-- Mathlib Laplacian eigenvalue equation `Δ φ̂_j(x) = -(λ̂_j * φ̂_j(x))` on `ℝ^d`. -/
theorem laplacian_dirichletMDSineFun (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (dirichletMDSineFun d j) x = -(dirichletMDContEig d j * dirichletMDSineFun d j x) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (dirichletMDSineFun d j)) :=
    (contDiff_two_dirichletMDSineFun d j).fderiv_right (m := 1) le_rfl
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      (hf1.differentiable one_ne_zero).differentiableAt,
    Finset.sum_congr rfl fun p _ ↦ fderiv_fderiv_dirichletMDSineFun_basisFun d j x p,
    Finset.sum_neg_distrib, ← Finset.sum_mul, ← dirichletMDContEig_apply]

/-- Positive-operator Laplacian eigenvalue equation `-Δ φ̂_j(x) = λ̂_j * φ̂_j(x)` on `ℝ^d`. -/
theorem neg_laplacian_dirichletMDSineFun (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (dirichletMDSineFun d j) x = dirichletMDContEig d j * dirichletMDSineFun d j x := by
  rw [laplacian_dirichletMDSineFun, neg_neg]

/-- Directional eigenvalue decomposition `-Δ φ̂_j(x) = ∑ p, μ_{j_p}² φ̂_j(x)`. -/
theorem neg_laplacian_dirichletMDSineFun_eq_sum (d : ℕ) (j : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    -Δ (dirichletMDSineFun d j) x =
      ∑ p : Fin d, MeasureTheory.dirichletEigenvalue (j p) * dirichletMDSineFun d j x := by
  rw [neg_laplacian_dirichletMDSineFun, dirichletMDContEig_apply, Finset.sum_mul]

/-- Homogeneous Dirichlet boundary vanishing on `[0, 1]^d` whenever some `x p ∈ {0, 1}`. -/
theorem dirichletMDSineFun_eq_zero_of_coord_zero_or_one {d : ℕ} (j : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∃ p : Fin d, x p = 0 ∨ x p = 1) :
    dirichletMDSineFun d j x = 0 := by
  rcases hx with ⟨p, hp0 | hp1⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp0, MeasureTheory.dirichletSineFun_zero])
  · exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp1, MeasureTheory.dirichletSineFun_one])

end ContinuousHypercube

/-! ### 2. Multi-Dimensional Finite-Difference Dirichlet Laplacian and Eigenmodes -/

section GridLaplacian

/-- `d`-dimensional finite-difference Dirichlet Laplacian on the interior grid `Fin d → Fin N`. -/
noncomputable def dirichletMDGridMat (d N : ℕ) (h : ℝ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  ∑ p : Fin d, Matrix.of fun α β ↦
    if ∀ q : Fin d, q ≠ p → α q = β q then Matrix.dirichletLaplacian1D N h (α p) (β p) else 0

/-- Definitional unfolding of `dirichletMDGridMat`. -/
theorem dirichletMDGridMat_def (d N : ℕ) (h : ℝ) :
    dirichletMDGridMat d N h = ∑ p : Fin d, Matrix.of fun α β ↦
      if ∀ q : Fin d, q ≠ p → α q = β q then Matrix.dirichletLaplacian1D N h (α p) (β p)
      else 0 := by rfl

/-- Entry formula for `dirichletMDGridMat`. -/
@[simp, grind =]
theorem dirichletMDGridMat_apply (d N : ℕ) (h : ℝ) (α β : Fin d → Fin N) :
    dirichletMDGridMat d N h α β = ∑ p : Fin d,
      if ∀ q : Fin d, q ≠ p → α q = β q then Matrix.dirichletLaplacian1D N h (α p) (β p)
      else 0 := by simp only [dirichletMDGridMat_def, Matrix.sum_apply, Matrix.of_apply]

/-- Symmetry of `dirichletMDGridMat d N h`. -/
theorem isSymm_dirichletMDGridMat (d N : ℕ) (h : ℝ) : (dirichletMDGridMat d N h).IsSymm := by
  ext α β
  rw [Matrix.transpose_apply, dirichletMDGridMat_apply, dirichletMDGridMat_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcond : (∀ q : Fin d, q ≠ p → β q = α q) ↔ (∀ q : Fin d, q ≠ p → α q = β q) :=
    ⟨fun hq q hqp ↦ (hq q hqp).symm, fun hq q hqp ↦ (hq q hqp).symm⟩
  simp only [hcond]; split_ifs with hq
  · exact (Matrix.isSymm_dirichletLaplacian1D N h).apply (α p) (β p)
  · rfl

/-- 1D specialization: reindexing `dirichletMDGridMat 1 N h` by `Equiv.funUnique` yields `L_{N,h}`.
-/
theorem submatrix_dirichletMDGridMat_one (N : ℕ) (h : ℝ) :
    (dirichletMDGridMat 1 N h).submatrix
        (Equiv.funUnique (Fin 1) (Fin N)).symm (Equiv.funUnique (Fin 1) (Fin N)).symm =
      Matrix.dirichletLaplacian1D N h := by
  ext i j
  rw [Matrix.submatrix_apply, dirichletMDGridMat_apply, Fin.sum_univ_one]
  have hvac : ∀ q : Fin 1, q ≠ 0 →
      (Equiv.funUnique (Fin 1) (Fin N)).symm i q = (Equiv.funUnique (Fin 1) (Fin N)).symm j q :=
    fun q hq ↦ absurd (Subsingleton.elim q 0) hq
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hvac hnot]; rfl

/-- Discrete `d`-dimensional Dirichlet eigenvalue `∑ p : Fin d, dirichlet1DEig N h (k p)`. -/
noncomputable def dirichletMDEig (d N : ℕ) (h : ℝ) (k : Fin d → Fin N) : ℝ :=
  ∑ p : Fin d, dirichlet1DEig N h (k p)

/-- Definitional unfolding of `dirichletMDEig`. -/
theorem dirichletMDEig_def (d N : ℕ) (h : ℝ) (k : Fin d → Fin N) :
    dirichletMDEig d N h k = ∑ p : Fin d, dirichlet1DEig N h (k p) := by rfl

/-- Evaluation formula for `dirichletMDEig`. -/
@[simp, grind =]
theorem dirichletMDEig_apply (d N : ℕ) (h : ℝ) (k : Fin d → Fin N) :
    dirichletMDEig d N h k = ∑ p : Fin d, dirichlet1DEig N h (k p) := by rfl

/-- Explicit trigonometric sum formula `λ_k = (4 / h²) ∑ p, sin²(((k_p + 1) π h) / 2)`. -/
theorem dirichletMDEig_eq_four_div_sq_mul_sum_sin_sq (d N : ℕ) (h : ℝ) (k : Fin d → Fin N) :
    dirichletMDEig d N h k =
      (4 / h ^ 2) * ∑ p : Fin d, Real.sin ((((k p).1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 := by
  rw [dirichletMDEig_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ dirichlet1DEig_apply N h (k p)

/-- Eigenvalue bounds `0 < dirichletMDEig d N h k < (4 * d) / h²` for `[NeZero d]` and
`h = 1 / (N + 1)`. -/
theorem dirichletMDEig_pos_and_lt (d N : ℕ) [NeZero d] {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (k : Fin d → Fin N) :
    0 < dirichletMDEig d N h k ∧ dirichletMDEig d N h k < (4 * (d : ℝ)) / h ^ 2 := by
  rw [dirichletMDEig_apply]
  refine ⟨Finset.sum_pos (fun p _ ↦ (dirichlet1DEig_pos_and_lt N hh (k p)).1)
    Finset.univ_nonempty, ?_⟩
  calc
    ∑ p : Fin d, dirichlet1DEig N h (k p)
      < ∑ _p : Fin d, (4 / h ^ 2) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun p _ ↦ (dirichlet1DEig_pos_and_lt N hh (k p)).2
    _ = (d : ℝ) * (4 / h ^ 2) := by simp [Finset.sum_const]
    _ = (4 * (d : ℝ)) / h ^ 2 := by ring

/-- Projected `d`-dimensional Dirichlet sine mode on the interior mesh `Fin d → Fin N`. -/
noncomputable def dirichletMDProjectedMode (d N : ℕ) (h : ℝ) (j : Fin d → Fin N) :
    (Fin d → Fin N) → ℝ :=
  fun k ↦ ∏ p : Fin d, dirichlet1DProjectedMode N h (j p) (k p)

/-- Definitional unfolding of `dirichletMDProjectedMode`. -/
theorem dirichletMDProjectedMode_def (d N : ℕ) (h : ℝ) (j : Fin d → Fin N) :
    dirichletMDProjectedMode d N h j =
      fun k ↦ ∏ p : Fin d, dirichlet1DProjectedMode N h (j p) (k p) := by rfl

/-- Entry formula for `dirichletMDProjectedMode`. -/
@[simp, grind =]
theorem dirichletMDProjectedMode_apply (d N : ℕ) (h : ℝ) (j k : Fin d → Fin N) :
    dirichletMDProjectedMode d N h j k =
      ∏ p : Fin d, dirichlet1DProjectedMode N h (j p) (k p) := by rfl

/-- Mesh-projection identity relating `dirichletMDProjectedMode` to `dirichletMDSineFun`. -/
theorem dirichletMDProjectedMode_eq_dirichletMDSineFun (d N : ℕ) (h : ℝ) (j k : Fin d → Fin N) :
    dirichletMDProjectedMode d N h j k =
      dirichletMDSineFun d (fun p ↦ (j p).1)
        (WithLp.toLp 2 (fun p : Fin d ↦ (((k p).1 : ℝ) + 1) * h)) := by
  simp only [dirichletMDProjectedMode_apply, dirichletMDSineFun_apply,
    dirichlet1DProjectedMode_apply]

/-- Explicit `2^(d/2)` product-sine formula for `dirichletMDProjectedMode`. -/
theorem dirichletMDProjectedMode_eq_rpow_mul_prod_sin (d N : ℕ) (h : ℝ) (j k : Fin d → Fin N) :
    dirichletMDProjectedMode d N h j k =
      (2 : ℝ) ^ ((d : ℝ) / 2) *
        ∏ p : Fin d, Real.sin ((((j p).1 : ℝ) + 1) * Real.pi * (((k p).1 : ℝ) + 1) * h) := by
  rw [dirichletMDProjectedMode_eq_dirichletMDSineFun, dirichletMDSineFun_eq_rpow_mul_prod_sin]
  congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_; congr 1
  change Real.pi * (((j p).1 : ℝ) + 1) * ((((k p).1 : ℝ) + 1) * h) =
    (((j p).1 : ℝ) + 1) * Real.pi * (((k p).1 : ℝ) + 1) * h; ring

/-- Euclidean-normalized `d`-dimensional discrete Dirichlet sine mode on `Fin d → Fin N`. -/
noncomputable def dirichletMDNormalizedMode (d N : ℕ) (h : ℝ) (j : Fin d → Fin N) :
    (Fin d → Fin N) → ℝ :=
  fun k ↦ ∏ p : Fin d, dirichlet1DNormalizedMode N h (j p) (k p)

/-- Definitional unfolding of `dirichletMDNormalizedMode`. -/
theorem dirichletMDNormalizedMode_def (d N : ℕ) (h : ℝ) (j : Fin d → Fin N) :
    dirichletMDNormalizedMode d N h j =
      fun k ↦ ∏ p : Fin d, dirichlet1DNormalizedMode N h (j p) (k p) := by rfl

/-- Entry formula for `dirichletMDNormalizedMode`. -/
@[simp, grind =]
theorem dirichletMDNormalizedMode_apply (d N : ℕ) (h : ℝ) (j k : Fin d → Fin N) :
    dirichletMDNormalizedMode d N h j k =
      ∏ p : Fin d, dirichlet1DNormalizedMode N h (j p) (k p) := by rfl

/-- Scalar proportionality between `dirichletMDNormalizedMode` and `dirichletMDProjectedMode`. -/
theorem dirichletMDNormalizedMode_eq_smul_projectedMode (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin d → Fin N) :
    dirichletMDNormalizedMode d N h j =
      ((1 / Real.sqrt ((N : ℝ) + 1)) ^ d) • dirichletMDProjectedMode d N h j := by
  ext k
  rw [dirichletMDNormalizedMode_apply, Pi.smul_apply, smul_eq_mul, dirichletMDProjectedMode_apply,
    show (∏ p : Fin d, dirichlet1DNormalizedMode N h (j p) (k p)) =
      ∏ p : Fin d, ((1 / Real.sqrt ((N : ℝ) + 1)) * dirichlet1DProjectedMode N h (j p) (k p)) from
    Finset.prod_congr rfl fun p _ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        congr_fun (dirichlet1DNormalizedMode_eq_smul_projectedMode N hh (j p)) (k p),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma sum_off_coord_eq_sum_update {d N : ℕ} (α : Fin d → Fin N) (p : Fin d)
    (F : (Fin d → Fin N) → ℝ) :
    (∑ β : Fin d → Fin N, if ∀ q : Fin d, q ≠ p → α q = β q then F β else 0) =
      ∑ r : Fin N, F (Function.update α p r) := by
  have hpoint : ∀ β : Fin d → Fin N,
      (if ∀ q : Fin d, q ≠ p → α q = β q then F β else 0) =
        ∑ r : Fin N, if β = Function.update α p r then F β else 0 := fun β ↦ by
    split_ifs with hβ
    · rw [Finset.sum_eq_single (β p)]
      · have heq : β = Function.update α p (β p) := by
          ext q; by_cases hqp : q = p
          · subst hqp; simp
          · simp [hqp, (hβ q hqp).symm]
        exact (ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot).symm
      · intro r _ hr; refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hr
        have hp := congr_fun heq p; simp at hp; exact hp.symm
      · intro hmem; exact absurd (Finset.mem_univ (β p)) hmem
    · refine (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hβ).symm
      intro q hqp; rw [heq, Function.update_of_ne hqp]
  rw [Finset.sum_congr rfl fun β _ ↦ hpoint β, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

/-- Eigenpair equation for `dirichletMDGridMat` and `dirichletMDProjectedMode` when
`h = 1 / (N + 1)`. -/
theorem mulVec_dirichletMDGridMat_projectedMode (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin d → Fin N) :
    dirichletMDGridMat d N h *ᵥ dirichletMDProjectedMode d N h j =
      dirichletMDEig d N h j • dirichletMDProjectedMode d N h j := by
  ext α; rw [Pi.smul_apply, smul_eq_mul]
  change (∑ β : Fin d → Fin N,
      dirichletMDGridMat d N h α β * dirichletMDProjectedMode d N h j β) =
    dirichletMDEig d N h j * dirichletMDProjectedMode d N h j α
  have hexpand : (∑ β : Fin d → Fin N,
      dirichletMDGridMat d N h α β * dirichletMDProjectedMode d N h j β) =
    ∑ β : Fin d → Fin N, ∑ p : Fin d,
      (if ∀ q : Fin d, q ≠ p → α q = β q then
        Matrix.dirichletLaplacian1D N h (α p) (β p) * dirichletMDProjectedMode d N h j β
      else 0) := Finset.sum_congr rfl fun β _ ↦ by
    rw [dirichletMDGridMat_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  rw [hexpand, Finset.sum_comm]
  have hcoord : ∀ p : Fin d,
      (∑ β : Fin d → Fin N, if ∀ q : Fin d, q ≠ p → α q = β q then
          Matrix.dirichletLaplacian1D N h (α p) (β p) * dirichletMDProjectedMode d N h j β
        else 0) = dirichlet1DEig N h (j p) * dirichletMDProjectedMode d N h j α := fun p ↦ by
    rw [sum_off_coord_eq_sum_update α p]
    let C : ℝ := ∏ q ∈ Finset.univ.erase p, dirichlet1DProjectedMode N h (j q) (α q)
    have hupd : (∑ r : Fin N, Matrix.dirichletLaplacian1D N h (α p) (Function.update α p r p) *
          dirichletMDProjectedMode d N h j (Function.update α p r)) =
        (∑ r : Fin N, Matrix.dirichletLaplacian1D N h (α p) r *
          dirichlet1DProjectedMode N h (j p) r) * C := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [dirichletMDProjectedMode_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        Function.update_self]
      have herase : (∏ q ∈ Finset.univ.erase p,
          dirichlet1DProjectedMode N h (j q) (Function.update α p r q)) = C :=
        Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      rw [herase, mul_assoc]
    have h1d : (∑ r : Fin N, Matrix.dirichletLaplacian1D N h (α p) r *
        dirichlet1DProjectedMode N h (j p) r) =
        dirichlet1DEig N h (j p) * dirichlet1DProjectedMode N h (j p) (α p) := by
      have h1d0 := congr_fun (mulVec_dirichletLaplacian1D_projectedMode N hh (j p)) (α p)
      rw [Pi.smul_apply, smul_eq_mul] at h1d0; exact h1d0
    rw [hupd, h1d, mul_assoc]; congr 1
    rw [dirichletMDProjectedMode_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  rw [Finset.sum_congr rfl fun p _ ↦ hcoord p, ← Finset.sum_mul, ← dirichletMDEig_apply]

/-- Eigenpair equation for `dirichletMDGridMat` and `dirichletMDNormalizedMode` when
`h = 1 / (N + 1)`. -/
theorem mulVec_dirichletMDGridMat_normalizedMode (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin d → Fin N) :
    dirichletMDGridMat d N h *ᵥ dirichletMDNormalizedMode d N h j =
      dirichletMDEig d N h j • dirichletMDNormalizedMode d N h j := by
  rw [dirichletMDNormalizedMode_eq_smul_projectedMode d N hh j, Matrix.mulVec_smul,
    mulVec_dirichletMDGridMat_projectedMode d N hh j, smul_comm]

private lemma dotProduct_prod_eq_prod_dotProduct (d N : ℕ) (u v : Fin d → Fin N → ℝ) :
    dotProduct (fun k : Fin d → Fin N ↦ ∏ p : Fin d, u p (k p))
        (fun k : Fin d → Fin N ↦ ∏ p : Fin d, v p (k p)) = ∏ p : Fin d, dotProduct (u p) (v p) := by
  simp only [dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun p r ↦ u p r * v p r).symm

private lemma weightedDot_pow_prod_eq_prod_weightedDot (d : ℕ) (w : ℝ) {N : ℕ}
    (u v : Fin d → Fin N → ℝ) :
    weightedDot (w ^ d) (fun k : Fin d → Fin N ↦ ∏ p : Fin d, u p (k p))
        (fun k : Fin d → Fin N ↦ ∏ p : Fin d, v p (k p)) =
      ∏ p : Fin d, weightedDot w (u p) (v p) := by
  rw [weightedDot_def, dotProduct_prod_eq_prod_dotProduct,
    show (1 / w ^ d) = ∏ _p : Fin d, (1 / w) by
      rw [Finset.prod_const, Finset.card_fin, _root_.one_div_pow], ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ (weightedDot_def w (u p) (v p)).symm

/-- Unit norm of `dirichletMDProjectedMode` under `weightedDot (((N : ℝ) + 1) ^ d)`. -/
theorem weightedDot_dirichletMDProjectedMode_self (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin d → Fin N) :
    weightedDot (((N : ℝ) + 1) ^ d) (dirichletMDProjectedMode d N h j)
        (dirichletMDProjectedMode d N h j) = 1 := by
  rw [dirichletMDProjectedMode_def, weightedDot_pow_prod_eq_prod_weightedDot]
  exact Finset.prod_eq_one fun p _ ↦ weightedDot_dirichlet1DProjectedMode_self N hh (j p)

/-- Pairwise orthogonality of `dirichletMDProjectedMode` under `weightedDot (((N : ℝ) + 1) ^ d)`. -/
theorem pairwise_weightedDot_dirichletMDProjectedMode (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) :
    Pairwise (fun i j ↦ weightedDot (((N : ℝ) + 1) ^ d) (dirichletMDProjectedMode d N h i)
        (dirichletMDProjectedMode d N h j) = 0) := by
  intro i j hij; obtain ⟨p, hp⟩ := Function.ne_iff.mp hij
  rw [dirichletMDProjectedMode_def, dirichletMDProjectedMode_def,
    weightedDot_pow_prod_eq_prod_weightedDot]
  exact Finset.prod_eq_zero (Finset.mem_univ p)
    (pairwise_weightedDot_dirichlet1DProjectedMode N hh hp)

/-- Unit Euclidean norm of `dirichletMDNormalizedMode` when `h = 1 / (N + 1)`. -/
theorem dotProduct_dirichletMDNormalizedMode_self (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin d → Fin N) :
    dotProduct (dirichletMDNormalizedMode d N h j) (dirichletMDNormalizedMode d N h j) = 1 := by
  rw [dirichletMDNormalizedMode_def, dotProduct_prod_eq_prod_dotProduct]
  exact Finset.prod_eq_one fun p _ ↦ dotProduct_dirichlet1DNormalizedMode_self N hh (j p)

/-- Pairwise Euclidean orthogonality of `dirichletMDNormalizedMode` when `h = 1 / (N + 1)`. -/
theorem pairwise_dotProduct_dirichletMDNormalizedMode (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) :
    Pairwise (fun i j ↦
      dotProduct (dirichletMDNormalizedMode d N h i) (dirichletMDNormalizedMode d N h j) = 0) := by
  intro i j hij; obtain ⟨p, hp⟩ := Function.ne_iff.mp hij
  rw [dirichletMDNormalizedMode_def, dirichletMDNormalizedMode_def,
    dotProduct_prod_eq_prod_dotProduct]
  exact Finset.prod_eq_zero (Finset.mem_univ p)
    (pairwise_dotProduct_dirichlet1DNormalizedMode N hh hp)

/-- Positive definiteness of `dirichletMDGridMat d N h` when `[NeZero d]` and `h = 1 / (N + 1)`. -/
theorem posDef_dirichletMDGridMat (d N : ℕ) [NeZero d] {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1)) :
    (dirichletMDGridMat d N h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletMDGridMat d N h), fun x hx ↦ ?_⟩
  let v := dirichletMDNormalizedMode d N h
  have hv_norm : ∀ j, weightedDot 1 (v j) (v j) = 1 := fun j ↦ by
    rw [weightedDot_def, div_one, one_mul]; exact dotProduct_dirichletMDNormalizedMode_self d N hh j
  have hv_ne : ∀ j, v j ≠ 0 := fun j hj0 ↦ by
    have h1 := hv_norm j; rw [hj0, weightedDot_def, dotProduct_zero, mul_zero] at h1
    exact zero_ne_one h1
  have hv_orth : Pairwise (fun i j ↦ weightedDot 1 (v i) (v j) = 0) := fun i j hij ↦ by
    dsimp only; rw [weightedDot_def, div_one, one_mul]
    exact pairwise_dotProduct_dirichletMDNormalizedMode d N hh hij
  have hx_exp : x = ∑ j : Fin d → Fin N, dotProduct x (v j) • v j :=
    (eq_sum_betaCoeff_smul zero_lt_one hv_ne hv_orth x).trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [betaCoeff_def, hv_norm j, div_one, weightedDot_def, div_one, one_mul])
  have hex_c : ∃ j : Fin d → Fin N, dotProduct x (v j) ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hx (hx_exp.trans (Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_smul]))
  obtain ⟨j₀, hj₀⟩ := hex_c
  have hmul : dirichletMDGridMat d N h *ᵥ x =
      ∑ j : Fin d → Fin N, (dotProduct x (v j) * dirichletMDEig d N h j) • v j := by
    conv_lhs => rw [hx_exp]
    rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.mulVec_smul, mulVec_dirichletMDGridMat_normalizedMode d N hh j, smul_smul]
  rw [star_trivial, hmul, dotProduct_sum,
    show (∑ j : Fin d → Fin N, dotProduct x ((dotProduct x (v j) * dirichletMDEig d N h j) • v j)) =
      ∑ j : Fin d → Fin N, dirichletMDEig d N h j * (dotProduct x (v j)) ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (dirichletMDEig_pos_and_lt d N hh j).1.le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (dirichletMDEig_pos_and_lt d N hh j₀).1 (sq_pos_of_ne_zero hj₀)⟩

end GridLaplacian

/-! ### 3. Base-`N` Multi-Index Flattening and Polynomial Inversion -/

section FlattenedLaplacian

/-- Flattened `N^d × N^d` Dirichlet Laplacian via `finFunctionFinEquiv`. -/
noncomputable def dirichletMDMat (d N : ℕ) (h : ℝ) : Matrix (Fin (N ^ d)) (Fin (N ^ d)) ℝ :=
  (dirichletMDGridMat d N h).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm

/-- Definitional unfolding of `dirichletMDMat`. -/
theorem dirichletMDMat_def (d N : ℕ) (h : ℝ) :
    dirichletMDMat d N h =
      (dirichletMDGridMat d N h).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by
  rfl

/-- Entry formula for `dirichletMDMat`. -/
@[simp, grind =]
theorem dirichletMDMat_apply (d N : ℕ) (h : ℝ) (α β : Fin (N ^ d)) :
    dirichletMDMat d N h α β =
      dirichletMDGridMat d N h (finFunctionFinEquiv.symm α) (finFunctionFinEquiv.symm β) := by rfl

/-- Symmetry of `dirichletMDMat d N h`. -/
theorem isSymm_dirichletMDMat (d N : ℕ) (h : ℝ) : (dirichletMDMat d N h).IsSymm :=
  (isSymm_dirichletMDGridMat d N h).submatrix finFunctionFinEquiv.symm

/-- Positive definiteness of `dirichletMDMat d N h` when `[NeZero d]` and `h = 1 / (N + 1)`. -/
theorem posDef_dirichletMDMat (d N : ℕ) [NeZero d] {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1)) :
    (dirichletMDMat d N h).PosDef :=
  (posDef_dirichletMDGridMat d N hh).submatrix finFunctionFinEquiv.symm.injective

/-- First 1-based base-`N` flattening identity for `j : Fin (d + 1) → Fin N`. -/
theorem finFunctionFinEquiv_val_add_one_eq_sum_succ (d N : ℕ) (j : Fin (d + 1) → Fin N) :
    (finFunctionFinEquiv j).1 + 1 =
      (∑ p : Fin d, (j p.succ).1 * N ^ (p.1 + 1)) + ((j 0).1 + 1) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]; omega

/-- Second 1-based base-`N` flattening identity over `ℤ` for `j : Fin (d + 1) → Fin N`. -/
theorem finFunctionFinEquiv_val_add_one_intCast_eq (d N : ℕ) (j : Fin (d + 1) → Fin N) :
    (((finFunctionFinEquiv j).1 + 1 : ℕ) : ℤ) =
      (∑ p : Fin (d + 1), (((j p).1 + 1 : ℕ) : ℤ) * (N : ℤ) ^ p.1) -
        ∑ q ∈ Finset.Ico 1 (d + 1), (N : ℤ) ^ q := by
  have hbase : (((finFunctionFinEquiv j).1 : ℕ) : ℤ) =
      ∑ p : Fin (d + 1), ((j p).1 : ℤ) * (N : ℤ) ^ p.1 := by
    rw [finFunctionFinEquiv_apply]; push_cast; rfl
  have hsplit : (∑ p : Fin (d + 1), (((j p).1 + 1 : ℕ) : ℤ) * (N : ℤ) ^ p.1) =
      (∑ p : Fin (d + 1), ((j p).1 : ℤ) * (N : ℤ) ^ p.1) + ∑ p : Fin (d + 1), (N : ℤ) ^ p.1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by push_cast; ring
  have hpow_sum :
      (∑ p : Fin (d + 1), (N : ℤ) ^ p.1) = 1 + ∑ q ∈ Finset.Ico 1 (d + 1), (N : ℤ) ^ q := by
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ (N : ℤ) ^ q) (d + 1), ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (f := fun q : ℕ ↦ (N : ℤ) ^ q) (Nat.zero_le 1)
        (Nat.succ_le_succ (Nat.zero_le d))]; simp
  rw [Nat.cast_add, Nat.cast_one, hbase, hsplit, hpow_sum]; ring

/-- Flattened projected Dirichlet mode on `Fin (N ^ d)`. -/
noncomputable def dirichletMDFlatMode (d N : ℕ) (h : ℝ) (jhat : Fin (N ^ d)) : Fin (N ^ d) → ℝ :=
  fun khat ↦
    dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) (finFunctionFinEquiv.symm khat)

/-- Definitional unfolding of `dirichletMDFlatMode`. -/
theorem dirichletMDFlatMode_def (d N : ℕ) (h : ℝ) (jhat : Fin (N ^ d)) :
    dirichletMDFlatMode d N h jhat = fun khat ↦
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat)
        (finFunctionFinEquiv.symm khat) := by rfl

/-- Entry formula for `dirichletMDFlatMode`. -/
@[simp, grind =]
theorem dirichletMDFlatMode_apply (d N : ℕ) (h : ℝ) (jhat khat : Fin (N ^ d)) :
    dirichletMDFlatMode d N h jhat khat =
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat)
        (finFunctionFinEquiv.symm khat) := by rfl

/-- Flattened eigenpair identity for `dirichletMDMat` and `dirichletMDFlatMode`. -/
theorem mulVec_dirichletMDMat_flatMode (d N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (jhat : Fin (N ^ d)) :
    dirichletMDMat d N h *ᵥ dirichletMDFlatMode d N h jhat =
      dirichletMDEig d N h (finFunctionFinEquiv.symm jhat) • dirichletMDFlatMode d N h jhat := by
  ext khat; rw [Pi.smul_apply, smul_eq_mul, dirichletMDFlatMode_apply]
  change (∑ βhat : Fin (N ^ d),
      dirichletMDGridMat d N h (finFunctionFinEquiv.symm khat) (finFunctionFinEquiv.symm βhat) *
        dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat)
          (finFunctionFinEquiv.symm βhat)) =
    dirichletMDEig d N h (finFunctionFinEquiv.symm jhat) *
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) (finFunctionFinEquiv.symm khat)
  rw [Equiv.sum_comp finFunctionFinEquiv.symm
    (fun β ↦ dirichletMDGridMat d N h (finFunctionFinEquiv.symm khat) β *
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) β)]
  have hgrid := congr_fun
    (mulVec_dirichletMDGridMat_projectedMode d N hh (finFunctionFinEquiv.symm jhat))
    (finFunctionFinEquiv.symm khat)
  rw [Pi.smul_apply, smul_eq_mul] at hgrid; exact hgrid

/-- Flattened `weightedDot (((N : ℝ) + 1) ^ d)` unit-norm identity for `dirichletMDFlatMode`. -/
theorem weightedDot_dirichletMDFlatMode_self (d N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (jhat : Fin (N ^ d)) :
    weightedDot (((N : ℝ) + 1) ^ d) (dirichletMDFlatMode d N h jhat)
        (dirichletMDFlatMode d N h jhat) = 1 := by
  refine Eq.trans ?_ (weightedDot_dirichletMDProjectedMode_self d N hh
    (finFunctionFinEquiv.symm jhat))
  rw [weightedDot_apply, weightedDot_apply]; congr 1
  exact Equiv.sum_comp finFunctionFinEquiv.symm fun β ↦
    dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) β *
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) β

/-- Pairwise `weightedDot (((N : ℝ) + 1) ^ d)` orthogonality of `dirichletMDFlatMode`. -/
theorem pairwise_weightedDot_dirichletMDFlatMode (d N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1)) :
    Pairwise (fun ihat jhat ↦
      weightedDot (((N : ℝ) + 1) ^ d) (dirichletMDFlatMode d N h ihat)
        (dirichletMDFlatMode d N h jhat) = 0) := by
  intro ihat jhat hij
  have hgrid : weightedDot (((N : ℝ) + 1) ^ d)
      (dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm ihat))
      (dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat)) = 0 :=
    pairwise_weightedDot_dirichletMDProjectedMode d N hh (finFunctionFinEquiv.symm.injective.ne hij)
  rw [← hgrid, weightedDot_apply, weightedDot_apply]; congr 1
  exact Equiv.sum_comp finFunctionFinEquiv.symm fun β ↦
    dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm ihat) β *
      dirichletMDProjectedMode d N h (finFunctionFinEquiv.symm jhat) β

/-- Positive definiteness of nonzero nonnegative-coefficient polynomials in `dirichletMDMat`. -/
theorem posDef_aeval_dirichletMDMat_of_coeff_nonneg (d N : ℕ) [NeZero d] {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) {P : Polynomial ℝ} (hP_ne : P ≠ 0)
    (hP_nn : ∀ m : ℕ, 0 ≤ P.coeff m) :
    (Polynomial.aeval (dirichletMDMat d N h) P).PosDef :=
  posDef_aeval_of_coeff_nonneg (posDef_dirichletMDMat d N hh) hP_ne hP_nn

/-- Closed-form spectral solution of `Polynomial.aeval (dirichletMDMat d N h) P *ᵥ x = b`. -/
theorem dirichletMDMat_aeval_solve_iff (d N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {P : Polynomial ℝ} (hP : ∀ k : Fin d → Fin N, P.eval (dirichletMDEig d N h k) ≠ 0)
    (b x : Fin (N ^ d) → ℝ) :
    Polynomial.aeval (dirichletMDMat d N h) P *ᵥ x = b ↔
      x = ∑ jhat : Fin (N ^ d),
        (weightedDot (((N : ℝ) + 1) ^ d) b (dirichletMDFlatMode d N h jhat) /
          P.eval (dirichletMDEig d N h (finFunctionFinEquiv.symm jhat))) •
          dirichletMDFlatMode d N h jhat :=
  aeval_solve_iff (by positivity) (weightedDot_dirichletMDFlatMode_self d N hh)
    (pairwise_weightedDot_dirichletMDFlatMode d N hh) (mulVec_dirichletMDMat_flatMode d N hh)
    (fun jhat ↦ hP (finFunctionFinEquiv.symm jhat)) b x

/-- Entrywise spectral inverse of `Polynomial.aeval (dirichletMDMat d N h) P` on `Fin (N ^ d)`. -/
theorem dirichletMDMat_aeval_inv_apply (d N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {P : Polynomial ℝ} (hP : ∀ k : Fin d → Fin N, P.eval (dirichletMDEig d N h k) ≠ 0)
    (α β : Fin (N ^ d)) :
    (Polynomial.aeval (dirichletMDMat d N h) P)⁻¹ α β =
      ∑ j : Fin d → Fin N,
        (dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm β) /
          ((((N : ℝ) + 1) ^ d) * P.eval (dirichletMDEig d N h j))) *
          dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm α) := by
  rw [aeval_inv_apply_eq_sum (by positivity) (weightedDot_dirichletMDFlatMode_self d N hh)
    (pairwise_weightedDot_dirichletMDFlatMode d N hh) (mulVec_dirichletMDMat_flatMode d N hh)
    (fun jhat ↦ hP (finFunctionFinEquiv.symm jhat)) α β]
  exact Equiv.sum_comp finFunctionFinEquiv.symm fun j ↦
    (dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm β) /
      ((((N : ℝ) + 1) ^ d) * P.eval (dirichletMDEig d N h j))) *
      dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm α)

/-- Closed-form spectral solution of `dirichletMDMat d N h *ᵥ x = b` when `[NeZero d]`. -/
theorem dirichletMDMat_solve_iff (d N : ℕ) [NeZero d] {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (b x : Fin (N ^ d) → ℝ) :
    dirichletMDMat d N h *ᵥ x = b ↔
      x = ∑ jhat : Fin (N ^ d),
        (weightedDot (((N : ℝ) + 1) ^ d) b (dirichletMDFlatMode d N h jhat) /
          dirichletMDEig d N h (finFunctionFinEquiv.symm jhat)) • dirichletMDFlatMode d N h jhat :=
  solve_eq_iff_of_weightedDot_orthonormal (by positivity)
    (weightedDot_dirichletMDFlatMode_self d N hh) (pairwise_weightedDot_dirichletMDFlatMode d N hh)
    (mulVec_dirichletMDMat_flatMode d N hh)
    (fun jhat ↦ (dirichletMDEig_pos_and_lt d N hh (finFunctionFinEquiv.symm jhat)).1.ne') b x

/-- Entrywise spectral inverse `(dirichletMDMat d N h)⁻¹ α β` when `[NeZero d]`. -/
theorem dirichletMDMat_inv_apply (d N : ℕ) [NeZero d] {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (α β : Fin (N ^ d)) :
    (dirichletMDMat d N h)⁻¹ α β =
      ∑ j : Fin d → Fin N,
        (dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm β) /
          ((((N : ℝ) + 1) ^ d) * dirichletMDEig d N h j)) *
          dirichletMDProjectedMode d N h j (finFunctionFinEquiv.symm α) := by
  have hX : dirichletMDMat d N h = Polynomial.aeval (dirichletMDMat d N h) (Polynomial.X : ℝ[X]) :=
    (Polynomial.aeval_X (R := ℝ) (dirichletMDMat d N h)).symm
  have hP : ∀ k : Fin d → Fin N,
      (Polynomial.X : ℝ[X]).eval (dirichletMDEig d N h k) ≠ 0 := fun k ↦ by
    rw [Polynomial.eval_X]; exact (dirichletMDEig_pos_and_lt d N hh k).1.ne'
  conv_lhs => rw [hX]
  simpa only [Polynomial.eval_X] using dirichletMDMat_aeval_inv_apply d N hh hP α β

end FlattenedLaplacian

/-! ### 4. Non-Vacuity Witness in Dimension `d = 3` (`N = 2`, `h = 1 / 3`, `Fin 8`) -/

section Witnesses

/-- Concrete 3D (`d = 3`, `N = 2`, `h = 1 / 3`) non-vacuity witness on `Fin 3 → Fin 2` and `Fin 8`:
positive definiteness of `dirichletMDMat 3 2 (1 / 3)` and `X ^ 2 + X + 1` evaluated at it, exact
fundamental eigenvalue `27`, and 1-based flattening index `6` for `![1, 0, 1]`. -/
theorem dirichletMD_dim3_fin2_witness :
    (dirichletMDMat 3 2 (1 / 3)).PosDef ∧
      (Polynomial.aeval (dirichletMDMat 3 2 (1 / 3))
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ)).PosDef ∧
      dirichletMDEig 3 2 (1 / 3) (fun _ ↦ 0) = 27 ∧
      (finFunctionFinEquiv (![1, 0, 1] : Fin 3 → Fin 2)).1 + 1 = 6 := by
  have hh : (1 / 3 : ℝ) = 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num
  let P : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) h0; simp [P] at hc
  have hP_nn : ∀ m : ℕ, 0 ≤ P.coeff m := fun m ↦ by
    rcases m with _ | _ | _ | m <;>
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have heig : dirichletMDEig 3 2 (1 / 3) (fun _ ↦ 0) = 27 := by
    rw [dirichletMDEig_apply, Fin.sum_univ_three, dirichlet1DEig_apply]
    have hsin : Real.sin ((((0 : Fin 2).1 : ℝ) + 1) * Real.pi * (1 / 3) / 2) = 1 / 2 := by
      rw [show (((0 : Fin 2).1 : ℝ) + 1) * Real.pi * (1 / 3) / 2 = Real.pi / 6 by simp; ring,
        Real.sin_pi_div_six]
    rw [hsin]; norm_num
  have hflat : (finFunctionFinEquiv (![1, 0, 1] : Fin 3 → Fin 2)).1 + 1 = 6 := by
    rw [finFunctionFinEquiv_val_add_one_eq_sum_succ 2 2 (![1, 0, 1] : Fin 3 → Fin 2)]
    simp [Fin.sum_univ_two]
  exact ⟨posDef_dirichletMDMat 3 2 hh,
    posDef_aeval_dirichletMDMat_of_coeff_nonneg 3 2 hh hP_ne hP_nn, heig, hflat⟩

end Witnesses

end Papers.arxiv_2511_19724
