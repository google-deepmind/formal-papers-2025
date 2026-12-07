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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2511_19724.Dirichlet1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# 2D Finite-Difference Laplacian: Kronecker-Sum Eigenpairs, Fourth-Order Inversion, and Mixed BCs

This module formalizes Section 4.2 (`Two dimensional Laplace on a rectangle`, lines 415–538) of
`Manuscript.tex` (`arXiv:2511.19724v2`) inside `Papers.arxiv_2511_19724`:

1. **Continuous 2D Dirichlet eigenproblem on `(0, 1)²`** (`L418–437`): tensor-product modes
   `dirichlet2DSineFun` and eigenvalues `dirichlet2DContEig`, `C^∞` smoothness, Mathlib Laplacian
   `-Δ φ_{j₁,j₂} = λ_{j₁,j₂} φ_{j₁,j₂}`, boundary vanishing, and `L²((0, 1)²)` orthonormality.
2. **Discrete 2D 5-point Dirichlet Laplacian, flattening bijection, and eigenpairs** (`L438–491`):
   Kronecker-sum grid matrix `dirichlet2DGridMat` and 5-point stencil, 1-based lexicographic
   flattening `flatten2DEquiv` and piecewise `mod`/`div` inverse, flattened matrix `dirichlet2DMat`,
   eigenpairs, `((N + 1)²)`-weighted orthonormality, positive definiteness, and spectral solvers
   and entrywise inverses on `Fin N × Fin N` and `Fin (N * N)`.
3. **Poisson `-Δu = 1` and fourth-order `Δ²u - Δu + u = 1`** (`L493–514`): continuous fourth-order
   eigenmode equation, discrete Poisson solver, and `PosDef`, spectral solution, and inverse for
   `X² + X + 1` evaluated at `dirichlet2DMat`.
4. **Mixed Dirichlet–Neumann 2D problem and errata counterexamples** (`L515–531`): continuous modes
   `mixed1DSineFun`, `mixed2DSineFun` and eigenvalues `mixed2DContEig` with Dirichlet/Neumann BCs
   and `L²((0, 1)²)` orthonormality, ghost-point 1D matrix `mixed1DLaplacian` and 2D Kronecker sum
   `mixed2DLaplacian` on `h = 1 / N`, boundary-halved trapezoidal orthonormality, invertibility,
   spectral solution and inverse, plus counterexamples to `L525` and `L529`.
5. **Non-vacuity witnesses**: `N = 2` witnesses for positive definiteness and invertibility.

## Main declarations

* `dirichlet2DSineFun`, `dirichlet2DContEig`, `contDiff_dirichlet2DSineFun`,
  `neg_laplacian_dirichlet2DSineFun`, `dirichlet2DSineFun_boundary_zero`,
  `intervalIntegral_dirichlet2DSineFun_mul`.
* `dirichlet2DGridMat`, `dirichlet2DGridMat_stencil`, `flatten2DEquiv`,
  `flatten2DEquiv_val_add_one`, `flatten2DEquiv_symm_fst_add_one`,
  `flatten2DEquiv_symm_snd_add_one`, `dirichlet2DMat`, `dirichlet2DEig`, `dirichlet2DProjectedMode`,
  `dirichlet2DFlatEig`, `dirichlet2DFlatMode`, `posDef_dirichlet2DGridMat`, `posDef_dirichlet2DMat`,
  `dirichlet2DGrid_solve_iff`, `dirichlet2DGrid_inv_apply`, `dirichlet2D_solve_iff`,
  `dirichlet2D_inv_apply`.
* `fourthOrder_dirichlet2DSineFun`, `dirichlet2D_poisson_ones_solve_iff`,
  `posDef_aeval_fourthOrder_dirichlet2DMat`, `dirichlet2D_fourthOrder_solve_iff`,
  `dirichlet2D_fourthOrder_inv_apply`.
* `mixed1DSineFun`, `mixed2DSineFun`, `mixed2DSineFun_eq_two_mul_sin_mul_sin`, `mixed2DContEig`,
  `neg_laplacian_mixed2DSineFun`, `mixed2DSineFun_dirichlet_bc`, `mixed2DSineFun_neumann_x_one`,
  `mixed2DSineFun_neumann_y_one`, `intervalIntegral_mixed2DSineFun_mul`, `mixed1DLaplacian`,
  `mixed1DEig`, `mixed1DMode`, `mixedTrapWeight`, `mixed1DTrapDot`, `mixed2DLaplacian`,
  `mixed2DEig`, `mixed2DMode`, `mixed2DTrapDot`, `isUnit_mixed2DLaplacian`, `mixed2D_solve_iff`,
  `mixed2D_inv_apply`, `mixed2D_line525_counterexample`, `mixed2D_line529_counterexample`,
  `dirichlet2D_fin2_witness`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.2, `L415–538`):
  * Continuous 2D eigenproblem (`L418–437`): `dirichlet2DSineFun`, `dirichlet2DContEig`,
    `neg_laplacian_dirichlet2DSineFun`, `dirichlet2DSineFun_boundary_zero`,
    `intervalIntegral_dirichlet2DSineFun_mul`.
  * Discrete 5-point matrix, flattening, eigenpairs, and solver (`L438–491`):
    `dirichlet2DGridMat`, `dirichlet2DGridMat_stencil`, `flatten2DEquiv`, `dirichlet2DMat`,
    `dirichlet2DEig`, `dirichlet2DProjectedMode`, `dirichlet2D_solve_iff`, `dirichlet2D_inv_apply`.
  * Poisson and fourth-order BVP (`L493–514`): `fourthOrder_dirichlet2DSineFun`,
    `dirichlet2D_poisson_ones_solve_iff`, `posDef_aeval_fourthOrder_dirichlet2DMat`,
    `dirichlet2D_fourthOrder_solve_iff`, `dirichlet2D_fourthOrder_inv_apply`.
  * Mixed Dirichlet–Neumann problem (`L515–531`): `mixed2DSineFun`,
    `mixed2DSineFun_eq_two_mul_sin_mul_sin`, `mixed2DContEig`,
    `intervalIntegral_mixed2DSineFun_mul`, `mixed1DLaplacian`, `mixed1DEig`, `mixed2DLaplacian`,
    `mixed2DEig`, `mixed2D_solve_iff`, `mixed2D_inv_apply`.

## Formalization Notes

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.2, `L525`):
  `φ_{k₁,k₂}(x, y) = 2 sin((π/2)(2k₁ - 1)x) sin((π/2)(2k₂ - 1)x)` repeats `x` instead of `y`,
  evaluating to `2 ≠ 0` at `(x, y) = (1, 0)` for `k₁ = k₂ = 1` and violating `u(x, 0) = 0` (`L519`)
  (`mixed2D_line525_counterexample`). Repaired in `mixed2DSineFun` using `x 1` in the second factor.
* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.2, `L529`):
  `(4 / h²)(sin²((π/4)(2k₁ - 1)) + sin²((π/4)(2k₂ - 1)))` omits the factor `h` inside both sines,
  giving `16` at `N = 2, h = 1 / 2, k₁ = k₂ = 1` rather than the true eigenvalue `16 - 8 √2` of
  `mixed2DLaplacian 2 (1 / 2)` (`mixed2D_line529_counterexample`). Repaired in `mixed1DEig` and
  `mixed2DEig`.
-/

public section

namespace Papers.arxiv_2511_19724

open Matrix Polynomial
open scoped ContDiff Kronecker Laplacian

/-! ### 1. Continuous 2D Dirichlet Eigenproblem on `(0, 1)²` -/

section Continuous2DDirichlet

private lemma contDiff_prodFun {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0) * g (x 1)) :=
  (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma hasFDerivAt_prodFun {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
      ((deriv f (x 0) * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (f (x 0) * deriv g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hf0 := ((hf.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hg1 := ((hg.differentiable (by simp)) (x 1)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) _ x :=
    hf0.mul hg1
  convert hmul using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  change deriv f (x 0) * g (x 1) * v 0 + f (x 0) * deriv g (x 1) * v 1 =
    f (x 0) * (deriv g (x 1) * v 1) + g (x 1) * (deriv f (x 0) * v 0)
  ring

private lemma fderiv_prodFun_single_zero {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) x
        (EuclideanSpace.single 0 1) = deriv f (x 0) * g (x 1) := by
  rw [(hasFDerivAt_prodFun hf hg x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change deriv f (x 0) * g (x 1) * EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0 +
      f (x 0) * deriv g (x 1) * EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1 = _
  simp

private lemma fderiv_prodFun_single_one {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) x
        (EuclideanSpace.single 1 1) = f (x 0) * deriv g (x 1) := by
  rw [(hasFDerivAt_prodFun hf hg x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change deriv f (x 0) * g (x 1) * EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0 +
      f (x 0) * deriv g (x 1) * EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1 = _
  simp

private lemma laplacian_prodFun {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) x =
      deriv (deriv f) (x 0) * g (x 1) + f (x 0) * deriv (deriv g) (x 1) := by
  have hdiff2 : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))) x :=
    (((contDiff_prodFun hf hg).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff2,
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  have hdf : ContDiff ℝ ∞ (deriv f) := (show ContDiff ℝ (∞ + 1) f by simpa using hf).deriv'
  have hdg : ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
  rw [funext (fderiv_prodFun_single_zero hf hg), funext (fderiv_prodFun_single_one hf hg),
    fderiv_prodFun_single_zero hdf hg x, fderiv_prodFun_single_one hf hdg x]

/-- Tensor-product 2D Dirichlet sine eigenmode on `(0, 1)²`. -/
noncomputable def dirichlet2DSineFun (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  MeasureTheory.dirichletSineFun j₁ (x 0) * MeasureTheory.dirichletSineFun j₂ (x 1)

/-- Definitional unfolding of `dirichlet2DSineFun`. -/
theorem dirichlet2DSineFun_def (j₁ j₂ : ℕ) :
    dirichlet2DSineFun j₁ j₂ =
      fun x ↦ MeasureTheory.dirichletSineFun j₁ (x 0) *
        MeasureTheory.dirichletSineFun j₂ (x 1) := by rfl

/-- Pointwise evaluation of `dirichlet2DSineFun`. -/
@[simp, grind =]
theorem dirichlet2DSineFun_apply (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DSineFun j₁ j₂ x =
      MeasureTheory.dirichletSineFun j₁ (x 0) * MeasureTheory.dirichletSineFun j₂ (x 1) := by rfl

/-- Explicit `2 sin(π(j₁ + 1)x₀) sin(π(j₂ + 1)x₁)` formula for `dirichlet2DSineFun`. -/
theorem dirichlet2DSineFun_eq_two_mul_sin_mul_sin (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DSineFun j₁ j₂ x =
      2 * Real.sin (Real.pi * ((j₁ : ℝ) + 1) * x 0) *
        Real.sin (Real.pi * ((j₂ : ℝ) + 1) * x 1) := by
  rw [dirichlet2DSineFun_apply, MeasureTheory.dirichletSineFun_def,
    MeasureTheory.dirichletSineFun_def]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [show ((j₁ : ℝ) + 1) * Real.pi * x 0 = Real.pi * ((j₁ : ℝ) + 1) * x 0 by ring,
    show ((j₂ : ℝ) + 1) * Real.pi * x 1 = Real.pi * ((j₂ : ℝ) + 1) * x 1 by ring]
  linear_combination Real.sin (Real.pi * ((j₁ : ℝ) + 1) * x 0) *
    Real.sin (Real.pi * ((j₂ : ℝ) + 1) * x 1) * hsq

/-- Continuous 2D Dirichlet Laplacian eigenvalue `λ_{k₁} + λ_{k₂}`. -/
noncomputable def dirichlet2DContEig (k₁ k₂ : ℕ) : ℝ :=
  MeasureTheory.dirichletEigenvalue k₁ + MeasureTheory.dirichletEigenvalue k₂

/-- Definitional unfolding of `dirichlet2DContEig`. -/
theorem dirichlet2DContEig_def (k₁ k₂ : ℕ) :
    dirichlet2DContEig k₁ k₂ =
      MeasureTheory.dirichletEigenvalue k₁ + MeasureTheory.dirichletEigenvalue k₂ := by rfl

/-- Evaluation of `dirichlet2DContEig`. -/
@[simp, grind =]
theorem dirichlet2DContEig_apply (k₁ k₂ : ℕ) :
    dirichlet2DContEig k₁ k₂ =
      MeasureTheory.dirichletEigenvalue k₁ + MeasureTheory.dirichletEigenvalue k₂ := by rfl

/-- Explicit `π²((k₁ + 1)² + (k₂ + 1)²)` formula for `dirichlet2DContEig`. -/
theorem dirichlet2DContEig_eq_pi_sq_mul (k₁ k₂ : ℕ) :
    dirichlet2DContEig k₁ k₂ = Real.pi ^ 2 * (((k₁ : ℝ) + 1) ^ 2 + ((k₂ : ℝ) + 1) ^ 2) := by
  rw [dirichlet2DContEig_apply, MeasureTheory.dirichletEigenvalue_def,
    MeasureTheory.dirichletEigenvalue_def]; ring

/-- Smoothness (`C^∞`) of `dirichlet2DSineFun j₁ j₂`. -/
theorem contDiff_dirichlet2DSineFun (j₁ j₂ : ℕ) : ContDiff ℝ ∞ (dirichlet2DSineFun j₁ j₂) :=
  contDiff_prodFun (contDiff_dirichletSineFun j₁) (contDiff_dirichletSineFun j₂)

/-- Mathlib Laplacian eigenvalue equation `Δ φ_{j₁,j₂}(x) = -(λ_{j₁,j₂} φ_{j₁,j₂}(x))`. -/
theorem laplacian_dirichlet2DSineFun (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (dirichlet2DSineFun j₁ j₂) x = -(dirichlet2DContEig j₁ j₂ * dirichlet2DSineFun j₁ j₂ x) := by
  rw [dirichlet2DSineFun_def,
    laplacian_prodFun (contDiff_dirichletSineFun j₁) (contDiff_dirichletSineFun j₂) x,
    (hasDerivAt_deriv_dirichletSineFun j₁ (x 0)).deriv,
    (hasDerivAt_deriv_dirichletSineFun j₂ (x 1)).deriv, dirichlet2DContEig_apply]
  dsimp only; ring

/-- Positive-operator 2D Dirichlet Laplacian eigenvalue identity `-Δ φ = λ φ`. -/
theorem neg_laplacian_dirichlet2DSineFun (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (dirichlet2DSineFun j₁ j₂) x = dirichlet2DContEig j₁ j₂ * dirichlet2DSineFun j₁ j₂ x := by
  rw [laplacian_dirichlet2DSineFun, neg_neg]

/-- Homogeneous Dirichlet boundary vanishing on all four sides of `∂((0, 1)²)`. -/
theorem dirichlet2DSineFun_boundary_zero (j₁ j₂ : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) : dirichlet2DSineFun j₁ j₂ x = 0 := by
  rw [dirichlet2DSineFun_apply]
  rcases hx with h | h | h | h <;>
    simp [h, MeasureTheory.dirichletSineFun_zero, MeasureTheory.dirichletSineFun_one]

/-- Iterated interval-integral `L²((0, 1)²)` orthonormality of `dirichlet2DSineFun`. -/
theorem intervalIntegral_dirichlet2DSineFun_mul (j₁ j₂ k₁ k₂ : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        dirichlet2DSineFun j₁ j₂ !₂[x, y] * dirichlet2DSineFun k₁ k₂ !₂[x, y]) =
      if j₁ = k₁ ∧ j₂ = k₂ then 1 else 0 := by
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, dirichlet2DSineFun j₁ j₂ !₂[x, y] * dirichlet2DSineFun k₁ k₂ !₂[x, y]) =
        (MeasureTheory.dirichletSineFun j₁ x * MeasureTheory.dirichletSineFun k₁ x) *
          (if j₂ = k₂ then 1 else 0) := fun x ↦ by
    have hfun : (fun y : ℝ ↦
          dirichlet2DSineFun j₁ j₂ !₂[x, y] * dirichlet2DSineFun k₁ k₂ !₂[x, y]) =
        fun y ↦ (MeasureTheory.dirichletSineFun j₁ x * MeasureTheory.dirichletSineFun k₁ x) *
          (MeasureTheory.dirichletSineFun j₂ y * MeasureTheory.dirichletSineFun k₂ y) := by
      ext y; simp only [dirichlet2DSineFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_dirichletSineFun_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const, intervalIntegral_dirichletSineFun_mul]
  by_cases h1 : j₁ = k₁ <;> by_cases h2 : j₂ = k₂ <;> simp [h1, h2]

end Continuous2DDirichlet

/-! ### 2. Discrete 2D 5-Point Dirichlet Laplacian, Flattening Bijection, and Eigenpairs -/

section Discrete2DDirichlet

private lemma weightedDot_prod_mul {α β : Type*} [Fintype α] [Fintype β] (w₁ w₂ : ℝ)
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    weightedDot (w₁ * w₂) (fun k : α × β ↦ u₁ k.1 * v₁ k.2) (fun k ↦ u₂ k.1 * v₂ k.2) =
      weightedDot w₁ u₁ u₂ * weightedDot w₂ v₁ v₂ := by
  simp only [weightedDot_apply, Fintype.sum_prod_type]
  have hsum : (∑ a : α, ∑ b : β, u₁ a * v₁ b * (u₂ a * v₂ b)) =
      (∑ a : α, u₁ a * u₂ a) * ∑ b : β, v₁ b * v₂ b := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← one_div_mul_one_div]; ring

private lemma mulVec_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℝ) (v : α → ℝ) :
    A.submatrix e.symm e.symm *ᵥ (v ∘ e.symm) = (A *ᵥ v) ∘ e.symm := by
  ext b; simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact e.symm.sum_comp (fun a ↦ A (e.symm b) a * v a)

private lemma weightedDot_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (w : ℝ) (u v : α → ℝ) : weightedDot w (u ∘ e.symm) (v ∘ e.symm) = weightedDot w u v := by
  simp only [weightedDot_apply, Function.comp_apply]
  exact congrArg _ (e.symm.sum_comp fun a ↦ u a * v a)

private lemma posDef_kroneckerSum {m n : Type*} [DecidableEq m]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerSum A B).PosDef := by
  have hA1 : (A ⊗ₖ (1 : Matrix n n ℝ)).PosDef := by
    rw [← submatrix_swap_kronecker (1 : Matrix n n ℝ) A]
    exact hA.one_kronecker.submatrix (Equiv.prodComm m n).injective
  exact (kroneckerSum_def A B).symm ▸ hA1.add hB.one_kronecker

/-- Discrete 2D 5-point Dirichlet Laplacian on `Fin N × Fin N` as a Kronecker sum. -/
noncomputable def dirichlet2DGridMat (N : ℕ) (h : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.kroneckerSum (Matrix.dirichletLaplacian1D N h) (Matrix.dirichletLaplacian1D N h)

/-- Definitional unfolding of `dirichlet2DGridMat`. -/
theorem dirichlet2DGridMat_def (N : ℕ) (h : ℝ) :
    dirichlet2DGridMat N h =
      Matrix.kroneckerSum (Matrix.dirichletLaplacian1D N h) (Matrix.dirichletLaplacian1D N h) := by
  rfl

/-- Entry formula for `dirichlet2DGridMat`. -/
@[simp, grind =]
theorem dirichlet2DGridMat_apply (N : ℕ) (h : ℝ) (p q : Fin N × Fin N) :
    dirichlet2DGridMat N h p q =
      (if p.2 = q.2 then Matrix.dirichletLaplacian1D N h p.1 q.1 else 0) +
        (if p.1 = q.1 then Matrix.dirichletLaplacian1D N h p.2 q.2 else 0) := by
  simp [dirichlet2DGridMat_def]

/-- Explicit 5-point stencil of `dirichlet2DGridMat` (`4 / h²` diagonal, `-1 / h²` neighbors). -/
theorem dirichlet2DGridMat_stencil (N : ℕ) (h : ℝ) (p q : Fin N × Fin N) :
    dirichlet2DGridMat N h p q =
      if p = q then 4 / h ^ 2
      else if (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
          (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))
        then -1 / h ^ 2
      else 0 := by
  rw [dirichlet2DGridMat_apply]
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  by_cases hpq : (p₁, p₂) = (q₁, q₂)
  · cases hpq; simp [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]; ring
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hpq heq).elim]
    by_cases h2 : p₂ = q₂
    · subst h2
      have h1 : p₁ ≠ q₁ := fun heq ↦ hpq (congrArg (·, p₂) heq)
      simp only [ite_true, h1, ite_false, add_zero, true_and, false_and, or_false,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Fin.val_inj.ne.mpr h1]
      split_ifs <;> ring
    · by_cases h1 : p₁ = q₁
      · subst h1
        simp only [h2, ite_false, ite_true, zero_add, false_and, true_and, false_or,
          Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Fin.val_inj.ne.mpr h2]
        split_ifs <;> ring
      · simp [h1, h2]

/-- Row-wise lexicographic flattening bijection `(j₁, j₂) ↦ j₂ * N + j₁` onto `Fin (N * N)`. -/
def flatten2DEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) :=
  (Equiv.prodComm (Fin N) (Fin N)).trans finProdFinEquiv

/-- Definitional unfolding of `flatten2DEquiv`. -/
theorem flatten2DEquiv_def (N : ℕ) :
    flatten2DEquiv N = (Equiv.prodComm (Fin N) (Fin N)).trans finProdFinEquiv := by rfl

/-- 1-based forward index formula `(j₂ - 1) N + j₁` for `flatten2DEquiv`. -/
theorem flatten2DEquiv_val_add_one (N : ℕ) (p : Fin N × Fin N) :
    (flatten2DEquiv N p).1 + 1 = p.2.1 * N + (p.1.1 + 1) := by
  simp only [flatten2DEquiv_def, Equiv.trans_apply, Equiv.prodComm_apply,
    finProdFinEquiv_apply_val, Prod.fst_swap, Prod.snd_swap]; ring

private lemma nat_succ_mod_div (N a : ℕ) (hpos : 0 < N) :
    (if (a + 1) % N ≠ 0 then (a + 1) % N else N) = a % N + 1 ∧
      (if (a + 1) % N ≠ 0 then (a + 1) / N + 1 else (a + 1) / N) = a / N + 1 := by
  have hr_lt : a % N < N := Nat.mod_lt a hpos
  have ha : a + 1 = (a % N + 1) + N * (a / N) := by have := Nat.mod_add_div a N; omega
  by_cases hlt : a % N + 1 < N
  · have hm : (a + 1) % N = a % N + 1 := by
      rw [ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hd : (a + 1) / N = a / N := by
      rw [ha, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hm, hd]; simp
  · have hrN : a % N + 1 = N := by omega
    have ha' : a + 1 = 0 + N * (a / N + 1) := by rw [ha, hrN]; ring
    have hm : (a + 1) % N = 0 := by rw [ha', Nat.add_mul_mod_self_left, Nat.zero_mod]
    have hd : (a + 1) / N = a / N + 1 := by
      rw [ha', Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hpos, Nat.zero_add]
    rw [hrN, hm, hd]; simp

/-- 1-based first-coordinate inverse formula for `(flatten2DEquiv N).symm`. -/
theorem flatten2DEquiv_symm_fst_add_one (N : ℕ) [NeZero N] (m : Fin (N * N)) :
    ((flatten2DEquiv N).symm m).1.1 + 1 =
      if (m.1 + 1) % N ≠ 0 then (m.1 + 1) % N else N := by
  simp only [flatten2DEquiv_def, Equiv.symm_trans_apply, finProdFinEquiv_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Fin.modNat]
  exact (nat_succ_mod_div N m.1 (NeZero.pos N)).1.symm

/-- 1-based second-coordinate inverse formula for `(flatten2DEquiv N).symm`. -/
theorem flatten2DEquiv_symm_snd_add_one (N : ℕ) [NeZero N] (m : Fin (N * N)) :
    ((flatten2DEquiv N).symm m).2.1 + 1 =
      if (m.1 + 1) % N ≠ 0 then (m.1 + 1) / N + 1 else (m.1 + 1) / N := by
  simp only [flatten2DEquiv_def, Equiv.symm_trans_apply, finProdFinEquiv_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Fin.divNat]
  exact (nat_succ_mod_div N m.1 (NeZero.pos N)).2.symm

/-- Flattened `N² × N²` discrete 2D Dirichlet Laplacian. -/
noncomputable def dirichlet2DMat (N : ℕ) (h : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  (dirichlet2DGridMat N h).submatrix (flatten2DEquiv N).symm (flatten2DEquiv N).symm

/-- Definitional unfolding of `dirichlet2DMat`. -/
theorem dirichlet2DMat_def (N : ℕ) (h : ℝ) :
    dirichlet2DMat N h =
      (dirichlet2DGridMat N h).submatrix (flatten2DEquiv N).symm (flatten2DEquiv N).symm := by rfl

/-- Entry formula for `dirichlet2DMat`. -/
@[simp, grind =]
theorem dirichlet2DMat_apply (N : ℕ) (h : ℝ) (i k : Fin (N * N)) :
    dirichlet2DMat N h i k =
      dirichlet2DGridMat N h ((flatten2DEquiv N).symm i) ((flatten2DEquiv N).symm k) := by rfl

/-- Discrete 2D Dirichlet Laplacian eigenvalue `λ_{k₁} + λ_{k₂}`. -/
noncomputable def dirichlet2DEig (N : ℕ) (h : ℝ) (k : Fin N × Fin N) : ℝ :=
  dirichlet1DEig N h k.1 + dirichlet1DEig N h k.2

/-- Definitional unfolding of `dirichlet2DEig`. -/
theorem dirichlet2DEig_def (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    dirichlet2DEig N h k = dirichlet1DEig N h k.1 + dirichlet1DEig N h k.2 := by rfl

/-- Evaluation of `dirichlet2DEig`. -/
@[simp, grind =]
theorem dirichlet2DEig_apply (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    dirichlet2DEig N h k = dirichlet1DEig N h k.1 + dirichlet1DEig N h k.2 := by rfl

/-- Explicit `(4 / h²)(sin²((k₁ + 1)πh/2) + sin²((k₂ + 1)πh/2))` formula for `dirichlet2DEig`. -/
theorem dirichlet2DEig_eq_four_div_sq_mul (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    dirichlet2DEig N h k =
      (4 / h ^ 2) * (Real.sin (((k.1.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 +
        Real.sin (((k.2.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2) := by
  rw [dirichlet2DEig_apply, dirichlet1DEig_apply, dirichlet1DEig_apply]; ring

/-- Eigenvalue bounds `0 < dirichlet2DEig N h k < 8 / h²` when `h = 1 / (N + 1)`. -/
theorem dirichlet2DEig_pos_and_lt (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (k : Fin N × Fin N) : 0 < dirichlet2DEig N h k ∧ dirichlet2DEig N h k < 8 / h ^ 2 := by
  obtain ⟨h1_pos, h1_lt⟩ := dirichlet1DEig_pos_and_lt N hh k.1
  obtain ⟨h2_pos, h2_lt⟩ := dirichlet1DEig_pos_and_lt N hh k.2
  have h8 : 4 / h ^ 2 + 4 / h ^ 2 = 8 / h ^ 2 := by ring
  rw [dirichlet2DEig_apply]; exact ⟨by linarith, by linarith⟩

/-- Tensor-product discrete 2D Dirichlet sine mode on `Fin N × Fin N`. -/
noncomputable def dirichlet2DProjectedMode (N : ℕ) (h : ℝ) (j : Fin N × Fin N) :
    Fin N × Fin N → ℝ :=
  fun k ↦ dirichlet1DProjectedMode N h j.1 k.1 * dirichlet1DProjectedMode N h j.2 k.2

/-- Definitional unfolding of `dirichlet2DProjectedMode`. -/
theorem dirichlet2DProjectedMode_def (N : ℕ) (h : ℝ) (j : Fin N × Fin N) :
    dirichlet2DProjectedMode N h j =
      fun k ↦ dirichlet1DProjectedMode N h j.1 k.1 * dirichlet1DProjectedMode N h j.2 k.2 := by rfl

/-- Entry formula for `dirichlet2DProjectedMode`. -/
@[simp, grind =]
theorem dirichlet2DProjectedMode_apply (N : ℕ) (h : ℝ) (j k : Fin N × Fin N) :
    dirichlet2DProjectedMode N h j k =
      dirichlet1DProjectedMode N h j.1 k.1 * dirichlet1DProjectedMode N h j.2 k.2 := by rfl

/-- Explicit `2 sin((j₁ + 1)π(k₁ + 1)h) sin((j₂ + 1)π(k₂ + 1)h)` formula for
`dirichlet2DProjectedMode`. -/
theorem dirichlet2DProjectedMode_eq_two_mul_sin_mul_sin (N : ℕ) (h : ℝ) (j k : Fin N × Fin N) :
    dirichlet2DProjectedMode N h j k =
      2 * Real.sin (((j.1.1 : ℝ) + 1) * Real.pi * ((k.1.1 : ℝ) + 1) * h) *
        Real.sin (((j.2.1 : ℝ) + 1) * Real.pi * ((k.2.1 : ℝ) + 1) * h) := by
  rw [dirichlet2DProjectedMode_apply, dirichlet1DProjectedMode_apply,
    dirichlet1DProjectedMode_apply, MeasureTheory.dirichletSineFun_def,
    MeasureTheory.dirichletSineFun_def]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [show ((j.1.1 : ℝ) + 1) * Real.pi * (((k.1.1 : ℝ) + 1) * h) =
        ((j.1.1 : ℝ) + 1) * Real.pi * ((k.1.1 : ℝ) + 1) * h by ring,
      show ((j.2.1 : ℝ) + 1) * Real.pi * (((k.2.1 : ℝ) + 1) * h) =
        ((j.2.1 : ℝ) + 1) * Real.pi * ((k.2.1 : ℝ) + 1) * h by ring]
  linear_combination Real.sin (((j.1.1 : ℝ) + 1) * Real.pi * ((k.1.1 : ℝ) + 1) * h) *
    Real.sin (((j.2.1 : ℝ) + 1) * Real.pi * ((k.2.1 : ℝ) + 1) * h) * hsq

/-- Flattened discrete 2D Dirichlet eigenvalue indexed by `Fin (N * N)`. -/
noncomputable def dirichlet2DFlatEig (N : ℕ) (h : ℝ) (m : Fin (N * N)) : ℝ :=
  dirichlet2DEig N h ((flatten2DEquiv N).symm m)

/-- Definitional unfolding of `dirichlet2DFlatEig`. -/
theorem dirichlet2DFlatEig_def (N : ℕ) (h : ℝ) (m : Fin (N * N)) :
    dirichlet2DFlatEig N h m = dirichlet2DEig N h ((flatten2DEquiv N).symm m) := by rfl

/-- Evaluation of `dirichlet2DFlatEig`. -/
@[simp, grind =]
theorem dirichlet2DFlatEig_apply (N : ℕ) (h : ℝ) (m : Fin (N * N)) :
    dirichlet2DFlatEig N h m = dirichlet2DEig N h ((flatten2DEquiv N).symm m) := by rfl

/-- Flattened discrete 2D Dirichlet mode on `Fin (N * N)`. -/
noncomputable def dirichlet2DFlatMode (N : ℕ) (h : ℝ) (m : Fin (N * N)) : Fin (N * N) → ℝ :=
  dirichlet2DProjectedMode N h ((flatten2DEquiv N).symm m) ∘ (flatten2DEquiv N).symm

/-- Definitional unfolding of `dirichlet2DFlatMode`. -/
theorem dirichlet2DFlatMode_def (N : ℕ) (h : ℝ) (m : Fin (N * N)) :
    dirichlet2DFlatMode N h m =
      dirichlet2DProjectedMode N h ((flatten2DEquiv N).symm m) ∘ (flatten2DEquiv N).symm := by rfl

/-- Entry formula for `dirichlet2DFlatMode`. -/
@[simp, grind =]
theorem dirichlet2DFlatMode_apply (N : ℕ) (h : ℝ) (m r : Fin (N * N)) :
    dirichlet2DFlatMode N h m r =
      dirichlet2DProjectedMode N h ((flatten2DEquiv N).symm m) ((flatten2DEquiv N).symm r) := by rfl

/-- Grid eigenpair equation `dirichlet2DGridMat N h *ᵥ v_j = λ_j • v_j` for `h = 1 / (N + 1)`. -/
theorem mulVec_dirichlet2DGridMat_projectedMode (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin N × Fin N) :
    dirichlet2DGridMat N h *ᵥ dirichlet2DProjectedMode N h j =
      dirichlet2DEig N h j • dirichlet2DProjectedMode N h j :=
  Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (mulVec_dirichletLaplacian1D_projectedMode N hh j.1)
    (mulVec_dirichletLaplacian1D_projectedMode N hh j.2)

/-- Unit self-norm of `dirichlet2DProjectedMode` under `weightedDot (((N : ℝ) + 1) ^ 2)`. -/
theorem weightedDot_dirichlet2DProjectedMode_self (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin N × Fin N) :
    weightedDot (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h j)
      (dirichlet2DProjectedMode N h j) = 1 := by
  rw [sq, dirichlet2DProjectedMode_def, weightedDot_prod_mul,
    weightedDot_dirichlet1DProjectedMode_self N hh j.1,
    weightedDot_dirichlet1DProjectedMode_self N hh j.2, mul_one]

/-- Pairwise orthogonality of `dirichlet2DProjectedMode` under
`weightedDot (((N : ℝ) + 1) ^ 2)`. -/
theorem pairwise_weightedDot_dirichlet2DProjectedMode (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) :
    Pairwise (fun i j ↦
      weightedDot (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h i)
        (dirichlet2DProjectedMode N h j) = 0) := by
  intro i j hij
  rw [sq, dirichlet2DProjectedMode_def, dirichlet2DProjectedMode_def, weightedDot_prod_mul]
  by_cases h1 : i.1 = j.1
  · rw [pairwise_weightedDot_dirichlet1DProjectedMode N hh (fun h2 ↦ hij (Prod.ext h1 h2)),
      mul_zero]
  · rw [pairwise_weightedDot_dirichlet1DProjectedMode N hh h1, zero_mul]

/-- Symmetric positive definiteness of `dirichlet2DGridMat N h` for `h ≠ 0`. -/
theorem posDef_dirichlet2DGridMat (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (dirichlet2DGridMat N h).PosDef :=
  posDef_kroneckerSum (Matrix.posDef_dirichletLaplacian1D N hh)
    (Matrix.posDef_dirichletLaplacian1D N hh)

/-- Symmetric positive definiteness of `dirichlet2DMat N h` for `h ≠ 0`. -/
theorem posDef_dirichlet2DMat (N : ℕ) {h : ℝ} (hh : h ≠ 0) : (dirichlet2DMat N h).PosDef :=
  (posDef_dirichlet2DGridMat N hh).submatrix (flatten2DEquiv N).symm.injective

/-- Flattened eigenpair equation on `Fin (N * N)` when `h = 1 / (N + 1)`. -/
theorem mulVec_dirichlet2DMat_flatMode (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (m : Fin (N * N)) :
    dirichlet2DMat N h *ᵥ dirichlet2DFlatMode N h m =
      dirichlet2DFlatEig N h m • dirichlet2DFlatMode N h m := by
  rw [dirichlet2DMat_def, dirichlet2DFlatMode_def, mulVec_submatrix_equiv,
    mulVec_dirichlet2DGridMat_projectedMode N hh]; rfl

/-- Unit self-norm of `dirichlet2DFlatMode` under `weightedDot (((N : ℝ) + 1) ^ 2)`. -/
theorem weightedDot_dirichlet2DFlatMode_self (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (m : Fin (N * N)) :
    weightedDot (((N : ℝ) + 1) ^ 2) (dirichlet2DFlatMode N h m)
      (dirichlet2DFlatMode N h m) = 1 := by
  rw [dirichlet2DFlatMode_def, weightedDot_comp_equiv,
    weightedDot_dirichlet2DProjectedMode_self N hh]

/-- Pairwise orthogonality of `dirichlet2DFlatMode` under `weightedDot (((N : ℝ) + 1) ^ 2)`. -/
theorem pairwise_weightedDot_dirichlet2DFlatMode (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1)) :
    Pairwise (fun i j ↦
      weightedDot (((N : ℝ) + 1) ^ 2) (dirichlet2DFlatMode N h i)
        (dirichlet2DFlatMode N h j) = 0) := by
  intro i j hij
  rw [dirichlet2DFlatMode_def, dirichlet2DFlatMode_def, weightedDot_comp_equiv]
  exact pairwise_weightedDot_dirichlet2DProjectedMode N hh
    ((flatten2DEquiv N).symm.injective.ne hij)

/-- Unique spectral solution of `dirichlet2DGridMat N h *ᵥ x = b` when `h = 1 / (N + 1)`. -/
theorem dirichlet2DGrid_solve_iff (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (b x : Fin N × Fin N → ℝ) :
    dirichlet2DGridMat N h *ᵥ x = b ↔
      x = ∑ j : Fin N × Fin N,
        (weightedDot (((N : ℝ) + 1) ^ 2) b (dirichlet2DProjectedMode N h j) /
          dirichlet2DEig N h j) • dirichlet2DProjectedMode N h j :=
  solve_eq_iff_of_weightedDot_orthonormal (by positivity)
    (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_dirichlet2DGridMat_projectedMode N hh)
    (fun k ↦ (dirichlet2DEig_pos_and_lt N hh k).1.ne') b x

/-- Entrywise spectral inverse of `dirichlet2DGridMat N h` when `h = 1 / (N + 1)`. -/
theorem dirichlet2DGrid_inv_apply (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (p q : Fin N × Fin N) :
    (dirichlet2DGridMat N h)⁻¹ p q =
      ∑ j : Fin N × Fin N,
        (dirichlet2DProjectedMode N h j q / ((((N : ℝ) + 1) ^ 2) * dirichlet2DEig N h j)) *
          dirichlet2DProjectedMode N h j p :=
  inv_apply_eq_sum_of_weightedDot_orthonormal (by positivity)
    (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_dirichlet2DGridMat_projectedMode N hh)
    (fun r ↦ (dirichlet2DEig_pos_and_lt N hh r).1.ne') p q

/-- Unique spectral solution of `dirichlet2DMat N h *ᵥ x = b` when `h = 1 / (N + 1)`. -/
theorem dirichlet2D_solve_iff (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (b x : Fin (N * N) → ℝ) :
    dirichlet2DMat N h *ᵥ x = b ↔
      x = ∑ j : Fin (N * N),
        (weightedDot (((N : ℝ) + 1) ^ 2) b (dirichlet2DFlatMode N h j) /
          dirichlet2DFlatEig N h j) • dirichlet2DFlatMode N h j :=
  solve_eq_iff_of_weightedDot_orthonormal (by positivity)
    (weightedDot_dirichlet2DFlatMode_self N hh) (pairwise_weightedDot_dirichlet2DFlatMode N hh)
    (mulVec_dirichlet2DMat_flatMode N hh)
    (fun m ↦ (dirichlet2DEig_pos_and_lt N hh ((flatten2DEquiv N).symm m)).1.ne') b x

/-- Entrywise spectral inverse of `dirichlet2DMat N h` when `h = 1 / (N + 1)`. -/
theorem dirichlet2D_inv_apply (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (i k : Fin (N * N)) :
    (dirichlet2DMat N h)⁻¹ i k =
      ∑ j : Fin (N * N),
        (dirichlet2DFlatMode N h j k / ((((N : ℝ) + 1) ^ 2) * dirichlet2DFlatEig N h j)) *
          dirichlet2DFlatMode N h j i :=
  inv_apply_eq_sum_of_weightedDot_orthonormal (by positivity)
    (weightedDot_dirichlet2DFlatMode_self N hh) (pairwise_weightedDot_dirichlet2DFlatMode N hh)
    (mulVec_dirichlet2DMat_flatMode N hh)
    (fun m ↦ (dirichlet2DEig_pos_and_lt N hh ((flatten2DEquiv N).symm m)).1.ne') i k

end Discrete2DDirichlet

/-! ### 3. Poisson `-Δu = 1` and Fourth-Order `Δ²u - Δu + u = 1` -/

section FourthOrderAndPoisson

/-- Continuous fourth-order eigenmode identity `Δ²φ - Δφ + φ = (λ² + λ + 1) φ`. -/
theorem fourthOrder_dirichlet2DSineFun (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (Δ (dirichlet2DSineFun j₁ j₂)) x - Δ (dirichlet2DSineFun j₁ j₂) x +
        dirichlet2DSineFun j₁ j₂ x =
      (dirichlet2DContEig j₁ j₂ ^ 2 + dirichlet2DContEig j₁ j₂ + 1) *
        dirichlet2DSineFun j₁ j₂ x := by
  let f₁ : ℝ → ℝ := fun t ↦ (-dirichlet2DContEig j₁ j₂) * MeasureTheory.dirichletSineFun j₁ t
  have hlap : Δ (dirichlet2DSineFun j₁ j₂) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ f₁ (y 0) * MeasureTheory.dirichletSineFun j₂ (y 1) := by
    ext y; rw [laplacian_dirichlet2DSineFun, dirichlet2DSineFun_apply]; dsimp [f₁]; ring
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_const.mul (contDiff_dirichletSineFun j₁)
  have hdf₁ : deriv f₁ = fun t ↦ (-dirichlet2DContEig j₁ j₂) *
      deriv (MeasureTheory.dirichletSineFun j₁) t := by
    ext t; rw [deriv_dirichletSineFun]
    exact ((hasDerivAt_dirichletSineFun j₁ t).const_mul (-dirichlet2DContEig j₁ j₂)).deriv
  have hddf₁ : deriv (deriv f₁) (x 0) =
      dirichlet2DContEig j₁ j₂ * MeasureTheory.dirichletEigenvalue j₁ *
        MeasureTheory.dirichletSineFun j₁ (x 0) := by
    rw [hdf₁]
    exact (((hasDerivAt_deriv_dirichletSineFun j₁ (x 0)).const_mul
      (-dirichlet2DContEig j₁ j₂)).deriv).trans (by ring)
  rw [hlap, laplacian_prodFun hf₁ (contDiff_dirichletSineFun j₂) x, hddf₁,
    (hasDerivAt_deriv_dirichletSineFun j₂ (x 1)).deriv, dirichlet2DSineFun_apply]
  dsimp [f₁]; rw [dirichlet2DContEig_apply]; ring

/-- Unique spectral solution of the discrete 2D Poisson problem `dirichlet2DMat N h *ᵥ x = 1`. -/
theorem dirichlet2D_poisson_ones_solve_iff (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (x : Fin (N * N) → ℝ) :
    dirichlet2DMat N h *ᵥ x = (fun _ ↦ 1) ↔
      x = ∑ j : Fin (N * N),
        (weightedDot (((N : ℝ) + 1) ^ 2) (fun _ ↦ 1) (dirichlet2DFlatMode N h j) /
          dirichlet2DFlatEig N h j) • dirichlet2DFlatMode N h j :=
  dirichlet2D_solve_iff N hh (fun _ ↦ 1) x

/-- Positive definiteness of `(X² + X + 1)(dirichlet2DMat N h)` for `h ≠ 0`. -/
theorem posDef_aeval_fourthOrder_dirichlet2DMat (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (Polynomial.aeval (dirichlet2DMat N h)
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ)).PosDef := by
  have hP_ne : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0
  have hP_nn : ∀ d : ℕ, 0 ≤ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).coeff d := by
    rintro (_ | _ | _ | d) <;> simp [Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  exact posDef_aeval_of_coeff_nonneg (posDef_dirichlet2DMat N hh) hP_ne hP_nn

private lemma eval_fourthOrder_flatEig_ne_zero (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (m : Fin (N * N)) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).eval (dirichlet2DFlatEig N h m) ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  have hpos := (dirichlet2DEig_pos_and_lt N hh ((flatten2DEquiv N).symm m)).1
  rw [← dirichlet2DFlatEig_apply] at hpos; nlinarith

/-- Unique spectral solution of `(X² + X + 1)(dirichlet2DMat N h) *ᵥ x = b` when
`h = 1 / (N + 1)`. -/
theorem dirichlet2D_fourthOrder_solve_iff (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (b x : Fin (N * N) → ℝ) :
    Polynomial.aeval (dirichlet2DMat N h)
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) *ᵥ x = b ↔
      x = ∑ j : Fin (N * N),
        (weightedDot (((N : ℝ) + 1) ^ 2) b (dirichlet2DFlatMode N h j) /
          (dirichlet2DFlatEig N h j ^ 2 + dirichlet2DFlatEig N h j + 1)) •
          dirichlet2DFlatMode N h j := by
  simpa only [eval_add, eval_pow, eval_X, eval_one] using
    aeval_solve_iff (by positivity) (weightedDot_dirichlet2DFlatMode_self N hh)
      (pairwise_weightedDot_dirichlet2DFlatMode N hh) (mulVec_dirichlet2DMat_flatMode N hh)
      (eval_fourthOrder_flatEig_ne_zero N hh) b x

/-- Entrywise spectral inverse of `(X² + X + 1)(dirichlet2DMat N h)` when `h = 1 / (N + 1)`. -/
theorem dirichlet2D_fourthOrder_inv_apply (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    (i k : Fin (N * N)) :
    (Polynomial.aeval (dirichlet2DMat N h)
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ))⁻¹ i k =
      ∑ j : Fin (N * N),
        (dirichlet2DFlatMode N h j k /
          ((((N : ℝ) + 1) ^ 2) *
            (dirichlet2DFlatEig N h j ^ 2 + dirichlet2DFlatEig N h j + 1))) *
          dirichlet2DFlatMode N h j i := by
  simpa only [eval_add, eval_pow, eval_X, eval_one] using
    aeval_inv_apply_eq_sum (by positivity) (weightedDot_dirichlet2DFlatMode_self N hh)
      (pairwise_weightedDot_dirichlet2DFlatMode N hh) (mulVec_dirichlet2DMat_flatMode N hh)
      (eval_fourthOrder_flatEig_ne_zero N hh) i k

end FourthOrderAndPoisson

/-! ### 4. Mixed Dirichlet–Neumann 2D Problem and Errata Counterexamples -/

section MixedDirichletNeumann

private lemma cos_odd_mul_pi_div_two (k : ℕ) :
    Real.cos ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1)) = 0 := by
  rw [show (Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
  ring

/-- Continuous 1D mixed Dirichlet–Neumann sine mode `√2 sin((π/2)(2(k + 1) - 1)x)`. -/
noncomputable def mixed1DSineFun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) * x)

/-- Definitional unfolding of `mixed1DSineFun`. -/
theorem mixed1DSineFun_def (k : ℕ) :
    mixed1DSineFun k =
      fun x ↦ Real.sqrt 2 * Real.sin ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) * x) := by rfl

/-- Pointwise evaluation of `mixed1DSineFun`. -/
@[simp, grind =]
theorem mixed1DSineFun_apply (k : ℕ) (x : ℝ) :
    mixed1DSineFun k x =
      Real.sqrt 2 * Real.sin ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) * x) := by rfl

private lemma contDiff_mixed1DSineFun (k : ℕ) : ContDiff ℝ ∞ (mixed1DSineFun k) := by
  rw [mixed1DSineFun_def]; exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)

private lemma hasDerivAt_mixed1DSineFun (k : ℕ) (x : ℝ) :
    HasDerivAt (mixed1DSineFun k)
      (Real.sqrt 2 * ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1)) *
        Real.cos ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) * x)) x := by
  rw [mixed1DSineFun_def]
  convert (((hasDerivAt_id' x).const_mul ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1))).sin).const_mul
    (Real.sqrt 2) using 1; ring

private lemma hasDerivAt_deriv_mixed1DSineFun (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (mixed1DSineFun k))
      (-(((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1)) ^ 2 * mixed1DSineFun k x)) x := by
  rw [funext fun t ↦ (hasDerivAt_mixed1DSineFun k t).deriv]
  convert (((hasDerivAt_id' x).const_mul
    ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1))).cos).const_mul
    (Real.sqrt 2 * ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1))) using 1
  rw [mixed1DSineFun_apply]; ring

private lemma deriv_mixed1DSineFun_one (k : ℕ) : deriv (mixed1DSineFun k) 1 = 0 := by
  rw [(hasDerivAt_mixed1DSineFun k 1).deriv, mul_one, cos_odd_mul_pi_div_two, mul_zero]

/-- Continuous 2D mixed Dirichlet–Neumann eigenmode on `(0, 1)²`. -/
noncomputable def mixed2DSineFun (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mixed1DSineFun k₁ (x 0) * mixed1DSineFun k₂ (x 1)

/-- Definitional unfolding of `mixed2DSineFun`. -/
theorem mixed2DSineFun_def (k₁ k₂ : ℕ) :
    mixed2DSineFun k₁ k₂ = fun x ↦ mixed1DSineFun k₁ (x 0) * mixed1DSineFun k₂ (x 1) := by rfl

/-- Pointwise evaluation of `mixed2DSineFun`. -/
@[simp, grind =]
theorem mixed2DSineFun_apply (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    mixed2DSineFun k₁ k₂ x = mixed1DSineFun k₁ (x 0) * mixed1DSineFun k₂ (x 1) := by rfl

/-- Continuous 2D mixed Dirichlet–Neumann eigenvalue. -/
noncomputable def mixed2DContEig (k₁ k₂ : ℕ) : ℝ :=
  (Real.pi / 2) ^ 2 * ((2 * ((k₁ : ℝ) + 1) - 1) ^ 2 + (2 * ((k₂ : ℝ) + 1) - 1) ^ 2)

/-- Definitional unfolding of `mixed2DContEig`. -/
theorem mixed2DContEig_def (k₁ k₂ : ℕ) :
    mixed2DContEig k₁ k₂ =
      (Real.pi / 2) ^ 2 * ((2 * ((k₁ : ℝ) + 1) - 1) ^ 2 + (2 * ((k₂ : ℝ) + 1) - 1) ^ 2) := by rfl

/-- Evaluation of `mixed2DContEig`. -/
@[simp, grind =]
theorem mixed2DContEig_apply (k₁ k₂ : ℕ) :
    mixed2DContEig k₁ k₂ =
      (Real.pi / 2) ^ 2 * ((2 * ((k₁ : ℝ) + 1) - 1) ^ 2 + (2 * ((k₂ : ℝ) + 1) - 1) ^ 2) := by rfl

/-- Continuous 2D mixed Dirichlet–Neumann Laplacian eigenvalue identity `-Δ φ = λ φ`. -/
theorem neg_laplacian_mixed2DSineFun (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (mixed2DSineFun k₁ k₂) x = mixed2DContEig k₁ k₂ * mixed2DSineFun k₁ k₂ x := by
  rw [mixed2DSineFun_def,
    laplacian_prodFun (contDiff_mixed1DSineFun k₁) (contDiff_mixed1DSineFun k₂) x,
    (hasDerivAt_deriv_mixed1DSineFun k₁ (x 0)).deriv,
    (hasDerivAt_deriv_mixed1DSineFun k₂ (x 1)).deriv, mixed2DContEig_apply]
  dsimp only; ring

/-- Homogeneous Dirichlet boundary vanishing at `x 0 = 0` and `x 1 = 0`. -/
theorem mixed2DSineFun_dirichlet_bc (k₁ k₂ : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 1 = 0) : mixed2DSineFun k₁ k₂ x = 0 := by
  rw [mixed2DSineFun_apply, mixed1DSineFun_apply, mixed1DSineFun_apply]
  rcases hx with h | h <;> simp [h]

/-- Homogeneous Neumann normal-derivative boundary condition along `x 0 = 1`. -/
theorem mixed2DSineFun_neumann_x_one (k₁ k₂ : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 1) :
    fderiv ℝ (mixed2DSineFun k₁ k₂) x (EuclideanSpace.single 0 1) = 0 := by
  rw [mixed2DSineFun_def,
    fderiv_prodFun_single_zero (contDiff_mixed1DSineFun k₁) (contDiff_mixed1DSineFun k₂) x,
    hx, deriv_mixed1DSineFun_one, zero_mul]

/-- Homogeneous Neumann normal-derivative boundary condition along `x 1 = 1`. -/
theorem mixed2DSineFun_neumann_y_one (k₁ k₂ : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hy : x 1 = 1) :
    fderiv ℝ (mixed2DSineFun k₁ k₂) x (EuclideanSpace.single 1 1) = 0 := by
  rw [mixed2DSineFun_def,
    fderiv_prodFun_single_one (contDiff_mixed1DSineFun k₁) (contDiff_mixed1DSineFun k₂) x,
    hy, deriv_mixed1DSineFun_one, mul_zero]

/-- Explicit `2 sin((π/2)(2(k₁+1)-1)x₀) sin((π/2)(2(k₂+1)-1)x₁)` formula for `mixed2DSineFun`. -/
theorem mixed2DSineFun_eq_two_mul_sin_mul_sin (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    mixed2DSineFun k₁ k₂ x =
      2 * Real.sin ((Real.pi / 2) * (2 * ((k₁ : ℝ) + 1) - 1) * x 0) *
        Real.sin ((Real.pi / 2) * (2 * ((k₂ : ℝ) + 1) - 1) * x 1) := by
  rw [mixed2DSineFun_apply, mixed1DSineFun_apply, mixed1DSineFun_apply]
  linear_combination Real.sin ((Real.pi / 2) * (2 * ((k₁ : ℝ) + 1) - 1) * x 0) *
    Real.sin ((Real.pi / 2) * (2 * ((k₂ : ℝ) + 1) - 1) * x 1) * Real.mul_self_sqrt zero_le_two

private lemma intervalIntegral_mixed1DSineFun_mul (k l : ℕ) :
    (∫ x in (0 : ℝ)..1, mixed1DSineFun k x * mixed1DSineFun l x) =
      if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl; rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
    set ξ : ℝ := (Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) with hξ
    have hξ_pos : 0 < ξ := by rw [hξ]; have : 0 < 2 * ((k : ℝ) + 1) - 1 := by linarith
                              positivity
    have hfun : (fun x : ℝ ↦ mixed1DSineFun k x * mixed1DSineFun k x) =
        fun x ↦ 1 - Real.cos (2 * ξ * x) := by
      ext x; rw [mixed1DSineFun_apply, show (Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1) * x = ξ * x
        by rw [hξ], show 2 * ξ * x = 2 * (ξ * x) by ring, Real.cos_two_mul, Real.cos_sq']
      linear_combination Real.sin (ξ * x) ^ 2 * Real.mul_self_sqrt zero_le_two
    let F : ℝ → ℝ := fun x ↦ x - Real.sin (2 * ξ * x) / (2 * ξ)
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 - Real.cos (2 * ξ * x)) x := fun x _ ↦ by
      have hs := (((hasDerivAt_id' x).const_mul (2 * ξ)).sin).div_const (2 * ξ)
      convert (hasDerivAt_id' x).sub hs using 1; field_simp [hξ_pos.ne']
    have hint : IntervalIntegrable (fun x ↦ 1 - Real.cos (2 * ξ * x)) MeasureTheory.volume 0 1 :=
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; dsimp [F]
    have hsin1 : Real.sin (2 * ξ * 1) = 0 := by
      rw [hξ, show 2 * ((Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1)) * 1 =
        ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k + 1)
    rw [hsin1]; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hkl hc).elim]
    set ξk : ℝ := (Real.pi / 2) * (2 * ((k : ℝ) + 1) - 1)
    set ξl : ℝ := (Real.pi / 2) * (2 * ((l : ℝ) + 1) - 1)
    let W : ℝ → ℝ := fun x ↦ deriv (mixed1DSineFun k) x * mixed1DSineFun l x -
      mixed1DSineFun k x * deriv (mixed1DSineFun l) x
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt W ((ξl ^ 2 - ξk ^ 2) * (mixed1DSineFun k x * mixed1DSineFun l x)) x :=
      fun x _ ↦ by
        have uk := hasDerivAt_mixed1DSineFun k x; have ul := hasDerivAt_mixed1DSineFun l x
        have h1 := (hasDerivAt_deriv_mixed1DSineFun k x).mul (ul.deriv ▸ ul)
        have h2 := (uk.deriv ▸ uk).mul (hasDerivAt_deriv_mixed1DSineFun l x)
        convert h1.sub h2 using 1; ring
    have hint : IntervalIntegrable (fun x ↦ mixed1DSineFun k x * mixed1DSineFun l x)
        MeasureTheory.volume 0 1 :=
      (((contDiff_mixed1DSineFun k).continuous).mul
        ((contDiff_mixed1DSineFun l).continuous)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hint.const_mul (ξl ^ 2 - ξk ^ 2))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hW0 : W 0 = 0 := by simp [W, mixed1DSineFun_apply]
    have hW1 : W 1 = 0 := by simp [W, deriv_mixed1DSineFun_one]
    rw [hW1, hW0, sub_zero] at hftc
    have hne : ξl ^ 2 - ξk ^ 2 ≠ 0 := by
      have hk_ne_l : (k : ℝ) ≠ (l : ℝ) := by exact_mod_cast hkl
      have hξ_pos : 0 < ξl + ξk := by
        have : 0 < 2 * ((k : ℝ) + 1) - 1 := by linarith
        have : 0 < 2 * ((l : ℝ) + 1) - 1 := by linarith
        positivity
      have hξ_sub : ξl - ξk ≠ 0 := fun hs ↦ hk_ne_l (by
        have := Real.pi_pos; dsimp [ξk, ξl] at hs; nlinarith)
      exact (show ξl ^ 2 - ξk ^ 2 = (ξl - ξk) * (ξl + ξk) by ring) ▸ mul_ne_zero hξ_sub hξ_pos.ne'
    exact (mul_eq_zero.mp hftc).resolve_left hne

/-- Iterated interval-integral `L²((0, 1)²)` orthonormality of `mixed2DSineFun`. -/
theorem intervalIntegral_mixed2DSineFun_mul (k₁ k₂ l₁ l₂ : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        mixed2DSineFun k₁ k₂ !₂[x, y] * mixed2DSineFun l₁ l₂ !₂[x, y]) =
      if k₁ = l₁ ∧ k₂ = l₂ then 1 else 0 := by
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, mixed2DSineFun k₁ k₂ !₂[x, y] * mixed2DSineFun l₁ l₂ !₂[x, y]) =
        (mixed1DSineFun k₁ x * mixed1DSineFun l₁ x) * (if k₂ = l₂ then 1 else 0) := fun x ↦ by
    have hfun : (fun y : ℝ ↦ mixed2DSineFun k₁ k₂ !₂[x, y] * mixed2DSineFun l₁ l₂ !₂[x, y]) =
        fun y ↦ (mixed1DSineFun k₁ x * mixed1DSineFun l₁ x) *
          (mixed1DSineFun k₂ y * mixed1DSineFun l₂ y) := by
      ext y; simp only [mixed2DSineFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_mixed1DSineFun_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const, intervalIntegral_mixed1DSineFun_mul]
  by_cases h1 : k₁ = l₁ <;> by_cases h2 : k₂ = l₂ <;> simp [h1, h2]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing the repeated-`x` continuous mode display
for `(k₁, k₂) = (0, 0)` violates both the Dirichlet boundary condition along `x 1 = 0` at
`!₂[1, 0]` and `-Δ φ = mixed2DContEig 0 0 * φ` at `!₂[1 / 2, 1 / 2]`. -/
theorem mixed2D_line525_counterexample :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      2 * Real.sin ((Real.pi / 2) * (2 * 1 - 1) * x 0) *
        Real.sin ((Real.pi / 2) * (2 * 1 - 1) * x 0)
    ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
        φ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      -Δ φ (!₂[(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) ≠
        mixed2DContEig 0 0 * φ (!₂[(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) := by
  intro φ
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · change 2 * Real.sin ((Real.pi / 2) * (2 * 1 - 1) * (1 : ℝ)) *
      Real.sin ((Real.pi / 2) * (2 * 1 - 1) * (1 : ℝ)) ≠ 0
    rw [show (Real.pi / 2) * (2 * 1 - 1) * (1 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · let f : ℝ → ℝ := fun t ↦ 1 - Real.cos (Real.pi * t)
    have hφ_eq : φ = fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * (fun _ : ℝ ↦ (1 : ℝ)) (y 1) := by
      ext y; dsimp only [φ, f]; set θ := Real.pi * y 0 / 2
      rw [show (Real.pi / 2) * (2 * 1 - 1) * y 0 = θ by ring,
        show Real.pi * y 0 = 2 * θ by ring, Real.cos_two_mul, Real.cos_sq']
      ring
    have hf : ContDiff ℝ ∞ f :=
      contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hd1 : ∀ t : ℝ, HasDerivAt f (Real.pi * Real.sin (Real.pi * t)) t := fun t ↦ by
      convert (((hasDerivAt_id' t).const_mul Real.pi).cos).const_sub (1 : ℝ) using 1; ring
    have hd2 : HasDerivAt (deriv f) (Real.pi ^ 2 * Real.cos (Real.pi * (1 / 2))) (1 / 2) := by
      rw [funext fun t ↦ (hd1 t).deriv]
      convert (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul Real.pi).sin).const_mul Real.pi using 1; ring
    let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
    have hlap : Δ φ p = 0 := by
      rw [hφ_eq, laplacian_prodFun hf contDiff_const p, show p 0 = 1 / 2 from rfl, hd2.deriv]
      simp only [deriv_const', mul_zero, add_zero, mul_one,
        show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hφp : φ p = 1 := by
      rw [hφ_eq]; dsimp only [f]
      rw [show p 0 = 1 / 2 from rfl, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
        Real.cos_pi_div_two]; ring
    have heig_pos : 0 < mixed2DContEig 0 0 := by
      rw [mixed2DContEig_apply]; have := Real.pi_pos; positivity
    change -Δ φ p ≠ mixed2DContEig 0 0 * φ p
    rw [hlap, neg_zero, hφp, mul_one]; exact heig_pos.ne

/-- Discrete 1D ghost-point mixed Dirichlet–Neumann Laplacian (`u_0 = 0`, `u_{N+1} = u_{N-1}`). -/
noncomputable def mixed1DLaplacian (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / h ^ 2) • Matrix.of fun i j : Fin N ↦
    if i.1 = j.1 then 2 else if i.1 + 1 = j.1 then -1
    else if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) else 0

theorem mixed1DLaplacian_def (N : ℕ) (h : ℝ) :
    mixed1DLaplacian N h = (1 / h ^ 2) • Matrix.of fun i j : Fin N ↦
      if i.1 = j.1 then 2 else if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) else 0 := by rfl

@[simp, grind =]
theorem mixed1DLaplacian_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    mixed1DLaplacian N h i j = (1 / h ^ 2) *
      (if i = j then 2 else if i.1 + 1 = j.1 then -1
      else if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) else 0) := by
  simp [mixed1DLaplacian_def, Fin.ext_iff]

/-- Discrete 1D mixed Dirichlet–Neumann eigenvalue `(4 / h²) sin²((π/4)(2(k + 1) - 1)h)`. -/
noncomputable def mixed1DEig (N : ℕ) (h : ℝ) (k : Fin N) : ℝ :=
  (4 / h ^ 2) * Real.sin ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) ^ 2

theorem mixed1DEig_def (N : ℕ) (h : ℝ) (k : Fin N) :
    mixed1DEig N h k =
      (4 / h ^ 2) * Real.sin ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) ^ 2 := by rfl

@[simp, grind =]
theorem mixed1DEig_apply (N : ℕ) (h : ℝ) (k : Fin N) :
    mixed1DEig N h k =
      (4 / h ^ 2) * Real.sin ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) ^ 2 := by rfl

/-- Sampled discrete 1D mixed Dirichlet–Neumann mode on `x_j = (j + 1) h`. -/
noncomputable def mixed1DMode (N : ℕ) (h : ℝ) (k : Fin N) : Fin N → ℝ :=
  fun j ↦ Real.sqrt 2 * Real.sin ((Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * ((j.1 : ℝ) + 1) * h)

theorem mixed1DMode_def (N : ℕ) (h : ℝ) (k : Fin N) :
    mixed1DMode N h k = fun j ↦ Real.sqrt 2 *
      Real.sin ((Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * ((j.1 : ℝ) + 1) * h) := by rfl

@[simp, grind =]
theorem mixed1DMode_apply (N : ℕ) (h : ℝ) (k j : Fin N) :
    mixed1DMode N h k j = Real.sqrt 2 *
      Real.sin ((Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * ((j.1 : ℝ) + 1) * h) := by rfl

private lemma mixed1DAngle_bounds (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) (k : Fin N) :
    0 < (Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h ∧
      (Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h < Real.pi / 2 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hk0 : 0 < 2 * ((k.1 : ℝ) + 1) - 1 := by linarith
  have hkN : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
  have hdiv : (2 * ((k.1 : ℝ) + 1) - 1) / (2 * (N : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨by positivity, ?_⟩
  rw [hh, show (Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * (1 / (N : ℝ)) =
    ((2 * ((k.1 : ℝ) + 1) - 1) / (2 * (N : ℝ))) * (Real.pi / 2) by field_simp [hN.ne']; ring]
  nlinarith [Real.pi_pos]

/-- Strict positivity `0 < mixed1DEig N h k` for `[NeZero N]` and `h = 1 / N`. -/
theorem mixed1DEig_pos (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) (k : Fin N) :
    0 < mixed1DEig N h k := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := by rw [hh]; positivity
  obtain ⟨hpos, hlt⟩ := mixed1DAngle_bounds N hh k
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos (lt_trans hlt (half_lt_self Real.pi_pos))
  rw [mixed1DEig_apply]; exact mul_pos (by positivity) (sq_pos_of_pos hsin)

private lemma strictMono_mixed1DEig (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) :
    StrictMono (mixed1DEig N h) := fun a b hab ↦ by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := by rw [hh]; positivity
  obtain ⟨ha0, ha1⟩ := mixed1DAngle_bounds N hh a
  obtain ⟨hb0, hb1⟩ := mixed1DAngle_bounds N hh b
  have hab' : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
  have hπh : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
  have hφ_lt : (Real.pi / 4) * (2 * ((a.1 : ℝ) + 1) - 1) * h <
      (Real.pi / 4) * (2 * ((b.1 : ℝ) + 1) - 1) * h := by nlinarith
  have hsin_lt := Real.strictMonoOn_sin
    ⟨le_trans (by linarith [Real.pi_pos]) ha0.le, ha1.le⟩
    ⟨le_trans (by linarith [Real.pi_pos]) hb0.le, hb1.le⟩ hφ_lt
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi ha0 (lt_trans ha1 (half_lt_self Real.pi_pos))
  have hsq_lt : Real.sin ((Real.pi / 4) * (2 * ((a.1 : ℝ) + 1) - 1) * h) ^ 2 <
      Real.sin ((Real.pi / 4) * (2 * ((b.1 : ℝ) + 1) - 1) * h) ^ 2 := by
    refine sq_lt_sq.mpr ?_
    rw [abs_of_pos hsin_pos, abs_of_pos (lt_trans hsin_pos hsin_lt)]
    exact hsin_lt
  rw [mixed1DEig_apply, mixed1DEig_apply]
  exact mul_lt_mul_of_pos_left hsq_lt (by positivity)

/-- Eigenpair identity `mixed1DLaplacian N h *ᵥ mixed1DMode N h k = mixed1DEig N h k • v_k`. -/
theorem mulVec_mixed1DLaplacian_mode (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ))
    (k : Fin N) :
    mixed1DLaplacian N h *ᵥ mixed1DMode N h k = mixed1DEig N h k • mixed1DMode N h k := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set θ : ℝ := (Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * h with hθ_def
  have hcos_Nθ : Real.cos ((N : ℝ) * θ) = 0 := by
    have hang : (N : ℝ) * θ = (Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) := by
      rw [hθ_def, hh]; field_simp [hN_ne]
    rw [hang]; exact cos_odd_mul_pi_div_two k.1
  let g : ℕ → ℝ := fun r ↦ Real.sqrt 2 * Real.sin ((r : ℝ) * θ)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_ghost : g (N + 1) = g (N - 1) := by
    dsimp [g]
    rw [show ((N + 1 : ℕ) : ℝ) * θ = (N : ℝ) * θ + θ by push_cast; ring,
      show ((N - 1 : ℕ) : ℝ) * θ = (N : ℝ) * θ - θ by
        rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring,
      Real.sin_add, Real.sin_sub, hcos_Nθ]; ring
  ext i; rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hmode : ∀ j : Fin N, mixed1DMode N h k j = g (j.1 + 1) := fun j ↦ by
    rw [mixed1DMode_apply]; dsimp [g]; congr 2; rw [hθ_def]; push_cast; ring
  have hsum : (∑ j : Fin N, mixed1DLaplacian N h i j * mixed1DMode N h k j) =
      (1 / h ^ 2) * (2 * g (i.1 + 1) - g (i.1 + 2) - g i.1) := by
    simp_rw [mixed1DLaplacian_apply, hmode, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hsplit : ∀ j : Fin N,
        (if i = j then 2 else if i.1 + 1 = j.1 then -1
          else if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) else 0) * g (j.1 + 1) =
          (if i = j then 2 * g (j.1 + 1) else 0) + (if i.1 + 1 = j.1 then -g (j.1 + 1) else 0) +
            (if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) * g (j.1 + 1) else 0) := by
      intro j
      by_cases h0 : i = j
      · subst h0; simp
      · by_cases h1 : i.1 + 1 = j.1
        · have hne2 : j.1 + 1 ≠ i.1 := by omega
          simp [h0, h1, hne2]
        · by_cases h2 : j.1 + 1 = i.1 <;> simp [h0, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s0 : (∑ j : Fin N, if i = j then 2 * g (j.1 + 1) else 0) = 2 * g (i.1 + 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact ite_eq_right_iff.mpr fun hij ↦ (hji hij.symm).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have s1 : (∑ j : Fin N, if i.1 + 1 = j.1 then -g (j.1 + 1) else 0) =
        if i.1 + 1 < N then -g (i.1 + 2) else 0 := by
      by_cases hlt : i.1 + 1 < N
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim, Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
        · simp
        · intro j _ hne; exact ite_eq_right_iff.mpr fun heq ↦ (hne (Fin.ext heq.symm)).elim
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by omega
    have s2 : (∑ j : Fin N,
          if j.1 + 1 = i.1 then (if i.1 + 1 = N then -2 else -1) * g (j.1 + 1) else 0) =
        if 0 < i.1 then (if i.1 + 1 = N then -2 else -1) * g i.1 else 0 := by
      by_cases hp : 0 < i.1
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
        let j2 : Fin N := ⟨i.1 - 1, by omega⟩
        rw [Finset.sum_eq_single j2]
        · have hj2 : j2.1 + 1 = i.1 := Nat.sub_add_cancel hp
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc hj2).elim, hj2]
        · intro j _ hne
          have hv : j.1 + 1 ≠ i.1 := fun heq ↦ hne (Fin.ext (show j.1 = i.1 - 1 by omega))
          exact ite_eq_right_iff.mpr fun hc ↦ (hv hc).elim
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by omega
    rw [s0, s1, s2]
    have hi_lt := i.isLt
    split_ifs with c1 c2 c3
    · omega
    · ring
    · rw [show i.1 = 0 by omega, hg0]; ring
    · rw [show i.1 + 2 = N + 1 by omega, hg_ghost, show N - 1 = i.1 by omega]; ring
    · omega
    · have hi0 : i.1 = 0 := by omega
      have hN1 : N = 1 := by omega
      rw [hi0, show 0 + 2 = N + 1 by omega, hg_ghost, hN1]; simp [hg0]
  rw [hsum, hmode i, mixed1DEig_apply]; dsimp [g]
  have htrig : Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) + Real.sin ((i.1 : ℝ) * θ) =
      2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
    rw [show ((i.1 + 2 : ℕ) : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      show (i.1 : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring
  have hcos_half : 1 - Real.cos θ =
      2 * Real.sin ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) ^ 2 := by
    rw [show θ = 2 * ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) by rw [hθ_def]; ring,
      Real.cos_two_mul, Real.cos_sq']; ring
  linear_combination (1 / h ^ 2) * Real.sqrt 2 * (-htrig) +
    (2 / h ^ 2) * Real.sqrt 2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) * hcos_half

/-- Boundary-halved trapezoidal quadrature weight (`1` for `j.1 + 1 < N`, `1 / 2` at `j.1 + 1 = N`).
-/
noncomputable def mixedTrapWeight (N : ℕ) (j : Fin N) : ℝ := if j.1 + 1 < N then 1 else 1 / 2

/-- Definitional unfolding of `mixedTrapWeight`. -/
theorem mixedTrapWeight_def (N : ℕ) (j : Fin N) :
    mixedTrapWeight N j = if j.1 + 1 < N then 1 else 1 / 2 := by rfl

/-- Evaluation of `mixedTrapWeight`. -/
@[simp, grind =]
theorem mixedTrapWeight_apply (N : ℕ) (j : Fin N) :
    mixedTrapWeight N j = if j.1 + 1 < N then 1 else 1 / 2 := by rfl

/-- 1D boundary-halved trapezoidal inner product on `Fin N → ℝ`. -/
noncomputable def mixed1DTrapDot (N : ℕ) (u v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, mixedTrapWeight N j * u j * v j

/-- Definitional unfolding of `mixed1DTrapDot`. -/
theorem mixed1DTrapDot_def (N : ℕ) (u v : Fin N → ℝ) :
    mixed1DTrapDot N u v = (1 / (N : ℝ)) * ∑ j : Fin N, mixedTrapWeight N j * u j * v j := by rfl

/-- Evaluation of `mixed1DTrapDot`. -/
@[simp, grind =]
theorem mixed1DTrapDot_apply (N : ℕ) (u v : Fin N → ℝ) :
    mixed1DTrapDot N u v = (1 / (N : ℝ)) * ∑ j : Fin N, mixedTrapWeight N j * u j * v j := by rfl

private lemma mixedTrapWeight_mul_mixed1DLaplacian_comm (N : ℕ) (h : ℝ) (i j : Fin N) :
    mixedTrapWeight N i * mixed1DLaplacian N h i j =
      mixedTrapWeight N j * mixed1DLaplacian N h j i := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  simp only [mixedTrapWeight_apply, mixed1DLaplacian_apply, Fin.mk.injEq]
  (split_ifs <;> try (exfalso; omega)) <;> ring

private lemma mixed1DTrapDot_mulVec_comm (N : ℕ) (h : ℝ) (u v : Fin N → ℝ) :
    mixed1DTrapDot N (mixed1DLaplacian N h *ᵥ u) v =
      mixed1DTrapDot N u (mixed1DLaplacian N h *ᵥ v) := by
  simp only [mixed1DTrapDot_apply, mulVec, dotProduct]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination u j * v i * mixedTrapWeight_mul_mixed1DLaplacian_comm N h i j

private lemma two_sin_mul_sum_cos_even (m : ℕ) (θ : ℝ) :
    2 * Real.sin θ * (∑ j : Fin m, Real.cos (2 * ((j.1 : ℝ) + 1) * θ)) =
      Real.sin ((2 * (m : ℝ) + 1) * θ) - Real.sin θ := by
  induction m with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih,
        show (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((r : ℝ) + 1) * θ + θ by push_cast; ring,
        show (2 * (r : ℝ) + 1) * θ = 2 * ((r : ℝ) + 1) * θ - θ by ring,
        Real.sin_add, Real.sin_sub]
      ring

/-- Unit self-norm `mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h k) = 1`. -/
theorem mixed1DTrapDot_mode_self (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) (k : Fin N) :
    mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h k) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hN_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set θ : ℝ := (Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * h with hθ_def
  have hcos_Nθ : Real.cos (((m + 1 : ℕ) : ℝ) * θ) = 0 := by
    have hang : ((m + 1 : ℕ) : ℝ) * θ = (Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) := by
      rw [hθ_def, hh]; field_simp [hN_ne]
    rw [hang]; exact cos_odd_mul_pi_div_two k.1
  have hcos_2Nθ : Real.cos (2 * (((m + 1 : ℕ) : ℝ) * θ)) = -1 := by
    rw [Real.cos_two_mul, hcos_Nθ]; norm_num
  have hsin_2Nθ : Real.sin (2 * (((m + 1 : ℕ) : ℝ) * θ)) = 0 := by
    rw [Real.sin_two_mul, hcos_Nθ, mul_zero]
  obtain ⟨hb0, hb1⟩ := mixed1DAngle_bounds (m + 1) hh k
  have hθ2 : θ = 2 * ((Real.pi / 4) * (2 * ((k.1 : ℝ) + 1) - 1) * h) := by rw [hθ_def]; ring
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsq : ∀ j : Fin (m + 1),
      mixed1DMode (m + 1) h k j * mixed1DMode (m + 1) h k j =
        1 - Real.cos (2 * (((j.1 : ℝ) + 1) * θ)) := fun j ↦ by
    rw [mixed1DMode_apply, show (Real.pi / 2) * (2 * ((k.1 : ℝ) + 1) - 1) * ((j.1 : ℝ) + 1) * h =
        ((j.1 : ℝ) + 1) * θ by rw [hθ_def]; ring,
      Real.cos_two_mul, Real.cos_sq']
    linear_combination Real.sin (((j.1 : ℝ) + 1) * θ) ^ 2 * Real.mul_self_sqrt zero_le_two
  rw [mixed1DTrapDot_apply, Fin.sum_univ_castSucc]
  have hint : ∀ j : Fin m,
      mixedTrapWeight (m + 1) j.castSucc *
          mixed1DMode (m + 1) h k j.castSucc * mixed1DMode (m + 1) h k j.castSucc =
        1 - Real.cos (2 * ((j.1 : ℝ) + 1) * θ) := fun j ↦ by
    have hj_lt : j.1 + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    rw [mul_assoc, hsq j.castSucc, mixedTrapWeight_apply, Fin.val_castSucc,
      ite_eq_left_iff.mpr fun hc ↦ (hc hj_lt).elim, one_mul]
    ring_nf
  have hlast : mixedTrapWeight (m + 1) (Fin.last m) *
      mixed1DMode (m + 1) h k (Fin.last m) * mixed1DMode (m + 1) h k (Fin.last m) = 1 := by
    rw [mul_assoc, hsq (Fin.last m), mixedTrapWeight_apply, Fin.val_last,
      ite_eq_right_iff.mpr (by omega), show ((m : ℝ) + 1) * θ = ((m + 1 : ℕ) : ℝ) * θ by
        push_cast; rfl, hcos_2Nθ]; norm_num
  have htel := two_sin_mul_sum_cos_even m θ
  rw [show (2 * (m : ℝ) + 1) * θ = 2 * (((m + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
    Real.sin_sub, hsin_2Nθ, hcos_2Nθ] at htel
  have hcos_sum : (∑ j : Fin m, Real.cos (2 * ((j.1 : ℝ) + 1) * θ)) = 0 :=
    (mul_eq_zero.mp (htel.trans (by ring))).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
  simp_rw [hint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hcos_sum, sub_zero, hlast]
  push_cast at hN_ne ⊢; field_simp [hN_ne]

/-- Pairwise orthogonality of `mixed1DMode N h` under `mixed1DTrapDot N`. -/
theorem pairwise_mixed1DTrapDot_mode (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) :
    Pairwise (fun k l ↦ mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h l) = 0) := by
  intro k l hkl
  have hsym := mixed1DTrapDot_mulVec_comm N h (mixed1DMode N h k) (mixed1DMode N h l)
  rw [mulVec_mixed1DLaplacian_mode N hh k, mulVec_mixed1DLaplacian_mode N hh l] at hsym
  have hsmul_l : mixed1DTrapDot N (mixed1DEig N h k • mixed1DMode N h k) (mixed1DMode N h l) =
      mixed1DEig N h k * mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h l) := by
    simp only [mixed1DTrapDot_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsmul_r : mixed1DTrapDot N (mixed1DMode N h k) (mixed1DEig N h l • mixed1DMode N h l) =
      mixed1DEig N h l * mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h l) := by
    simp only [mixed1DTrapDot_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsmul_l, hsmul_r] at hsym
  have hne : mixed1DEig N h k - mixed1DEig N h l ≠ 0 :=
    sub_ne_zero.mpr ((strictMono_mixed1DEig N hh).injective.ne hkl)
  exact (mul_eq_zero.mp (show (mixed1DEig N h k - mixed1DEig N h l) *
    mixed1DTrapDot N (mixed1DMode N h k) (mixed1DMode N h l) = 0 by linarith)).resolve_left hne

/-- Discrete 2D mixed Dirichlet–Neumann Laplacian on `Fin N × Fin N` as a Kronecker sum. -/
noncomputable def mixed2DLaplacian (N : ℕ) (h : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.kroneckerSum (mixed1DLaplacian N h) (mixed1DLaplacian N h)

/-- Definitional unfolding of `mixed2DLaplacian`. -/
theorem mixed2DLaplacian_def (N : ℕ) (h : ℝ) :
    mixed2DLaplacian N h = Matrix.kroneckerSum (mixed1DLaplacian N h) (mixed1DLaplacian N h) := by
  rfl

/-- Entry formula for `mixed2DLaplacian`. -/
@[simp, grind =]
theorem mixed2DLaplacian_apply (N : ℕ) (h : ℝ) (p q : Fin N × Fin N) :
    mixed2DLaplacian N h p q =
      (if p.2 = q.2 then mixed1DLaplacian N h p.1 q.1 else 0) +
        (if p.1 = q.1 then mixed1DLaplacian N h p.2 q.2 else 0) := by
  simp [mixed2DLaplacian_def]

/-- Discrete 2D mixed Dirichlet–Neumann eigenvalue `λ_{k₁} + λ_{k₂}`. -/
noncomputable def mixed2DEig (N : ℕ) (h : ℝ) (k : Fin N × Fin N) : ℝ :=
  mixed1DEig N h k.1 + mixed1DEig N h k.2

/-- Definitional unfolding of `mixed2DEig`. -/
theorem mixed2DEig_def (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    mixed2DEig N h k = mixed1DEig N h k.1 + mixed1DEig N h k.2 := by rfl

/-- Evaluation of `mixed2DEig`. -/
@[simp, grind =]
theorem mixed2DEig_apply (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    mixed2DEig N h k = mixed1DEig N h k.1 + mixed1DEig N h k.2 := by rfl

/-- Tensor-product discrete 2D mixed Dirichlet–Neumann mode on `Fin N × Fin N`. -/
noncomputable def mixed2DMode (N : ℕ) (h : ℝ) (k : Fin N × Fin N) : Fin N × Fin N → ℝ :=
  fun j ↦ mixed1DMode N h k.1 j.1 * mixed1DMode N h k.2 j.2

/-- Definitional unfolding of `mixed2DMode`. -/
theorem mixed2DMode_def (N : ℕ) (h : ℝ) (k : Fin N × Fin N) :
    mixed2DMode N h k = fun j ↦ mixed1DMode N h k.1 j.1 * mixed1DMode N h k.2 j.2 := by rfl

/-- Entry formula for `mixed2DMode`. -/
@[simp, grind =]
theorem mixed2DMode_apply (N : ℕ) (h : ℝ) (k j : Fin N × Fin N) :
    mixed2DMode N h k j = mixed1DMode N h k.1 j.1 * mixed1DMode N h k.2 j.2 := by rfl

/-- 2D tensor-product boundary-halved trapezoidal inner product on `Fin N × Fin N → ℝ`. -/
noncomputable def mixed2DTrapDot (N : ℕ) (u v : Fin N × Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) ^ 2)) *
    ∑ j : Fin N × Fin N, (mixedTrapWeight N j.1 * mixedTrapWeight N j.2) * u j * v j

/-- Definitional unfolding of `mixed2DTrapDot`. -/
theorem mixed2DTrapDot_def (N : ℕ) (u v : Fin N × Fin N → ℝ) :
    mixed2DTrapDot N u v = (1 / ((N : ℝ) ^ 2)) *
      ∑ j : Fin N × Fin N, (mixedTrapWeight N j.1 * mixedTrapWeight N j.2) * u j * v j := by rfl

/-- Evaluation of `mixed2DTrapDot`. -/
@[simp, grind =]
theorem mixed2DTrapDot_apply (N : ℕ) (u v : Fin N × Fin N → ℝ) :
    mixed2DTrapDot N u v = (1 / ((N : ℝ) ^ 2)) *
      ∑ j : Fin N × Fin N, (mixedTrapWeight N j.1 * mixedTrapWeight N j.2) * u j * v j := by rfl

/-- Strict positivity `0 < mixed2DEig N h k` for `[NeZero N]` and `h = 1 / N`. -/
theorem mixed2DEig_pos (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) (k : Fin N × Fin N) :
    0 < mixed2DEig N h k := add_pos (mixed1DEig_pos N hh k.1) (mixed1DEig_pos N hh k.2)

/-- 2D mixed Dirichlet–Neumann eigenpair identity. -/
theorem mulVec_mixed2DLaplacian_mode (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ))
    (k : Fin N × Fin N) :
    mixed2DLaplacian N h *ᵥ mixed2DMode N h k = mixed2DEig N h k • mixed2DMode N h k :=
  Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (mulVec_mixed1DLaplacian_mode N hh k.1) (mulVec_mixed1DLaplacian_mode N hh k.2)

private lemma mixed2DTrapDot_prod_mul (N : ℕ) (u₁ u₂ v₁ v₂ : Fin N → ℝ) :
    mixed2DTrapDot N (fun j ↦ u₁ j.1 * v₁ j.2) (fun j ↦ u₂ j.1 * v₂ j.2) =
      mixed1DTrapDot N u₁ u₂ * mixed1DTrapDot N v₁ v₂ := by
  simp only [mixed2DTrapDot_apply, mixed1DTrapDot_apply, Fintype.sum_prod_type]
  have hsum : (∑ a : Fin N, ∑ b : Fin N,
        (mixedTrapWeight N a * mixedTrapWeight N b) * (u₁ a * v₁ b) * (u₂ a * v₂ b)) =
      (∑ a : Fin N, mixedTrapWeight N a * u₁ a * u₂ a) *
        ∑ b : Fin N, mixedTrapWeight N b * v₁ b * v₂ b := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sq, ← one_div_mul_one_div]; ring

/-- Unit self-norm `mixed2DTrapDot N (mixed2DMode N h k) (mixed2DMode N h k) = 1`. -/
theorem mixed2DTrapDot_mode_self (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ))
    (k : Fin N × Fin N) : mixed2DTrapDot N (mixed2DMode N h k) (mixed2DMode N h k) = 1 := by
  rw [mixed2DMode_def, mixed2DTrapDot_prod_mul, mixed1DTrapDot_mode_self N hh k.1,
    mixed1DTrapDot_mode_self N hh k.2, mul_one]

/-- Pairwise orthogonality of `mixed2DMode N h` under `mixed2DTrapDot N`. -/
theorem pairwise_mixed2DTrapDot_mode (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) :
    Pairwise (fun k l ↦ mixed2DTrapDot N (mixed2DMode N h k) (mixed2DMode N h l) = 0) := by
  intro k l hkl; rw [mixed2DMode_def, mixed2DMode_def, mixed2DTrapDot_prod_mul]
  by_cases h1 : k.1 = l.1
  · rw [pairwise_mixed1DTrapDot_mode N hh (fun h2 ↦ hkl (Prod.ext h1 h2)), mul_zero]
  · rw [pairwise_mixed1DTrapDot_mode N hh h1, zero_mul]

/-- Unique spectral solution of `mixed2DLaplacian N h *ᵥ x = b` for `[NeZero N]`, `h = 1 / N`. -/
theorem mixed2D_solve_iff (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ))
    (b x : Fin N × Fin N → ℝ) :
    mixed2DLaplacian N h *ᵥ x = b ↔
      x = ∑ k : Fin N × Fin N,
        (mixed2DTrapDot N b (mixed2DMode N h k) / mixed2DEig N h k) • mixed2DMode N h k := by
  have hw : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N); positivity
  let s : Fin N × Fin N → ℝ := fun j ↦ Real.sqrt (mixedTrapWeight N j.1 * mixedTrapWeight N j.2)
  have hs_pos : ∀ j, 0 < s j := fun j ↦ Real.sqrt_pos.mpr
    (mul_pos (by rw [mixedTrapWeight_apply]; split_ifs <;> norm_num)
      (by rw [mixedTrapWeight_apply]; split_ifs <;> norm_num))
  have hs_sq : ∀ j, s j * s j = mixedTrapWeight N j.1 * mixedTrapWeight N j.2 := fun j ↦
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mp (hs_pos j)))
  let B : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
    Matrix.of fun i j ↦ s i * mixed2DLaplacian N h i j * (s j)⁻¹
  let v_sc : Fin N × Fin N → Fin N × Fin N → ℝ := fun k j ↦ s j * mixed2DMode N h k j
  have hB_mul : ∀ u : Fin N × Fin N → ℝ,
      B *ᵥ (fun j ↦ s j * u j) = fun i ↦ s i * (mixed2DLaplacian N h *ᵥ u) i := fun u ↦ by
    ext i; simp only [B, mulVec, dotProduct, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (hs_pos j).ne'; field_simp [hj]
  have hdot : ∀ u v : Fin N × Fin N → ℝ,
      weightedDot ((N : ℝ) ^ 2) (fun j ↦ s j * u j) (fun j ↦ s j * v j) =
        mixed2DTrapDot N u v := fun u v ↦ by
    simp only [weightedDot_apply, mixed2DTrapDot_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show s j * u j * (s j * v j) = (s j * s j) * u j * v j by ring, hs_sq j]
  have heig : ∀ k, B *ᵥ v_sc k = mixed2DEig N h k • v_sc k := fun k ↦ by
    ext i; rw [hB_mul, mulVec_mixed2DLaplacian_mode N hh k]; simp [v_sc]; ring
  have hiff := solve_eq_iff_of_weightedDot_orthonormal hw
    (fun k ↦ (hdot _ _).trans (mixed2DTrapDot_mode_self N hh k))
    (fun k l hkl ↦ (hdot _ _).trans (pairwise_mixed2DTrapDot_mode N hh hkl))
    heig (fun k ↦ (mixed2DEig_pos N hh k).ne') (fun i ↦ s i * b i) (fun j ↦ s j * x j)
  have h_lhs : mixed2DLaplacian N h *ᵥ x = b ↔
      B *ᵥ (fun j ↦ s j * x j) = fun i ↦ s i * b i := by
    rw [hB_mul, funext_iff, funext_iff]
    exact forall_congr' fun i ↦ ⟨fun hi ↦ by rw [hi], fun hi ↦ mul_left_cancel₀ (hs_pos i).ne' hi⟩
  rw [h_lhs, hiff, funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdot b]
  have hsum_s : (∑ k : Fin N × Fin N,
        mixed2DTrapDot N b (mixed2DMode N h k) / mixed2DEig N h k * (s j * mixed2DMode N h k j)) =
      s j * ∑ k : Fin N × Fin N,
        mixed2DTrapDot N b (mixed2DMode N h k) / mixed2DEig N h k * mixed2DMode N h k j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_s]
  exact ⟨mul_left_cancel₀ (hs_pos j).ne', fun hj ↦ by rw [hj]⟩

/-- Invertibility (`IsUnit`) of `mixed2DLaplacian N h` for `[NeZero N]` and `h = 1 / N`. -/
theorem isUnit_mixed2DLaplacian (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ)) :
    IsUnit (mixed2DLaplacian N h) :=
  mulVec_injective_iff_isUnit.mp fun x y hxy ↦
    ((mixed2D_solve_iff N hh _ x).mp hxy).trans ((mixed2D_solve_iff N hh _ y).mp rfl).symm

/-- Entrywise spectral inverse of `mixed2DLaplacian N h` for `[NeZero N]` and `h = 1 / N`. -/
theorem mixed2D_inv_apply (N : ℕ) [NeZero N] {h : ℝ} (hh : h = 1 / (N : ℝ))
    (p q : Fin N × Fin N) :
    (mixed2DLaplacian N h)⁻¹ p q =
      ∑ k : Fin N × Fin N,
        ((mixedTrapWeight N q.1 * mixedTrapWeight N q.2 * mixed2DMode N h k q) /
          (((N : ℝ) ^ 2) * mixed2DEig N h k)) * mixed2DMode N h k p := by
  have hunit := isUnit_mixed2DLaplacian N hh
  have hmul : mixed2DLaplacian N h *ᵥ (fun r ↦ (mixed2DLaplacian N h)⁻¹ r q) = Pi.single q 1 := by
    ext r; simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun (congrFun
        (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)) r) q
  have hp := congr_fun ((mixed2D_solve_iff N hh (Pi.single q 1) _).mp hmul) p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
  refine hp.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hsingle : mixed2DTrapDot N (Pi.single q 1) (mixed2DMode N h k) =
      (mixedTrapWeight N q.1 * mixedTrapWeight N q.2 * mixed2DMode N h k q) / ((N : ℝ) ^ 2) := by
    rw [mixed2DTrapDot_apply, Finset.sum_eq_single q]
    · simp only [Pi.single_eq_same]; ring
    · intro j _ hjq; simp [Pi.single_eq_of_ne hjq]
    · intro hq_abs; exact (hq_abs (Finset.mem_univ q)).elim
  rw [hsingle, div_div]

/-- Counterexample to the missing factor `h` in the displayed mixed discrete eigenvalue (`N = 2`,
`h = 1 / 2`, mode `(0, 0)`). -/
theorem mixed2D_line529_counterexample :
    (4 / (1 / 2 : ℝ) ^ 2) *
        (Real.sin ((Real.pi / 4) * (2 * 1 - 1)) ^ 2 +
          Real.sin ((Real.pi / 4) * (2 * 1 - 1)) ^ 2) = 16 ∧
      mixed2DEig 2 (1 / 2) (0, 0) ≠ 16 ∧
      mixed2DLaplacian 2 (1 / 2) *ᵥ
          (fun j ↦ mixed1DMode 2 (1 / 2) 0 j.1 * mixed1DMode 2 (1 / 2) 0 j.2) ≠
        (16 : ℝ) • (fun j ↦ mixed1DMode 2 (1 / 2) 0 j.1 * mixed1DMode 2 (1 / 2) 0 j.2) := by
  have h16 : (4 / (1 / 2 : ℝ) ^ 2) * (Real.sin ((Real.pi / 4) * (2 * 1 - 1)) ^ 2 +
      Real.sin ((Real.pi / 4) * (2 * 1 - 1)) ^ 2) = 16 := by
    rw [show (Real.pi / 4) * (2 * 1 - 1) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith
  have heig_val : mixed2DEig 2 (1 / 2) (0, 0) = 16 - 8 * Real.sqrt 2 := by
    rw [mixed2DEig_apply, mixed1DEig_apply]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    rw [show (Real.pi / 4) * (2 * 1 - 1) * (1 / 2 : ℝ) = Real.pi / 8 by ring]
    have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      rw [show (Real.pi / 4 : ℝ) = 2 * (Real.pi / 8) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    rw [Real.cos_pi_div_four] at hcos; linarith
  have heig_ne : mixed2DEig 2 (1 / 2) (0, 0) ≠ 16 := by
    rw [heig_val]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  refine ⟨h16, heig_ne, fun hbad ↦ ?_⟩
  have hh2 : (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) := by norm_num
  have htrue := mulVec_mixed2DLaplacian_mode 2 hh2 (0, 0)
  rw [mixed2DMode_def] at htrue
  have h11 : mixed1DMode 2 (1 / 2) 0 1 * mixed1DMode 2 (1 / 2) 0 1 = 2 := by
    rw [mixed1DMode_apply]; simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_add]
    rw [show (Real.pi / 2) * (2 * 1 - 1) * (1 + 1) * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
    exact Real.mul_self_sqrt zero_le_two
  have heq := congr_fun (htrue.symm.trans hbad) (1, 1)
  simp only [Pi.smul_apply, smul_eq_mul, h11] at heq; exact heig_ne (by linarith)

end MixedDirichletNeumann

/-! ### 5. Non-Vacuity Witnesses (`N = 2`) -/

section Witnesses

/-- Concrete `N = 2` non-vacuity witness verifying `PosDef` of `dirichlet2DGridMat 2 (1 / 3)`,
`dirichlet2DMat 2 (1 / 3)`, and `(X² + X + 1)(dirichlet2DMat 2 (1 / 3))`, the Poisson solution
`x = 1 / 18`, and `IsUnit (mixed2DLaplacian 2 (1 / 2))`. -/
theorem dirichlet2D_fin2_witness :
    (dirichlet2DGridMat 2 (1 / 3)).PosDef ∧
      (dirichlet2DMat 2 (1 / 3)).PosDef ∧
      (Polynomial.aeval (dirichlet2DMat 2 (1 / 3))
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ)).PosDef ∧
      (dirichlet2DMat 2 (1 / 3) *ᵥ (fun _ ↦ (1 : ℝ) / 18) = fun _ ↦ 1) ∧
      IsUnit (mixed2DLaplacian 2 (1 / 2)) := by
  have hh3 : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have hh2 : (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) := by norm_num
  have hgrid : dirichlet2DGridMat 2 (1 / 3) *ᵥ (fun _ ↦ (1 : ℝ) / 18) = fun _ ↦ 1 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [dirichlet2DGridMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hsol : dirichlet2DMat 2 (1 / 3) *ᵥ (fun _ ↦ (1 : ℝ) / 18) = fun _ ↦ 1 := by
    rw [dirichlet2DMat_def]
    exact (mulVec_submatrix_equiv (flatten2DEquiv 2) (dirichlet2DGridMat 2 (1 / 3))
      (fun _ ↦ (1 : ℝ) / 18)).trans (by rw [hgrid]; rfl)
  exact ⟨posDef_dirichlet2DGridMat 2 hh3, posDef_dirichlet2DMat 2 hh3,
    posDef_aeval_fourthOrder_dirichlet2DMat 2 hh3, hsol, isUnit_mixed2DLaplacian 2 hh2⟩

end Witnesses

end Papers.arxiv_2511_19724
