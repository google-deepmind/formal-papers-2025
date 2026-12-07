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

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2511_19724.SpectralExpansion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Finite-Difference Dirichlet Laplacian: Eigenpairs, Green's Function, and Screened Inversion

This module formalizes Section 4.1 (`One dimensional Laplacian matrix`, lines 259–413) of
`Manuscript.tex` (`arXiv:2511.19724v2`) inside `Papers.arxiv_2511_19724`, bridging the continuous
1D Sturm–Liouville Dirichlet eigenproblem on `(0, 1)` (`UnitIntervalP1`), the discrete 1D
finite-difference Dirichlet Laplacian `Matrix.dirichletLaplacian1D` and DST-I modes
(`DirichletLaplacian`), and the general orthogonal-eigenvector and matrix-polynomial inversion
framework (`SpectralExpansion`):

1. **Continuous 1D Sturm–Liouville Dirichlet eigenproblem** (`L282–291`): smoothness, first and
   second derivatives, genuine Mathlib Laplacian `-Δ φ_k = λ_k φ_k`, boundary conditions
   `φ_k(0) = φ_k(1) = 0`, and `L^2((0, 1))` interval-integral orthonormality for
   `MeasureTheory.dirichletSineFun k` and `MeasureTheory.dirichletEigenvalue k`.
2. **Discrete 1D Dirichlet eigenpairs and modes** (`L269–317`, `L333–344`): exact eigenvalues
   `dirichlet1DEig n h k = (4 / h²) sin²((k+1)πh/2) = (2 / h²)(1 - cos((k+1)πh))`, eigenvalue bounds
   `0 < λ_k < 4 / h²`, link to `Matrix.poissonTridiagEig`, `Matrix.discreteSineMode`, and
   `Matrix.dstOneMatrix`, eigenpair identities for `Matrix.dirichletLaplacian1D`, vanishing at the
   right boundary node `(n + 1) h`, `(n + 1)`-weighted orthonormality of the continuous projections
   `dirichlet1DProjectedMode`, and Euclidean orthonormality of `dirichlet1DNormalizedMode`.
3. **Closed-form solution, Green's function, and algebraic DST proof** (`L308–398`): unique solution
   `dirichlet1DSol` of `L_{n,h} x = b`, spectral inverse `dirichlet1DSpectralInv`, discrete
   fundamental-solution inverse `dirichlet1DClosedInv`, weighted power/trigonometric finite sums
   `sum_nat_mul_pow`, `sum_nat_mul_sin`, `sum_nat_mul_cos`, shifted ramp sine sum
   `sum_posPart_mul_sin`, explicit DST coefficient formula
   `dotProduct_dirichlet1DClosedInv_normalizedMode`, and Theorem 2 equating `(L_{n,h})⁻¹`,
   `dirichlet1DClosedInv`, and `dirichlet1DSpectralInv`.
4. **Screened Poisson / reaction–diffusion problem `-u'' + α u = 1`** (`L400–412`): continuous
   eigenmode equation `(-Δ + α) φ_k = (λ_k + α) φ_k`, matrix polynomial `X + C α`, SPD
   preservation for `α ≥ 0`, exact spectral solution and entrywise inverse of
   `(L_{n,h} + α I)x = b`, and concrete `Fin 2` (`h = 1 / 3`) non-vacuity witnesses.

## Main declarations

* `contDiff_dirichletSineFun`, `hasDerivAt_dirichletSineFun`,
  `hasDerivAt_deriv_dirichletSineFun`, `iteratedDeriv_two_dirichletSineFun`,
  `laplacian_dirichletSineFun`, `neg_laplacian_dirichletSineFun`,
  `dirichletSineFun_sturmLiouville`, `intervalIntegral_dirichletSineFun_mul`: continuous 1D
  Dirichlet eigenproblem on `(0, 1)`.
* `dirichlet1DEig`, `dirichlet1DProjectedMode`, `dirichlet1DNormalizedMode`,
  `dirichletSineFun_right_boundary`, `dirichlet1DEig_eq_two_sub_two_cos`,
  `dirichlet1DEig_eq_div_sq_mul_poissonTridiagEig`, `dirichlet1DEig_pos_and_lt`,
  `mulVec_dirichletLaplacian1D_projectedMode`, `mulVec_dirichletLaplacian1D_normalizedMode`,
  `weightedDot_dirichlet1DProjectedMode_self`, `pairwise_weightedDot_dirichlet1DProjectedMode`,
  `dotProduct_dirichlet1DNormalizedMode_self`, `pairwise_dotProduct_dirichlet1DNormalizedMode`,
  `weightedDot_one_dirichlet1DNormalizedMode_self`,
  `pairwise_weightedDot_one_dirichlet1DNormalizedMode`: discrete 1D eigenpairs and orthonormality
  under both inner products.
* `dirichlet1DSol`, `dirichlet1DSpectralInv`, `dirichlet1DClosedInv`, `dirichlet1D_solve_iff`,
  `dirichlet1D_inv_eq_spectralInv`, `dirichlet1D_inv_eq_closedInv`, `sum_nat_mul_pow`,
  `sum_nat_mul_sin`, `sum_nat_mul_cos`, `sum_posPart_mul_sin`,
  `dotProduct_dirichlet1DClosedInv_normalizedMode`, `dirichlet1D_closedInv_eq_spectralInv`: spectral
  solution, finite weighted trigonometric sums, algebraic DST coefficients, and equivalence of the
  two inverse forms.
* `neg_laplacian_add_smul_dirichletSineFun`, `aeval_dirichletLaplacian1D_X_add_C`,
  `posDef_dirichletLaplacian1D_add_smul`, `dirichlet1D_screened_solve_iff`,
  `dirichlet1D_screened_solve_ones_iff`, `dirichlet1D_screened_inv_apply`,
  `dirichlet1D_fin2_witness`, `dirichlet1D_line355_counterexample`: screened Poisson
  `-u'' + α u = 1` inversion and `Fin 2` witnesses.

## Source correspondence

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.1, lines
  259–413):
  * Continuous eigenproblem (`L282–291`): `laplacian_dirichletSineFun`,
    `neg_laplacian_dirichletSineFun`, `dirichletSineFun_sturmLiouville`,
    `intervalIntegral_dirichletSineFun_mul`.
  * Discrete eigenpairs and projected/normalized modes (`L269–317`, `L333–344`):
    `dirichlet1DEig`, `dirichlet1DEig_eq_two_sub_two_cos`, `dirichlet1DEig_pos_and_lt`,
    `dirichlet1DProjectedMode`, `dirichletSineFun_right_boundary`,
    `mulVec_dirichletLaplacian1D_projectedMode`, `weightedDot_dirichlet1DProjectedMode_self`,
    `pairwise_weightedDot_dirichlet1DProjectedMode`, `dirichlet1DNormalizedMode`,
    `mulVec_dirichletLaplacian1D_normalizedMode`, `dotProduct_dirichlet1DNormalizedMode_self`,
    `pairwise_dotProduct_dirichlet1DNormalizedMode`,
    `weightedDot_one_dirichlet1DNormalizedMode_self`,
    `pairwise_weightedDot_one_dirichlet1DNormalizedMode`.
  * Linear system solution and fundamental-solution inverse (`L308–326`; the sum over
    `k = 1, ..., n + 1` at `L309` has zero `(n + 1)`-st mode entry `v_{j, n + 1} = 0` per `L311`,
    verified by `dirichletSineFun_right_boundary`):
    `dirichlet1DSol`, `dirichlet1D_solve_iff`, `dirichlet1DSpectralInv`,
    `dirichlet1D_inv_eq_spectralInv`, `dirichlet1DClosedInv`, `dirichlet1D_inv_eq_closedInv`.
  * Main inverse comparison, weighted power/trigonometric sums, and DST coefficients (`L326–398`):
    `sum_nat_mul_pow`, `sum_nat_mul_sin`, `sum_nat_mul_cos`, `sum_posPart_mul_sin`,
    `dotProduct_dirichlet1DClosedInv_normalizedMode`, `dirichlet1D_closedInv_eq_spectralInv`.
  * Illustrative reaction–diffusion example `-u'' + α u = 1` (`L400–412`):
    `neg_laplacian_add_smul_dirichletSineFun`, `aeval_dirichletLaplacian1D_X_add_C`,
    `posDef_dirichletLaplacian1D_add_smul`, `dirichlet1D_screened_solve_iff`,
    `dirichlet1D_screened_solve_ones_iff`, `dirichlet1D_screened_inv_apply`,
    `dirichlet1D_fin2_witness`.

## Formalization Notes

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.1, line 355): the
  intermediate display `(A^{-1})_{ik} = h^2 ((n + 1 - k)/(n + 1) x_i - (x_i - x_k)_+)` inserts mesh
  coordinates `x_i = i h` and `x_k = k h` in place of integer indices `i` and `k`, introducing an
  extraneous factor of `h`. At `n = 2`, `h = 1 / 3`, and 1-based indices `i = 1, k = 2`
  (`0, 1 : Fin 2`), the line 355 expression evaluates to `1 / 81` rather than
  `(L_{2, 1/3})⁻¹ 0 1 = 1 / 27` (`dirichlet1D_line355_counterexample`). Line 321, the main inverse
  identity at line 329, and line 359 use the exact index formula formalized in
  `dirichlet1DClosedInv`.
-/

public section

open Matrix
open scoped ContDiff Laplacian

namespace Papers.arxiv_2511_19724

/-! ### 1. Continuous 1D Sturm–Liouville Dirichlet Eigenproblem -/

section ContinuousSturmLiouville

/-- Each Dirichlet sine eigenmode `MeasureTheory.dirichletSineFun k` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_dirichletSineFun (k : ℕ) :
    ContDiff ℝ ∞ (MeasureTheory.dirichletSineFun k) := by
  have hfun : MeasureTheory.dirichletSineFun k =
      fun x ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x) :=
    funext (MeasureTheory.dirichletSineFun_def k)
  rw [hfun]
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)

/-- First derivative of `MeasureTheory.dirichletSineFun k` at any `x : ℝ`. -/
theorem hasDerivAt_dirichletSineFun (k : ℕ) (x : ℝ) :
    HasDerivAt (MeasureTheory.dirichletSineFun k)
      (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x)) x := by
  have hfun : MeasureTheory.dirichletSineFun k =
      fun t ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t) :=
    funext (MeasureTheory.dirichletSineFun_def k)
  rw [hfun]
  convert (((hasDerivAt_id' x).const_mul (((k : ℝ) + 1) * Real.pi)).sin).const_mul
    (Real.sqrt 2) using 1
  ring

/-- Value of `deriv (MeasureTheory.dirichletSineFun k) x` for any `x : ℝ`. -/
theorem deriv_dirichletSineFun (k : ℕ) (x : ℝ) :
    deriv (MeasureTheory.dirichletSineFun k) x =
      Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x) :=
  (hasDerivAt_dirichletSineFun k x).deriv

/-- Derivative of `deriv (MeasureTheory.dirichletSineFun k)` at any `x : ℝ`, yielding the
eigenvalue equation `-φ_k'' = λ_k φ_k`. -/
theorem hasDerivAt_deriv_dirichletSineFun (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (MeasureTheory.dirichletSineFun k))
      (-(MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x)) x := by
  have hfun : deriv (MeasureTheory.dirichletSineFun k) =
      fun t ↦ Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
        Real.cos (((k : ℝ) + 1) * Real.pi * t) :=
    funext (deriv_dirichletSineFun k)
  rw [hfun]
  convert (((hasDerivAt_id' x).const_mul (((k : ℝ) + 1) * Real.pi)).cos).const_mul
    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi)) using 1
  rw [MeasureTheory.dirichletEigenvalue_def, MeasureTheory.dirichletSineFun_def]
  ring

/-- Second iterated derivative of `MeasureTheory.dirichletSineFun k` at any `x : ℝ`. -/
theorem iteratedDeriv_two_dirichletSineFun (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (MeasureTheory.dirichletSineFun k) x =
      -(MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_dirichletSineFun k x).deriv

/-- Mathlib Laplacian eigenvalue identity `Δ φ_k x = -(λ_k * φ_k x)` on `ℝ`. -/
theorem laplacian_dirichletSineFun (k : ℕ) (x : ℝ) :
    Δ (MeasureTheory.dirichletSineFun k) x =
      -(MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_two_dirichletSineFun]

/-- Positive-operator Sturm–Liouville eigenvalue identity `-Δ φ_k x = λ_k * φ_k x`. -/
theorem neg_laplacian_dirichletSineFun (k : ℕ) (x : ℝ) :
    -Δ (MeasureTheory.dirichletSineFun k) x =
      MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x := by
  rw [laplacian_dirichletSineFun, neg_neg]

/-- Combined 1D continuous Sturm–Liouville Dirichlet eigenproblem:
`Δ φ_k x + λ_k φ_k x = 0` everywhere on `ℝ` and `φ_k(0) = φ_k(1) = 0`. -/
theorem dirichletSineFun_sturmLiouville (k : ℕ) (x : ℝ) :
    Δ (MeasureTheory.dirichletSineFun k) x +
        MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x = 0 ∧
      MeasureTheory.dirichletSineFun k 0 = 0 ∧
      MeasureTheory.dirichletSineFun k 1 = 0 :=
  ⟨by rw [laplacian_dirichletSineFun]; ring,
    MeasureTheory.dirichletSineFun_zero k, MeasureTheory.dirichletSineFun_one k⟩

/-- Continuous `L^2((0, 1))` interval-integral orthonormality of the Dirichlet sine eigenmodes. -/
theorem intervalIntegral_dirichletSineFun_mul (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
        MeasureTheory.dirichletSineFun j x * MeasureTheory.dirichletSineFun k x =
      if j = k then 1 else 0 := by
  rw [← MeasureTheory.inner_toLp_unitInterval (MeasureTheory.memLp_dirichletSineFun j)
    (MeasureTheory.memLp_dirichletSineFun k)]
  rw [← MeasureTheory.dirichletSineL2_def j, ← MeasureTheory.dirichletSineL2_def k]
  exact MeasureTheory.inner_dirichletSineL2 j k

end ContinuousSturmLiouville

/-! ### 2. Discrete 1D Dirichlet Eigenpairs and Projected / Normalized Modes -/

section DiscreteEigenmodes

/-- Discrete 1D finite-difference Dirichlet Laplacian eigenvalue:
`λ_k = (4 / h²) sin²((k + 1) π h / 2)` for `k : Fin n`. -/
noncomputable def dirichlet1DEig (n : ℕ) (h : ℝ) (k : Fin n) : ℝ :=
  (4 / h ^ 2) * Real.sin (((k.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2

/-- Definitional unfolding of `dirichlet1DEig`. -/
theorem dirichlet1DEig_def (n : ℕ) (h : ℝ) (k : Fin n) :
    dirichlet1DEig n h k =
      (4 / h ^ 2) * Real.sin (((k.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 := by
  rfl

/-- Component evaluation of `dirichlet1DEig`. -/
@[simp, grind =]
theorem dirichlet1DEig_apply (n : ℕ) (h : ℝ) (k : Fin n) :
    dirichlet1DEig n h k =
      (4 / h ^ 2) * Real.sin (((k.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 := by
  rfl

/-- Projected continuous Dirichlet sine mode sampled at the interior mesh nodes `x_j = (j + 1) h`:
`v_{k,j} = √2 sin((k + 1) π (j + 1) h)`. -/
noncomputable def dirichlet1DProjectedMode (n : ℕ) (h : ℝ) (k : Fin n) : Fin n → ℝ :=
  fun j ↦ MeasureTheory.dirichletSineFun k.1 (((j.1 : ℝ) + 1) * h)

/-- Definitional unfolding of `dirichlet1DProjectedMode`. -/
theorem dirichlet1DProjectedMode_def (n : ℕ) (h : ℝ) (k : Fin n) :
    dirichlet1DProjectedMode n h k =
      fun j ↦ MeasureTheory.dirichletSineFun k.1 (((j.1 : ℝ) + 1) * h) := by
  rfl

/-- Entry formula for `dirichlet1DProjectedMode`. -/
@[simp, grind =]
theorem dirichlet1DProjectedMode_apply (n : ℕ) (h : ℝ) (k j : Fin n) :
    dirichlet1DProjectedMode n h k j =
      MeasureTheory.dirichletSineFun k.1 (((j.1 : ℝ) + 1) * h) := by
  rfl

/-- At the right boundary mesh node `x_{n+1} = (n + 1) h = 1`, every Dirichlet sine mode vanishes
(`v_{j, n+1} = 0`). -/
theorem dirichletSineFun_right_boundary (n k : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1)) :
    MeasureTheory.dirichletSineFun k (((n : ℝ) + 1) * h) = 0 := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hh, mul_one_div_cancel hn1]
  exact MeasureTheory.dirichletSineFun_one k

/-- Euclidean-normalized discrete Dirichlet sine mode:
`φ_{k,j} = √(2 / (n + 1)) sin((k + 1) π (j + 1) h)`. -/
noncomputable def dirichlet1DNormalizedMode (n : ℕ) (h : ℝ) (k : Fin n) : Fin n → ℝ :=
  fun j ↦ Real.sqrt (2 / ((n : ℝ) + 1)) *
    Real.sin (((k.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)

/-- Definitional unfolding of `dirichlet1DNormalizedMode`. -/
theorem dirichlet1DNormalizedMode_def (n : ℕ) (h : ℝ) (k : Fin n) :
    dirichlet1DNormalizedMode n h k =
      fun j ↦ Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h) := by
  rfl

/-- Entry formula for `dirichlet1DNormalizedMode`. -/
@[simp, grind =]
theorem dirichlet1DNormalizedMode_apply (n : ℕ) (h : ℝ) (k j : Fin n) :
    dirichlet1DNormalizedMode n h k j =
      Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h) := by
  rfl

/-- Cosine form of `dirichlet1DEig`:
`(4 / h²) sin²((k + 1) π h / 2) = (2 / h²)(1 - cos((k + 1) π h))`. -/
theorem dirichlet1DEig_eq_two_sub_two_cos (n : ℕ) (h : ℝ) (k : Fin n) :
    dirichlet1DEig n h k =
      (2 / h ^ 2) * (1 - Real.cos (((k.1 : ℝ) + 1) * Real.pi * h)) := by
  rw [dirichlet1DEig_apply]
  let φ : ℝ := ((k.1 : ℝ) + 1) * Real.pi * h / 2
  have h2φ : ((k.1 : ℝ) + 1) * Real.pi * h = 2 * φ := by
    dsimp [φ]
    ring
  rw [h2φ, Real.cos_two_mul, Real.cos_sq']
  have hhalf : 2 * φ / 2 = φ := by ring
  rw [hhalf]
  ring

/-- Relation between `dirichlet1DEig` and `Matrix.poissonTridiagEig` when `h = 1 / (n + 1)`. -/
theorem dirichlet1DEig_eq_div_sq_mul_poissonTridiagEig (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    dirichlet1DEig n h k = (1 / h ^ 2) * Matrix.poissonTridiagEig n k := by
  rw [dirichlet1DEig_apply, Matrix.poissonTridiagEig_def, hh]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hang : ((k.1 : ℝ) + 1) * Real.pi * (1 / ((n : ℝ) + 1)) / 2 =
      ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1)) := by
    field_simp [hn1]
  rw [hang]
  ring

/-- Eigenvalue bounds: for `h = 1 / (n + 1)` and `k : Fin n`,
`0 < dirichlet1DEig n h k ∧ dirichlet1DEig n h k < 4 / h²`. -/
theorem dirichlet1DEig_pos_and_lt (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    0 < dirichlet1DEig n h k ∧ dirichlet1DEig n h k < 4 / h ^ 2 := by
  rw [dirichlet1DEig_apply]
  have hh_pos : 0 < h := by
    rw [hh]
    positivity
  let θ : ℝ := ((k.1 : ℝ) + 1) * Real.pi * h / 2
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ_lt : θ < Real.pi / 2 := by
    have hk_lt : (k.1 : ℝ) + 1 < (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ k.isLt
    have hdiv_lt : ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 hk_lt
    have hθ_eq : θ = (((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) * (Real.pi / 2) := by
      dsimp [θ]
      rw [hh]
      ring
    rw [hθ_eq]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt (half_lt_self Real.pi_pos))
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsin_sq_lt : Real.sin θ ^ 2 < 1 := by
    have hpyth := Real.sin_sq_add_cos_sq θ
    have hcos_sq_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
    linarith
  have hcoef_pos : 0 < 4 / h ^ 2 := by positivity
  refine ⟨mul_pos hcoef_pos (sq_pos_of_pos hsin_pos), ?_⟩
  nlinarith

/-- When `h = 1 / (n + 1)`, `dirichlet1DProjectedMode n h k` equals
`√2 • Matrix.discreteSineMode n k`. -/
theorem dirichlet1DProjectedMode_eq_smul_discreteSineMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    dirichlet1DProjectedMode n h k = Real.sqrt 2 • Matrix.discreteSineMode n k := by
  ext j
  rw [dirichlet1DProjectedMode_apply, MeasureTheory.dirichletSineFun_def, Pi.smul_apply,
    smul_eq_mul, Matrix.discreteSineMode_apply, hh]
  congr 1
  congr 1
  push_cast
  ring

/-- When `h = 1 / (n + 1)`, `dirichlet1DNormalizedMode n h k` equals the `k`-th row/column of the
symmetric DST-I matrix `Matrix.dstOneMatrix n`. -/
theorem dirichlet1DNormalizedMode_eq_dstOneMatrix (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    dirichlet1DNormalizedMode n h k = Matrix.dstOneMatrix n k := by
  ext j
  rw [dirichlet1DNormalizedMode_apply, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply, hh]
  congr 1
  congr 1
  push_cast
  ring

/-- Relation between Euclidean-normalized and projected modes when `h = 1 / (n + 1)`:
`dirichlet1DNormalizedMode n h k = (1 / √(n + 1)) • dirichlet1DProjectedMode n h k`. -/
theorem dirichlet1DNormalizedMode_eq_smul_projectedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    dirichlet1DNormalizedMode n h k =
      (1 / Real.sqrt ((n : ℝ) + 1)) • dirichlet1DProjectedMode n h k := by
  ext j
  rw [dirichlet1DNormalizedMode_apply, Pi.smul_apply, smul_eq_mul,
    dirichlet1DProjectedMode_apply, MeasureTheory.dirichletSineFun_def, hh]
  have hsqrt : Real.sqrt (2 / ((n : ℝ) + 1)) = (1 / Real.sqrt ((n : ℝ) + 1)) * Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_two]
    ring
  have hang : ((k.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * (1 / ((n : ℝ) + 1)) =
      ((k.1 : ℝ) + 1) * Real.pi * (((j.1 : ℝ) + 1) * (1 / ((n : ℝ) + 1))) := by ring
  rw [hsqrt, hang]
  ring

/-- Eigenpair equation for `Matrix.dirichletLaplacian1D` and `dirichlet1DProjectedMode` when
`h = 1 / (n + 1)`. -/
theorem mulVec_dirichletLaplacian1D_projectedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    Matrix.dirichletLaplacian1D n h *ᵥ dirichlet1DProjectedMode n h k =
      dirichlet1DEig n h k • dirichlet1DProjectedMode n h k := by
  rw [Matrix.dirichletLaplacian1D_def, dirichlet1DProjectedMode_eq_smul_discreteSineMode n hh k,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_poissonTridiag_discreteSineMode,
    dirichlet1DEig_eq_div_sq_mul_poissonTridiagEig n hh k, Matrix.poissonTridiagEig_def]
  simp only [smul_smul]
  congr 1
  ring

/-- Eigenpair equation for `Matrix.dirichletLaplacian1D` and `dirichlet1DNormalizedMode` when
`h = 1 / (n + 1)`. -/
theorem mulVec_dirichletLaplacian1D_normalizedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    Matrix.dirichletLaplacian1D n h *ᵥ dirichlet1DNormalizedMode n h k =
      dirichlet1DEig n h k • dirichlet1DNormalizedMode n h k := by
  rw [dirichlet1DNormalizedMode_eq_smul_projectedMode n hh k, Matrix.mulVec_smul,
    mulVec_dirichletLaplacian1D_projectedMode n hh k, smul_comm]

/-- Self-norm of `dirichlet1DProjectedMode n h k` under `weightedDot ((n : ℝ) + 1)`:
`((n + 1)⁻¹) (v_k · v_k) = 1`. -/
theorem weightedDot_dirichlet1DProjectedMode_self (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    weightedDot ((n : ℝ) + 1) (dirichlet1DProjectedMode n h k)
      (dirichlet1DProjectedMode n h k) = 1 := by
  rw [dirichlet1DProjectedMode_eq_smul_discreteSineMode n hh k,
    weightedDot_smul_left, weightedDot_smul_right, weightedDot_def,
    Matrix.dotProduct_discreteSineMode_self]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  calc
    Real.sqrt 2 * (Real.sqrt 2 * ((1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2)))
      = (Real.sqrt 2 * Real.sqrt 2) * ((1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2)) := by ring
    _ = 2 * ((1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2)) := by rw [hsq]
    _ = 1 := by field_simp [hn1]

/-- Pairwise orthogonality of `dirichlet1DProjectedMode n h` under `weightedDot ((n : ℝ) + 1)`. -/
theorem pairwise_weightedDot_dirichlet1DProjectedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) :
    Pairwise (fun i j ↦
      weightedDot ((n : ℝ) + 1) (dirichlet1DProjectedMode n h i)
        (dirichlet1DProjectedMode n h j) = 0) := by
  intro i j hij
  rw [dirichlet1DProjectedMode_eq_smul_discreteSineMode n hh i,
    dirichlet1DProjectedMode_eq_smul_discreteSineMode n hh j,
    weightedDot_smul_left, weightedDot_smul_right, weightedDot_def,
    Matrix.dotProduct_discreteSineMode_eq_zero hij]
  ring

/-- Unit Euclidean norm of `dirichlet1DNormalizedMode n h k`. -/
theorem dotProduct_dirichlet1DNormalizedMode_self (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    dotProduct (dirichlet1DNormalizedMode n h k) (dirichlet1DNormalizedMode n h k) = 1 := by
  rw [dirichlet1DNormalizedMode_eq_dstOneMatrix n hh k]
  have hmul : dotProduct (Matrix.dstOneMatrix n k) (Matrix.dstOneMatrix n k) =
      (Matrix.dstOneMatrix n * Matrix.dstOneMatrix n) k k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(Matrix.isSymm_dstOneMatrix n).apply j k]
  rw [hmul, Matrix.dstOneMatrix_mul_self, Matrix.one_apply_eq]

/-- Pairwise Euclidean orthogonality of `dirichlet1DNormalizedMode n h`. -/
theorem pairwise_dotProduct_dirichlet1DNormalizedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) :
    Pairwise (fun i j ↦
      dotProduct (dirichlet1DNormalizedMode n h i) (dirichlet1DNormalizedMode n h j) = 0) := by
  intro i j hij
  rw [dirichlet1DNormalizedMode_eq_dstOneMatrix n hh i,
    dirichlet1DNormalizedMode_eq_dstOneMatrix n hh j]
  have hmul : dotProduct (Matrix.dstOneMatrix n i) (Matrix.dstOneMatrix n j) =
      (Matrix.dstOneMatrix n * Matrix.dstOneMatrix n) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Matrix.isSymm_dstOneMatrix n).apply l j]
  rw [hmul, Matrix.dstOneMatrix_mul_self, Matrix.one_apply_ne hij]

/-- Unit `weightedDot 1`-norm of `dirichlet1DNormalizedMode n h k`. -/
theorem weightedDot_one_dirichlet1DNormalizedMode_self (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k : Fin n) :
    weightedDot 1 (dirichlet1DNormalizedMode n h k) (dirichlet1DNormalizedMode n h k) = 1 := by
  rw [weightedDot_def, div_one, one_mul, dotProduct_dirichlet1DNormalizedMode_self n hh k]

/-- Pairwise `weightedDot 1`-orthogonality of `dirichlet1DNormalizedMode n h`. -/
theorem pairwise_weightedDot_one_dirichlet1DNormalizedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) :
    Pairwise (fun i j ↦
      weightedDot 1 (dirichlet1DNormalizedMode n h i) (dirichlet1DNormalizedMode n h j) = 0) := by
  intro i j hij
  rw [weightedDot_def, div_one, one_mul, pairwise_dotProduct_dirichlet1DNormalizedMode n hh hij]

end DiscreteEigenmodes

/-! ### 3. Closed-Form Solution, Fundamental-Solution Inverse, and Algebraic DST Equivalence -/

section InverseAndDST

/-- Closed-form spectral solution of `L_{n,h} x = b`:
`x = ∑ j, ((h² * weightedDot (n + 1) b v_j) / (4 sin²((j + 1) π h / 2))) • v_j`. -/
noncomputable def dirichlet1DSol (n : ℕ) (h : ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  ∑ j : Fin n,
    ((h ^ 2 * weightedDot ((n : ℝ) + 1) b (dirichlet1DProjectedMode n h j)) /
      (4 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) •
      dirichlet1DProjectedMode n h j

/-- Definitional unfolding of `dirichlet1DSol`. -/
theorem dirichlet1DSol_def (n : ℕ) (h : ℝ) (b : Fin n → ℝ) :
    dirichlet1DSol n h b =
      ∑ j : Fin n,
        ((h ^ 2 * weightedDot ((n : ℝ) + 1) b (dirichlet1DProjectedMode n h j)) /
          (4 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) •
          dirichlet1DProjectedMode n h j := by
  rfl

/-- Component formula for `dirichlet1DSol`. -/
@[simp, grind =]
theorem dirichlet1DSol_apply (n : ℕ) (h : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    dirichlet1DSol n h b i =
      ∑ j : Fin n,
        ((h ^ 2 * weightedDot ((n : ℝ) + 1) b (dirichlet1DProjectedMode n h j)) /
          (4 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) *
          dirichlet1DProjectedMode n h j i := by
  simp only [dirichlet1DSol_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Spectral inverse entry `(L_{n,h}⁻¹)_{ik}`:
`(h² / (2(n + 1))) ∑ j, (sin((j+1)π(k+1)h) / sin²((j+1)πh/2)) sin((j+1)π(i+1)h)`. -/
noncomputable def dirichlet1DSpectralInv (n : ℕ) (h : ℝ) (i k : Fin n) : ℝ :=
  (h ^ 2 / (2 * ((n : ℝ) + 1))) *
    ∑ j : Fin n,
      (Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
        Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2) *
      Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h)

/-- Definitional unfolding of `dirichlet1DSpectralInv`. -/
theorem dirichlet1DSpectralInv_def (n : ℕ) (h : ℝ) (i k : Fin n) :
    dirichlet1DSpectralInv n h i k =
      (h ^ 2 / (2 * ((n : ℝ) + 1))) *
        ∑ j : Fin n,
          (Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
            Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2) *
          Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h) := by
  rfl

/-- Entry formula for `dirichlet1DSpectralInv`. -/
@[simp, grind =]
theorem dirichlet1DSpectralInv_apply (n : ℕ) (h : ℝ) (i k : Fin n) :
    dirichlet1DSpectralInv n h i k =
      (h ^ 2 / (2 * ((n : ℝ) + 1))) *
        ∑ j : Fin n,
          (Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
            Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2) *
          Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h) := by
  rfl

/-- Discrete fundamental-solution inverse entry:
`h² (((n + 1 - (k + 1)) / (n + 1)) (i + 1) - max ((i + 1) - (k + 1)) 0)`. -/
noncomputable def dirichlet1DClosedInv (n : ℕ) (h : ℝ) (i k : Fin n) : ℝ :=
  h ^ 2 *
    ((((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((n : ℝ) + 1)) * ((i.1 : ℝ) + 1) -
      max (((i.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0)

/-- Definitional unfolding of `dirichlet1DClosedInv`. -/
theorem dirichlet1DClosedInv_def (n : ℕ) (h : ℝ) (i k : Fin n) :
    dirichlet1DClosedInv n h i k =
      h ^ 2 *
        ((((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((n : ℝ) + 1)) * ((i.1 : ℝ) + 1) -
          max (((i.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0) := by
  rfl

/-- Entry formula for `dirichlet1DClosedInv`. -/
@[simp, grind =]
theorem dirichlet1DClosedInv_apply (n : ℕ) (h : ℝ) (i k : Fin n) :
    dirichlet1DClosedInv n h i k =
      h ^ 2 *
        ((((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((n : ℝ) + 1)) * ((i.1 : ℝ) + 1) -
          max (((i.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0) := by
  rfl

/-- Unique spectral solution of the discrete 1D Dirichlet system `L_{n,h} x = b` when
`h = 1 / (n + 1)`. -/
theorem dirichlet1D_solve_iff (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1)) (b x : Fin n → ℝ) :
    Matrix.dirichletLaplacian1D n h *ᵥ x = b ↔ x = dirichlet1DSol n h b := by
  have hw : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv_norm := weightedDot_dirichlet1DProjectedMode_self n hh
  have hv_orth := pairwise_weightedDot_dirichlet1DProjectedMode n hh
  have heig := mulVec_dirichletLaplacian1D_projectedMode n hh
  have hlam : ∀ j : Fin n, dirichlet1DEig n h j ≠ 0 :=
    fun j ↦ (dirichlet1DEig_pos_and_lt n hh j).1.ne'
  have hh_ne : h ≠ 0 := by
    rw [hh]
    positivity
  have hsum :
      (∑ j : Fin n,
          (weightedDot ((n : ℝ) + 1) b (dirichlet1DProjectedMode n h j) /
            dirichlet1DEig n h j) • dirichlet1DProjectedMode n h j) =
        dirichlet1DSol n h b := by
    rw [dirichlet1DSol_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [dirichlet1DEig_apply]
    field_simp [hh_ne]
  rw [solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam b x, hsum]

/-- Spectral entry formula for `(Matrix.dirichletLaplacian1D n h)⁻¹` when `h = 1 / (n + 1)`. -/
theorem dirichlet1D_inv_eq_spectralInv (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    (i k : Fin n) :
    (Matrix.dirichletLaplacian1D n h)⁻¹ i k = dirichlet1DSpectralInv n h i k := by
  have hw : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv_norm := weightedDot_dirichlet1DProjectedMode_self n hh
  have hv_orth := pairwise_weightedDot_dirichlet1DProjectedMode n hh
  have heig := mulVec_dirichletLaplacian1D_projectedMode n hh
  have hlam : ∀ j : Fin n, dirichlet1DEig n h j ≠ 0 :=
    fun j ↦ (dirichlet1DEig_pos_and_lt n hh j).1.ne'
  rw [inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth heig hlam i k]
  rw [dirichlet1DSpectralInv_apply, Finset.mul_sum]
  have hh_ne : h ≠ 0 := by
    rw [hh]
    positivity
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dirichlet1DProjectedMode_apply, dirichlet1DProjectedMode_apply,
    MeasureTheory.dirichletSineFun_def, MeasureTheory.dirichletSineFun_def, dirichlet1DEig_apply]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsin_ne : Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ≠ 0 := by
    have hpos := (dirichlet1DEig_pos_and_lt n hh j).1
    rw [dirichlet1DEig_apply] at hpos
    intro h0
    simp [h0] at hpos
  have hang_k : ((j.1 : ℝ) + 1) * Real.pi * (((k.1 : ℝ) + 1) * h) =
      ((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h := by ring
  have hang_i : ((j.1 : ℝ) + 1) * Real.pi * (((i.1 : ℝ) + 1) * h) =
      ((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h := by ring
  rw [hang_k, hang_i]
  have hnum :
      Real.sqrt 2 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
          (((n : ℝ) + 1) * (4 / h ^ 2 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) *
          (Real.sqrt 2 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h)) =
        (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) *
            Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h)) /
          (((n : ℝ) + 1) * (4 / h ^ 2 * Real.sin (((j.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) := by
    ring
  rw [hnum, hsqrt2]
  field_simp [hh_ne, hsin_ne]
  ring

private lemma sum_poissonTridiag_mul_seq (n : ℕ) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hgn : g (n + 1) = 0) (i : Fin n) :
    ∑ j : Fin n, Matrix.poissonTridiag n i j * g (j.1 + 1) =
      2 * g (i.1 + 1) - g (i.1 + 2) - g i.1 := by
  have hsplit : ∀ j : Fin n,
      Matrix.poissonTridiag n i j * g (j.1 + 1) =
        (if i.1 = j.1 then 2 * g (j.1 + 1) else 0) +
          (if i.1 + 1 = j.1 then -g (j.1 + 1) else 0) +
          (if j.1 + 1 = i.1 then -g (j.1 + 1) else 0) := by
    intro j
    rw [Matrix.poissonTridiag_apply]
    by_cases h0 : i.1 = j.1
    · have h1 : ¬ (i.1 + 1 = j.1) := by omega
      have h2 : ¬ (j.1 + 1 = i.1) := by omega
      simp [h0]
    · by_cases h1 : i.1 + 1 = j.1
      · have h2 : ¬ (j.1 + 1 = i.1) := by omega
        simp [h0, h1, h2]
      · by_cases h2 : j.1 + 1 = i.1
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s0 : ∑ j : Fin n, (if i.1 = j.1 then 2 * g (j.1 + 1) else 0) = 2 * g (i.1 + 1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have s1 : ∑ j : Fin n, (if i.1 + 1 = j.1 then -g (j.1 + 1) else 0) = -g (i.1 + 2) := by
    by_cases hlt : i.1 + 1 < n
    · let j1 : Fin n := ⟨i.1 + 1, hlt⟩
      rw [Finset.sum_eq_single j1]
      · simp [j1]
      · intro j _ hjj1
        have hne : ¬ (i.1 + 1 = j.1) := fun h ↦ hjj1 (Fin.ext h.symm)
        simp [hne]
      · intro hj1
        exact absurd (Finset.mem_univ j1) hj1
    · have heq : i.1 + 1 = n := by omega
      have hzero : ∀ j : Fin n, ¬ (i.1 + 1 = j.1) := fun j h ↦ by omega
      simp only [hzero, ite_false, Finset.sum_const_zero]
      rw [show i.1 + 2 = n + 1 by omega, hgn, neg_zero]
  have s2 : ∑ j : Fin n, (if j.1 + 1 = i.1 then -g (j.1 + 1) else 0) = -g i.1 := by
    by_cases hpos : 0 < i.1
    · let j2 : Fin n := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j2]
      · simp [j2, Nat.sub_add_cancel hpos]
      · intro j _ hjj2
        have hne : ¬ (j.1 + 1 = i.1) := fun h ↦
          hjj2 (Fin.ext (show j.1 = i.1 - 1 by omega))
        simp [hne]
      · intro hj2
        exact absurd (Finset.mem_univ j2) hj2
    · have hi0 : i.1 = 0 := by omega
      have hzero : ∀ j : Fin n, ¬ (j.1 + 1 = i.1) := fun j h ↦ by omega
      simp only [hzero, ite_false, Finset.sum_const_zero]
      rw [hi0, hg0, neg_zero]
  rw [s0, s1, s2]
  ring

/-- Closed-form fundamental-solution inverse of `Matrix.dirichletLaplacian1D n h` for every
`h ≠ 0`. -/
theorem dirichlet1D_inv_eq_closedInv (n : ℕ) {h : ℝ} (hh : h ≠ 0) (i k : Fin n) :
    (Matrix.dirichletLaplacian1D n h)⁻¹ i k = dirichlet1DClosedInv n h i k := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of (dirichlet1DClosedInv n h)
  have hmul : Matrix.dirichletLaplacian1D n h * G = 1 := by
    ext i0 k0
    rw [Matrix.mul_apply, Matrix.one_apply]
    let c : ℝ := ((n : ℝ) + 1 - ((k0.1 : ℝ) + 1)) / ((n : ℝ) + 1)
    let g : ℕ → ℝ := fun r ↦ c * (r : ℝ) - max ((r : ℝ) - ((k0.1 : ℝ) + 1)) 0
    have hg0 : g 0 = 0 := by
      dsimp [g]
      have hk0 : (0 : ℝ) - ((k0.1 : ℝ) + 1) ≤ 0 := by linarith
      rw [Nat.cast_zero, mul_zero, max_eq_right hk0, sub_zero]
    have hgn : g (n + 1) = 0 := by
      dsimp [g, c]
      have hdiff : 0 ≤ ((n : ℝ) + 1) - ((k0.1 : ℝ) + 1) := by
        have hklt : (k0.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ k0.isLt.le
        linarith
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, max_eq_left hdiff]
      field_simp [hn1]
      ring
    have hsum_eq : (∑ j : Fin n, Matrix.dirichletLaplacian1D n h i0 j * G j k0) =
        ∑ j : Fin n, Matrix.poissonTridiag n i0 j * g (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Matrix.dirichletLaplacian1D n h i0 j * dirichlet1DClosedInv n h j k0 =
        Matrix.poissonTridiag n i0 j * g (j.1 + 1)
      rw [Matrix.dirichletLaplacian1D_apply, dirichlet1DClosedInv_apply]
      have hg_j : g (j.1 + 1) =
          c * ((j.1 : ℝ) + 1) - max (((j.1 : ℝ) + 1) - ((k0.1 : ℝ) + 1)) 0 := by
        dsimp [g]
        push_cast
        rfl
      rw [hg_j]
      dsimp [c]
      field_simp [hh]
    rw [hsum_eq, sum_poissonTridiag_mul_seq n g hg0 hgn i0]
    rcases lt_trichotomy i0.1 k0.1 with hik | hik | hik
    · have hif : ¬ (i0 = k0) := fun h ↦ hik.ne (congrArg Fin.val h)
      rw [ite_eq_right hif]
      have hm0 : max (((i0.1 : ℝ)) - ((k0.1 : ℝ) + 1)) 0 = 0 := by
        refine max_eq_right ?_
        have hle : (i0.1 : ℝ) ≤ (k0.1 : ℝ) := by exact_mod_cast hik.le
        linarith
      have hm1 : max (((i0.1 + 1 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 = 0 := by
        refine max_eq_right ?_
        have hle : (i0.1 : ℝ) ≤ (k0.1 : ℝ) := by exact_mod_cast hik.le
        push_cast
        linarith
      have hm2 : max (((i0.1 + 2 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 = 0 := by
        refine max_eq_right ?_
        have hlt : (i0.1 : ℝ) + 1 ≤ (k0.1 : ℝ) := by exact_mod_cast hik
        push_cast
        linarith
      dsimp [g]
      rw [hm0, hm1, hm2]
      push_cast
      ring
    · have hieq : i0 = k0 := Fin.ext hik
      rw [ite_eq_left hieq]
      have hm0 : max (((i0.1 : ℝ)) - ((k0.1 : ℝ) + 1)) 0 = 0 := by
        refine max_eq_right ?_
        rw [hik]
        linarith
      have hm1 : max (((i0.1 + 1 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 = 0 := by
        refine max_eq_right ?_
        rw [hik]
        push_cast
        linarith
      have hm2 : max (((i0.1 + 2 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 = 1 := by
        rw [max_eq_left (by rw [hik]; push_cast; linarith), hik]
        push_cast
        ring
      dsimp [g]
      rw [hm0, hm1, hm2]
      push_cast
      ring
    · have hif : ¬ (i0 = k0) := fun h ↦ hik.ne' (congrArg Fin.val h)
      rw [ite_eq_right hif]
      have hm0 : max (((i0.1 : ℝ)) - ((k0.1 : ℝ) + 1)) 0 =
          ((i0.1 : ℝ)) - ((k0.1 : ℝ) + 1) := by
        refine max_eq_left ?_
        have hlt : (k0.1 : ℝ) + 1 ≤ (i0.1 : ℝ) := by exact_mod_cast hik
        linarith
      have hm1 : max (((i0.1 + 1 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 =
          ((i0.1 + 1 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1) := by
        refine max_eq_left ?_
        have hlt : (k0.1 : ℝ) + 1 ≤ (i0.1 : ℝ) := by exact_mod_cast hik
        push_cast
        linarith
      have hm2 : max (((i0.1 + 2 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1)) 0 =
          ((i0.1 + 2 : ℕ) : ℝ) - ((k0.1 : ℝ) + 1) := by
        refine max_eq_left ?_
        have hlt : (k0.1 : ℝ) + 1 ≤ (i0.1 : ℝ) := by exact_mod_cast hik
        push_cast
        linarith
      dsimp [g]
      rw [hm0, hm1, hm2]
      push_cast
      ring
  have hinv := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  rfl

/-- Weighted geometric power sum:
`∑ k ∈ Icc 1 n, k z^k = n(n + 1)/2` if `z = 1`, and
`z (1 - (n + 1) z^n + n z^(n + 1)) / (1 - z)²` if `z ≠ 1`. -/
theorem sum_nat_mul_pow (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * z ^ k =
      if z = 1 then (n : ℂ) * ((n : ℂ) + 1) / 2
      else z * (1 - ((n : ℂ) + 1) * z ^ n + (n : ℂ) * z ^ (n + 1)) / (1 - z) ^ 2 := by
  by_cases hz : z = 1
  · subst hz
    rw [ite_eq_left rfl]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
      push_cast
      ring
  · rw [ite_eq_right hz]
    have h1z : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hz))
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
      push_cast
      field_simp [h1z]
      ring

private lemma sum_nat_mul_cexp (n : ℕ) {x : ℝ} (hx : ∀ p : ℤ, x ≠ 2 * (p : ℝ) * Real.pi) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) =
      (-(4 * (Real.sin (x / 2) : ℂ) ^ 2)⁻¹) *
        (1 - ((n : ℂ) + 1) * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) +
          (n : ℂ) * Complex.exp (((n : ℂ) + 1) * (x : ℂ) * Complex.I)) := by
  let z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨p, hp⟩ := h1
    have him : ((x : ℂ) * Complex.I).im = ((p : ℂ) * (2 * ↑Real.pi * Complex.I)).im := by
      rw [hp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im, zero_mul, sub_zero] at him
    exact hx p (by linarith)
  have hsum_z : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * z ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_z, sum_nat_mul_pow, ite_eq_right hz_ne]
  have hsin_ne : (Real.sin (x / 2) : ℂ) ≠ 0 := by
    intro h0
    have h0r : Real.sin (x / 2) = 0 := Complex.ofReal_eq_zero.mp h0
    rw [Real.sin_eq_zero_iff] at h0r
    obtain ⟨p, hp⟩ := h0r
    exact hx p (by linarith)
  have hdenom : (1 - z) ^ 2 = z * (-4 * (Real.sin (x / 2) : ℂ) ^ 2) := by
    have hz_trig : z = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      dsimp [z]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hpyth : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq x
    have hcos_half : (Real.cos x : ℂ) = 1 - 2 * (Real.sin (x / 2) : ℂ) ^ 2 := by
      have hx2 : x = 2 * (x / 2) := by ring
      have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        conv_lhs => rw [hx2]
        rw [Real.cos_two_mul, Real.cos_sq']
        ring
      exact_mod_cast hc
    rw [hz_trig]
    linear_combination -hpyth + (2 * (Real.cos x : ℂ) + 2 * (Real.sin x : ℂ) * Complex.I) *
      hcos_half + (Real.sin x : ℂ) ^ 2 * Complex.I_sq
  have h1z_ne : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hz_ne))
  have hz_nonzero : z ≠ 0 := Complex.exp_ne_zero _
  have hzn : z ^ n = Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hzn1 : z ^ (n + 1) = Complex.exp (((n : ℂ) + 1) * (x : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hzn, hzn1]
  have hcoef : z / (1 - z) ^ 2 = -(4 * (Real.sin (x / 2) : ℂ) ^ 2)⁻¹ := by
    rw [hdenom]
    field_simp [hz_nonzero, hsin_ne]
  rw [mul_div_right_comm, hcoef]

private lemma im_cexp_real_mul (r x : ℝ) :
    (Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).im = Real.sin (r * x) := by
  rw [show (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma re_cexp_real_mul (r x : ℝ) :
    (Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).re = Real.cos (r * x) := by
  rw [show (r : ℂ) * (x : ℂ) * Complex.I = ((r * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Weighted finite sine sum:
`∑ k ∈ Icc 1 n, k sin(k x) = ((n + 1) sin(n x) - n sin((n + 1) x)) / (4 sin²(x / 2))`
for `x ≠ 2 p π`. -/
theorem sum_nat_mul_sin (n : ℕ) {x : ℝ} (hx : ∀ p : ℤ, x ≠ 2 * (p : ℝ) * Real.pi) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.sin ((k : ℝ) * x) =
      (((n : ℝ) + 1) * Real.sin ((n : ℝ) * x) - (n : ℝ) * Real.sin (((n : ℝ) + 1) * x)) /
        (4 * Real.sin (x / 2) ^ 2) := by
  have him := congrArg Complex.im (sum_nat_mul_cexp n hx)
  have hlhs : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).im =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.sin ((k : ℝ) * x) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
      im_cexp_real_mul]
  have hreal_coef :
      (-(4 * (Real.sin (x / 2) : ℂ) ^ 2)⁻¹) = ((-(4 * Real.sin (x / 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hlhs, hreal_coef, Complex.im_ofReal_mul] at him
  have hrhs_im :
      (1 - ((n : ℂ) + 1) * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) +
          (n : ℂ) * Complex.exp (((n : ℂ) + 1) * (x : ℂ) * Complex.I)).im =
        -((n : ℝ) + 1) * Real.sin ((n : ℝ) * x) + (n : ℝ) * Real.sin (((n : ℝ) + 1) * x) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, zero_sub]
    rw [im_cexp_real_mul (n : ℝ) x, im_cexp_real_mul ((n : ℝ) + 1) x]
    ring
  rw [him, hrhs_im]
  ring

/-- Weighted finite cosine sum:
`∑ k ∈ Icc 1 n, k cos(k x) = ((n + 1) cos(n x) - n cos((n + 1) x) - 1) / (4 sin²(x / 2))`
for `x ≠ 2 p π`. -/
theorem sum_nat_mul_cos (n : ℕ) {x : ℝ} (hx : ∀ p : ℤ, x ≠ 2 * (p : ℝ) * Real.pi) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.cos ((k : ℝ) * x) =
      (((n : ℝ) + 1) * Real.cos ((n : ℝ) * x) - (n : ℝ) * Real.cos (((n : ℝ) + 1) * x) - 1) /
        (4 * Real.sin (x / 2) ^ 2) := by
  have hre := congrArg Complex.re (sum_nat_mul_cexp n hx)
  have hlhs : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.cos ((k : ℝ) * x) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      re_cexp_real_mul]
  have hreal_coef :
      (-(4 * (Real.sin (x / 2) : ℂ) ^ 2)⁻¹) = ((-(4 * Real.sin (x / 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hlhs, hreal_coef, Complex.re_ofReal_mul] at hre
  have hrhs_re :
      (1 - ((n : ℂ) + 1) * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) +
          (n : ℂ) * Complex.exp (((n : ℂ) + 1) * (x : ℂ) * Complex.I)).re =
        1 - ((n : ℝ) + 1) * Real.cos ((n : ℝ) * x) + (n : ℝ) * Real.cos (((n : ℝ) + 1) * x) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [re_cexp_real_mul (n : ℝ) x, re_cexp_real_mul ((n : ℝ) + 1) x]
  rw [hre, hrhs_re]
  ring

private lemma sum_fin_eq_sum_Icc (n : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin n, f (j.1 + 1)) = ∑ r ∈ Finset.Icc 1 n, f r := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (Nat.succ_pos m), ← ih]
      rfl

private lemma sum_Icc_posPart_add (K d : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc 1 (K + d), max ((r : ℝ) - (K : ℝ)) 0 * g r) =
      ∑ p ∈ Finset.Icc 1 d, (p : ℝ) * g (p + K) := by
  induction d with
  | zero =>
      rw [Nat.add_zero]
      have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by simp
      rw [hempty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrK : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
      rw [max_eq_right (by linarith), zero_mul]
  | succ m ih =>
      rw [show K + (m + 1) = (K + m) + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.succ_pos (K + m)), ih,
        Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      congr 1
      have hmax : max (((K + m + 1 : ℕ) : ℝ) - (K : ℝ)) 0 = ((m + 1 : ℕ) : ℝ) := by
        have hsub : ((K + m + 1 : ℕ) : ℝ) - (K : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hsub, max_eq_left (by positivity)]
      rw [hmax, show K + m + 1 = m + 1 + K by omega]

/-- Shifted positive-part sine sum for `h = 1 / (n + 1)`:
`∑ j : Fin n, max((j + 1) - (k + 1), 0) sin((l + 1) π (j + 1) h) =`
`((n - k) sin(n (l + 1) π h) - sin((k + 1)(l + 1) π h)) / (4 sin²((l + 1) π h / 2))`. -/
theorem sum_posPart_mul_sin (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1)) (k l : Fin n) :
    ∑ j : Fin n,
        max (((j.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0 *
          Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h) =
      (((n : ℝ) - ((k.1 : ℝ) + 1) + 1) * Real.sin ((n : ℝ) * (((l.1 : ℝ) + 1) * Real.pi * h)) -
          Real.sin (((k.1 : ℝ) + 1) * (((l.1 : ℝ) + 1) * Real.pi * h))) /
        (4 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2) := by
  set θ : ℝ := ((l.1 : ℝ) + 1) * Real.pi * h with hθ_def
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    have hpos := (dirichlet1DEig_pos_and_lt n hh l).1
    rw [dirichlet1DEig_apply, ← hθ_def] at hpos
    intro h0
    simp [h0] at hpos
  have hθ_ne : ∀ p : ℤ, θ ≠ 2 * (p : ℝ) * Real.pi := by
    intro p hp
    have hhalf : θ / 2 = (p : ℝ) * Real.pi := by linarith
    exact hsin_ne (by rw [hhalf, Real.sin_int_mul_pi])
  let K : ℕ := k.1 + 1
  let d : ℕ := n - K
  have hKd : K + d = n := Nat.add_sub_of_le k.isLt
  have hcast_d : (d : ℝ) = (n : ℝ) - (K : ℝ) := by
    have h1 : (K : ℝ) + (d : ℝ) = (n : ℝ) := by exact_mod_cast hKd
    linarith
  have hcast_K : (K : ℝ) = (k.1 : ℝ) + 1 := by
    dsimp [K]
    push_cast
    rfl
  let f : ℕ → ℝ := fun r ↦ max ((r : ℝ) - (K : ℝ)) 0 * Real.sin ((r : ℝ) * θ)
  have hlhs :
      (∑ j : Fin n,
          max (((j.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0 *
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) =
        ∑ p ∈ Finset.Icc 1 d, (p : ℝ) * Real.sin (((p : ℝ) + (K : ℝ)) * θ) := by
    have h1 :
        (∑ j : Fin n,
            max (((j.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0 *
              Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) =
          ∑ j : Fin n, f (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f]
      have hm : ((j.1 : ℝ) + 1) - ((k.1 : ℝ) + 1) = (((j.1 + 1 : ℕ) : ℝ) - (K : ℝ)) := by
        rw [hcast_K]
        push_cast
        ring
      have hs : ((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h = ((j.1 + 1 : ℕ) : ℝ) * θ := by
        rw [hθ_def]
        push_cast
        ring
      rw [hm, hs]
    rw [h1, sum_fin_eq_sum_Icc n f, ← hKd]
    dsimp [f]
    rw [sum_Icc_posPart_add K d (fun r ↦ Real.sin ((r : ℝ) * θ))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    push_cast
    rfl
  rw [hlhs]
  have htrig :
      (∑ p ∈ Finset.Icc 1 d, (p : ℝ) * Real.sin (((p : ℝ) + (K : ℝ)) * θ)) =
        Real.cos ((K : ℝ) * θ) * (∑ p ∈ Finset.Icc 1 d, (p : ℝ) * Real.sin ((p : ℝ) * θ)) +
          Real.sin ((K : ℝ) * θ) * (∑ p ∈ Finset.Icc 1 d, (p : ℝ) * Real.cos ((p : ℝ) * θ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [add_mul, Real.sin_add]
    ring
  rw [htrig, sum_nat_mul_sin d hθ_ne, sum_nat_mul_cos d hθ_ne]
  have hadd1 :
      Real.cos ((K : ℝ) * θ) * Real.sin ((d : ℝ) * θ) +
          Real.sin ((K : ℝ) * θ) * Real.cos ((d : ℝ) * θ) =
        Real.sin ((n : ℝ) * θ) := by
    have hsum_ang : (d : ℝ) * θ + (K : ℝ) * θ = (n : ℝ) * θ := by
      rw [hcast_d]
      ring
    rw [← hsum_ang, Real.sin_add]
    ring
  have hadd2 :
      Real.cos ((K : ℝ) * θ) * Real.sin (((d : ℝ) + 1) * θ) +
          Real.sin ((K : ℝ) * θ) * Real.cos (((d : ℝ) + 1) * θ) = 0 := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsum_ang : ((d : ℝ) + 1) * θ + (K : ℝ) * θ = ((l.1 + 1 : ℕ) : ℝ) * Real.pi := by
      rw [hcast_d, hθ_def, hh]
      push_cast
      field_simp [hn1]
      ring
    calc
      Real.cos ((K : ℝ) * θ) * Real.sin (((d : ℝ) + 1) * θ) +
            Real.sin ((K : ℝ) * θ) * Real.cos (((d : ℝ) + 1) * θ)
          = Real.sin ((((d : ℝ) + 1) * θ) + ((K : ℝ) * θ)) := by rw [Real.sin_add]; ring
      _ = Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi) := by rw [hsum_ang]
      _ = 0 := Real.sin_nat_mul_pi (l.1 + 1)
  have hden : 4 * Real.sin (θ / 2) ^ 2 ≠ 0 := by positivity
  rw [← hcast_K, ← hcast_d]
  have hcomb :
      Real.cos ((K : ℝ) * θ) *
            ((((d : ℝ) + 1) * Real.sin ((d : ℝ) * θ) -
                (d : ℝ) * Real.sin (((d : ℝ) + 1) * θ)) /
              (4 * Real.sin (θ / 2) ^ 2)) +
          Real.sin ((K : ℝ) * θ) *
            ((((d : ℝ) + 1) * Real.cos ((d : ℝ) * θ) -
                (d : ℝ) * Real.cos (((d : ℝ) + 1) * θ) - 1) /
              (4 * Real.sin (θ / 2) ^ 2)) =
        (((d : ℝ) + 1) *
              (Real.cos ((K : ℝ) * θ) * Real.sin ((d : ℝ) * θ) +
                Real.sin ((K : ℝ) * θ) * Real.cos ((d : ℝ) * θ)) -
            (d : ℝ) *
              (Real.cos ((K : ℝ) * θ) * Real.sin (((d : ℝ) + 1) * θ) +
                Real.sin ((K : ℝ) * θ) * Real.cos (((d : ℝ) + 1) * θ)) -
            Real.sin ((K : ℝ) * θ)) /
          (4 * Real.sin (θ / 2) ^ 2) := by
    ring
  rw [hcomb, hadd1, hadd2]
  ring

/-- Discrete sine transform coefficient `c_l = ∑_j (A⁻¹)_{jk} φ_l(x_j)` of the `k`-th column of
`dirichlet1DClosedInv n h` against `dirichlet1DNormalizedMode n h l` when `h = 1 / (n + 1)`. -/
theorem dotProduct_dirichlet1DClosedInv_normalizedMode (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (k l : Fin n) :
    dotProduct (fun j ↦ dirichlet1DClosedInv n h j k) (dirichlet1DNormalizedMode n h l) =
      Real.sqrt (2 / ((n : ℝ) + 1)) * h ^ 2 *
        (Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
          (4 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) := by
  set θ : ℝ := ((l.1 : ℝ) + 1) * Real.pi * h with hθ_def
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    have hpos := (dirichlet1DEig_pos_and_lt n hh l).1
    rw [dirichlet1DEig_apply, ← hθ_def] at hpos
    intro h0
    simp [h0] at hpos
  have hθ_ne : ∀ p : ℤ, θ ≠ 2 * (p : ℝ) * Real.pi := by
    intro p hp
    have hhalf : θ / 2 = (p : ℝ) * Real.pi := by linarith
    exact hsin_ne (by rw [hhalf, Real.sin_int_mul_pi])
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsin_n1 : Real.sin (((n : ℝ) + 1) * θ) = 0 := by
    have hang : ((n : ℝ) + 1) * θ = ((l.1 + 1 : ℕ) : ℝ) * Real.pi := by
      rw [hθ_def, hh]
      push_cast
      field_simp [hn1]
    rw [hang]
    exact Real.sin_nat_mul_pi (l.1 + 1)
  let g : ℕ → ℝ := fun r ↦ (r : ℝ) * Real.sin ((r : ℝ) * θ)
  have hlin_sum :
      (∑ j : Fin n, ((j.1 : ℝ) + 1) *
          Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) =
        (((n : ℝ) + 1) * Real.sin ((n : ℝ) * θ)) / (4 * Real.sin (θ / 2) ^ 2) := by
    have h1 :
        (∑ j : Fin n, ((j.1 : ℝ) + 1) *
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) =
          ∑ j : Fin n, g (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g]
      have hs : ((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h = ((j.1 + 1 : ℕ) : ℝ) * θ := by
        rw [hθ_def]
        push_cast
        ring
      rw [hs]
      push_cast
      rfl
    rw [h1, sum_fin_eq_sum_Icc n g]
    dsimp [g]
    rw [sum_nat_mul_sin n hθ_ne, hsin_n1, mul_zero, sub_zero]
  have hsplit :
      dotProduct (fun j ↦ dirichlet1DClosedInv n h j k) (dirichlet1DNormalizedMode n h l) =
        Real.sqrt (2 / ((n : ℝ) + 1)) * h ^ 2 *
          ((((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((n : ℝ) + 1)) *
              (∑ j : Fin n, ((j.1 : ℝ) + 1) *
                Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) -
            ∑ j : Fin n,
              max (((j.1 : ℝ) + 1) - ((k.1 : ℝ) + 1)) 0 *
                Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((j.1 : ℝ) + 1) * h)) := by
    simp only [dotProduct, dirichlet1DClosedInv_apply, dirichlet1DNormalizedMode_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hpos_sum := sum_posPart_mul_sin n hh k l
  rw [← hθ_def] at hpos_sum
  rw [hsplit, hlin_sum, hpos_sum]
  have hang_k : ((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h = ((k.1 : ℝ) + 1) * θ := by
    rw [hθ_def]
    ring
  rw [hang_k]
  congr 1
  have hcancel :
      (((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((n : ℝ) + 1)) *
          ((((n : ℝ) + 1) * Real.sin ((n : ℝ) * θ)) / (4 * Real.sin (θ / 2) ^ 2)) =
        (((n : ℝ) + 1 - ((k.1 : ℝ) + 1)) * Real.sin ((n : ℝ) * θ)) /
          (4 * Real.sin (θ / 2) ^ 2) := by
    have hden : 4 * Real.sin (θ / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hn1, hden]
  rw [hcancel]
  ring

/-- Entrywise equality of `(Matrix.dirichletLaplacian1D n h)⁻¹`, the fundamental-solution inverse
`dirichlet1DClosedInv n h` (reconstructed algebraically from its DST coefficients
`dotProduct_dirichlet1DClosedInv_normalizedMode`), and the spectral inverse
`dirichlet1DSpectralInv n h` when `h = 1 / (n + 1)`. -/
theorem dirichlet1D_closedInv_eq_spectralInv (n : ℕ) {h : ℝ}
    (hh : h = 1 / ((n : ℝ) + 1)) (i k : Fin n) :
    (Matrix.dirichletLaplacian1D n h)⁻¹ i k = dirichlet1DClosedInv n h i k ∧
      dirichlet1DClosedInv n h i k = dirichlet1DSpectralInv n h i k := by
  have hh_ne : h ≠ 0 := by
    rw [hh]
    positivity
  have hclosed := dirichlet1D_inv_eq_closedInv n hh_ne i k
  have hdst : dirichlet1DClosedInv n h i k =
      ∑ l : Fin n,
        dotProduct (fun j ↦ dirichlet1DClosedInv n h j k) (dirichlet1DNormalizedMode n h l) *
          dirichlet1DNormalizedMode n h l i := by
    have hexp := eq_sum_betaCoeff_smul zero_lt_one
      (fun l : Fin n ↦ by
        intro h0
        have h1 := weightedDot_one_dirichlet1DNormalizedMode_self n hh l
        rw [h0, weightedDot_def, dotProduct_zero, mul_zero] at h1
        exact zero_ne_one h1)
      (pairwise_weightedDot_one_dirichlet1DNormalizedMode n hh)
      (fun j ↦ dirichlet1DClosedInv n h j k)
    have hi := congr_fun hexp i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, betaCoeff_apply,
      weightedDot_one_dirichlet1DNormalizedMode_self n hh, div_one, weightedDot_def, one_mul] at hi
    exact hi
  refine ⟨hclosed, hdst.trans ?_⟩
  rw [dirichlet1DSpectralInv_apply, Finset.mul_sum]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) =
      2 / ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_dirichlet1DClosedInv_normalizedMode n hh k l, dirichlet1DNormalizedMode_apply]
  have hden : Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 ≠ 0 := by
    have hpos := (dirichlet1DEig_pos_and_lt n hh l).1
    rw [dirichlet1DEig_apply] at hpos
    intro h0
    simp [h0] at hpos
  have hn1 : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  calc
    Real.sqrt (2 / ((n : ℝ) + 1)) * h ^ 2 *
          (Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
            (4 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) *
          (Real.sqrt (2 / ((n : ℝ) + 1)) *
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h))
        = (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))) *
            (h ^ 2 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) *
              Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h) /
              (4 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) := by ring
    _ = (2 / ((n : ℝ) + 1)) *
          (h ^ 2 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) *
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h) /
            (4 * Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2)) := by rw [hsq]
    _ = h ^ 2 / (2 * ((n : ℝ) + 1)) *
          (Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1) * h) /
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * h / 2) ^ 2 *
            Real.sin (((l.1 : ℝ) + 1) * Real.pi * ((i.1 : ℝ) + 1) * h)) := by
          field_simp [hn1, hden]
          ring

end InverseAndDST

/-! ### 4. Screened Poisson / Reaction–Diffusion Problem `-u'' + α u = 1` -/

section ScreenedPoisson

/-- Continuous screened Sturm–Liouville identity:
`-Δ φ_k x + α φ_k x = (λ_k + α) φ_k x`. -/
theorem neg_laplacian_add_smul_dirichletSineFun (k : ℕ) (α x : ℝ) :
    -Δ (MeasureTheory.dirichletSineFun k) x + α * MeasureTheory.dirichletSineFun k x =
      (MeasureTheory.dirichletEigenvalue k + α) * MeasureTheory.dirichletSineFun k x := by
  rw [neg_laplacian_dirichletSineFun]
  ring

/-- Matrix polynomial representation of the discrete screened Dirichlet Laplacian:
`aeval (Matrix.dirichletLaplacian1D n h) (X + C α) = Matrix.dirichletLaplacian1D n h + α • 1`. -/
theorem aeval_dirichletLaplacian1D_X_add_C (n : ℕ) (h α : ℝ) :
    Polynomial.aeval (Matrix.dirichletLaplacian1D n h)
        (Polynomial.X + Polynomial.C α) =
      Matrix.dirichletLaplacian1D n h + α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Positive definiteness of the screened discrete Dirichlet Laplacian
`L_{n,h} + α I = aeval L_{n,h} (X + C α)` for `h ≠ 0` and `0 ≤ α`. -/
theorem posDef_dirichletLaplacian1D_add_smul (n : ℕ) {h : ℝ} (hh : h ≠ 0) {α : ℝ}
    (hα : 0 ≤ α) :
    (Matrix.dirichletLaplacian1D n h + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [← aeval_dirichletLaplacian1D_X_add_C]
  have hP_ne : (Polynomial.X + Polynomial.C α : Polynomial ℝ) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    simp at hcoeff
  have hP_nn : ∀ d : ℕ, 0 ≤ (Polynomial.X + Polynomial.C α : Polynomial ℝ).coeff d := by
    intro d
    rcases d with _ | _ | _
    · simpa using hα
    · simp
    · simp [Polynomial.coeff_X]
  exact posDef_aeval_of_coeff_nonneg (Matrix.posDef_dirichletLaplacian1D n hh) hP_ne hP_nn

/-- Unique spectral solution of the discrete screened Dirichlet system
`(L_{n,h} + α I) x = b` for `h = 1 / (n + 1)` and `0 ≤ α`. -/
theorem dirichlet1D_screened_solve_iff (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {α : ℝ} (hα : 0 ≤ α) (b x : Fin n → ℝ) :
    (Matrix.dirichletLaplacian1D n h + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = b ↔
      x = ∑ j : Fin n,
        (weightedDot ((n : ℝ) + 1) b (dirichlet1DProjectedMode n h j) /
          (dirichlet1DEig n h j + α)) • dirichlet1DProjectedMode n h j := by
  have hw : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv_norm := weightedDot_dirichlet1DProjectedMode_self n hh
  have hv_orth := pairwise_weightedDot_dirichlet1DProjectedMode n hh
  have heig := mulVec_dirichletLaplacian1D_projectedMode n hh
  have hP : ∀ j : Fin n,
      (Polynomial.X + Polynomial.C α : Polynomial ℝ).eval (dirichlet1DEig n h j) ≠ 0 := by
    intro j
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linarith [(dirichlet1DEig_pos_and_lt n hh j).1]
  rw [← aeval_dirichletLaplacian1D_X_add_C]
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
    aeval_solve_iff hw hv_norm hv_orth heig hP b x

/-- Specialization of `dirichlet1D_screened_solve_iff` to the constant right-hand side
`b = fun _ ↦ 1` (`-u'' + α u = 1`). -/
theorem dirichlet1D_screened_solve_ones_iff (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {α : ℝ} (hα : 0 ≤ α) (x : Fin n → ℝ) :
    (Matrix.dirichletLaplacian1D n h + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
        (fun _ ↦ 1) ↔
      x = ∑ j : Fin n,
        (weightedDot ((n : ℝ) + 1) (fun _ ↦ 1) (dirichlet1DProjectedMode n h j) /
          (dirichlet1DEig n h j + α)) • dirichlet1DProjectedMode n h j :=
  dirichlet1D_screened_solve_iff n hh hα (fun _ ↦ 1) x

/-- Entrywise spectral inverse formula for `(L_{n,h} + α I)⁻¹` when `h = 1 / (n + 1)` and
`0 ≤ α`. -/
theorem dirichlet1D_screened_inv_apply (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {α : ℝ} (hα : 0 ≤ α) (i k : Fin n) :
    (Matrix.dirichletLaplacian1D n h + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ i k =
      ∑ j : Fin n,
        (dirichlet1DProjectedMode n h j k /
          (((n : ℝ) + 1) * (dirichlet1DEig n h j + α))) *
          dirichlet1DProjectedMode n h j i := by
  have hw : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv_norm := weightedDot_dirichlet1DProjectedMode_self n hh
  have hv_orth := pairwise_weightedDot_dirichlet1DProjectedMode n hh
  have heig := mulVec_dirichletLaplacian1D_projectedMode n hh
  have hP : ∀ j : Fin n,
      (Polynomial.X + Polynomial.C α : Polynomial ℝ).eval (dirichlet1DEig n h j) ≠ 0 := by
    intro j
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linarith [(dirichlet1DEig_pos_and_lt n hh j).1]
  rw [← aeval_dirichletLaplacian1D_X_add_C]
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
    aeval_inv_apply_eq_sum hw hv_norm hv_orth heig hP i k

end ScreenedPoisson

/-! ### 5. Non-Vacuity Witnesses on `Fin 2` (`n = 2, h = 1 / 3`) -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness (`n = 2`, `h = 1 / 3`):
1. `dirichletLaplacian1D 2 (1 / 3)` and `dirichletLaplacian1D 2 (1 / 3) + 1 • 1` are positive
   definite.
2. `(L_{2, 1/3})⁻¹ 0 1 = dirichlet1DClosedInv 2 (1/3) 0 1 = dirichlet1DSpectralInv 2 (1/3) 0 1 =
   1 / 27`.
3. For `α = 1` and constant load `b = fun _ ↦ 1`, `(L_{2, 1/3} + 1 • 1) *ᵥ x = b` has the
   unique solution `x = fun _ ↦ 1 / 10` and inverse entry `(L_{2, 1/3} + 1 • 1)⁻¹ 0 1 = 9 / 280`.
-/
theorem dirichlet1D_fin2_witness :
    (Matrix.dirichletLaplacian1D 2 (1 / 3)).PosDef ∧
      (Matrix.dirichletLaplacian1D 2 (1 / 3) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (Matrix.dirichletLaplacian1D 2 (1 / 3))⁻¹ 0 1 = 1 / 27 ∧
      dirichlet1DClosedInv 2 (1 / 3) 0 1 = 1 / 27 ∧
      dirichlet1DSpectralInv 2 (1 / 3) 0 1 = 1 / 27 ∧
      ((Matrix.dirichletLaplacian1D 2 (1 / 3) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        (fun _ ↦ (1 : ℝ) / 10) = fun _ ↦ 1) ∧
      (Matrix.dirichletLaplacian1D 2 (1 / 3) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ 0 1 =
        9 / 280 := by
  have hh : (1 / 3 : ℝ) = 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num
  have hh_ne : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have hpd0 : (Matrix.dirichletLaplacian1D 2 (1 / 3)).PosDef :=
    Matrix.posDef_dirichletLaplacian1D 2 hh_ne
  have hpd1 : (Matrix.dirichletLaplacian1D 2 (1 / 3) +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_dirichletLaplacian1D_add_smul 2 hh_ne zero_le_one
  have hclosed : dirichlet1DClosedInv 2 (1 / 3) 0 1 = 1 / 27 := by
    rw [dirichlet1DClosedInv_apply]
    norm_num
  obtain ⟨hthm2_inv, hthm2_eq⟩ := dirichlet1D_closedInv_eq_spectralInv 2 hh 0 1
  have hinv01 : (Matrix.dirichletLaplacian1D 2 (1 / 3))⁻¹ 0 1 = 1 / 27 :=
    hthm2_inv.trans hclosed
  have hspec01 : dirichlet1DSpectralInv 2 (1 / 3) 0 1 = 1 / 27 :=
    hthm2_eq.symm.trans hclosed
  have hsol : (Matrix.dirichletLaplacian1D 2 (1 / 3) +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (fun _ ↦ (1 : ℝ) / 10) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply]
  have hscr_inv :
      (Matrix.dirichletLaplacian1D 2 (1 / 3) +
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ 0 1 = 9 / 280 := by
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (19 / 280 : ℝ) else 9 / 280
    have hmul :
        (Matrix.dirichletLaplacian1D 2 (1 / 3) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply,
          Matrix.poissonTridiag_apply]
    have hbinv := Matrix.inv_eq_right_inv hmul
    rw [hbinv]
    norm_num [B]
  exact ⟨hpd0, hpd1, hinv01, hclosed, hspec01, hsol, hscr_inv⟩

/-- Explicit counterexample showing the unscaled coordinate expression
`h^2 ((n + 1 - k)/(n + 1) x_i - (x_i - x_k)_+)` on real mesh nodes `x_r = (r + 1) h` disagrees
with `(L_{2, 1/3})⁻¹` at `n = 2`, `h = 1 / 3` for both `(i, k) = (0, 1)` and `(i, k) = (1, 0)`
(where the positive-part ramp `(x_1 - x_0)_+ = 1 / 3 > 0` is active). -/
theorem dirichlet1D_line355_counterexample :
    let h : ℝ := 1 / 3
    let x : Fin 2 → ℝ := fun r ↦ ((r.1 : ℝ) + 1) * h
    let badFormula : Fin 2 → Fin 2 → ℝ := fun i k ↦
      h ^ 2 *
        ((((2 : ℝ) + 1 - ((k.1 : ℝ) + 1)) / ((2 : ℝ) + 1)) * x i - max (x i - x k) (0 : ℝ))
    badFormula 0 1 ≠ (Matrix.dirichletLaplacian1D 2 h)⁻¹ 0 1 ∧
      badFormula 1 0 ≠ (Matrix.dirichletLaplacian1D 2 h)⁻¹ 1 0 := by
  intro h x badFormula
  have hinv01 : (Matrix.dirichletLaplacian1D 2 h)⁻¹ 0 1 = 1 / 27 :=
    dirichlet1D_fin2_witness.2.2.1
  have hh : h = 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num [h]
  have hinv10 : (Matrix.dirichletLaplacian1D 2 h)⁻¹ 1 0 = 1 / 27 := by
    rw [(dirichlet1D_closedInv_eq_spectralInv 2 hh 1 0).1, dirichlet1DClosedInv_apply]
    norm_num [h]
  refine ⟨?_, ?_⟩
  · rw [hinv01]; norm_num [badFormula, x, h]
  · rw [hinv10]; norm_num [badFormula, x, h]

end Witnesses

end Papers.arxiv_2511_19724
