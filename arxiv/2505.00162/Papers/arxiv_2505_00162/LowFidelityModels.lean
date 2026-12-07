module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuojin Cheng, Alireza Doostan, Stephen
   Becker, "Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search",
   arXiv:2505.00162 (v2), https://arxiv.org/abs/2505.00162. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2505_00162.BiFidelityConvergence
public import Papers.arxiv_2505_00162.SubspaceProjection

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt

/-!
# Low-Fidelity Model Constructions and BF-SSD Implementation Components

Formalization under standard Lean axioms of the low-fidelity objective constructions and residual
Lipschitz bounds (affine transformations, spectral rank-`r` approximations of positive semidefinite
quadratic objectives, mini-batch empirical risk objectives, and generic Lipschitz pairs) together
with the zeroth-order bi-fidelity stochastic subspace descent (BF-SSD) implementation components
(forward finite-difference subspace gradient estimators, dynamic fidelity scaling, bounded-horizon
Armijo backtracking, search-direction normalization, and the BF-SSD outer loop and minimum-value
tracker) on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `bfResidual_eq_of_affine`, `hasBiFidelityLipschitz_of_affine`,
  `bfSurrogate_eq_hfLineObj_of_affine`: constant residual, `W = 0` residual Lipschitz bound, and
  exact 1D line-objective recovery when `fHF x = ρ * fLF x + c₀`.
* `quadBiFidelityObj`, `quadBiFidelityGrad`, `isMinOn_quadBiFidelityObj_quadMinimizer`,
  `hasFDerivAt_quadBiFidelityObj`, `hasLipschitzGrad_quadBiFidelityObj`,
  `norm_quadBiFidelityGrad_sub_le`, `abs_quadBiFidelityObj_sub_on_closedBall_le`: quadratic
  objectives, global minimum attainment under `A.PosDef`, `‖A‖`-smooth gradients, and closed-ball
  residual Lipschitz bounds.
* `spectralEigenbasis`, `sortedEigenvalue`, `spectralLowRankApprox`,
  `isSymm_spectralLowRankApprox`, `posSemidef_spectralLowRankApprox`,
  `rank_spectralLowRankApprox_le`, `opNorm_euclideanLin_sub_spectralLowRankApprox`,
  `norm_quadBiFidelityGrad_sub_spectralLowRankApprox_le`,
  `abs_quadBiFidelityObj_sub_spectralLowRankApprox_on_closedBall_le`,
  `exists_quadBiFidelity_spectralLowRankApprox_witness`: spectral rank-`r` truncation of symmetric
  and positive semidefinite matrices with exact operator-norm error `λ_{r+1}` and `λ_{r+1} * R`
  gradient and closed-ball residual Lipschitz bounds.
* `fullBatchObj`, `miniBatchObj`, `fullBatchGrad`, `miniBatchGrad`,
  `norm_fullBatchGrad_sub_miniBatchGrad_le`, `hasLipschitzGrad_fullBatchObj`,
  `hasBiFidelityLipschitz_fullBatch_miniBatch`, `hasBiFidelityLipschitz_of_lipschitz`: full-batch
  and mini-batch empirical risk objectives and generic `L_HF + |ρ| * L_LF` residual Lipschitz bound.
* `fdSubspaceCoord`, `fdSubspaceEstimator`, `abs_fdSubspaceCoord_sub_inner_le`,
  `norm_fdSubspaceEstimator_sub_le`, `sum_inner_col_smul_col_eq_ssdProjOp`,
  `norm_fdSubspaceEstimator_matrix_sub_ssdProjOp_le`, `dynamicFidelityScale`,
  `algSurrogateConstruct`, `algBoundedBacktrackingExp`, `algBoundedBacktrackingStep`,
  `algBoundedBacktrackingStep_eq_bfBacktrackingStep`, `normalizeSearchDir`,
  `abs_bfSurrogate_sub_hfLineObj_normalizeSearchDir_le`, `algBFSSDStep`, `algBFSSDTrajectory`,
  `algBFSSDMinVal`: BF-SSD finite-difference estimators (bridged directly to `ssdProjOp`), dynamic
  scaling, bounded-`M` backtracking, direction normalization, and outer-loop trajectory and
  minimum high-fidelity value tracker.

## Source correspondence

Read against `main.tex` (arXiv:2505.00162v2):

* `\label{ssec:examples}` (lines 450–493): `bfResidual_eq_of_affine`,
  `hasBiFidelityLipschitz_of_affine`, `bfSurrogate_eq_hfLineObj_of_affine`, `quadBiFidelityObj`,
  `quadBiFidelityGrad`, `isMinOn_quadBiFidelityObj_quadMinimizer`, `hasFDerivAt_quadBiFidelityObj`,
  `hasLipschitzGrad_quadBiFidelityObj`, `norm_quadBiFidelityGrad_sub_le`,
  `abs_quadBiFidelityObj_sub_on_closedBall_le`, `sortedEigenvalue`, `spectralLowRankApprox`,
  `isSymm_spectralLowRankApprox`, `rank_spectralLowRankApprox_le`,
  `opNorm_euclideanLin_sub_spectralLowRankApprox`,
  `norm_quadBiFidelityGrad_sub_spectralLowRankApprox_le`,
  `abs_quadBiFidelityObj_sub_spectralLowRankApprox_on_closedBall_le`, `fullBatchObj`,
  `miniBatchObj`, `fullBatchGrad`, `miniBatchGrad`, `norm_fullBatchGrad_sub_miniBatchGrad_le`,
  `hasLipschitzGrad_fullBatchObj`, `hasBiFidelityLipschitz_fullBatch_miniBatch`,
  `hasBiFidelityLipschitz_of_lipschitz`.
* `\label{sec:implementation}`, `\label{alg:bf-ssd}`
  (lines 495–623): `fdSubspaceCoord`, `fdSubspaceEstimator`, `abs_fdSubspaceCoord_sub_inner_le`,
  `norm_fdSubspaceEstimator_sub_le`, `sum_inner_col_smul_col_eq_ssdProjOp`,
  `norm_fdSubspaceEstimator_matrix_sub_ssdProjOp_le`, `dynamicFidelityScale`,
  `bfResidual_dynamicFidelityScale_self`, `algSurrogateConstruct`, `algSurrogateConstruct_zero`,
  `algBoundedBacktrackingExp`, `algBoundedBacktrackingStep`,
  `algBoundedBacktrackingExp_eq_bfBacktrackingExp`,
  `algBoundedBacktrackingStep_eq_bfBacktrackingStep`, `normalizeSearchDir`,
  `norm_normalizeSearchDir`, `norm_normalizeSearchDir_le_one`,
  `abs_bfSurrogate_sub_hfLineObj_normalizeSearchDir_le`, `algBFSSDStep`, `algBFSSDTrajectory`,
  `algBFSSDMinVal`, `algBFSSDMinVal_le_apply`, `exists_mem_eq_algBFSSDMinVal`.

## Formalization Notes

None (in Section 3 pseudocode, minor typographical inconsistencies in `main.tex` — `+ α v_k` in
`\label{eq:varphi-def}` / `\label{alg:bf-sc}` vs. the descent step `x_k - α v_k` of
`\label{eq:iterative_scheme}` / `\label{eq:build-surrogate}` / `\label{alg:bf-ssd}`, the unshifted
node index in `\label{eq:piecewise-def}`, and `‖ṽ_k‖²` in `\label{alg:bf-bt}` vs. the normalized
`v_k` passed by `\label{alg:bf-ssd}` — are normalized coherently to the descent convention).
-/

@[expose] public section

noncomputable section

open Filter Set Topology WithLp
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_00162

/-! ### Low-fidelity constructions and bi-fidelity residual Lipschitz bounds -/

section LowFidelityExamples

variable {D : ℕ}

/-- When `fHF x = ρ * fLF x + c₀` for all `x`, `bfResidual fHF fLF ρ` is identically `c₀`. -/
theorem bfResidual_eq_of_affine {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ c₀ : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin D), fHF x = ρ * fLF x + c₀) (x : EuclideanSpace ℝ (Fin D)) :
    bfResidual fHF fLF ρ x = c₀ := by rw [bfResidual_def, h x]; ring

/-- **Affine bi-fidelity relationship implies `W = 0`.** If `fHF x = ρ * fLF x + c₀` for all `x`,
then `HasBiFidelityLipschitz fHF fLF ρ 0`. -/
theorem hasBiFidelityLipschitz_of_affine {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ c₀ : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin D), fHF x = ρ * fLF x + c₀) :
    HasBiFidelityLipschitz fHF fLF ρ 0 :=
  ⟨le_rfl, fun x y ↦ by
    rw [bfResidual_eq_of_affine h x, bfResidual_eq_of_affine h y, sub_self, abs_zero, zero_mul]⟩

/-- **Exact surrogate recovery under an affine bi-fidelity relationship.** If
`∀ x, fHF x = ρ * fLF x + c₀`, then for `0 ≤ αMax`, `1 ≤ n`, and `α ∈ Set.Icc 0 αMax`,
`bfSurrogate fHF fLF ρ x v αMax n α = hfLineObj fHF x v α`. -/
theorem bfSurrogate_eq_hfLineObj_of_affine {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ c₀ αMax α : ℝ} {n : ℕ} (h : ∀ x : EuclideanSpace ℝ (Fin D), fHF x = ρ * fLF x + c₀)
    (x v : EuclideanSpace ℝ (Fin D)) (hαMax : 0 ≤ αMax) (hn : 1 ≤ n) (hα : α ∈ Icc 0 αMax) :
    bfSurrogate fHF fLF ρ x v αMax n α = hfLineObj fHF x v α := by
  have herr := abs_bfSurrogate_sub_hfLineObj_le (hasBiFidelityLipschitz_of_affine h) x v hαMax hn hα
  rwa [zero_mul, zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero] at herr

/-- Quadratic objective `f(x) = (1 / 2) * ⟪x, A x⟫ + ⟪x, a⟫` on `EuclideanSpace ℝ (Fin D)`. -/
def quadBiFidelityObj (A : Matrix (Fin D) (Fin D) ℝ) (a x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Optimization.euclideanLin A x⟫ + ⟪x, a⟫

theorem quadBiFidelityObj_def (A : Matrix (Fin D) (Fin D) ℝ) (a x : EuclideanSpace ℝ (Fin D)) :
    quadBiFidelityObj A a x = (1 / 2 : ℝ) * ⟪x, Optimization.euclideanLin A x⟫ + ⟪x, a⟫ := rfl

@[simp, grind =] theorem quadBiFidelityObj_zero (A : Matrix (Fin D) (Fin D) ℝ)
    (a : EuclideanSpace ℝ (Fin D)) : quadBiFidelityObj A a 0 = 0 := by simp [quadBiFidelityObj_def]

/-- Connection between `quadBiFidelityObj A a` and `Optimization.quadSteepestObj A (-a)`. -/
theorem quadBiFidelityObj_eq_quadSteepestObj (A : Matrix (Fin D) (Fin D) ℝ)
    (a x : EuclideanSpace ℝ (Fin D)) :
    quadBiFidelityObj A a x = Optimization.quadSteepestObj A (-a) x := by
  rw [quadBiFidelityObj_def, Optimization.quadSteepestObj_def, inner_neg_left,
    real_inner_comm a x, sub_neg_eq_add]

/-- Global minimum attainment of `quadBiFidelityObj A a` on `Set.univ` at
`Optimization.quadMinimizer A (-a) = -A⁻¹ a` when `A` is positive definite. -/
theorem isMinOn_quadBiFidelityObj_quadMinimizer {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (a : EuclideanSpace ℝ (Fin D)) :
    IsMinOn (quadBiFidelityObj A a) Set.univ (Optimization.quadMinimizer A (-a)) := by
  rw [funext (quadBiFidelityObj_eq_quadSteepestObj A a)]
  exact Optimization.isMinOn_quadSteepestObj_quadMinimizer hA (-a)

/-- Gradient `∇ f(x) = A x + a` of `quadBiFidelityObj A a` for symmetric `A`. -/
def quadBiFidelityGrad (A : Matrix (Fin D) (Fin D) ℝ)
    (a x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) := Optimization.euclideanLin A x + a

theorem quadBiFidelityGrad_def (A : Matrix (Fin D) (Fin D) ℝ) (a x : EuclideanSpace ℝ (Fin D)) :
    quadBiFidelityGrad A a x = Optimization.euclideanLin A x + a := rfl

@[simp, grind =] theorem quadBiFidelityGrad_zero (A : Matrix (Fin D) (Fin D) ℝ)
    (a : EuclideanSpace ℝ (Fin D)) : quadBiFidelityGrad A a 0 = a := by
  simp [quadBiFidelityGrad_def]

/-- Connection between `quadBiFidelityGrad A a` and `Optimization.quadGrad A (-a)`. -/
theorem quadBiFidelityGrad_eq_quadGrad (A : Matrix (Fin D) (Fin D) ℝ)
    (a x : EuclideanSpace ℝ (Fin D)) :
    quadBiFidelityGrad A a x = Optimization.quadGrad A (-a) x := by
  rw [quadBiFidelityGrad_def, Optimization.quadGrad_def, sub_neg_eq_add]

/-- Fréchet derivative of `quadBiFidelityObj A a` at `x` for any symmetric matrix `A`. -/
theorem hasFDerivAt_quadBiFidelityObj {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsSymm)
    (a x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (quadBiFidelityObj A a) (innerSL ℝ (quadBiFidelityGrad A a x)) x := by
  rw [funext (quadBiFidelityObj_eq_quadSteepestObj A a), quadBiFidelityGrad_eq_quadGrad]
  have hgrad := (hasGradientAt_iff_hasFDerivAt.mp
    (Optimization.hasGradientAt_quadSteepestObj hA (-a) x))
  exact hgrad.congr_fderiv (by ext v; rfl)

/-- `quadBiFidelityObj A a` has `‖A‖`-Lipschitz gradient `quadBiFidelityGrad A a` for symmetric
`A`. -/
theorem hasLipschitzGrad_quadBiFidelityObj {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsSymm)
    (a : EuclideanSpace ℝ (Fin D)) :
    TauCeti.HasLipschitzGrad ‖(Optimization.euclideanLin A).toContinuousLinearMap‖
      (quadBiFidelityObj A a) (quadBiFidelityGrad A a) := by
  refine ⟨norm_nonneg _, fun x ↦ hasFDerivAt_quadBiFidelityObj hA a x, fun x y ↦ ?_⟩
  have hsub : quadBiFidelityGrad A a x - quadBiFidelityGrad A a y =
      (Optimization.euclideanLin A).toContinuousLinearMap (x - y) := by
    rw [quadBiFidelityGrad_def, quadBiFidelityGrad_def, add_sub_add_right_eq_sub, ← map_sub]; rfl
  rw [hsub]; exact ContinuousLinearMap.le_opNorm _ (x - y)

/-- **Gradient discrepancy bound for quadratic approximations.** For any matrices
`A ATilde : Matrix (Fin D) (Fin D) ℝ`,
`‖quadBiFidelityGrad A a x - quadBiFidelityGrad ATilde a x‖ ≤ ‖A - ATilde‖ * ‖x‖`. -/
theorem norm_quadBiFidelityGrad_sub_le (A ATilde : Matrix (Fin D) (Fin D) ℝ)
    (a x : EuclideanSpace ℝ (Fin D)) :
    ‖quadBiFidelityGrad A a x - quadBiFidelityGrad ATilde a x‖ ≤
      ‖(Optimization.euclideanLin (A - ATilde)).toContinuousLinearMap‖ * ‖x‖ := by
  have hsub : quadBiFidelityGrad A a x - quadBiFidelityGrad ATilde a x =
      (Optimization.euclideanLin (A - ATilde)).toContinuousLinearMap x := by
    rw [quadBiFidelityGrad_def, quadBiFidelityGrad_def, add_sub_add_right_eq_sub,
      ← LinearMap.sub_apply, ← Optimization.euclideanLin_sub]; rfl
  rw [hsub]; exact ContinuousLinearMap.le_opNorm _ x

/-- **Quadratic bi-fidelity residual Lipschitz bound on `Metric.closedBall 0 R`.** For symmetric
matrices `A` and `ATilde` and `x, y ∈ Metric.closedBall 0 R`, the quadratic residual
`d(x) = quadBiFidelityObj A a x - quadBiFidelityObj ATilde a x` is Lipschitz with constant
`‖A - ATilde‖ * R`. -/
theorem abs_quadBiFidelityObj_sub_on_closedBall_le {A ATilde : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsSymm) (hATilde : ATilde.IsSymm) (a : EuclideanSpace ℝ (Fin D))
    {R : ℝ} {x y : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :
    |(quadBiFidelityObj A a x - quadBiFidelityObj ATilde a x) -
        (quadBiFidelityObj A a y - quadBiFidelityObj ATilde a y)| ≤
      ‖(Optimization.euclideanLin (A - ATilde)).toContinuousLinearMap‖ * R * ‖x - y‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  set B := A - ATilde
  have hsym : ⟪x, Optimization.euclideanLin B y⟫ = ⟪y, Optimization.euclideanLin B x⟫ := by
    rw [Optimization.inner_euclideanLin_symm (hA.sub hATilde) x y, real_inner_comm]
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin D),
      quadBiFidelityObj A a z - quadBiFidelityObj ATilde a z =
        (1 / 2 : ℝ) * ⟪z, Optimization.euclideanLin B z⟫ := fun z ↦ by
    have hlin : Optimization.euclideanLin A z - Optimization.euclideanLin ATilde z =
        Optimization.euclideanLin B z := by
      rw [← LinearMap.sub_apply, ← Optimization.euclideanLin_sub]
    rw [quadBiFidelityObj_def, quadBiFidelityObj_def, ← hlin, inner_sub_right]; ring
  have hpol : (quadBiFidelityObj A a x - quadBiFidelityObj ATilde a x) -
      (quadBiFidelityObj A a y - quadBiFidelityObj ATilde a y) =
      (1 / 2 : ℝ) * ⟪x + y, Optimization.euclideanLin B (x - y)⟫ := by
    rw [hdiff x, hdiff y, map_sub, inner_add_left, inner_sub_right, inner_sub_right]; linarith
  have hxy_norm : ‖x + y‖ ≤ 2 * R :=
    (norm_add_le x y).trans ((add_le_add hx hy).trans_eq (by ring))
  have hB_norm := ContinuousLinearMap.le_opNorm
    (Optimization.euclideanLin B).toContinuousLinearMap (x - y)
  rw [hpol, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * |⟪x + y, Optimization.euclideanLin B (x - y)⟫|
        ≤ (1 / 2 : ℝ) * (‖x + y‖ * ‖Optimization.euclideanLin B (x - y)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2 * R) *
          (‖(Optimization.euclideanLin B).toContinuousLinearMap‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxy_norm hB_norm (norm_nonneg _) (by linarith [norm_nonneg x]))
            (by norm_num)
    _ = ‖(Optimization.euclideanLin B).toContinuousLinearMap‖ * R * ‖x - y‖ := by ring

/-! #### Spectral rank-`r` low-fidelity quadratic approximation -/

private theorem eigenvalues₀_eq_eigenvalues {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace := rfl

/-- Orthonormal eigenbasis of `EuclideanSpace ℝ (Fin D)` for a real symmetric (Hermitian) matrix
`A : Matrix (Fin D) (Fin D) ℝ`, ordered so that vector `j` has eigenvalue `hA.eigenvalues₀ j`. -/
def spectralEigenbasis {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card (Fin D))) ℝ (EuclideanSpace ℝ (Fin D)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

theorem spectralEigenbasis_def {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    spectralEigenbasis hA =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace := rfl

/-- Action of `Optimization.euclideanLin A` on each vector of `spectralEigenbasis hA`. -/
theorem euclideanLin_spectralEigenbasis {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card (Fin D))) :
    Optimization.euclideanLin A (spectralEigenbasis hA j) =
      hA.eigenvalues₀ j • spectralEigenbasis hA j := by
  rw [Optimization.euclideanLin_eq_toEuclideanLin, spectralEigenbasis_def,
    eigenvalues₀_eq_eigenvalues]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace j

/-- Coordinatewise diagonalization of `Optimization.euclideanLin A` in `spectralEigenbasis hA`. -/
theorem repr_spectralEigenbasis_euclideanLin {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin (Fintype.card (Fin D))) :
    (spectralEigenbasis hA).repr (Optimization.euclideanLin A x) j =
      hA.eigenvalues₀ j * (spectralEigenbasis hA).repr x j := by
  rw [Optimization.euclideanLin_eq_toEuclideanLin, spectralEigenbasis_def,
    eigenvalues₀_eq_eigenvalues]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace x j

/-- The `(r + 1)`-th largest eigenvalue (`0`-indexed by `r < D`) of a real symmetric (Hermitian)
matrix `A : Matrix (Fin D) (Fin D) ℝ`. -/
def sortedEigenvalue {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) {r : ℕ}
    (hr : r < D) : ℝ :=
  hA.eigenvalues₀ ⟨r, hr.trans_eq (Fintype.card_fin D).symm⟩

theorem sortedEigenvalue_def {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) {r : ℕ}
    (hr : r < D) :
    sortedEigenvalue hA hr = hA.eigenvalues₀ ⟨r, hr.trans_eq (Fintype.card_fin D).symm⟩ := rfl

/-- Spectral rank-`r` approximation `ATilde` of a real symmetric (Hermitian) matrix `A`: the unique
matrix whose Euclidean operator acts in `spectralEigenbasis hA` with the top `r` eigenvalues
`hA.eigenvalues₀ j` (`j < r`) preserved and all remaining eigenvalues set to `0`. -/
def spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.toEuclideanLin.symm
    ((spectralEigenbasis hA).repr.symm.toLinearMap.comp
      ((Optimization.euclideanLin
        (Matrix.diagonal fun j : Fin (Fintype.card (Fin D)) ↦
          if j.val < r then hA.eigenvalues₀ j else 0)).comp
        (spectralEigenbasis hA).repr.toLinearMap))

theorem spectralLowRankApprox_def {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    spectralLowRankApprox hA r =
      Matrix.toEuclideanLin.symm
        ((spectralEigenbasis hA).repr.symm.toLinearMap.comp
          ((Optimization.euclideanLin
            (Matrix.diagonal fun j : Fin (Fintype.card (Fin D)) ↦
              if j.val < r then hA.eigenvalues₀ j else 0)).comp
            (spectralEigenbasis hA).repr.toLinearMap)) := rfl

/-- Coordinatewise action of `spectralLowRankApprox hA r` in `spectralEigenbasis hA`. -/
theorem repr_spectralEigenbasis_spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (x : EuclideanSpace ℝ (Fin D))
    (j : Fin (Fintype.card (Fin D))) :
    (spectralEigenbasis hA).repr (Optimization.euclideanLin (spectralLowRankApprox hA r) x) j =
      (if j.val < r then hA.eigenvalues₀ j else 0) * (spectralEigenbasis hA).repr x j := by
  rw [Optimization.euclideanLin_eq_toEuclideanLin, spectralLowRankApprox_def,
    LinearEquiv.apply_symm_apply]
  change ((spectralEigenbasis hA).repr ((spectralEigenbasis hA).repr.symm
      (Optimization.euclideanLin (Matrix.diagonal fun k : Fin (Fintype.card (Fin D)) ↦
        if k.val < r then hA.eigenvalues₀ k else 0) ((spectralEigenbasis hA).repr x)))).ofLp j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Optimization.euclideanLin_diagonal _ _ j

/-- Explicit spectral rank-one sum expansion of `spectralLowRankApprox hA r` on `x`. -/
theorem euclideanLin_spectralLowRankApprox_apply {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    Optimization.euclideanLin (spectralLowRankApprox hA r) x =
      ∑ j : Fin (Fintype.card (Fin D)),
        (if j.val < r then hA.eigenvalues₀ j * ⟪spectralEigenbasis hA j, x⟫ else 0) •
          spectralEigenbasis hA j := by
  rw [← (spectralEigenbasis hA).sum_repr
    (Optimization.euclideanLin (spectralLowRankApprox hA r) x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repr_spectralEigenbasis_spectralLowRankApprox, (spectralEigenbasis hA).repr_apply_apply]
  split_ifs <;> simp

/-- Action of `spectralLowRankApprox hA r` on each eigenvector in `spectralEigenbasis hA`. -/
theorem euclideanLin_spectralLowRankApprox_eigenbasis {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (j : Fin (Fintype.card (Fin D))) :
    Optimization.euclideanLin (spectralLowRankApprox hA r) (spectralEigenbasis hA j) =
      (if j.val < r then hA.eigenvalues₀ j else 0) • spectralEigenbasis hA j := by
  apply (spectralEigenbasis hA).repr.injective; ext k
  rw [repr_spectralEigenbasis_spectralLowRankApprox, map_smul, PiLp.smul_apply, smul_eq_mul,
    (spectralEigenbasis hA).repr_self]
  by_cases hkj : k = j
  · subst hkj; rfl
  · simp [Ne.symm hkj]

/-- `spectralLowRankApprox hA r` is Hermitian. -/
theorem isHermitian_spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (r : ℕ) : (spectralLowRankApprox hA r).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]; intro x y
  rw [← Optimization.euclideanLin_eq_toEuclideanLin,
    ← (spectralEigenbasis hA).repr.inner_map_map, ← (spectralEigenbasis hA).repr.inner_map_map x]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repr_spectralEigenbasis_spectralLowRankApprox, repr_spectralEigenbasis_spectralLowRankApprox]
  ring

/-- `spectralLowRankApprox hA r` is symmetric (`ATildeᵀ = ATilde`). -/
theorem isSymm_spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (r : ℕ) : (spectralLowRankApprox hA r).IsSymm :=
  (isHermitian_spectralLowRankApprox hA r).isSymm

/-- **Rank upper bound for `spectralLowRankApprox`.** For every `r : ℕ`,
`(spectralLowRankApprox hA r).rank ≤ r`. -/
theorem rank_spectralLowRankApprox_le {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (r : ℕ) : (spectralLowRankApprox hA r).rank ≤ r := by
  set d : Fin (Fintype.card (Fin D)) → ℝ :=
    fun j ↦ if j.val < r then hA.eigenvalues₀ j else 0
  set e := (spectralEigenbasis hA).repr.toLinearEquiv
  set Td := Optimization.euclideanLin (Matrix.diagonal d)
  have hrange : LinearMap.range (Matrix.toEuclideanLin (spectralLowRankApprox hA r)) =
      (LinearMap.range Td).map e.symm.toLinearMap := by
    rw [spectralLowRankApprox_def, LinearEquiv.apply_symm_apply]
    change LinearMap.range (e.symm.toLinearMap.comp (Td.comp e.toLinearMap)) = _
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top Td e.range]
  have hfin1 : (spectralLowRankApprox hA r).rank = Module.finrank ℝ (LinearMap.range Td) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin D) ℝ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      hrange]
    exact e.symm.finrank_map_eq (LinearMap.range Td)
  have hfin2 : Module.finrank ℝ (LinearMap.range Td) = (Matrix.diagonal d).rank := by
    rw [Matrix.rank_eq_finrank_range_toLin _
      (EuclideanSpace.basisFun (Fin (Fintype.card (Fin D))) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (Fintype.card (Fin D))) ℝ).toBasis,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Optimization.euclideanLin_eq_toEuclideanLin]
  rw [hfin1, hfin2, Matrix.rank_diagonal]
  let f : {j : Fin (Fintype.card (Fin D)) // d j ≠ 0} → Fin r := fun ⟨j, hj⟩ ↦
    ⟨j.val, by by_contra hge; exact hj (by simp [d, hge])⟩
  have hf_inj : Function.Injective f := fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h ↦ by
    have hval : (f ⟨j₁, hj₁⟩).val = (f ⟨j₂, hj₂⟩).val := congr_arg Fin.val h
    exact Subtype.ext (Fin.ext hval)
  exact (Fintype.card_le_of_injective f hf_inj).trans_eq (Fintype.card_fin r)

/-- All sorted eigenvalues `hA_psd.isHermitian.eigenvalues₀ j` of a positive semidefinite matrix
are nonnegative. -/
theorem eigenvalues₀_nonneg_of_posSemidef {A : Matrix (Fin D) (Fin D) ℝ} (hA_psd : A.PosSemidef)
    (j : Fin (Fintype.card (Fin D))) : 0 ≤ hA_psd.isHermitian.eigenvalues₀ j := by
  set b := spectralEigenbasis hA_psd.isHermitian
  have hnn := Optimization.inner_euclideanLin_nonneg_of_posSemidef hA_psd (b j)
  rwa [euclideanLin_spectralEigenbasis, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.norm_eq_one j, one_pow, mul_one] at hnn

/-- Nonnegativity of `sortedEigenvalue` for a positive semidefinite matrix `A`. -/
theorem sortedEigenvalue_nonneg_of_posSemidef {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_psd : A.PosSemidef) {r : ℕ} (hr : r < D) :
    0 ≤ sortedEigenvalue hA_psd.isHermitian hr :=
  eigenvalues₀_nonneg_of_posSemidef hA_psd _

/-- For positive semidefinite `A`, `spectralLowRankApprox hA_psd.isHermitian r` is positive
semidefinite. -/
theorem posSemidef_spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ} (hA_psd : A.PosSemidef)
    (r : ℕ) : (spectralLowRankApprox hA_psd.isHermitian r).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_spectralLowRankApprox hA_psd.isHermitian r, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin D) := toLp 2 x
  have hdot : dotProduct (star x) ((spectralLowRankApprox hA_psd.isHermitian r).mulVec x) =
      ⟪y, Optimization.euclideanLin (spectralLowRankApprox hA_psd.isHermitian r) y⟫ := by
    rw [Optimization.inner_euclideanLin_right, star_trivial]
  rw [hdot, ← (spectralEigenbasis hA_psd.isHermitian).repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, repr_spectralEigenbasis_spectralLowRankApprox]
  have hd_nn : 0 ≤ if j.val < r then hA_psd.isHermitian.eigenvalues₀ j else 0 := by
    split_ifs with hj
    · exact eigenvalues₀_nonneg_of_posSemidef hA_psd j
    · exact le_rfl
  nlinarith [sq_nonneg ((spectralEigenbasis hA_psd.isHermitian).repr y j)]

/-- **Exact spectral operator norm of the rank-`r` truncation residual.** For a positive
semidefinite matrix `A : Matrix (Fin D) (Fin D) ℝ` and `r < D`, the Euclidean operator norm of
`A - spectralLowRankApprox hA_psd.isHermitian r` equals the `(r + 1)`-th largest eigenvalue
`sortedEigenvalue hA_psd.isHermitian hr`. -/
theorem opNorm_euclideanLin_sub_spectralLowRankApprox {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_psd : A.PosSemidef) {r : ℕ} (hr : r < D) :
    ‖(Optimization.euclideanLin
        (A - spectralLowRankApprox hA_psd.isHermitian r)).toContinuousLinearMap‖ =
      sortedEigenvalue hA_psd.isHermitian hr := by
  set hA := hA_psd.isHermitian
  set b := spectralEigenbasis hA
  set ATilde := spectralLowRankApprox hA r
  set E := (Optimization.euclideanLin (A - ATilde)).toContinuousLinearMap
  set lam := sortedEigenvalue hA hr
  have hlam_nn : 0 ≤ lam := sortedEigenvalue_nonneg_of_posSemidef hA_psd hr
  let rIdx : Fin (Fintype.card (Fin D)) := ⟨r, hr.trans_eq (Fintype.card_fin D).symm⟩
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin D)) (j : Fin (Fintype.card (Fin D))),
      b.repr (E x) j = (if j.val < r then 0 else hA.eigenvalues₀ j) * b.repr x j := fun x j ↦ by
    change b.repr (Optimization.euclideanLin (A - ATilde) x) j = _
    rw [Optimization.euclideanLin_sub, LinearMap.sub_apply, map_sub, PiLp.sub_apply,
      repr_spectralEigenbasis_euclideanLin, repr_spectralEigenbasis_spectralLowRankApprox]
    split_ifs <;> ring
  have hrem_nn : ∀ j : Fin (Fintype.card (Fin D)),
      0 ≤ (if j.val < r then 0 else hA.eigenvalues₀ j) := fun j ↦ by
    split_ifs
    · exact le_rfl
    · exact eigenvalues₀_nonneg_of_posSemidef hA_psd j
  have hrem_le : ∀ j : Fin (Fintype.card (Fin D)),
      (if j.val < r then 0 else hA.eigenvalues₀ j) ≤ lam := fun j ↦ by
    split_ifs with hj
    · exact hlam_nn
    · exact hA.eigenvalues₀_antitone (Nat.le_of_not_lt hj)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound E hlam_nn fun x ↦ ?_
    have hsq : ‖E x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (E x), ← b.repr.norm_map x, mul_pow,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hcoord x j, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hrem_nn j) (hrem_le j) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam_nn (norm_nonneg _))).mp hsq
  · set u := b rIdx
    have hEu : E u = lam • u := by
      apply b.repr.injective; ext j
      rw [hcoord u j, map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hj : j = rIdx
      · subst hj; simp [lam, sortedEigenvalue, rIdx]
      · simp [Ne.symm hj]
    have hle := ContinuousLinearMap.le_opNorm E u
    rwa [hEu, norm_smul, Real.norm_of_nonneg hlam_nn, b.norm_eq_one rIdx, mul_one, mul_one] at hle

/-- **Spectral rank-`r` gradient discrepancy bound on a radius-`R` ball.** For positive
semidefinite `A`, `r < D`, and `‖x‖ ≤ R`,
`‖quadBiFidelityGrad A a x - quadBiFidelityGrad (spectralLowRankApprox hA_psd.isHermitian r) a x‖`
is at most `sortedEigenvalue hA_psd.isHermitian hr * R`. -/
theorem norm_quadBiFidelityGrad_sub_spectralLowRankApprox_le {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_psd : A.PosSemidef) {r : ℕ} (hr : r < D) (a : EuclideanSpace ℝ (Fin D))
    {R : ℝ} {x : EuclideanSpace ℝ (Fin D)} (hx : ‖x‖ ≤ R) :
    ‖quadBiFidelityGrad A a x -
        quadBiFidelityGrad (spectralLowRankApprox hA_psd.isHermitian r) a x‖ ≤
      sortedEigenvalue hA_psd.isHermitian hr * R := by
  calc
    ‖quadBiFidelityGrad A a x -
        quadBiFidelityGrad (spectralLowRankApprox hA_psd.isHermitian r) a x‖
        ≤ ‖(Optimization.euclideanLin
            (A - spectralLowRankApprox hA_psd.isHermitian r)).toContinuousLinearMap‖ * ‖x‖ :=
          norm_quadBiFidelityGrad_sub_le _ _ a x
    _ = sortedEigenvalue hA_psd.isHermitian hr * ‖x‖ := by
          rw [opNorm_euclideanLin_sub_spectralLowRankApprox hA_psd hr]
    _ ≤ sortedEigenvalue hA_psd.isHermitian hr * R :=
          mul_le_mul_of_nonneg_left hx (sortedEigenvalue_nonneg_of_posSemidef hA_psd hr)

/-- **Spectral rank-`r` quadratic residual Lipschitz bound on `Metric.closedBall 0 R`.** For
positive semidefinite `A`, `r < D`, and `x, y ∈ Metric.closedBall 0 R`, the quadratic bi-fidelity
residual between `A` and `spectralLowRankApprox hA_psd.isHermitian r` is Lipschitz with constant
`sortedEigenvalue hA_psd.isHermitian hr * R`. -/
theorem abs_quadBiFidelityObj_sub_spectralLowRankApprox_on_closedBall_le
    {A : Matrix (Fin D) (Fin D) ℝ} (hA_psd : A.PosSemidef) {r : ℕ} (hr : r < D)
    (a : EuclideanSpace ℝ (Fin D)) {R : ℝ} {x y : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :
    |(quadBiFidelityObj A a x -
          quadBiFidelityObj (spectralLowRankApprox hA_psd.isHermitian r) a x) -
        (quadBiFidelityObj A a y -
          quadBiFidelityObj (spectralLowRankApprox hA_psd.isHermitian r) a y)| ≤
      sortedEigenvalue hA_psd.isHermitian hr * R * ‖x - y‖ := by
  rw [← opNorm_euclideanLin_sub_spectralLowRankApprox hA_psd hr]
  exact abs_quadBiFidelityObj_sub_on_closedBall_le hA_psd.isHermitian.isSymm
    (isSymm_spectralLowRankApprox hA_psd.isHermitian r) a hx hy

/-- **Non-degenerate intended-domain witness for spectral rank-`1` quadratic low-fidelity
truncation on `EuclideanSpace ℝ (Fin 2)`.** Exhibits `A = Matrix.diagonal ![4, 1]` (`A.PosDef`,
`A.rank = 2`) and nonzero shift `a` whose rank-`1` spectral approximation has exact rank `1`,
second eigenvalue `sortedEigenvalue = 1 > 0`, global minimizer attainment, and sharp `1 * R`
closed-ball residual Lipschitz constant. -/
theorem exists_quadBiFidelity_spectralLowRankApprox_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (a : EuclideanSpace ℝ (Fin 2)),
      A.rank = 2 ∧ (spectralLowRankApprox hA.isHermitian 1).rank = 1 ∧
      sortedEigenvalue hA.isHermitian (by decide : 1 < 2) = 1 ∧
      IsMinOn (quadBiFidelityObj A a) Set.univ (Optimization.quadMinimizer A (-a)) ∧
      (∀ R > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          |(quadBiFidelityObj A a x -
                quadBiFidelityObj (spectralLowRankApprox hA.isHermitian 1) a x) -
              (quadBiFidelityObj A a y -
                quadBiFidelityObj (spectralLowRankApprox hA.isHermitian 1) a y)| ≤
            R * ‖x - y‖) := by
  let d : Fin 2 → ℝ := ![4, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hA : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A, d], fun x hx ↦ by
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
      simp only [A, d, star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]⟩
  have hSym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.1
  have heig : ∀ i : Fin 2, Module.End.HasEigenvalue A.toEuclideanLin (d i) := fun i ↦ by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single i (1 : ℝ))
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ ?_⟩
    · ext k; rw [← Optimization.euclideanLin_eq_toEuclideanLin, Optimization.euclideanLin_diagonal]
      fin_cases i <;> fin_cases k <;> simp [d]
    · have h1 := congr_fun (congr_arg WithLp.ofLp h0) i; simp at h1
  obtain ⟨i4, hi4⟩ := hSym.exists_eigenvalues_eq finrank_euclideanSpace (heig 0)
  obtain ⟨i1, hi1⟩ := hSym.exists_eigenvalues_eq finrank_euclideanSpace (heig 1)
  have hi4' : hA.isHermitian.eigenvalues₀ i4 = 4 := by
    rw [eigenvalues₀_eq_eigenvalues]; exact hi4
  have hi1' : hA.isHermitian.eigenvalues₀ i1 = 1 := by
    rw [eigenvalues₀_eq_eigenvalues]; exact hi1
  have htwo : ∀ k : Fin (Fintype.card (Fin 2)),
      k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := fun k ↦ by
    have hk : k.val < 2 := k.is_lt.trans_eq (Fintype.card_fin 2)
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · left; exact Fin.ext hk0
    · right; exact Fin.ext (show k.val = 1 by omega)
  have hev : hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 4 ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
    have hanti := hA.isHermitian.eigenvalues₀_antitone (show (⟨0, by decide⟩ : Fin _) ≤
      ⟨1, by decide⟩ from Nat.zero_le 1)
    rcases htwo i4 with rfl | rfl <;> rcases htwo i1 with rfl | rfl <;>
      [ linarith ; exact ⟨hi4', hi1'⟩ ; linarith ; linarith ]
  have hrankA : A.rank = 2 :=
    (Matrix.rank_of_det_ne_zero (Optimization.isUnit_det_of_posDef hA).ne_zero).trans
      (Fintype.card_fin 2)
  have hrankTilde : (spectralLowRankApprox hA.isHermitian 1).rank = 1 := by
    refine le_antisymm (rank_spectralLowRankApprox_le hA.isHermitian 1) ?_
    by_contra hlt
    have h0 : (spectralLowRankApprox hA.isHermitian 1).rank = 0 := by omega
    have hne : spectralLowRankApprox hA.isHermitian 1 ≠ 0 := fun hzero ↦ by
      have happ := euclideanLin_spectralLowRankApprox_eigenbasis hA.isHermitian 1 ⟨0, by decide⟩
      simp only [hzero, Optimization.euclideanLin_zero, LinearMap.zero_apply, Nat.zero_lt_one,
        ↓reduceIte, hev.1] at happ
      have hnorm := congr_arg norm happ.symm
      rw [norm_smul, (spectralEigenbasis hA.isHermitian).norm_eq_one, norm_zero] at hnorm
      norm_num at hnorm
    rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
      at h0
    exact hne (Matrix.toEuclideanLin.injective
      (by simpa using LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)))
  let a : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -2]
  refine ⟨A, hA, a, hrankA, hrankTilde, hev.2, isMinOn_quadBiFidelityObj_quadMinimizer hA a,
    fun R _ x hx y hy ↦ ?_⟩
  simpa [sortedEigenvalue_def, hev.2, one_mul] using
    abs_quadBiFidelityObj_sub_spectralLowRankApprox_on_closedBall_le hA.posSemidef
      (by decide : 1 < 2) a hx hy

/-! #### Full-batch HF and mini-batch LF empirical risk objectives -/

/-- Full-batch high-fidelity empirical objective `f^HF(x) = (1 / n) * ∑_{i=1}^n f_i(x)`. -/
def fullBatchObj {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

theorem fullBatchObj_def {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : fullBatchObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- Mini-batch low-fidelity empirical objective `f^LF(x) = (1 / r) * ∑_{i=1}^r f_i(x)` for
`r ≤ n`. -/
def miniBatchObj {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ) (r : ℕ) (hr : r ≤ n)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := (r : ℝ)⁻¹ * ∑ i : Fin r, f (Fin.castLE hr i) x

theorem miniBatchObj_def {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ) (r : ℕ) (hr : r ≤ n)
    (x : EuclideanSpace ℝ (Fin D)) :
    miniBatchObj f r hr x = (r : ℝ)⁻¹ * ∑ i : Fin r, f (Fin.castLE hr i) x := rfl

/-- Full-batch gradient `∇ f^HF(x) = (1 / n) • ∑_{i=1}^n ∇ f_i(x)`. -/
def fullBatchGrad {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) := (n : ℝ)⁻¹ • ∑ i : Fin n, g i x

theorem fullBatchGrad_def {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : fullBatchGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := rfl

/-- Mini-batch gradient `∇ f^LF(x) = (1 / r) • ∑_{i=1}^r ∇ f_i(x)` for `r ≤ n`. -/
def miniBatchGrad {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (r : ℕ) (hr : r ≤ n) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (r : ℝ)⁻¹ • ∑ i : Fin r, g (Fin.castLE hr i) x

theorem miniBatchGrad_def {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (r : ℕ) (hr : r ≤ n) (x : EuclideanSpace ℝ (Fin D)) :
    miniBatchGrad g r hr x = (r : ℝ)⁻¹ • ∑ i : Fin r, g (Fin.castLE hr i) x := rfl

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n r : ℕ} (hr : r ≤ n)
    (v : Fin n → M) :
    ∑ i : Fin n, v i = (∑ i : Fin r, v (Fin.castLE hr i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val), v i := by
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ i.val < r) v).symm
  have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < r) =
      Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val) := by ext i; simp
  have hfirst : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r), v i =
      ∑ i : Fin r, v (Fin.castLE hr i) :=
    (Finset.sum_bij (fun (i : Fin r) _ ↦ Fin.castLE hr i) (fun i _ ↦ by simp [Fin.is_lt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hpart, hfirst, hnot]

private theorem card_filter_ge_fin {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val)).card = n - r := by
  have h := sum_fin_split hr (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h; omega

private theorem batch_weight_bound {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    {S₁ S₂ A B : ℝ} (hS₁ : S₁ ≤ (r : ℝ) * A) (hS₂ : S₂ ≤ ((n : ℝ) - (r : ℝ)) * B) :
    |(n : ℝ)⁻¹ - (r : ℝ)⁻¹| * S₁ + |(n : ℝ)⁻¹| * S₂ ≤
      ((n : ℝ) - (r : ℝ)) / (n : ℝ) * (A + B) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hr_pos.trans_le (Nat.cast_le.2 hr)
  have hrn_le : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hr
  have habs1 : |(n : ℝ)⁻¹ - (r : ℝ)⁻¹| = ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * (r : ℝ)) := by
    rw [abs_of_nonpos (sub_nonpos.2 (inv_anti₀ hr_pos hrn_le)), neg_sub]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
  have hcoeff1 : 0 ≤ ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * (r : ℝ)) :=
    div_nonneg (sub_nonneg.2 hrn_le) (mul_pos hn_pos hr_pos).le
  rw [habs1, abs_of_pos (inv_pos.2 hn_pos)]
  calc
    ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * (r : ℝ)) * S₁ + (n : ℝ)⁻¹ * S₂
        ≤ ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * (r : ℝ)) * ((r : ℝ) * A) +
            (n : ℝ)⁻¹ * (((n : ℝ) - (r : ℝ)) * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hS₁ hcoeff1)
            (mul_le_mul_of_nonneg_left hS₂ (inv_pos.2 hn_pos).le)
    _ = ((n : ℝ) - (r : ℝ)) / (n : ℝ) * (A + B) := by
          have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp

/-- **Full-batch vs. mini-batch gradient discrepancy bound.** For `1 ≤ r ≤ n`, if
`‖g_i(x)‖ ≤ M_r` for `1 ≤ i ≤ r` and `‖g_i(x)‖ ≤ M_n` for `1 ≤ i ≤ n`, then
`‖fullBatchGrad g x - miniBatchGrad g r hr x‖ ≤ ((n - r) / n) * (M_r + M_n)`. -/
theorem norm_fullBatchGrad_sub_miniBatchGrad_le {n r : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hr1 : 1 ≤ r) (hr : r ≤ n) {M_r M_n : ℝ} (x : EuclideanSpace ℝ (Fin D))
    (hMr : ∀ i : Fin r, ‖g (Fin.castLE hr i) x‖ ≤ M_r)
    (hMn : ∀ i : Fin n, ‖g i x‖ ≤ M_n) :
    ‖fullBatchGrad g x - miniBatchGrad g r hr x‖ ≤
      ((n : ℝ) - (r : ℝ)) / (n : ℝ) * (M_r + M_n) := by
  set s := Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val)
  have hs_card : (s.card : ℝ) = (n : ℝ) - (r : ℝ) := by
    dsimp only [s]; rw [card_filter_ge_fin hr, Nat.cast_sub hr]
  have hdecomp : fullBatchGrad g x - miniBatchGrad g r hr x =
      ((n : ℝ)⁻¹ - (r : ℝ)⁻¹) • (∑ i : Fin r, g (Fin.castLE hr i) x) +
        (n : ℝ)⁻¹ • ∑ i ∈ s, g i x := by
    rw [fullBatchGrad_def, miniBatchGrad_def, sum_fin_split hr (fun i ↦ g i x)]; module
  have h1 : ‖∑ i : Fin r, g (Fin.castLE hr i) x‖ ≤ (r : ℝ) * M_r :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hMr i).trans_eq (by simp))
  have h2 : ‖∑ i ∈ s, g i x‖ ≤ ((n : ℝ) - (r : ℝ)) * M_n :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hMn i).trans_eq (by simp [hs_card]))
  rw [hdecomp]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact batch_weight_bound hr1 hr h1 h2

/-- **Average smoothness of the full-batch empirical objective.** If `1 ≤ n` and each component
`f i` has `L i`-Lipschitz gradient `g i`, then `fullBatchObj f` has `((1 / n) * ∑ i, L i)`-Lipschitz
gradient `fullBatchGrad g`. -/
theorem hasLipschitzGrad_fullBatchObj {n : ℕ} {L : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hn : 1 ≤ n) (h : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((n : ℝ)⁻¹ * ∑ i : Fin n, L i)
      (fullBatchObj f) (fullBatchGrad g) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  refine ⟨mul_nonneg (inv_pos.2 hn_pos).le (Finset.sum_nonneg fun i _ ↦ (h i).nonneg),
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := HasFDerivAt.sum (u := Finset.univ) (A := f) (fun i _ ↦ (h i).hasFDerivAt x)
    have heq : (∑ i : Fin n, f i) = (fun z ↦ ∑ i : Fin n, f i z) := by ext z; simp
    rw [heq] at h1
    exact (h1.const_mul (n : ℝ)⁻¹).congr_fderiv (by ext v; simp [fullBatchGrad_def])
  · have hsub : fullBatchGrad g x - fullBatchGrad g y =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (g i x - g i y) := by
      rw [fullBatchGrad_def, fullBatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hn_pos).le]
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n, (g i x - g i y)‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hn_pos).le
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (L i * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (h i).lipschitz x y)
              (inv_pos.2 hn_pos).le
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) * ‖x - y‖ := by rw [← Finset.sum_mul, mul_assoc]

/-- **Bi-fidelity Lipschitz condition for full-batch HF and mini-batch LF objectives.** If each
mini-batch loss `f_i` (`1 ≤ i ≤ r`) is `M_r`-Lipschitz and each full-batch loss `f_i` (`1 ≤ i ≤ n`)
is `M_n`-Lipschitz (`1 ≤ r ≤ n`, `0 ≤ M_r`, `0 ≤ M_n`), then `fullBatchObj f` and
`miniBatchObj f r hr` satisfy `HasBiFidelityLipschitz` with scale `ρ = 1` and constant
`((n - r) / n) * (M_r + M_n)`. -/
theorem hasBiFidelityLipschitz_fullBatch_miniBatch {n r : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin D) → ℝ)
    (hr1 : 1 ≤ r) (hr : r ≤ n) {M_r M_n : ℝ} (hMr0 : 0 ≤ M_r) (hMn0 : 0 ≤ M_n)
    (hMr : ∀ i : Fin r, ∀ x y, |f (Fin.castLE hr i) x - f (Fin.castLE hr i) y| ≤ M_r * ‖x - y‖)
    (hMn : ∀ i : Fin n, ∀ x y, |f i x - f i y| ≤ M_n * ‖x - y‖) :
    HasBiFidelityLipschitz (fullBatchObj f) (miniBatchObj f r hr) 1
      (((n : ℝ) - (r : ℝ)) / (n : ℝ) * (M_r + M_n)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hr_pos.trans_le (Nat.cast_le.2 hr)
  refine ⟨mul_nonneg (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hr)) hn_pos.le)
    (add_nonneg hMr0 hMn0), fun x y ↦ ?_⟩
  set s := Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val)
  have hs_card : (s.card : ℝ) = (n : ℝ) - (r : ℝ) := by
    dsimp only [s]; rw [card_filter_ge_fin hr, Nat.cast_sub hr]
  have hdecomp : bfResidual (fullBatchObj f) (miniBatchObj f r hr) 1 x -
      bfResidual (fullBatchObj f) (miniBatchObj f r hr) 1 y =
      ((n : ℝ)⁻¹ - (r : ℝ)⁻¹) * (∑ i : Fin r, (f (Fin.castLE hr i) x - f (Fin.castLE hr i) y)) +
        (n : ℝ)⁻¹ * ∑ i ∈ s, (f i x - f i y) := by
    calc
      bfResidual (fullBatchObj f) (miniBatchObj f r hr) 1 x -
          bfResidual (fullBatchObj f) (miniBatchObj f r hr) 1 y
          = ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x - (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) -
              ((r : ℝ)⁻¹ * ∑ i : Fin r, f (Fin.castLE hr i) x -
                (r : ℝ)⁻¹ * ∑ i : Fin r, f (Fin.castLE hr i) y) := by
            simp only [bfResidual_def, fullBatchObj_def, miniBatchObj_def, one_mul]; ring
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, (f i x - f i y)) -
            (r : ℝ)⁻¹ * ∑ i : Fin r, (f (Fin.castLE hr i) x - f (Fin.castLE hr i) y) := by
            rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ((n : ℝ)⁻¹ - (r : ℝ)⁻¹) *
            (∑ i : Fin r, (f (Fin.castLE hr i) x - f (Fin.castLE hr i) y)) +
            (n : ℝ)⁻¹ * ∑ i ∈ s, (f i x - f i y) := by
            rw [sum_fin_split hr (fun i ↦ f i x - f i y)]; ring
  have h1 : |∑ i : Fin r, (f (Fin.castLE hr i) x - f (Fin.castLE hr i) y)| ≤
      (r : ℝ) * (M_r * ‖x - y‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hMr i x y).trans_eq (by simp))
  have h2 : |∑ i ∈ s, (f i x - f i y)| ≤ ((n : ℝ) - (r : ℝ)) * (M_n * ‖x - y‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hMn i x y).trans_eq (by simp [hs_card]))
  rw [hdecomp]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (batch_weight_bound hr1 hr h1 h2).trans_eq (by ring)

/-- **Generic bi-fidelity Lipschitz bound.** If `fHF` is `L_HF`-Lipschitz and `fLF` is
`L_LF`-Lipschitz (`0 ≤ L_HF`, `0 ≤ L_LF`), then for any scaling factor `ρ : ℝ`,
`HasBiFidelityLipschitz fHF fLF ρ (L_HF + |ρ| * L_LF)`. -/
theorem hasBiFidelityLipschitz_of_lipschitz
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {L_HF L_LF : ℝ}
    (hL_HF : 0 ≤ L_HF) (hL_LF : 0 ≤ L_LF)
    (hHF : ∀ x y : EuclideanSpace ℝ (Fin D), |fHF x - fHF y| ≤ L_HF * ‖x - y‖)
    (hLF : ∀ x y : EuclideanSpace ℝ (Fin D), |fLF x - fLF y| ≤ L_LF * ‖x - y‖) (ρ : ℝ) :
    HasBiFidelityLipschitz fHF fLF ρ (L_HF + |ρ| * L_LF) := by
  refine ⟨add_nonneg hL_HF (mul_nonneg (abs_nonneg ρ) hL_LF), fun x y ↦ ?_⟩
  have hsub : bfResidual fHF fLF ρ x - bfResidual fHF fLF ρ y =
      (fHF x - fHF y) + (-ρ) * (fLF x - fLF y) := by simp only [bfResidual_def]; ring
  rw [hsub]
  calc
    |(fHF x - fHF y) + (-ρ) * (fLF x - fLF y)|
        ≤ |fHF x - fHF y| + |ρ| * |fLF x - fLF y| := by
          simpa only [abs_mul, abs_neg] using abs_add_le (fHF x - fHF y) ((-ρ) * (fLF x - fLF y))
    _ ≤ L_HF * ‖x - y‖ + |ρ| * (L_LF * ‖x - y‖) :=
          add_le_add (hHF x y) (mul_le_mul_of_nonneg_left (hLF x y) (abs_nonneg ρ))
    _ = (L_HF + |ρ| * L_LF) * ‖x - y‖ := by ring

end LowFidelityExamples

/-! ### BF-SSD implementation components: finite differences, dynamic scaling, and outer loop -/

section ImplementationComponents

variable {D ℓ : ℕ}

/-- Forward finite-difference directional derivative estimator
`(f^HF(x + Δ • p) - f^HF(x)) / Δ` along subspace direction `p`. -/
def fdSubspaceCoord (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x p : EuclideanSpace ℝ (Fin D)) (Δ : ℝ) : ℝ := (fHF (x + Δ • p) - fHF x) / Δ

theorem fdSubspaceCoord_def (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x p : EuclideanSpace ℝ (Fin D)) (Δ : ℝ) :
    fdSubspaceCoord fHF x p Δ = (fHF (x + Δ • p) - fHF x) / Δ := rfl

@[simp, grind =] theorem fdSubspaceCoord_zero_dir (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (Δ : ℝ) :
    fdSubspaceCoord fHF x 0 Δ = 0 := by simp [fdSubspaceCoord_def]

/-- Forward finite-difference subspace gradient estimator
`ṽ_k = P_k g_k = ∑_{i=1}^ℓ ((f^HF(x + Δ • p_i) - f^HF(x)) / Δ) • p_i`. -/
def fdSubspaceEstimator (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (P : Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin D) := ∑ i : Fin ℓ, fdSubspaceCoord fHF x (P i) Δ • P i

theorem fdSubspaceEstimator_def (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (P : Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ : ℝ) :
    fdSubspaceEstimator fHF x P Δ = ∑ i : Fin ℓ, fdSubspaceCoord fHF x (P i) Δ • P i := rfl

/-- **Finite-difference directional derivative truncation error bound.** Under
`TauCeti.HasLipschitzGrad L fHF gHF` and `Δ ≠ 0`,
`|fdSubspaceCoord fHF x p Δ - ⟪gHF x, p⟫| ≤ L * |Δ| / 2 * ‖p‖ ^ 2`. -/
theorem abs_fdSubspaceCoord_sub_inner_le
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L Δ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (x p : EuclideanSpace ℝ (Fin D)) (hΔ : Δ ≠ 0) :
    |fdSubspaceCoord fHF x p Δ - ⟪gHF x, p⟫| ≤ L * |Δ| / 2 * ‖p‖ ^ 2 := by
  have hquad := hsmooth.abs_sub_sub_inner_le x (x + Δ • p)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow] at hquad
  have hrew : fdSubspaceCoord fHF x p Δ - ⟪gHF x, p⟫ =
      (fHF (x + Δ • p) - fHF x - Δ * ⟪gHF x, p⟫) / Δ := by
    rw [fdSubspaceCoord_def, sub_div (fHF (x + Δ • p) - fHF x) (Δ * ⟪gHF x, p⟫) Δ,
      mul_div_cancel_left₀ _ hΔ]
  have habs_pos : 0 < |Δ| := abs_pos.2 hΔ
  rw [hrew, abs_div]
  calc
    |fHF (x + Δ • p) - fHF x - Δ * ⟪gHF x, p⟫| / |Δ|
        ≤ (L / 2 * (|Δ| ^ 2 * ‖p‖ ^ 2)) / |Δ| := div_le_div_of_nonneg_right hquad habs_pos.le
    _ = L * |Δ| / 2 * ‖p‖ ^ 2 := by have habs_ne : |Δ| ≠ 0 := habs_pos.ne'; field_simp

/-- **Finite-difference subspace gradient estimator truncation error bound.** Under
`TauCeti.HasLipschitzGrad L fHF gHF` and `Δ ≠ 0`,
`‖fdSubspaceEstimator fHF x P Δ - ∑ i, ⟪gHF x, P i⟫ • P i‖ ≤ ∑ i, (L * |Δ| / 2 * ‖P i‖ ^ 3)`. -/
theorem norm_fdSubspaceEstimator_sub_le
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L Δ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (x : EuclideanSpace ℝ (Fin D)) (P : Fin ℓ → EuclideanSpace ℝ (Fin D)) (hΔ : Δ ≠ 0) :
    ‖fdSubspaceEstimator fHF x P Δ - ∑ i : Fin ℓ, ⟪gHF x, P i⟫ • P i‖ ≤
      ∑ i : Fin ℓ, (L * |Δ| / 2 * ‖P i‖ ^ 3) := by
  have hsub : fdSubspaceEstimator fHF x P Δ - ∑ i : Fin ℓ, ⟪gHF x, P i⟫ • P i =
      ∑ i : Fin ℓ, (fdSubspaceCoord fHF x (P i) Δ - ⟪gHF x, P i⟫) • P i := by
    rw [fdSubspaceEstimator_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  rw [hsub]
  calc
    ‖∑ i : Fin ℓ, (fdSubspaceCoord fHF x (P i) Δ - ⟪gHF x, P i⟫) • P i‖
        ≤ ∑ i : Fin ℓ, ‖(fdSubspaceCoord fHF x (P i) Δ - ⟪gHF x, P i⟫) • P i‖ := norm_sum_le _ _
    _ = ∑ i : Fin ℓ, |fdSubspaceCoord fHF x (P i) Δ - ⟪gHF x, P i⟫| * ‖P i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin ℓ, (L * |Δ| / 2 * ‖P i‖ ^ 2) * ‖P i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (abs_fdSubspaceCoord_sub_inner_le hsmooth x (P i) hΔ) (norm_nonneg _)
    _ = ∑ i : Fin ℓ, (L * |Δ| / 2 * ‖P i‖ ^ 3) := Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Column-sum representation of `ssdProjOp P`.** For any matrix `P : Matrix (Fin D) (Fin ℓ) ℝ`
and vector `v : EuclideanSpace ℝ (Fin D)`, summing `⟪v, col_i(P)⟫ • col_i(P)` over `i : Fin ℓ`
recovers `ssdProjOp P v = (P Pᵀ) v`. -/
theorem sum_inner_col_smul_col_eq_ssdProjOp (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin ℓ, ⟪v, WithLp.toLp 2 (fun j ↦ P j i)⟫ • WithLp.toLp 2 (fun j ↦ P j i) =
      ssdProjOp P v := by
  ext a
  suffices ∑ i : Fin ℓ, (∑ j : Fin D, P j i * v.ofLp j) * P a i =
      ∑ j : Fin D, (∑ i : Fin ℓ, P a i * P j i) * v.ofLp j by
    simpa [ssdProjOp_def, ssdProjMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct] using this
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Finite-difference estimator error against `ssdProjOp P (gHF x)`.** Under
`TauCeti.HasLipschitzGrad L fHF gHF`, `IsScaledOrthogonalProjMatrix D ℓ P`, `1 ≤ ℓ`, and `Δ ≠ 0`,
the column-wise forward finite-difference estimator `fdSubspaceEstimator` approximates the exact
projected gradient `ssdProjOp P (gHF x)` with error at most
`(L * |Δ| / 2) * (D : ℝ) * Real.sqrt ((D : ℝ) / (ℓ : ℝ))`. -/
theorem norm_fdSubspaceEstimator_matrix_sub_ssdProjOp_le
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L Δ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (x : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hℓ : 1 ≤ ℓ) (hΔ : Δ ≠ 0) :
    ‖fdSubspaceEstimator fHF x (fun i ↦ WithLp.toLp 2 (fun j ↦ P j i)) Δ -
        ssdProjOp P (gHF x)‖ ≤
      (L * |Δ| / 2) * (D : ℝ) * Real.sqrt ((D : ℝ) / (ℓ : ℝ)) := by
  rw [← sum_inner_col_smul_col_eq_ssdProjOp P (gHF x)]
  have hbase := norm_fdSubspaceEstimator_sub_le hsmooth x (fun i ↦ WithLp.toLp 2 (fun j ↦ P j i)) hΔ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hcol_norm : ∀ i : Fin ℓ,
      ‖WithLp.toLp 2 (fun j ↦ P j i)‖ = Real.sqrt ((D : ℝ) / (ℓ : ℝ)) := fun i ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j ↦ P j i)‖ ^ 2 = (D : ℝ) / (ℓ : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      have hpt := congr_fun (congr_fun hP i) i
      simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply] using hpt
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcol_cube : ∀ i : Fin ℓ,
      ‖WithLp.toLp 2 (fun j ↦ P j i)‖ ^ 3 =
        ((D : ℝ) / (ℓ : ℝ)) * Real.sqrt ((D : ℝ) / (ℓ : ℝ)) := fun i ↦ by
    rw [hcol_norm i, pow_succ, sq, Real.mul_self_sqrt (by positivity)]
  refine hbase.trans_eq ?_
  simp_rw [hcol_cube, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  field_simp

/-- Dynamic fidelity scaling ratio `ρ_k = f^HF(x_k) / f^LF(x_k)` used in surrogate construction. -/
def dynamicFidelityScale (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := fHF x / fLF x

theorem dynamicFidelityScale_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : dynamicFidelityScale fHF fLF x = fHF x / fLF x := rfl

/-- When `fLF x ≠ 0`, `dynamicFidelityScale fHF fLF x` makes `bfResidual` vanish at `x`. -/
@[simp, grind =] theorem bfResidual_dynamicFidelityScale_self
    (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) {x : EuclideanSpace ℝ (Fin D)} (hx : fLF x ≠ 0) :
    bfResidual fHF fLF (dynamicFidelityScale fHF fLF x) x = 0 := by
  rw [bfResidual_def, dynamicFidelityScale_def, div_mul_cancel₀ _ hx, sub_self]

/-- 1D surrogate `φ̃_k` constructed with the dynamic ratio `ρ_k = f^HF(x_k) / f^LF(x_k)`. -/
def algSurrogateConstruct (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) : ℝ → ℝ :=
  bfSurrogate fHF fLF (dynamicFidelityScale fHF fLF x) x v αMax n

theorem algSurrogateConstruct_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) :
    algSurrogateConstruct fHF fLF x v αMax n =
      bfSurrogate fHF fLF (dynamicFidelityScale fHF fLF x) x v αMax n := rfl

/-- At `α = 0`, `algSurrogateConstruct` evaluates to `fHF x`. -/
@[simp, grind =] theorem algSurrogateConstruct_zero (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) :
    algSurrogateConstruct fHF fLF x v αMax n 0 = fHF x := by simp [algSurrogateConstruct_def]

/-- Bounded-horizon Armijo backtracking exponent from the `for m = 0 : M` loop: the smallest
`m ≤ M` satisfying `BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v`, or `M + 1` otherwise. -/
def algBoundedBacktrackingExp (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (M : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, m ≤ M ∧ BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v
    then Nat.find h else M + 1

theorem algBoundedBacktrackingExp_def (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    algBoundedBacktrackingExp φTilde fHF_x β c αMax v M = by
      classical
      exact if h : ∃ m : ℕ, m ≤ M ∧ BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v
        then Nat.find h else M + 1 := rfl

/-- Step size `c ^ m_k * αMax` returned by bounded-`M` bi-fidelity Armijo backtracking. -/
def algBoundedBacktrackingStep (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (M : ℕ) : ℝ :=
  c ^ algBoundedBacktrackingExp φTilde fHF_x β c αMax v M * αMax

theorem algBoundedBacktrackingStep_def (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    algBoundedBacktrackingStep φTilde fHF_x β c αMax v M =
      c ^ algBoundedBacktrackingExp φTilde fHF_x β c αMax v M * αMax := rfl

/-- Whenever `BiFidelityArmijo` holds for some `m ≤ M`, `algBoundedBacktrackingExp` agrees with
`bfBacktrackingExp`. -/
theorem algBoundedBacktrackingExp_eq_bfBacktrackingExp
    {φTilde : ℝ → ℝ} {fHF_x β c αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)} {M : ℕ}
    (hex : ∃ m : ℕ, m ≤ M ∧ BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v) :
    algBoundedBacktrackingExp φTilde fHF_x β c αMax v M =
      bfBacktrackingExp φTilde fHF_x β c αMax v := by
  classical
  have ⟨m, hmM, hm⟩ := hex
  have hex' : ∃ k : ℕ, BiFidelityArmijo φTilde fHF_x β (c ^ k * αMax) v := ⟨m, hm⟩
  have h1 : algBoundedBacktrackingExp φTilde fHF_x β c αMax v M = Nat.find hex := by
    rw [algBoundedBacktrackingExp_def]; split_ifs; rfl
  have h2 : bfBacktrackingExp φTilde fHF_x β c αMax v = Nat.find hex' := by
    rw [bfBacktrackingExp_def]; split_ifs; rfl
  rw [h1, h2]; refine le_antisymm ?_ (Nat.find_min' hex' (Nat.find_spec hex).2)
  exact Nat.find_min' hex ⟨(Nat.find_min' hex' hm).trans hmM, Nat.find_spec hex'⟩

/-- **Agreement of bounded-`M` backtracking and theoretical backtracking.** When some exponent
`m ≤ M` satisfies `BiFidelityArmijo`, `algBoundedBacktrackingStep` coincides with
`bfBacktrackingStep`. -/
theorem algBoundedBacktrackingStep_eq_bfBacktrackingStep
    {φTilde : ℝ → ℝ} {fHF_x β c αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)} {M : ℕ}
    (hex : ∃ m : ℕ, m ≤ M ∧ BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v) :
    algBoundedBacktrackingStep φTilde fHF_x β c αMax v M =
      bfBacktrackingStep φTilde fHF_x β c αMax v := by
  rw [algBoundedBacktrackingStep_def, bfBacktrackingStep_def,
    algBoundedBacktrackingExp_eq_bfBacktrackingExp hex]

/-- Search-direction normalization `v_k = ‖ṽ_k‖⁻¹ • ṽ_k` in the BF-SSD procedure. -/
def normalizeSearchDir (vTilde : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ‖vTilde‖⁻¹ • vTilde

theorem normalizeSearchDir_def (vTilde : EuclideanSpace ℝ (Fin D)) :
    normalizeSearchDir vTilde = ‖vTilde‖⁻¹ • vTilde := rfl

@[simp, grind =] theorem normalizeSearchDir_zero :
    normalizeSearchDir (0 : EuclideanSpace ℝ (Fin D)) = 0 := by simp [normalizeSearchDir_def]

/-- For any nonzero vector `vTilde ≠ 0`, `‖normalizeSearchDir vTilde‖ = 1`. -/
@[simp] theorem norm_normalizeSearchDir {vTilde : EuclideanSpace ℝ (Fin D)} (hv : vTilde ≠ 0) :
    ‖normalizeSearchDir vTilde‖ = 1 := by
  rw [normalizeSearchDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg vTilde)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- For every vector `vTilde`, `‖normalizeSearchDir vTilde‖ ≤ 1`. -/
theorem norm_normalizeSearchDir_le_one (vTilde : EuclideanSpace ℝ (Fin D)) :
    ‖normalizeSearchDir vTilde‖ ≤ 1 := by
  by_cases hv : vTilde = 0 <;> [ (subst hv; simp) ; rw [norm_normalizeSearchDir hv] ]

/-- **Surrogate accuracy for normalized BF-SSD search directions under the literal sample bound.**
Because `‖normalizeSearchDir vTilde‖ ≤ 1`, any sample count `n` satisfying
`BiFidelitySampleBoundPaper` along `v = normalizeSearchDir vTilde` satisfies the 1D surrogate
accuracy bound. -/
theorem abs_bfSurrogate_sub_hfLineObj_normalizeSearchDir_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W L c β αMax : ℝ}
    {x vTilde : EuclideanSpace ℝ (Fin D)} {n : ℕ} {α : ℝ}
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hn : BiFidelitySampleBoundPaper W L c β αMax (normalizeSearchDir vTilde) n)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) (hα : α ∈ Icc 0 αMax) :
    |bfSurrogate fHF fLF ρ x (normalizeSearchDir vTilde) αMax n α -
        hfLineObj fHF x (normalizeSearchDir vTilde) α| ≤
      c * β * ‖normalizeSearchDir vTilde‖ ^ 2 / (2 * (1 + c) * L) :=
  (abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBoundPaper_of_norm_le_one
    hLip hn (norm_normalizeSearchDir_le_one vTilde) hL hc hc1 hβ hβ_half hαMax hα).2

/-- Single outer-loop iteration of BF-SSD: computes `vTilde := fdSubspaceEstimator fHF x P Δ`,
normalizes `v := normalizeSearchDir vTilde`, builds `φTilde := algSurrogateConstruct fHF fLF x v
αMax n`, selects `α := algBoundedBacktrackingStep φTilde (fHF x) (ℓ / (2 * D)) c αMax v M`, and
returns `x - α • v`. -/
def algBFSSDStep (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  let vTilde := fdSubspaceEstimator fHF x P Δ
  let v := normalizeSearchDir vTilde
  let φTilde := algSurrogateConstruct fHF fLF x v αMax n
  let β := (ℓ : ℝ) / (2 * (D : ℝ))
  let α := algBoundedBacktrackingStep φTilde (fHF x) β c αMax v M
  x - α • v

theorem algBFSSDStep_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    algBFSSDStep fHF fLF P Δ c αMax n M x =
      let vTilde := fdSubspaceEstimator fHF x P Δ
      let v := normalizeSearchDir vTilde
      let φTilde := algSurrogateConstruct fHF fLF x v αMax n
      let β := (ℓ : ℝ) / (2 * (D : ℝ))
      let α := algBoundedBacktrackingStep φTilde (fHF x) β c αMax v M
      x - α • v := rfl

/-- Iterate sequence `x_0, x_1, ...` generated by the BF-SSD outer loop given subspace basis
columns `P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)` and initial point `x₀`. -/
def algBFSSDTrajectory (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => x₀
  | k + 1 =>
      algBFSSDStep fHF fLF (P k) Δ c αMax n M (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k)

@[simp, grind =] theorem algBFSSDTrajectory_zero (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ 0 = x₀ := rfl

@[simp, grind =] theorem algBFSSDTrajectory_succ (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ (k + 1) =
      algBFSSDStep fHF fLF (P k) Δ c αMax n M
        (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k) := rfl

/-- Minimum high-fidelity objective value `min_{0 ≤ k ≤ K + 1} f^HF(x_k)` over the recorded set
`𝒟 = {f^HF(x_0), ..., f^HF(x_{K+1})}` returned after `k = 0 : K` outer iterations of BF-SSD. -/
def algBFSSDMinVal (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (K : ℕ) : ℝ :=
  (Finset.Iic (K + 1)).inf' Finset.nonempty_Iic
    fun k ↦ fHF (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k)

theorem algBFSSDMinVal_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (K : ℕ) :
    algBFSSDMinVal fHF fLF P Δ c αMax n M x₀ K =
      (Finset.Iic (K + 1)).inf' Finset.nonempty_Iic
        fun k ↦ fHF (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k) := rfl

/-- Every recorded iterate `x_k` (`k ≤ K + 1`) has high-fidelity objective value at least
`algBFSSDMinVal`. -/
theorem algBFSSDMinVal_le_apply (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (K : ℕ) {k : ℕ} (hk : k ≤ K + 1) :
    algBFSSDMinVal fHF fLF P Δ c αMax n M x₀ K ≤
      fHF (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k) :=
  Finset.inf'_le _ (Finset.mem_Iic.2 hk)

/-- Attainment of `algBFSSDMinVal` at some recorded iterate index `k ≤ K + 1`. -/
theorem exists_mem_eq_algBFSSDMinVal (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin D)) (Δ c αMax : ℝ) (n M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (K : ℕ) :
    ∃ k ≤ K + 1,
      fHF (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ k) =
        algBFSSDMinVal fHF fLF P Δ c αMax n M x₀ K := by
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_Iic
    (fun j ↦ fHF (algBFSSDTrajectory fHF fLF P Δ c αMax n M x₀ j))
  exact ⟨k, Finset.mem_Iic.1 hk_mem, hk_eq.symm⟩

end ImplementationComponents

end Papers.arxiv_2505_00162

end
