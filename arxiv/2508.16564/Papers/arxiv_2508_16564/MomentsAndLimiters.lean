module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Papers.arxiv_2508_16564.NodalDG
public import Papers.arxiv_2508_16564.RankAdaptiveVelocity

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Velocity Moments, Quadrature Corrected Moments, and Slope Limiters

Formalizes the discrete macroscopic velocity moments, low-rank discrete moment fluxes and
semi-discrete moment equations, quadrature corrected moments (QCM) for discrete collision
invariance, and the post-processing minmod troubled-cell indicator and slope limiter on
canonical `UniformMesh`, `Matrix`, `lrdi`, and `NumericalAnalysis.FiniteVolume.minmod` carriers.

## Main declarations

* `MacroMoment`, `discreteMoments`, `lrdiMoments`, `lrdiMoments_eq_discreteMoments`: discrete
  mass, momentum, and energy moments on 2D uniform velocity grids and equivalence with low-rank
  double integration.
* `posVelPart`, `negVelPart`, `momentPosFluxMatrix`, `momentNegFluxMatrix`, `momentPosFluxCell`,
  `momentNegFluxCell`, `UniformMesh.momentUpwindPosFlux`, `UniformMesh.momentUpwindNegFlux`,
  `UniformMesh.discreteMoments_nodalUpwindPosFlux_eq`,
  `UniformMesh.discreteMoments_nodalUpwindNegFlux_eq`,
  `UniformMesh.sum_mass_smul_momentUpwindFlux_periodic`: directional half-moment fluxes, moment
  upwind operators, exact commutation with nodal kinetic upwind fluxes, and periodic global
  conservation.
* `qcmFactorX`, `qcmFactorY`, `qcmNormalization`, `qcmDiscreteMaxwellian`, `qcmResidual`,
  `IsQCMCorrected`, `discreteMoments_bgkCollision_eq_zero_of_isQCM`,
  `UniformMesh.semiDiscrete_momentEquation_of_isQCM`: rank-one QCM discrete Maxwellian, nonlinear
  residual equivalence, vanishing discrete BGK collision moments, and derivation of the
  semi-discrete moment equations.
* `minmodThree`, `minmodList`, `UniformMesh.cellAverage`, `minmodRightDiffMod`,
  `minmodLeftDiffMod`, `minmodModifiedLeftBoundary`, `minmodModifiedRightBoundary`,
  `IsTroubledCell`, `not_isTroubledCell_of_affine`, `minmodLimiterNodal`,
  `UniformMesh.cellAverage_minmodLimiterNodal`, `UniformMesh.minmodModified_eq_minmodLimiterNodal`:
  minmod limiters, troubled-cell exactness, and cell-average-preserving reconstruction.

## Source correspondence

* `sec_algorithm.tex:152–170`, Eq. (29): `discreteMoments`, `lrdiMoments`,
  `lrdiMoments_eq_discreteMoments`.
* `sec_algorithm.tex:173–209`, Eq. (30), Eq. (33):
  `momentPosFluxMatrix`, `momentNegFluxMatrix`, `momentPosFluxCell`, `momentNegFluxCell`,
  `UniformMesh.momentUpwindPosFlux`, `UniformMesh.momentUpwindNegFlux`,
  `UniformMesh.discreteMoments_nodalUpwindPosFlux_eq`,
  `UniformMesh.discreteMoments_nodalUpwindNegFlux_eq`,
  `UniformMesh.semiDiscrete_momentEquation_of_isQCM`.
* `sec_algorithm.tex:255–278`, Eq. (42), Eq. (43), Remark 2:
  `minmodThree`, `minmodList`, `UniformMesh.cellAverage`, `minmodRightDiffMod`,
  `minmodLeftDiffMod`, `minmodModifiedLeftBoundary`, `minmodModifiedRightBoundary`,
  `IsTroubledCell`, `not_isTroubledCell_of_affine`, `minmodLimiterNodal`,
  `UniformMesh.cellAverage_minmodLimiterNodal`, `UniformMesh.minmodModified_eq_minmodLimiterNodal`.
* `sec_algorithm.tex:285–324`, Eq. (44), Eq. (45a)–(45d):
  `qcmFactorX`, `qcmFactorY`, `qcmNormalization`, `qcmDiscreteMaxwellian`, `qcmResidual`,
  `IsQCMCorrected`, `discreteMoments_bgkCollision_eq_zero_of_isQCM`.

## Formalization Notes

* `sec_algorithm.tex:170` and `sec_algorithm.tex:189–206`:
  right-hand side `LRDI` arguments write fixed node subscript `p` instead of summation index `q`;
  repaired here by indexing nodal factors by `q` (counterexample in `Errata.lean`).
* `sec_algorithm.tex:299`: Gaussian basis exponents write `2T` instead of `2T_M`; repaired in
  `qcmFactorX` and `qcmFactorY` using `TM` (counterexample in `Errata.lean`).

All declarations live in `namespace Papers.arxiv_2508_16564` and use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_16564

open NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume
open scoped Matrix Polynomial

private lemma fin4_ext {u v : Fin 4 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) : u = v := by
  ext j; fin_cases j <;> assumption

/-! ### 1. Discrete Velocity Moments -/

section DiscreteMoments

/-- Four-component macroscopic moment vector `(n, n * u_x, n * u_y, E)`. -/
abbrev MacroMoment : Type := Fin 4 → ℝ

/-- Component index `0` for discrete number density `n`. -/
def idxMass : Fin 4 := 0
@[simp, grind =] theorem idxMass_eq : idxMass = 0 := by rfl

/-- Component index `1` for discrete x-momentum `n * u_x`. -/
def idxMomX : Fin 4 := 1
@[simp, grind =] theorem idxMomX_eq : idxMomX = 1 := by rfl

/-- Component index `2` for discrete y-momentum `n * u_y`. -/
def idxMomY : Fin 4 := 2
@[simp, grind =] theorem idxMomY_eq : idxMomY = 2 := by rfl

/-- Component index `3` for discrete total energy `E`. -/
def idxEnergy : Fin 4 := 3
@[simp, grind =] theorem idxEnergy_eq : idxEnergy = 3 := by rfl

private lemma gridDoubleIntegral_add {nv : ℕ} (hv : ℝ) (A B : Matrix (Fin nv) (Fin nv) ℝ) :
    gridDoubleIntegral hv (A + B) = gridDoubleIntegral hv A + gridDoubleIntegral hv B := by
  simp only [gridDoubleIntegral_def, Matrix.add_apply, Finset.sum_add_distrib]; ring

private lemma gridDoubleIntegral_smul {nv : ℕ} (hv c : ℝ) (A : Matrix (Fin nv) (Fin nv) ℝ) :
    gridDoubleIntegral hv (c • A) = c * gridDoubleIntegral hv A := by
  simp only [gridDoubleIntegral_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Full-matrix discrete velocity moments `(n, n * u_x, n * u_y, E)` over the uniform 2D velocity
grid `(vx, vy)` with spacing `hv`. -/
noncomputable def discreteMoments {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) : Fin 4 → ℝ :=
  ![gridDoubleIntegral hv C,
    gridDoubleIntegral hv (Matrix.of fun m n ↦ vx m * C m n),
    gridDoubleIntegral hv (Matrix.of fun m n ↦ vy n * C m n),
    (gridDoubleIntegral hv (Matrix.of fun m n ↦ (vx m) ^ 2 * C m n) +
      gridDoubleIntegral hv (Matrix.of fun m n ↦ (vy n) ^ 2 * C m n)) / 2]

theorem discreteMoments_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy C =
      ![gridDoubleIntegral hv C,
        gridDoubleIntegral hv (Matrix.of fun m n ↦ vx m * C m n),
        gridDoubleIntegral hv (Matrix.of fun m n ↦ vy n * C m n),
        (gridDoubleIntegral hv (Matrix.of fun m n ↦ (vx m) ^ 2 * C m n) +
          gridDoubleIntegral hv (Matrix.of fun m n ↦ (vy n) ^ 2 * C m n)) / 2] := by rfl

@[simp, grind =] theorem discreteMoments_apply_zero {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy C 0 = gridDoubleIntegral hv C := by rfl

@[simp, grind =] theorem discreteMoments_apply_one {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy C 1 =
      gridDoubleIntegral hv (Matrix.of fun m n ↦ vx m * C m n) := by rfl

@[simp, grind =] theorem discreteMoments_apply_two {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy C 2 =
      gridDoubleIntegral hv (Matrix.of fun m n ↦ vy n * C m n) := by rfl

@[simp, grind =] theorem discreteMoments_apply_three {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy C 3 =
      (gridDoubleIntegral hv (Matrix.of fun m n ↦ (vx m) ^ 2 * C m n) +
        gridDoubleIntegral hv (Matrix.of fun m n ↦ (vy n) ^ 2 * C m n)) / 2 := by rfl

@[simp, grind =] theorem discreteMoments_zero {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ) :
    discreteMoments hv vx vy (0 : Matrix (Fin nv) (Fin nv) ℝ) = 0 := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [gridDoubleIntegral_def]

/-- Additivity of `discreteMoments` with respect to matrix addition. -/
theorem discreteMoments_add {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (A B : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (A + B) =
      discreteMoments hv vx vy A + discreteMoments hv vx vy B := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp [gridDoubleIntegral_add]
  · simp only [discreteMoments_apply_one, Pi.add_apply, ← gridDoubleIntegral_add]
    congr 1; ext m n; simp [mul_add]
  · simp only [discreteMoments_apply_two, Pi.add_apply, ← gridDoubleIntegral_add]
    congr 1; ext m n; simp [mul_add]
  · simp only [discreteMoments_apply_three, Pi.add_apply]
    have h1 : (Matrix.of fun m n ↦ (vx m) ^ 2 * (A + B) m n) =
        (Matrix.of fun m n ↦ (vx m) ^ 2 * A m n) +
          (Matrix.of fun m n ↦ (vx m) ^ 2 * B m n) := by ext m n; simp [mul_add]
    have h2 : (Matrix.of fun m n ↦ (vy n) ^ 2 * (A + B) m n) =
        (Matrix.of fun m n ↦ (vy n) ^ 2 * A m n) +
          (Matrix.of fun m n ↦ (vy n) ^ 2 * B m n) := by ext m n; simp [mul_add]
    rw [h1, h2, gridDoubleIntegral_add, gridDoubleIntegral_add]; ring

/-- Scalar homogeneity of `discreteMoments`. -/
theorem discreteMoments_smul {nv : ℕ} (hv c : ℝ) (vx vy : Fin nv → ℝ)
    (A : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (c • A) = c • discreteMoments hv vx vy A := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp [gridDoubleIntegral_smul]
  · simp only [discreteMoments_apply_one, Pi.smul_apply, smul_eq_mul, ← gridDoubleIntegral_smul]
    congr 1; ext m n; simp [mul_left_comm]
  · simp only [discreteMoments_apply_two, Pi.smul_apply, smul_eq_mul, ← gridDoubleIntegral_smul]
    congr 1; ext m n; simp [mul_left_comm]
  · simp only [discreteMoments_apply_three, Pi.smul_apply, smul_eq_mul]
    have h1 : (Matrix.of fun m n ↦ (vx m) ^ 2 * (c • A) m n) =
        c • Matrix.of fun m n ↦ (vx m) ^ 2 * A m n := by ext m n; simp [mul_left_comm]
    have h2 : (Matrix.of fun m n ↦ (vy n) ^ 2 * (c • A) m n) =
        c • Matrix.of fun m n ↦ (vy n) ^ 2 * A m n := by ext m n; simp [mul_left_comm]
    rw [h1, h2, gridDoubleIntegral_smul, gridDoubleIntegral_smul]; ring

/-- Subtraction linearity of `discreteMoments`. -/
theorem discreteMoments_sub {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (A B : Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (A - B) =
      discreteMoments hv vx vy A - discreteMoments hv vx vy B := by
  rw [sub_eq_add_neg, discreteMoments_add, show -B = (-1 : ℝ) • B by simp,
    discreteMoments_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Finite-sum linearity of `discreteMoments`. -/
theorem discreteMoments_sum {nv : ℕ} {ι : Type*} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (s : Finset ι) (f : ι → Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (∑ q ∈ s, f q) =
      ∑ q ∈ s, discreteMoments hv vx vy (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, discreteMoments_add, ih]

/-- Low-rank discrete velocity moments evaluated via `lrdi` on row-scaled factor matrices. -/
noncomputable def lrdiMoments {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) : Fin 4 → ℝ :=
  ![lrdi hv Θ S Ψ,
    lrdi hv (Matrix.of fun m l ↦ vx m * Θ m l) S Ψ,
    lrdi hv Θ S (Matrix.of fun n l ↦ vy n * Ψ n l),
    (lrdi hv (Matrix.of fun m l ↦ (vx m) ^ 2 * Θ m l) S Ψ +
      lrdi hv Θ S (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2]

theorem lrdiMoments_def {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    lrdiMoments hv vx vy Θ S Ψ =
      ![lrdi hv Θ S Ψ,
        lrdi hv (Matrix.of fun m l ↦ vx m * Θ m l) S Ψ,
        lrdi hv Θ S (Matrix.of fun n l ↦ vy n * Ψ n l),
        (lrdi hv (Matrix.of fun m l ↦ (vx m) ^ 2 * Θ m l) S Ψ +
          lrdi hv Θ S (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2] := by rfl

@[simp, grind =] theorem lrdiMoments_apply_zero {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) : lrdiMoments hv vx vy Θ S Ψ 0 = lrdi hv Θ S Ψ := by rfl
@[simp, grind =] theorem lrdiMoments_apply_one {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    lrdiMoments hv vx vy Θ S Ψ 1 = lrdi hv (Matrix.of fun m l ↦ vx m * Θ m l) S Ψ := by rfl
@[simp, grind =] theorem lrdiMoments_apply_two {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    lrdiMoments hv vx vy Θ S Ψ 2 = lrdi hv Θ S (Matrix.of fun n l ↦ vy n * Ψ n l) := by rfl
@[simp, grind =] theorem lrdiMoments_apply_three {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    lrdiMoments hv vx vy Θ S Ψ 3 = (lrdi hv (Matrix.of fun m l ↦ (vx m) ^ 2 * Θ m l) S Ψ +
      lrdi hv Θ S (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2 := by rfl

private lemma rowScale_left_mul_transpose {nv r₁ r₂ : ℕ} (w : Fin nv → ℝ)
    (U : Matrix (Fin nv) (Fin r₁) ℝ) (S : Matrix (Fin r₁) (Fin r₂) ℝ)
    (V : Matrix (Fin nv) (Fin r₂) ℝ) :
    (Matrix.of fun m l ↦ w m * U m l) * S * Vᵀ =
      Matrix.of fun m n ↦ w m * (U * S * Vᵀ) m n := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l₁ _ ↦ by ring

private lemma rowScale_right_mul_transpose {nv r₁ r₂ : ℕ} (w : Fin nv → ℝ)
    (U : Matrix (Fin nv) (Fin r₁) ℝ) (S : Matrix (Fin r₁) (Fin r₂) ℝ)
    (V : Matrix (Fin nv) (Fin r₂) ℝ) :
    U * S * (Matrix.of fun n l ↦ w n * V n l)ᵀ =
      Matrix.of fun m n ↦ w n * (U * S * Vᵀ) m n := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l₂ _ ↦ by ring

/-- **Low-rank moment identity**: `lrdiMoments` on `(Θ, S, Ψ)` agrees identically with the
full-grid `discreteMoments` of `Θ * S * Ψᵀ`. -/
theorem lrdiMoments_eq_discreteMoments {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    lrdiMoments hv vx vy Θ S Ψ = discreteMoments hv vx vy (Θ * S * Ψᵀ) := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · rw [lrdiMoments_apply_zero, discreteMoments_apply_zero, lrdi_eq_gridDoubleIntegral]
  · rw [lrdiMoments_apply_one, discreteMoments_apply_one, lrdi_eq_gridDoubleIntegral,
      rowScale_left_mul_transpose]
  · rw [lrdiMoments_apply_two, discreteMoments_apply_two, lrdi_eq_gridDoubleIntegral,
      rowScale_right_mul_transpose]
  · rw [lrdiMoments_apply_three, discreteMoments_apply_three, lrdi_eq_gridDoubleIntegral,
      lrdi_eq_gridDoubleIntegral, rowScale_left_mul_transpose, rowScale_right_mul_transpose]

end DiscreteMoments

/-! ### 2. Discrete Moment Fluxes and Moment Equations -/

section MomentFluxes

/-- Positive velocity part `max (vx m) 0`. -/
noncomputable def posVelPart {nv : ℕ} (vx : Fin nv → ℝ) (m : Fin nv) : ℝ :=
  max (vx m) 0

theorem posVelPart_def {nv : ℕ} (vx : Fin nv → ℝ) : posVelPart vx = fun m ↦ max (vx m) 0 := by rfl
@[simp, grind =] theorem posVelPart_apply {nv : ℕ} (vx : Fin nv → ℝ) (m : Fin nv) :
    posVelPart vx m = max (vx m) 0 := by rfl

/-- Negative velocity part `min (vx m) 0`. -/
noncomputable def negVelPart {nv : ℕ} (vx : Fin nv → ℝ) (m : Fin nv) : ℝ :=
  min (vx m) 0

theorem negVelPart_def {nv : ℕ} (vx : Fin nv → ℝ) : negVelPart vx = fun m ↦ min (vx m) 0 := by rfl
@[simp, grind =] theorem negVelPart_apply {nv : ℕ} (vx : Fin nv → ℝ) (m : Fin nv) :
    negVelPart vx m = min (vx m) 0 := by rfl

private lemma mul_max_zero_eq_sq (v : ℝ) : v * max v 0 = (max v 0) ^ 2 := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left hv]; ring
  · rw [max_eq_right hv]; ring

private lemma sq_mul_max_zero_eq_cube (v : ℝ) : v ^ 2 * max v 0 = (max v 0) ^ 3 := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left hv]; ring
  · rw [max_eq_right hv]; ring

private lemma mul_min_zero_eq_sq (v : ℝ) : v * min v 0 = (min v 0) ^ 2 := by
  rcases le_total v 0 with hv | hv
  · rw [min_eq_left hv]; ring
  · rw [min_eq_right hv]; ring

private lemma sq_mul_min_zero_eq_cube (v : ℝ) : v ^ 2 * min v 0 = (min v 0) ^ 3 := by
  rcases le_total v 0 with hv | hv
  · rw [min_eq_left hv]; ring
  · rw [min_eq_right hv]; ring

/-- Full-matrix positive-velocity half-moment flux `discreteMoments` of `max(vx, 0) * C`. -/
noncomputable def momentPosFluxMatrix {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) : Fin 4 → ℝ :=
  discreteMoments hv vx vy (Matrix.of fun m n ↦ max (vx m) 0 * C m n)

theorem momentPosFluxMatrix_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    momentPosFluxMatrix hv vx vy C =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ max (vx m) 0 * C m n) := by rfl

@[simp, grind =]
theorem momentPosFluxMatrix_apply {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) (j : Fin 4) :
    momentPosFluxMatrix hv vx vy C j =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ max (vx m) 0 * C m n) j := by rfl

/-- Full-matrix negative-velocity half-moment flux `discreteMoments` of `min(vx, 0) * C`. -/
noncomputable def momentNegFluxMatrix {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) : Fin 4 → ℝ :=
  discreteMoments hv vx vy (Matrix.of fun m n ↦ min (vx m) 0 * C m n)

theorem momentNegFluxMatrix_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) :
    momentNegFluxMatrix hv vx vy C =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ min (vx m) 0 * C m n) := by rfl

@[simp, grind =]
theorem momentNegFluxMatrix_apply {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Matrix (Fin nv) (Fin nv) ℝ) (j : Fin 4) :
    momentNegFluxMatrix hv vx vy C j =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ min (vx m) 0 * C m n) j := by rfl

/-- Low-rank positive-velocity moment flux vector `F^{i,+}_q` evaluated via `lrdi`. -/
noncomputable def momentPosFluxCell {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) : Fin 4 → ℝ :=
  ![lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S Ψ,
    lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 2 * Θ m l) S Ψ,
    lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
      (Matrix.of fun n l ↦ vy n * Ψ n l),
    (lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 3 * Θ m l) S Ψ +
      lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
        (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2]

theorem momentPosFluxCell_def {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ =
      ![lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S Ψ,
        lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 2 * Θ m l) S Ψ,
        lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
          (Matrix.of fun n l ↦ vy n * Ψ n l),
        (lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 3 * Θ m l) S Ψ +
          lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
            (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2] := by rfl

@[simp, grind =] theorem momentPosFluxCell_apply_zero {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ 0 =
      lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S Ψ := by rfl
@[simp, grind =] theorem momentPosFluxCell_apply_one {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ 1 =
      lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 2 * Θ m l) S Ψ := by rfl
@[simp, grind =] theorem momentPosFluxCell_apply_two {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ 2 = lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
      (Matrix.of fun n l ↦ vy n * Ψ n l) := by rfl
@[simp, grind =] theorem momentPosFluxCell_apply_three {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ 3 =
      (lrdi hv (Matrix.of fun m l ↦ (posVelPart vx m) ^ 3 * Θ m l) S Ψ +
        lrdi hv (Matrix.of fun m l ↦ posVelPart vx m * Θ m l) S
          (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2 := by rfl

/-- Low-rank negative-velocity moment flux vector `F^{i,-}_q` evaluated via `lrdi`. -/
noncomputable def momentNegFluxCell {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) : Fin 4 → ℝ :=
  ![lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S Ψ,
    lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 2 * Θ m l) S Ψ,
    lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
      (Matrix.of fun n l ↦ vy n * Ψ n l),
    (lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 3 * Θ m l) S Ψ +
      lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
        (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2]

theorem momentNegFluxCell_def {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ =
      ![lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S Ψ,
        lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 2 * Θ m l) S Ψ,
        lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
          (Matrix.of fun n l ↦ vy n * Ψ n l),
        (lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 3 * Θ m l) S Ψ +
          lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
            (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2] := by rfl

@[simp, grind =] theorem momentNegFluxCell_apply_zero {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ 0 =
      lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S Ψ := by rfl
@[simp, grind =] theorem momentNegFluxCell_apply_one {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ 1 =
      lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 2 * Θ m l) S Ψ := by rfl
@[simp, grind =] theorem momentNegFluxCell_apply_two {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ 2 = lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
      (Matrix.of fun n l ↦ vy n * Ψ n l) := by rfl
@[simp, grind =] theorem momentNegFluxCell_apply_three {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ 3 =
      (lrdi hv (Matrix.of fun m l ↦ (negVelPart vx m) ^ 3 * Θ m l) S Ψ +
        lrdi hv (Matrix.of fun m l ↦ negVelPart vx m * Θ m l) S
          (Matrix.of fun n l ↦ (vy n) ^ 2 * Ψ n l)) / 2 := by rfl

/-- **Positive half-moment flux equivalence**: `momentPosFluxCell` equals `momentPosFluxMatrix`
on `Θ * S * Ψᵀ`. -/
theorem momentPosFluxCell_eq_discreteMoments {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentPosFluxCell hv vx vy Θ S Ψ =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ max (vx m) 0 * (Θ * S * Ψᵀ) m n) := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · rw [momentPosFluxCell_apply_zero, discreteMoments_apply_zero, lrdi_eq_gridDoubleIntegral]
    simp_rw [posVelPart_apply]; rw [rowScale_left_mul_transpose]
  · rw [momentPosFluxCell_apply_one, discreteMoments_apply_one, lrdi_eq_gridDoubleIntegral]
    simp_rw [posVelPart_apply]; rw [rowScale_left_mul_transpose]
    congr 1; ext m n; simp [← mul_assoc, mul_max_zero_eq_sq]
  · rw [momentPosFluxCell_apply_two, discreteMoments_apply_two, lrdi_eq_gridDoubleIntegral]
    simp_rw [posVelPart_apply]; rw [rowScale_right_mul_transpose, rowScale_left_mul_transpose]
  · rw [momentPosFluxCell_apply_three, discreteMoments_apply_three, lrdi_eq_gridDoubleIntegral,
      lrdi_eq_gridDoubleIntegral]
    simp_rw [posVelPart_apply]
    rw [rowScale_left_mul_transpose, rowScale_right_mul_transpose, rowScale_left_mul_transpose]
    have h1 : (Matrix.of fun m n ↦ max (vx m) 0 ^ 3 * (Θ * S * Ψᵀ) m n) =
        Matrix.of fun m n ↦ vx m ^ 2 *
          (Matrix.of fun m' n' ↦ max (vx m') 0 * (Θ * S * Ψᵀ) m' n') m n := by
      ext m n; simp [← mul_assoc, sq_mul_max_zero_eq_cube]
    rw [h1]

/-- **Negative half-moment flux equivalence**: `momentNegFluxCell` equals `momentNegFluxMatrix`
on `Θ * S * Ψᵀ`. -/
theorem momentNegFluxCell_eq_discreteMoments {nv r : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (Θ : Matrix (Fin nv) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (Ψ : Matrix (Fin nv) (Fin r) ℝ) :
    momentNegFluxCell hv vx vy Θ S Ψ =
      discreteMoments hv vx vy (Matrix.of fun m n ↦ min (vx m) 0 * (Θ * S * Ψᵀ) m n) := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · rw [momentNegFluxCell_apply_zero, discreteMoments_apply_zero, lrdi_eq_gridDoubleIntegral]
    simp_rw [negVelPart_apply]; rw [rowScale_left_mul_transpose]
  · rw [momentNegFluxCell_apply_one, discreteMoments_apply_one, lrdi_eq_gridDoubleIntegral]
    simp_rw [negVelPart_apply]; rw [rowScale_left_mul_transpose]
    congr 1; ext m n; simp [← mul_assoc, mul_min_zero_eq_sq]
  · rw [momentNegFluxCell_apply_two, discreteMoments_apply_two, lrdi_eq_gridDoubleIntegral]
    simp_rw [negVelPart_apply]; rw [rowScale_right_mul_transpose, rowScale_left_mul_transpose]
  · rw [momentNegFluxCell_apply_three, discreteMoments_apply_three, lrdi_eq_gridDoubleIntegral,
      lrdi_eq_gridDoubleIntegral]
    simp_rw [negVelPart_apply]
    rw [rowScale_left_mul_transpose, rowScale_right_mul_transpose, rowScale_left_mul_transpose]
    have h1 : (Matrix.of fun m n ↦ min (vx m) 0 ^ 3 * (Θ * S * Ψᵀ) m n) =
        Matrix.of fun m n ↦ vx m ^ 2 *
          (Matrix.of fun m' n' ↦ min (vx m') 0 * (Θ * S * Ψᵀ) m' n') m n := by
      ext m n; simp [← mul_assoc, sq_mul_min_zero_eq_cube]
    rw [h1]

/-- Spatial nodal DG positive-upwind moment flux operator `P^+_p(F^{i-1,+}, F^{i,+})`. -/
noncomputable def UniformMesh.momentUpwindPosFlux {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun comp ↦ -(1 / (m.meshWidth * glRefWeights k p)) *
    ∑ q : Fin (k + 1),
      (FPos i q comp * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        FPos (m.prevCell i) q comp * (refLagrangePoly k q).eval (1 / 2) *
          (refLagrangePoly k p).eval (-1 / 2) -
        FPos i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p)

theorem UniformMesh.momentUpwindPosFlux_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) :
    m.momentUpwindPosFlux k p i = fun FPos comp ↦
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FPos i q comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FPos (m.prevCell i) q comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FPos i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

@[simp, grind =]
theorem UniformMesh.momentUpwindPosFlux_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (comp : Fin 4) :
    m.momentUpwindPosFlux k p i FPos comp =
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FPos i q comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FPos (m.prevCell i) q comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FPos i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

/-- Spatial nodal DG negative-upwind moment flux operator `P^-_p(F^{i,-}, F^{i+1,-})`. -/
noncomputable def UniformMesh.momentUpwindNegFlux {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FNeg : Fin nx → Fin (k + 1) → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun comp ↦ -(1 / (m.meshWidth * glRefWeights k p)) *
    ∑ q : Fin (k + 1),
      (FNeg (m.nextCell i) q comp * (refLagrangePoly k q).eval (-1 / 2) *
          (refLagrangePoly k p).eval (1 / 2) -
        FNeg i q comp * (refLagrangePoly k q).eval (-1 / 2) *
          (refLagrangePoly k p).eval (-1 / 2) -
        FNeg i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p)

theorem UniformMesh.momentUpwindNegFlux_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) :
    m.momentUpwindNegFlux k p i = fun FNeg comp ↦
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FNeg (m.nextCell i) q comp * (refLagrangePoly k q).eval (-1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FNeg i q comp * (refLagrangePoly k q).eval (-1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FNeg i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

@[simp, grind =]
theorem UniformMesh.momentUpwindNegFlux_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FNeg : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (comp : Fin 4) :
    m.momentUpwindNegFlux k p i FNeg comp =
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FNeg (m.nextCell i) q comp * (refLagrangePoly k q).eval (-1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FNeg i q comp * (refLagrangePoly k q).eval (-1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FNeg i q comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

/-- Identification of `momentUpwindPosFlux` with `upwindPosFluxScalar` at unit speed. -/
theorem UniformMesh.momentUpwindPosFlux_eq_upwindPosFluxScalar {nx : ℕ} (m : UniformMesh nx)
    (k : ℕ) (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (comp : Fin 4) :
    m.momentUpwindPosFlux k p i FPos comp =
      m.upwindPosFluxScalar k 1 p (fun q ↦ FPos (m.prevCell i) q comp)
        (fun q ↦ FPos i q comp) := by
  rw [UniformMesh.momentUpwindPosFlux_apply, UniformMesh.upwindPosFluxScalar_apply,
    max_eq_left zero_le_one, mul_one]

/-- Identification of `momentUpwindNegFlux` with negated `upwindNegFluxScalar` at speed `-1`. -/
theorem UniformMesh.momentUpwindNegFlux_eq_upwindNegFluxScalar {nx : ℕ} (m : UniformMesh nx)
    (k : ℕ) (p : Fin (k + 1)) (i : Fin nx) (FNeg : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (comp : Fin 4) :
    m.momentUpwindNegFlux k p i FNeg comp =
      -m.upwindNegFluxScalar k (-1) p (fun q ↦ FNeg i q comp)
        (fun q ↦ FNeg (m.nextCell i) q comp) := by
  rw [UniformMesh.momentUpwindNegFlux_apply, UniformMesh.upwindNegFluxScalar_apply,
    min_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

/-- **Positive-flux moment commutation**: taking discrete velocity moments of the kinetic
positive-upwind flux `m.nodalUpwindPosFlux` yields `m.momentUpwindPosFlux` applied to the
positive half-moment fluxes `momentPosFluxMatrix`. -/
theorem UniformMesh.discreteMoments_nodalUpwindPosFlux_eq {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (m.nodalUpwindPosFlux k vx p i C) =
      m.momentUpwindPosFlux k p i (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) := by
  let scale : ℝ := -(1 / (m.meshWidth * glRefWeights k p))
  let posMat (j : Fin nx) (q : Fin (k + 1)) : Matrix (Fin nv) (Fin nv) ℝ :=
    Matrix.of fun mv ny ↦ max (vx mv) 0 * C j q mv ny
  have hmat : m.nodalUpwindPosFlux k vx p i C =
      scale • ∑ q : Fin (k + 1),
        (((refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2)) • posMat i q -
          ((refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2)) •
            posMat (m.prevCell i) q -
          (glRefWeights k q * diffMatrix1D (glRefNodes k) q p) • posMat i q) := by
    ext mv ny
    simp only [UniformMesh.nodalUpwindPosFlux_apply, UniformMesh.upwindPosFluxScalar_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, posMat, scale,
      Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hmat, discreteMoments_smul, discreteMoments_sum]
  ext comp
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, UniformMesh.momentUpwindPosFlux_apply,
    momentPosFluxMatrix_apply, scale]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [discreteMoments_sub, discreteMoments_sub, discreteMoments_smul, discreteMoments_smul,
    discreteMoments_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, posMat]
  ring

/-- **Negative-flux moment commutation**: taking discrete velocity moments of the kinetic
negative-upwind flux `m.nodalUpwindNegFlux` yields `m.momentUpwindNegFlux` applied to the
negative half-moment fluxes `momentNegFluxMatrix`. -/
theorem UniformMesh.discreteMoments_nodalUpwindNegFlux_eq {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    discreteMoments hv vx vy (m.nodalUpwindNegFlux k vx p i C) =
      m.momentUpwindNegFlux k p i (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q)) := by
  let scale : ℝ := -(1 / (m.meshWidth * glRefWeights k p))
  let negMat (j : Fin nx) (q : Fin (k + 1)) : Matrix (Fin nv) (Fin nv) ℝ :=
    Matrix.of fun mv ny ↦ min (vx mv) 0 * C j q mv ny
  have hmat : m.nodalUpwindNegFlux k vx p i C =
      scale • ∑ q : Fin (k + 1),
        (((refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2)) •
            negMat (m.nextCell i) q -
          ((refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2)) •
            negMat i q -
          (glRefWeights k q * diffMatrix1D (glRefNodes k) q p) • negMat i q) := by
    ext mv ny
    simp only [UniformMesh.nodalUpwindNegFlux_apply, UniformMesh.upwindNegFluxScalar_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, negMat, scale,
      Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hmat, discreteMoments_smul, discreteMoments_sum]
  ext comp
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, UniformMesh.momentUpwindNegFlux_apply,
    momentNegFluxMatrix_apply, scale]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [discreteMoments_sub, discreteMoments_sub, discreteMoments_smul, discreteMoments_smul,
    discreteMoments_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negMat]
  ring

/-- **Periodic global conservation for discrete moment fluxes**: summing the mass-weighted moment
upwind fluxes over all cells and quadrature nodes vanishes identically for every positive/negative
moment flux pair `(FPos, FNeg)`. -/
theorem UniformMesh.sum_mass_smul_momentUpwindFlux_periodic {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (FPos FNeg : Fin nx → Fin (k + 1) → Fin 4 → ℝ) :
    ∑ i : Fin nx, ∑ p : Fin (k + 1),
      m.dgMassEntry k i p p •
        (m.momentUpwindPosFlux k p i FPos + m.momentUpwindNegFlux k p i FNeg) = 0 := by
  have hnx : NeZero nx := ⟨m.hnx.ne'⟩
  ext comp
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply,
    mul_add, Finset.sum_add_distrib]
  simp_rw [m.momentUpwindPosFlux_eq_upwindPosFluxScalar,
    m.momentUpwindNegFlux_eq_upwindNegFluxScalar, mul_neg, Finset.sum_neg_distrib]
  simp_rw [m.sum_mass_mul_upwindPosFluxScalar, m.sum_mass_mul_upwindNegFluxScalar,
    max_eq_left zero_le_one, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
    m.prevCell_eq_sub_one, m.nextCell_eq_add_one]
  have hshiftPrev :
      (∑ i : Fin nx, ∑ q : Fin (k + 1), FPos (i - 1) q comp * (refLagrangePoly k q).eval (1 / 2)) =
        ∑ i : Fin nx, ∑ q : Fin (k + 1), FPos i q comp * (refLagrangePoly k q).eval (1 / 2) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin nx))
      (fun i ↦ ∑ q : Fin (k + 1), FPos i q comp * (refLagrangePoly k q).eval (1 / 2))
  have hshiftNext :
      (∑ i : Fin nx, ∑ q : Fin (k + 1),
          FNeg (i + 1) q comp * (refLagrangePoly k q).eval (-1 / 2)) =
        ∑ i : Fin nx, ∑ q : Fin (k + 1), FNeg i q comp * (refLagrangePoly k q).eval (-1 / 2) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin nx))
      (fun i ↦ ∑ q : Fin (k + 1), FNeg i q comp * (refLagrangePoly k q).eval (-1 / 2))
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshiftPrev, hshiftNext, sub_self, mul_zero,
    neg_zero, add_zero]

end MomentFluxes

/-! ### 3. Quadrature Corrected Moments (QCM) -/

section QCM

/-- Rank-one QCM Gaussian factor in `v_x`: `exp(-(v_{x,m} - u_{x,M})^2 / (2 * T_M))`. -/
noncomputable def qcmFactorX {nv : ℕ} (vx : Fin nv → ℝ) (uxM TM : ℝ) (m : Fin nv) : ℝ :=
  Real.exp (-((vx m - uxM) ^ 2) / (2 * TM))

theorem qcmFactorX_def {nv : ℕ} (vx : Fin nv → ℝ) (uxM TM : ℝ) :
    qcmFactorX vx uxM TM = fun m ↦ Real.exp (-((vx m - uxM) ^ 2) / (2 * TM)) := by rfl

@[simp, grind =]
theorem qcmFactorX_apply {nv : ℕ} (vx : Fin nv → ℝ) (uxM TM : ℝ) (m : Fin nv) :
    qcmFactorX vx uxM TM m = Real.exp (-((vx m - uxM) ^ 2) / (2 * TM)) := by rfl

/-- Rank-one QCM Gaussian factor in `v_y`: `exp(-(v_{y,n} - u_{y,M})^2 / (2 * T_M))`. -/
noncomputable def qcmFactorY {nv : ℕ} (vy : Fin nv → ℝ) (uyM TM : ℝ) (n : Fin nv) : ℝ :=
  Real.exp (-((vy n - uyM) ^ 2) / (2 * TM))

theorem qcmFactorY_def {nv : ℕ} (vy : Fin nv → ℝ) (uyM TM : ℝ) :
    qcmFactorY vy uyM TM = fun n ↦ Real.exp (-((vy n - uyM) ^ 2) / (2 * TM)) := by rfl

@[simp, grind =]
theorem qcmFactorY_apply {nv : ℕ} (vy : Fin nv → ℝ) (uyM TM : ℝ) (n : Fin nv) :
    qcmFactorY vy uyM TM n = Real.exp (-((vy n - uyM) ^ 2) / (2 * TM)) := by rfl

/-- QCM scalar normalization factor `n_M / (2 * π * T_M)`. -/
noncomputable def qcmNormalization (nM TM : ℝ) : ℝ :=
  nM / (2 * Real.pi * TM)

theorem qcmNormalization_def :
    qcmNormalization = fun nM TM ↦ nM / (2 * Real.pi * TM) := by rfl

@[simp, grind =]
theorem qcmNormalization_apply (nM TM : ℝ) :
    qcmNormalization nM TM = nM / (2 * Real.pi * TM) := by rfl

/-- Discrete QCM Maxwellian matrix `qcmNormalization nM TM • vecMulVec qcmFactorX qcmFactorY`. -/
noncomputable def qcmDiscreteMaxwellian {nv : ℕ} (vx vy : Fin nv → ℝ)
    (nM uxM uyM TM : ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  qcmNormalization nM TM • Matrix.vecMulVec (qcmFactorX vx uxM TM) (qcmFactorY vy uyM TM)

theorem qcmDiscreteMaxwellian_def {nv : ℕ} (vx vy : Fin nv → ℝ) (nM uxM uyM TM : ℝ) :
    qcmDiscreteMaxwellian vx vy nM uxM uyM TM =
      qcmNormalization nM TM •
        Matrix.vecMulVec (qcmFactorX vx uxM TM) (qcmFactorY vy uyM TM) := by rfl

@[simp, grind =]
theorem qcmDiscreteMaxwellian_apply {nv : ℕ} (vx vy : Fin nv → ℝ)
    (nM uxM uyM TM : ℝ) (m n : Fin nv) :
    qcmDiscreteMaxwellian vx vy nM uxM uyM TM m n =
      qcmNormalization nM TM * (qcmFactorX vx uxM TM m * qcmFactorY vy uyM TM n) := by
  simp [qcmDiscreteMaxwellian_def, Matrix.vecMulVec_apply]

/-- Rank-one matrix-product representation `N_{v_x} * I * N_{v_y}ᵀ` of `qcmDiscreteMaxwellian`. -/
theorem qcmDiscreteMaxwellian_eq_rankOneMul {nv : ℕ} (vx vy : Fin nv → ℝ)
    (nM uxM uyM TM : ℝ) :
    qcmDiscreteMaxwellian vx vy nM uxM uyM TM =
      (Matrix.of fun m (_ : Fin 1) ↦ qcmFactorX vx uxM TM m) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ qcmNormalization nM TM) *
        (Matrix.of fun n (_ : Fin 1) ↦ qcmFactorY vy uyM TM n)ᵀ := by
  ext m n
  rw [qcmDiscreteMaxwellian_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  ring

/-- `qcmDiscreteMaxwellian` evaluates `maxwellian2D` at every grid point `(vx m, vy n)`. -/
theorem qcmDiscreteMaxwellian_eq_maxwellian2D {nv : ℕ} (vx vy : Fin nv → ℝ)
    (nM uxM uyM TM : ℝ) (m n : Fin nv) :
    qcmDiscreteMaxwellian vx vy nM uxM uyM TM m n =
      maxwellian2D nM uxM uyM TM (vx m) (vy n) := by
  rw [qcmDiscreteMaxwellian_apply, maxwellian2D_eq_separable, qcmNormalization_apply,
    qcmFactorX_apply, qcmFactorY_apply]
  ring

/-- Four-component nonlinear QCM residual `R(M) = U - discreteMoments(M_QCM)`. -/
noncomputable def qcmResidual {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) : Fin 4 → ℝ :=
  U - discreteMoments hv vx vy (qcmDiscreteMaxwellian vx vy nM uxM uyM TM)

theorem qcmResidual_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) :
    qcmResidual hv vx vy U nM uxM uyM TM =
      U - discreteMoments hv vx vy (qcmDiscreteMaxwellian vx vy nM uxM uyM TM) := by rfl

@[simp, grind =]
theorem qcmResidual_apply {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) (j : Fin 4) :
    qcmResidual hv vx vy U nM uxM uyM TM j =
      U j - discreteMoments hv vx vy (qcmDiscreteMaxwellian vx vy nM uxM uyM TM) j := by rfl

/-- Equivalence of `qcmResidual` with the rank-one `lrdiMoments` formulation. -/
theorem qcmResidual_eq_sub_lrdiMoments {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) :
    qcmResidual hv vx vy U nM uxM uyM TM =
      U - lrdiMoments hv vx vy
        (Matrix.of fun m (_ : Fin 1) ↦ qcmFactorX vx uxM TM m)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ qcmNormalization nM TM)
        (Matrix.of fun n (_ : Fin 1) ↦ qcmFactorY vy uyM TM n) := by
  rw [qcmResidual_def, qcmDiscreteMaxwellian_eq_rankOneMul, lrdiMoments_eq_discreteMoments]

/-- Componentwise equivalence of `qcmResidual` with the four `lrdi` residual formulas. -/
theorem qcmResidual_components_eq_lrdi {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) :
    let Nx : Matrix (Fin nv) (Fin 1) ℝ := Matrix.of fun m _ ↦ qcmFactorX vx uxM TM m
    let Ic : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ qcmNormalization nM TM
    let Ny : Matrix (Fin nv) (Fin 1) ℝ := Matrix.of fun n _ ↦ qcmFactorY vy uyM TM n
    qcmResidual hv vx vy U nM uxM uyM TM 0 = U 0 - lrdi hv Nx Ic Ny ∧
      qcmResidual hv vx vy U nM uxM uyM TM 1 =
        U 1 - lrdi hv (Matrix.of fun m l ↦ vx m * Nx m l) Ic Ny ∧
      qcmResidual hv vx vy U nM uxM uyM TM 2 =
        U 2 - lrdi hv Nx Ic (Matrix.of fun n l ↦ vy n * Ny n l) ∧
      qcmResidual hv vx vy U nM uxM uyM TM 3 =
        U 3 - (lrdi hv (Matrix.of fun m l ↦ (vx m) ^ 2 * Nx m l) Ic Ny +
          lrdi hv Nx Ic (Matrix.of fun n l ↦ (vy n) ^ 2 * Ny n l)) / 2 := by
  intro Nx Ic Ny
  rw [qcmResidual_eq_sub_lrdiMoments]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Predicate asserting that `(nM, uxM, uyM, TM)` solves the QCM nonlinear residual `R(M) = 0`
for target discrete moments `U`. -/
def IsQCMCorrected {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) : Prop :=
  qcmResidual hv vx vy U nM uxM uyM TM = 0

theorem isQCMCorrected_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) :
    IsQCMCorrected hv vx vy U nM uxM uyM TM ↔
      qcmResidual hv vx vy U nM uxM uyM TM = 0 := by rfl

@[simp, grind =]
theorem isQCMCorrected_iff {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (nM uxM uyM TM : ℝ) :
    IsQCMCorrected hv vx vy U nM uxM uyM TM ↔
      qcmResidual hv vx vy U nM uxM uyM TM = 0 := by rfl

/-- If `(nM, uxM, uyM, TM)` is QCM-corrected for `U`, the discrete velocity moments of
`qcmDiscreteMaxwellian` match `U` identically. -/
theorem discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM {nv : ℕ} {hv : ℝ}
    {vx vy : Fin nv → ℝ} {U : Fin 4 → ℝ} {nM uxM uyM TM : ℝ}
    (hQCM : IsQCMCorrected hv vx vy U nM uxM uyM TM) :
    discreteMoments hv vx vy (qcmDiscreteMaxwellian vx vy nM uxM uyM TM) = U := by
  rw [isQCMCorrected_iff, qcmResidual_def, sub_eq_zero] at hQCM
  exact hQCM.symm

/-- **Exact discrete collision invariance**: when `(nM, uxM, uyM, TM)` is QCM-corrected for
`U = discreteMoments hv vx vy C`, all four discrete velocity moments of the BGK collision
operator `(1 / ε) • (M_QCM - C)` vanish identically. -/
theorem discreteMoments_bgkCollision_eq_zero_of_isQCM {nv : ℕ} {hv : ℝ}
    {vx vy : Fin nv → ℝ} {C : Matrix (Fin nv) (Fin nv) ℝ} {U : Fin 4 → ℝ}
    {nM uxM uyM TM : ℝ} (ε : ℝ)
    (hQCM : IsQCMCorrected hv vx vy U nM uxM uyM TM)
    (hC : discreteMoments hv vx vy C = U) :
    discreteMoments hv vx vy
      ((1 / ε) • (qcmDiscreteMaxwellian vx vy nM uxM uyM TM - C)) = 0 := by
  rw [discreteMoments_smul, discreteMoments_sub,
    discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM hQCM, hC, sub_self, smul_zero]

/-- **Semi-discrete moment equation under QCM**: taking discrete velocity moments of the nodal
semi-discrete BGK kinetic equation eliminates the stiff collision term and yields the explicit
moment transport equation `dU/dt = P^+_p(F^+) + P^-_p(F^-)`. -/
theorem UniformMesh.semiDiscrete_momentEquation_of_isQCM {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C dC_dt : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (ε nM uxM uyM TM : Fin nx → Fin (k + 1) → ℝ) (i : Fin nx) (p : Fin (k + 1))
    (hdC : dC_dt i p =
      m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C +
        (1 / ε i p) •
          (qcmDiscreteMaxwellian vx vy (nM i p) (uxM i p) (uyM i p) (TM i p) - C i p))
    (hQCM : IsQCMCorrected hv vx vy (discreteMoments hv vx vy (C i p))
      (nM i p) (uxM i p) (uyM i p) (TM i p)) :
    discreteMoments hv vx vy (dC_dt i p) =
      m.momentUpwindPosFlux k p i (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) +
        m.momentUpwindNegFlux k p i (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q)) := by
  rw [hdC, discreteMoments_add, discreteMoments_add,
    m.discreteMoments_nodalUpwindPosFlux_eq, m.discreteMoments_nodalUpwindNegFlux_eq,
    discreteMoments_bgkCollision_eq_zero_of_isQCM (ε i p) hQCM rfl, add_zero]

/-- Low-rank specialization of `UniformMesh.semiDiscrete_momentEquation_of_isQCM`. -/
theorem UniformMesh.semiDiscrete_momentEquation_lrdi_of_isQCM {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ)
    (r : Fin nx → Fin (k + 1) → ℕ)
    (Θ : ∀ j q, Matrix (Fin nv) (Fin (r j q)) ℝ)
    (S : ∀ j q, Matrix (Fin (r j q)) (Fin (r j q)) ℝ)
    (Ψ : ∀ j q, Matrix (Fin nv) (Fin (r j q)) ℝ)
    (C dC_dt : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (ε nM uxM uyM TM : Fin nx → Fin (k + 1) → ℝ) (i : Fin nx) (p : Fin (k + 1))
    (hC_lr : ∀ j q, C j q = Θ j q * S j q * (Ψ j q)ᵀ)
    (hdC : dC_dt i p =
      m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C +
        (1 / ε i p) •
          (qcmDiscreteMaxwellian vx vy (nM i p) (uxM i p) (uyM i p) (TM i p) - C i p))
    (hQCM : IsQCMCorrected hv vx vy (discreteMoments hv vx vy (C i p))
      (nM i p) (uxM i p) (uyM i p) (TM i p)) :
    discreteMoments hv vx vy (dC_dt i p) =
      m.momentUpwindPosFlux k p i
        (fun j q ↦ momentPosFluxCell hv vx vy (Θ j q) (S j q) (Ψ j q)) +
      m.momentUpwindNegFlux k p i
        (fun j q ↦ momentNegFluxCell hv vx vy (Θ j q) (S j q) (Ψ j q)) := by
  rw [m.semiDiscrete_momentEquation_of_isQCM k hv vx vy C dC_dt ε nM uxM uyM TM i p hdC hQCM]
  have hpos : (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) =
      fun j q ↦ momentPosFluxCell hv vx vy (Θ j q) (S j q) (Ψ j q) := by
    ext j q comp
    rw [momentPosFluxMatrix_apply, hC_lr j q, ← momentPosFluxCell_eq_discreteMoments]
  have hneg : (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q)) =
      fun j q ↦ momentNegFluxCell hv vx vy (Θ j q) (S j q) (Ψ j q) := by
    ext j q comp
    rw [momentNegFluxMatrix_apply, hC_lr j q, ← momentNegFluxCell_eq_discreteMoments]
  rw [hpos, hneg]

end QCM

/-! ### 4. Post-Processing Minmod Slope Limiter and Troubled-Cell Indicator -/

section MinmodAndTroubledCell

/-- Three-argument `minmod` limiter `minmod a (minmod b c)`. -/
noncomputable def minmodThree (a b c : ℝ) : ℝ :=
  minmod a (minmod b c)

theorem minmodThree_def (a b c : ℝ) : minmodThree a b c = minmod a (minmod b c) := by rfl
@[simp, grind =] theorem minmodThree_self (a : ℝ) : minmodThree a a a = a := by
  rw [minmodThree_def, minmod_self, minmod_self]
@[simp, grind =] theorem minmodThree_zero_left (b c : ℝ) : minmodThree 0 b c = 0 := by
  rw [minmodThree_def, minmod_zero_left]
@[simp, grind =] theorem minmodThree_zero_mid (a c : ℝ) : minmodThree a 0 c = 0 := by
  rw [minmodThree_def, minmod_zero_left, minmod_zero_right]
@[simp, grind =] theorem minmodThree_zero_right (a b : ℝ) : minmodThree a b 0 = 0 := by
  rw [minmodThree_def, minmod_zero_right, minmod_zero_right]

/-- When all three arguments are strictly positive, `minmodThree a b c = min a (min b c)`. -/
theorem minmodThree_eq_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    minmodThree a b c = min a (min b c) := by
  rw [minmodThree_def, minmod_def b c, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, hc⟩ h,
    minmod_def a (min b c), ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, lt_min hb hc⟩ h]

/-- When all three arguments are strictly negative, `minmodThree a b c = max a (max b c)`. -/
theorem minmodThree_eq_neg {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    minmodThree a b c = max a (max b c) := by
  have hbc_not_pos : ¬ (0 < b ∧ 0 < c) := fun h ↦ by linarith [h.1]
  have habc_not_pos : ¬ (0 < a ∧ 0 < max b c) := fun h ↦ by linarith [h.1]
  rw [minmodThree_def, minmod_def b c, ite_eq_right_iff.mpr fun h ↦ (hbc_not_pos h).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, hc⟩ h,
    minmod_def a (max b c), ite_eq_right_iff.mpr fun h ↦ (habc_not_pos h).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, max_lt hb hc⟩ h]

/-- When `a`, `b`, `c` are neither all strictly positive nor all strictly negative,
`minmodThree a b c = 0`. -/
theorem minmodThree_eq_zero_of_not_sameSign {a b c : ℝ}
    (hpos : ¬ (0 < a ∧ 0 < b ∧ 0 < c)) (hneg : ¬ (a < 0 ∧ b < 0 ∧ c < 0)) :
    minmodThree a b c = 0 := by
  rw [minmodThree_def]
  by_cases hbc_pos : 0 < b ∧ 0 < c
  · have ha : a ≤ 0 := le_of_not_gt fun ha_pos ↦ hpos ⟨ha_pos, hbc_pos.1, hbc_pos.2⟩
    have hbc_val : 0 ≤ minmod b c := minmod_nonneg_of_nonneg hbc_pos.1.le
    exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hbc_val)
  · by_cases hbc_neg : b < 0 ∧ c < 0
    · have ha : 0 ≤ a := le_of_not_gt fun ha_neg ↦ hneg ⟨ha_neg, hbc_neg.1, hbc_neg.2⟩
      have hbc_val : minmod b c ≤ 0 := minmod_nonpos_of_nonpos hbc_neg.1.le
      exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hbc_val)
    · have hbc0 : minmod b c = 0 := by
        rw [minmod_def b c, ite_eq_right_iff.mpr fun h ↦ (hbc_pos h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hbc_neg h).elim]
      rw [hbc0, minmod_zero_right]

/-- Magnitude contraction bound `|minmodThree a b c| ≤ min |a| (min |b| |c|)`. -/
theorem abs_minmodThree_le (a b c : ℝ) :
    |minmodThree a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmodThree_def]
  exact (abs_minmod_le_min a (minmod b c)).trans
    (min_le_min_left |a| (abs_minmod_le_min b c))

/-- Oddness of `minmodThree`: `minmodThree (-a) (-b) (-c) = -minmodThree a b c`. -/
theorem minmodThree_neg (a b c : ℝ) :
    minmodThree (-a) (-b) (-c) = -minmodThree a b c := by
  rw [minmodThree_def, minmodThree_def, minmod_neg b c, minmod_neg a (minmod b c)]

/-- Nonnegative homogeneity of `minmodThree`. -/
theorem minmodThree_mul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (a b c : ℝ) :
    minmodThree (s * a) (s * b) (s * c) = s * minmodThree a b c := by
  rw [minmodThree_def, minmodThree_def, minmod_mul_of_nonneg hs b c,
    minmod_mul_of_nonneg hs a (minmod b c)]

/-- General `ν`-argument `minmod` limiter on `List ℝ`. -/
noncomputable def minmodList : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: tl => minmod a (minmodList (b :: tl))

@[simp, grind =] theorem minmodList_nil : minmodList [] = 0 := by rfl
@[simp, grind =] theorem minmodList_singleton (a : ℝ) : minmodList [a] = a := by rfl
@[simp, grind =] theorem minmodList_cons_cons (a b : ℝ) (tl : List ℝ) :
    minmodList (a :: b :: tl) = minmod a (minmodList (b :: tl)) := by rfl
/-- Two-element specialization `minmodList [a, b] = minmod a b`. -/
theorem minmodList_pair (a b : ℝ) : minmodList [a, b] = minmod a b := by rfl

/-- Three-element specialization `minmodList [a, b, c] = minmodThree a b c`. -/
theorem minmodList_triple (a b c : ℝ) : minmodList [a, b, c] = minmodThree a b c := by rfl

/-- If `l ≠ []` has all strictly positive entries, `0 < minmodList l`. -/
theorem minmodList_pos_of_forall_pos {l : List ℝ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    0 < minmodList l := by
  match l with
  | [] => exact (hne rfl).elim
  | [a] => exact hpos a (by simp)
  | a :: b :: tl =>
    rw [minmodList_cons_cons]
    have ha : 0 < a := hpos a (by simp)
    have htail : 0 < minmodList (b :: tl) :=
      minmodList_pos_of_forall_pos (List.cons_ne_nil b tl)
        (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
    rw [minmod_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, htail⟩ h]
    exact lt_min ha htail

/-- If `l ≠ []` has all strictly negative entries, `minmodList l < 0`. -/
theorem minmodList_neg_of_forall_neg {l : List ℝ} (hne : l ≠ []) (hneg : ∀ x ∈ l, x < 0) :
    minmodList l < 0 := by
  match l with
  | [] => exact (hne rfl).elim
  | [a] => exact hneg a (by simp)
  | a :: b :: tl =>
    rw [minmodList_cons_cons]
    have ha : a < 0 := hneg a (by simp)
    have htail : minmodList (b :: tl) < 0 :=
      minmodList_neg_of_forall_neg (List.cons_ne_nil b tl)
        (fun x hx ↦ hneg x (List.mem_cons_of_mem a hx))
    have hnp : ¬ (0 < a ∧ 0 < minmodList (b :: tl)) := fun h ↦ by linarith [h.1]
    rw [minmod_def, ite_eq_right_iff.mpr fun h ↦ (hnp h).elim,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, htail⟩ h]
    exact max_lt ha htail

/-- If `l` is neither all strictly positive nor all strictly negative, `minmodList l = 0`. -/
theorem minmodList_eq_zero_of_not_sameSign {l : List ℝ}
    (hpos : ¬ ∀ x ∈ l, 0 < x) (hneg : ¬ ∀ x ∈ l, x < 0) :
    minmodList l = 0 := by
  match l with
  | [] => rfl
  | [a] =>
    have ha1 : a ≤ 0 := le_of_not_gt fun ha ↦ hpos fun x hx ↦ List.mem_singleton.mp hx ▸ ha
    have ha2 : 0 ≤ a := le_of_not_gt fun ha ↦ hneg fun x hx ↦ List.mem_singleton.mp hx ▸ ha
    simp [le_antisymm ha1 ha2]
  | a :: b :: tl =>
    rw [minmodList_cons_cons]
    by_cases htp : ∀ x ∈ b :: tl, 0 < x
    · have ha : a ≤ 0 := le_of_not_gt fun ha ↦ hpos fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ha
        · exact htp x hmem
      have hval := (minmodList_pos_of_forall_pos (List.cons_ne_nil b tl) htp).le
      exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hval)
    · by_cases htn : ∀ x ∈ b :: tl, x < 0
      · have ha : 0 ≤ a := le_of_not_gt fun ha ↦ hneg fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ha
          · exact htn x hmem
        have hval := (minmodList_neg_of_forall_neg (List.cons_ne_nil b tl) htn).le
        exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hval)
      · rw [minmodList_eq_zero_of_not_sameSign htp htn, minmod_zero_right]

/-- Gauss–Legendre quadrature cell average `∑ q, w_q * u_q` of nodal values `u` on a mesh cell. -/
noncomputable def UniformMesh.cellAverage {nx : ℕ} (_m : UniformMesh nx) (k : ℕ)
    (u : Fin (k + 1) → ℝ) : ℝ :=
  ∑ q : Fin (k + 1), glRefWeights k q * u q

theorem UniformMesh.cellAverage_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) :
    m.cellAverage k = fun u ↦ ∑ q : Fin (k + 1), glRefWeights k q * u q := by rfl

@[simp, grind =]
theorem UniformMesh.cellAverage_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (u : Fin (k + 1) → ℝ) :
    m.cellAverage k u = ∑ q : Fin (k + 1), glRefWeights k q * u q := by rfl

/-- Exactness of `UniformMesh.cellAverage`: `m.cellAverage k u` equals the exact cell average
`(1 / h_x) * ∫_{I_j} (m.dgCellPoly k j u)(x) dx` of the reconstructed nodal polynomial. -/
theorem UniformMesh.cellAverage_eq_integral {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (j : Fin nx) (u : Fin (k + 1) → ℝ) :
    m.cellAverage k u =
      (1 / m.meshWidth) *
        ∫ x in (m.cellLeft j)..(m.cellRight j), (m.dgCellPoly k j u).eval x := by
  have hdeg : (m.dgCellPoly k j u).natDegree ≤ 2 * k + 1 :=
    (m.natDegree_dgCellPoly_le k j u).trans (by omega)
  rw [← m.cellQuadrature_exact k j hdeg]
  simp_rw [m.dgCellPoly_eval_node, UniformMesh.cellAverage_apply]
  have hw : m.meshWidth ≠ 0 := m.meshWidth_ne_zero
  field_simp [hw]

/-- Interior left-boundary trace `U_{j-1/2}^+ = ∑ q, u_q * L_q(-1/2)` of nodal values `u`. -/
noncomputable def cellLeftTrace (k : ℕ) (u : Fin (k + 1) → ℝ) : ℝ :=
  ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (-1 / 2)

theorem cellLeftTrace_def (k : ℕ) :
    cellLeftTrace k = fun u ↦ ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (-1 / 2) := by
  rfl

@[simp, grind =]
theorem cellLeftTrace_apply (k : ℕ) (u : Fin (k + 1) → ℝ) :
    cellLeftTrace k u = ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (-1 / 2) := by rfl

/-- Interior right-boundary trace `U_{j+1/2}^- = ∑ q, u_q * L_q(1/2)` of nodal values `u`. -/
noncomputable def cellRightTrace (k : ℕ) (u : Fin (k + 1) → ℝ) : ℝ :=
  ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (1 / 2)

theorem cellRightTrace_def (k : ℕ) :
    cellRightTrace k = fun u ↦ ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (1 / 2) := by
  rfl

@[simp, grind =]
theorem cellRightTrace_apply (k : ℕ) (u : Fin (k + 1) → ℝ) :
    cellRightTrace k u = ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval (1 / 2) := by rfl

/-- Minmod-modified right boundary-to-average difference
`minmodThree (uRight - uBar) (uBarNext - uBar) (uBar - uBarPrev)`. -/
noncomputable def minmodRightDiffMod (uRight uBarPrev uBar uBarNext : ℝ) : ℝ :=
  minmodThree (uRight - uBar) (uBarNext - uBar) (uBar - uBarPrev)

theorem minmodRightDiffMod_def :
    minmodRightDiffMod = fun uRight uBarPrev uBar uBarNext ↦
      minmodThree (uRight - uBar) (uBarNext - uBar) (uBar - uBarPrev) := by rfl

@[simp, grind =]
theorem minmodRightDiffMod_apply (uRight uBarPrev uBar uBarNext : ℝ) :
    minmodRightDiffMod uRight uBarPrev uBar uBarNext =
      minmodThree (uRight - uBar) (uBarNext - uBar) (uBar - uBarPrev) := by rfl

/-- Minmod-modified left average-to-boundary difference
`minmodThree (uBar - uLeft) (uBarNext - uBar) (uBar - uBarPrev)`. -/
noncomputable def minmodLeftDiffMod (uLeft uBarPrev uBar uBarNext : ℝ) : ℝ :=
  minmodThree (uBar - uLeft) (uBarNext - uBar) (uBar - uBarPrev)

theorem minmodLeftDiffMod_def :
    minmodLeftDiffMod = fun uLeft uBarPrev uBar uBarNext ↦
      minmodThree (uBar - uLeft) (uBarNext - uBar) (uBar - uBarPrev) := by rfl

@[simp, grind =]
theorem minmodLeftDiffMod_apply (uLeft uBarPrev uBar uBarNext : ℝ) :
    minmodLeftDiffMod uLeft uBarPrev uBar uBarNext =
      minmodThree (uBar - uLeft) (uBarNext - uBar) (uBar - uBarPrev) := by rfl

/-- Minmod troubled-cell indicator: a cell is troubled when `minmod` modifies either the right
difference `uRight - uBar` or the left difference `uBar - uLeft`. -/
def IsTroubledCell (uLeft uRight uBarPrev uBar uBarNext : ℝ) : Prop :=
  minmodRightDiffMod uRight uBarPrev uBar uBarNext ≠ uRight - uBar ∨
    minmodLeftDiffMod uLeft uBarPrev uBar uBarNext ≠ uBar - uLeft

theorem isTroubledCell_def (uLeft uRight uBarPrev uBar uBarNext : ℝ) :
    IsTroubledCell uLeft uRight uBarPrev uBar uBarNext ↔
      minmodRightDiffMod uRight uBarPrev uBar uBarNext ≠ uRight - uBar ∨
        minmodLeftDiffMod uLeft uBarPrev uBar uBarNext ≠ uBar - uLeft := by rfl

@[simp, grind =]
theorem isTroubledCell_iff (uLeft uRight uBarPrev uBar uBarNext : ℝ) :
    IsTroubledCell uLeft uRight uBarPrev uBar uBarNext ↔
      minmodRightDiffMod uRight uBarPrev uBar uBarNext ≠ uRight - uBar ∨
        minmodLeftDiffMod uLeft uBarPrev uBar uBarNext ≠ uBar - uLeft := by rfl

private lemma minmodThree_half_self (s : ℝ) : minmodThree (s / 2) s s = s / 2 := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [minmodThree_eq_neg (by linarith) hs hs, max_self, max_eq_left (by linarith)]
  · norm_num
  · rw [minmodThree_eq_pos (by linarith) hs hs, min_self, min_eq_left (by linarith)]

/-- **Affine troubled-cell exactness**: on any affine cell-average and boundary profile
`(uLeft = uBar - s / 2, uRight = uBar + s / 2, uBarPrev = uBar - s, uBarNext = uBar + s)`,
the cell is never flagged as troubled. -/
theorem not_isTroubledCell_of_affine (uBar s : ℝ) :
    ¬ IsTroubledCell (uBar - s / 2) (uBar + s / 2) (uBar - s) uBar (uBar + s) := by
  rw [isTroubledCell_iff, minmodRightDiffMod_apply, minmodLeftDiffMod_apply]
  have hr : uBar + s / 2 - uBar = s / 2 := by ring
  have hl : uBar - (uBar - s / 2) = s / 2 := by ring
  have hn : uBar + s - uBar = s := by ring
  have hp : uBar - (uBar - s) = s := by ring
  rw [hr, hl, hn, hp, minmodThree_half_self]
  push Not
  exact ⟨rfl, rfl⟩

private lemma sum_glRefWeights_mul_glRefNodes (k : ℕ) :
    ∑ q : Fin (k + 1), glRefWeights k q * glRefNodes k q = 0 := by
  have hdeg : (Polynomial.X : ℝ[X]).natDegree ≤ 2 * k + 1 := by
    rw [Polynomial.natDegree_X]; omega
  have hex := glRefQuadrature_exact k hdeg
  simp only [Polynomial.eval_X] at hex
  rw [hex]
  have hd : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ξ ξ := fun ξ _ ↦ by
    simpa using ((hasDerivAt_pow 2 ξ).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.intervalIntegrable (-1 / 2) (1 / 2))]
  norm_num

/-- **Nodal affine troubled-cell exactness**: for polynomial degree `k ≥ 1`, sampling any global
affine function `x ↦ α + β * x` at the Gauss–Legendre nodes of cell `j` and its uniform-mesh
neighbors produces a non-troubled cell. -/
theorem UniformMesh.troubledCell_affine_false {nx : ℕ} (m : UniformMesh nx) {k : ℕ}
    (hk : 1 ≤ k) (j : Fin nx) (α β : ℝ) :
    let u : Fin (k + 1) → ℝ := fun q ↦ α + β * m.cellNodes k j q
    let uBar : ℝ := m.cellAverage k u
    let uBarPrev : ℝ := α + β * (m.cellCenter j - m.meshWidth)
    let uBarNext : ℝ := α + β * (m.cellCenter j + m.meshWidth)
    ¬ IsTroubledCell (cellLeftTrace k u) (cellRightTrace k u) uBarPrev uBar uBarNext := by
  intro u uBar uBarPrev uBarNext
  let Q : ℝ[X] := Polynomial.C (α + β * m.cellCenter j) + Polynomial.C (β * m.meshWidth) * .X
  have hQdeg : Q.natDegree ≤ k := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C _).le.trans (Nat.zero_le k)
    · exact (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans (by simpa using hk)
  have hQeval : ∀ ξ : ℝ, Q.eval ξ = α + β * m.cellCenter j + β * m.meshWidth * ξ :=
    fun ξ ↦ by simp [Q]
  have hu_eq : u = fun q ↦ Q.eval (glRefNodes k q) := by
    ext q; simp only [u, m.cellNodes_eq_center_add, hQeval]; ring
  have htrace : ∀ ξ : ℝ, ∑ q : Fin (k + 1), u q * (refLagrangePoly k q).eval ξ = Q.eval ξ :=
    fun ξ ↦ by
      have hrec := Lagrange.nodalReconstruct_eval_poly (injective_glRefNodes k) hQdeg ξ
      rw [Lagrange.nodalReconstruct_apply] at hrec
      rw [← hrec, hu_eq]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [refLagrangePoly_apply, smul_eq_mul, mul_comm]
  have huLeft : cellLeftTrace k u = α + β * m.cellCenter j - (β * m.meshWidth) / 2 := by
    rw [cellLeftTrace_apply, htrace (-1 / 2), hQeval]; ring
  have huRight : cellRightTrace k u = α + β * m.cellCenter j + (β * m.meshWidth) / 2 := by
    rw [cellRightTrace_apply, htrace (1 / 2), hQeval]; ring
  have huBar : uBar = α + β * m.cellCenter j := by
    simp only [uBar, UniformMesh.cellAverage_apply, u, m.cellNodes_eq_center_add]
    have hlin : ∀ q : Fin (k + 1),
        glRefWeights k q * (α + β * (m.cellCenter j + m.meshWidth * glRefNodes k q)) =
          (α + β * m.cellCenter j) * glRefWeights k q +
            (β * m.meshWidth) * (glRefWeights k q * glRefNodes k q) := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, sum_glRefWeights,
      sum_glRefWeights_mul_glRefNodes, mul_one, mul_zero, add_zero]
  have hPrev : uBarPrev = (α + β * m.cellCenter j) - β * m.meshWidth := by
    simp only [uBarPrev]; ring
  have hNext : uBarNext = (α + β * m.cellCenter j) + β * m.meshWidth := by
    simp only [uBarNext]; ring
  rw [huLeft, huRight, huBar, hPrev, hNext]
  exact not_isTroubledCell_of_affine (α + β * m.cellCenter j) (β * m.meshWidth)

/-- Linear interpolant `(1 / 2 - ξ) * vLeft + (1 / 2 + ξ) * vRight` on the reference element
`[-1/2, 1/2]` matching boundary values `vLeft` at `-1/2` and `vRight` at `1/2`. -/
noncomputable def linearBoundaryInterp (vLeft vRight ξ : ℝ) : ℝ :=
  (1 / 2 - ξ) * vLeft + (1 / 2 + ξ) * vRight

theorem linearBoundaryInterp_def (vLeft vRight : ℝ) :
    linearBoundaryInterp vLeft vRight =
      fun ξ ↦ (1 / 2 - ξ) * vLeft + (1 / 2 + ξ) * vRight := by rfl

@[simp, grind =]
theorem linearBoundaryInterp_apply (vLeft vRight ξ : ℝ) :
    linearBoundaryInterp vLeft vRight ξ = (1 / 2 - ξ) * vLeft + (1 / 2 + ξ) * vRight := by rfl

/-- Left reference-endpoint evaluation `linearBoundaryInterp vLeft vRight (-1/2) = vLeft`. -/
theorem linearBoundaryInterp_left (vLeft vRight : ℝ) :
    linearBoundaryInterp vLeft vRight (-1 / 2) = vLeft := by
  rw [linearBoundaryInterp_apply]; ring

/-- Right reference-endpoint evaluation `linearBoundaryInterp vLeft vRight (1/2) = vRight`. -/
theorem linearBoundaryInterp_right (vLeft vRight : ℝ) :
    linearBoundaryInterp vLeft vRight (1 / 2) = vRight := by
  rw [linearBoundaryInterp_apply]; ring

/-- Gauss–Legendre cell average of `linearBoundaryInterp vLeft vRight` at the reference nodes
equals `(vLeft + vRight) / 2` for every polynomial degree `k`. -/
theorem UniformMesh.cellAverage_linearBoundaryInterp {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vLeft vRight : ℝ) :
    m.cellAverage k (fun q ↦ linearBoundaryInterp vLeft vRight (glRefNodes k q)) =
      (vLeft + vRight) / 2 := by
  rw [UniformMesh.cellAverage_apply]
  have hterm : ∀ q : Fin (k + 1),
      glRefWeights k q * linearBoundaryInterp vLeft vRight (glRefNodes k q) =
        ((vLeft + vRight) / 2) * glRefWeights k q +
          (vRight - vLeft) * (glRefWeights k q * glRefNodes k q) := fun q ↦ by
    rw [linearBoundaryInterp_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_glRefWeights,
    sum_glRefWeights_mul_glRefNodes, mul_one, mul_zero, add_zero]

/-- Post-processing minmod nodal reconstruction on a troubled cell: evaluates the linear
interpolant between the minmod-limited boundary values `uBar - dMod` and `uBar + dMod` at the
reference Gauss–Legendre nodes `glRefNodes k q`. -/
noncomputable def minmodLimiterNodal (k : ℕ) (uBarPrev uBarNext : ℝ)
    (u : Fin (k + 1) → ℝ) (q : Fin (k + 1)) : ℝ :=
  let uBar := ∑ s : Fin (k + 1), glRefWeights k s * u s
  let dMod := minmodThree ((cellRightTrace k u - cellLeftTrace k u) / 2)
    (uBarNext - uBar) (uBar - uBarPrev)
  linearBoundaryInterp (uBar - dMod) (uBar + dMod) (glRefNodes k q)

theorem minmodLimiterNodal_def (k : ℕ) (uBarPrev uBarNext : ℝ) (u : Fin (k + 1) → ℝ) :
    minmodLimiterNodal k uBarPrev uBarNext u = fun q ↦
      let uBar := ∑ s : Fin (k + 1), glRefWeights k s * u s
      let dMod := minmodThree ((cellRightTrace k u - cellLeftTrace k u) / 2)
        (uBarNext - uBar) (uBar - uBarPrev)
      linearBoundaryInterp (uBar - dMod) (uBar + dMod) (glRefNodes k q) := by rfl

@[simp, grind =]
theorem minmodLimiterNodal_apply (k : ℕ) (uBarPrev uBarNext : ℝ)
    (u : Fin (k + 1) → ℝ) (q : Fin (k + 1)) :
    minmodLimiterNodal k uBarPrev uBarNext u q =
      linearBoundaryInterp
        ((∑ s : Fin (k + 1), glRefWeights k s * u s) -
          minmodThree ((cellRightTrace k u - cellLeftTrace k u) / 2)
            (uBarNext - ∑ s : Fin (k + 1), glRefWeights k s * u s)
            ((∑ s : Fin (k + 1), glRefWeights k s * u s) - uBarPrev))
        ((∑ s : Fin (k + 1), glRefWeights k s * u s) +
          minmodThree ((cellRightTrace k u - cellLeftTrace k u) / 2)
            (uBarNext - ∑ s : Fin (k + 1), glRefWeights k s * u s)
            ((∑ s : Fin (k + 1), glRefWeights k s * u s) - uBarPrev))
        (glRefNodes k q) := by rfl

/-- **Cell-average conservation of `minmodLimiterNodal`**: replacing the nodal values `u` on cell
`I_j` with `minmodLimiterNodal k uBarPrev uBarNext u` preserves `m.cellAverage k` identically. -/
theorem UniformMesh.cellAverage_minmodLimiterNodal {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (uBarPrev uBarNext : ℝ) (u : Fin (k + 1) → ℝ) :
    m.cellAverage k (minmodLimiterNodal k uBarPrev uBarNext u) = m.cellAverage k u := by
  simp only [minmodLimiterNodal_def]
  rw [m.cellAverage_linearBoundaryInterp, UniformMesh.cellAverage_apply]
  ring

/-- Minmod-modified left boundary `uBar - minmodLeftDiffMod uLeft uBarPrev uBar uBarNext`. -/
noncomputable def minmodModifiedLeftBoundary (uLeft uBarPrev uBar uBarNext : ℝ) : ℝ :=
  uBar - minmodLeftDiffMod uLeft uBarPrev uBar uBarNext

theorem minmodModifiedLeftBoundary_def : minmodModifiedLeftBoundary = fun uL uP uB uN ↦
    uB - minmodLeftDiffMod uL uP uB uN := by rfl

@[simp, grind =] theorem minmodModifiedLeftBoundary_apply (uL uP uB uN : ℝ) :
    minmodModifiedLeftBoundary uL uP uB uN = uB - minmodLeftDiffMod uL uP uB uN := by rfl

/-- Minmod-modified right boundary `uBar + minmodRightDiffMod uRight uBarPrev uBar uBarNext`. -/
noncomputable def minmodModifiedRightBoundary (uRight uBarPrev uBar uBarNext : ℝ) : ℝ :=
  uBar + minmodRightDiffMod uRight uBarPrev uBar uBarNext

theorem minmodModifiedRightBoundary_def : minmodModifiedRightBoundary = fun uR uP uB uN ↦
    uB + minmodRightDiffMod uR uP uB uN := by rfl

@[simp, grind =] theorem minmodModifiedRightBoundary_apply (uR uP uB uN : ℝ) :
    minmodModifiedRightBoundary uR uP uB uN = uB + minmodRightDiffMod uR uP uB uN := by rfl

/-- For degree `1`, the boundary traces satisfy
`cellLeftTrace 1 u + cellRightTrace 1 u = 2 * m.cellAverage 1 u`. -/
theorem UniformMesh.cellLeftTrace_add_cellRightTrace_one {nx : ℕ} (m : UniformMesh nx)
    (u : Fin 2 → ℝ) : cellLeftTrace 1 u + cellRightTrace 1 u = 2 * m.cellAverage 1 u := by
  have hlag (q : Fin 2) : (refLagrangePoly 1 q).eval (-1 / 2) +
      (refLagrangePoly 1 q).eval (1 / 2) = 2 * glRefWeights 1 q := by
    have hev (ξ : ℝ) : (refLagrangePoly 1 q).eval ξ =
        (refLagrangePoly 1 q).coeff 0 + (refLagrangePoly 1 q).coeff 1 * ξ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_refLagrangePoly_le 1 q)),
        Finset.sum_range_succ, Finset.sum_range_one]; ring
    have hs : ∑ s : Fin 2, glRefWeights 1 s * (refLagrangePoly 1 q).eval (glRefNodes 1 s) =
        glRefWeights 1 q := by
      rw [Fin.sum_univ_two, refLagrangePoly_eval_node, refLagrangePoly_eval_node]
      fin_cases q <;> simp
    have hl (s : Fin 2) : glRefWeights 1 s * ((refLagrangePoly 1 q).coeff 0 +
        (refLagrangePoly 1 q).coeff 1 * glRefNodes 1 s) =
        (refLagrangePoly 1 q).coeff 0 * glRefWeights 1 s +
          (refLagrangePoly 1 q).coeff 1 * (glRefWeights 1 s * glRefNodes 1 s) := by ring
    simp_rw [hev, hl, Finset.sum_add_distrib, ← Finset.mul_sum, sum_glRefWeights,
      sum_glRefWeights_mul_glRefNodes, mul_one, mul_zero, add_zero] at hs
    rw [hev, hev, hs]; ring
  simp only [cellLeftTrace_apply, cellRightTrace_apply, UniformMesh.cellAverage_apply,
    ← Finset.sum_add_distrib, ← mul_add, hlag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `cellLeftTrace k u + cellRightTrace k u = 2 * m.cellAverage k u`, the left and right
minmod-modified differences coincide and `linearBoundaryInterp` between the modified boundary
values recovers `minmodLimiterNodal` while preserving `m.cellAverage k`. -/
theorem UniformMesh.minmodModified_eq_minmodLimiterNodal {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (uBarPrev uBarNext : ℝ) (u : Fin (k + 1) → ℝ)
    (hSym : cellLeftTrace k u + cellRightTrace k u = 2 * m.cellAverage k u) :
    let uBar := m.cellAverage k u
    let vL := minmodModifiedLeftBoundary (cellLeftTrace k u) uBarPrev uBar uBarNext
    let vR := minmodModifiedRightBoundary (cellRightTrace k u) uBarPrev uBar uBarNext
    minmodLeftDiffMod (cellLeftTrace k u) uBarPrev uBar uBarNext =
        minmodRightDiffMod (cellRightTrace k u) uBarPrev uBar uBarNext ∧
      (∀ q : Fin (k + 1),
        linearBoundaryInterp vL vR (glRefNodes k q) =
          minmodLimiterNodal k uBarPrev uBarNext u q) ∧
      m.cellAverage k (fun q ↦ linearBoundaryInterp vL vR (glRefNodes k q)) = uBar := by
  intro uBar vL vR
  have hl : uBar - cellLeftTrace k u = (cellRightTrace k u - cellLeftTrace k u) / 2 := by linarith
  have hr : cellRightTrace k u - uBar = (cellRightTrace k u - cellLeftTrace k u) / 2 := by linarith
  have hdiff : minmodLeftDiffMod (cellLeftTrace k u) uBarPrev uBar uBarNext =
      minmodRightDiffMod (cellRightTrace k u) uBarPrev uBar uBarNext := by
    rw [minmodLeftDiffMod_apply, minmodRightDiffMod_apply, hl, hr]
  refine ⟨hdiff, fun q ↦ ?_, ?_⟩
  · dsimp only [vL, vR]
    rw [minmodModifiedLeftBoundary_apply, minmodModifiedRightBoundary_apply, hdiff,
      minmodRightDiffMod_apply, hr, minmodLimiterNodal_apply]
    dsimp only [uBar]
    rw [UniformMesh.cellAverage_apply]
  · dsimp only [vL, vR, uBar]
    rw [m.cellAverage_linearBoundaryInterp, minmodModifiedLeftBoundary_apply,
      minmodModifiedRightBoundary_apply, hdiff]
    ring

/-- Unconditional degree-`1` specialization of
`UniformMesh.minmodModified_eq_minmodLimiterNodal`. -/
theorem UniformMesh.minmodModified_eq_minmodLimiterNodal_one {nx : ℕ} (m : UniformMesh nx)
    (uBarPrev uBarNext : ℝ) (u : Fin 2 → ℝ) :
    let uBar := m.cellAverage 1 u
    let vL := minmodModifiedLeftBoundary (cellLeftTrace 1 u) uBarPrev uBar uBarNext
    let vR := minmodModifiedRightBoundary (cellRightTrace 1 u) uBarPrev uBar uBarNext
    minmodLeftDiffMod (cellLeftTrace 1 u) uBarPrev uBar uBarNext =
        minmodRightDiffMod (cellRightTrace 1 u) uBarPrev uBar uBarNext ∧
      (∀ q : Fin 2,
        linearBoundaryInterp vL vR (glRefNodes 1 q) =
          minmodLimiterNodal 1 uBarPrev uBarNext u q) ∧
      m.cellAverage 1 (fun q ↦ linearBoundaryInterp vL vR (glRefNodes 1 q)) = uBar :=
  m.minmodModified_eq_minmodLimiterNodal 1 uBarPrev uBarNext u
    (m.cellLeftTrace_add_cellRightTrace_one u)

end MinmodAndTroubledCell

/-! ### 5. Non-Vacuity Witness (`N_v = 2`) -/

section Witness

/-- Concrete non-equilibrium `N_v = 2` velocity-grid witness verifying `lrdiMoments`, nontrivial
QCM Maxwellian correction (`M_QCM - C ≠ 0`), exact vanishing of discrete BGK collision moments,
`minmodThree`, `not_isTroubledCell_of_affine`, and `cellAverage_minmodLimiterNodal`. -/
theorem exists_qcm_moments_and_limiter_fin_two_witness :
    let vx : Fin 2 → ℝ := ![-1, 1]
    let vy : Fin 2 → ℝ := ![-1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 1 / 2]
    let nM : ℝ := (Real.pi / 2) * Real.exp 1
    let Mqcm : Matrix (Fin 2) (Fin 2) ℝ := qcmDiscreteMaxwellian vx vy nM 0 0 1
    lrdiMoments 1 vx vy (1 : Matrix (Fin 2) (Fin 2) ℝ) C (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        discreteMoments 1 vx vy C ∧
      discreteMoments 1 vx vy C = ![1, 0, 0, 1] ∧
      Mqcm - C ≠ 0 ∧
      IsQCMCorrected 1 vx vy (discreteMoments 1 vx vy C) nM 0 0 1 ∧
      discreteMoments 1 vx vy ((1 / (1 / 10 : ℝ)) • (Mqcm - C)) = 0 ∧
      minmodThree 1 2 3 = 1 ∧
      minmodThree (-1) (-2) (-3) = -1 ∧
      minmodThree 1 (-2) 3 = 0 ∧
      ¬ IsTroubledCell (2 - 1 / 2) (2 + 1 / 2) 1 2 3 ∧
      ndg2WitnessMesh.cellAverage 1 (minmodLimiterNodal 1 0 4 ![1, 3]) =
        ndg2WitnessMesh.cellAverage 1 ![1, 3] := by
  intro vx vy C nM Mqcm
  have hlrdi : lrdiMoments 1 vx vy (1 : Matrix (Fin 2) (Fin 2) ℝ) C
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = discreteMoments 1 vx vy C := by
    simpa using lrdiMoments_eq_discreteMoments 1 vx vy (1 : Matrix (Fin 2) (Fin 2) ℝ) C 1
  have hC_mom : discreteMoments 1 vx vy C = ![1, 0, 0, 1] := by
    refine fin4_ext ?_ ?_ ?_ ?_ <;>
      simp [gridDoubleIntegral_def, Fin.sum_univ_two, vx, vy, C] <;> norm_num
  have hMqcm_entry : ∀ i j : Fin 2, Mqcm i j = 1 / 4 := fun i j ↦ by
    have hvx_sq : (vx i - 0) ^ 2 = 1 := by fin_cases i <;> simp [vx]
    have hvy_sq : (vy j - 0) ^ 2 = 1 := by fin_cases j <;> simp [vy]
    simp only [Mqcm, nM, qcmDiscreteMaxwellian_apply, qcmNormalization_apply, qcmFactorX_apply,
      qcmFactorY_apply, hvx_sq, hvy_sq]
    rw [← Real.exp_add, show -(1 : ℝ) / (2 * 1) + -1 / (2 * (1 : ℝ)) = -1 by ring]
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.pi / 2 * Real.exp 1) / (2 * Real.pi * 1) * Real.exp (-1)
        = (Real.pi / (4 * Real.pi)) * (Real.exp 1 * Real.exp (-1)) := by ring
      _ = 1 / 4 := by rw [he1, mul_one]; field_simp [Real.pi_ne_zero]
  have hMqcm_ne_C : Mqcm - C ≠ 0 := by
    intro h0
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h0
    simp only [Matrix.sub_apply, Matrix.zero_apply, hMqcm_entry 0 0, C] at h00
    norm_num at h00
  have hMqcm_mom : discreteMoments 1 vx vy Mqcm = ![1, 0, 0, 1] := by
    refine fin4_ext ?_ ?_ ?_ ?_ <;>
      simp [gridDoubleIntegral_def, Fin.sum_univ_two, hMqcm_entry, vx, vy] <;> norm_num
  have hQCM : IsQCMCorrected 1 vx vy (discreteMoments 1 vx vy C) nM 0 0 1 := by
    rw [isQCMCorrected_iff, qcmResidual_def, hC_mom, hMqcm_mom, sub_self]
  refine ⟨hlrdi, hC_mom, hMqcm_ne_C, hQCM,
    discreteMoments_bgkCollision_eq_zero_of_isQCM (1 / 10) hQCM rfl, ?_, ?_, ?_, ?_,
    ndg2WitnessMesh.cellAverage_minmodLimiterNodal 1 0 4 ![1, 3]⟩
  · rw [minmodThree_eq_pos (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [minmodThree_eq_neg (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · exact minmodThree_eq_zero_of_not_sameSign (by norm_num) (by norm_num)
  · convert not_isTroubledCell_of_affine 2 1 using 2 <;> norm_num

end Witness

end Papers.arxiv_2508_16564
