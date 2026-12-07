/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongwook Kim, "Random Processes with
   Stationary Increments and Intrinsic Random Functions on the Real Line", arXiv:2501.15680,
   https://arxiv.org/abs/2501.15680, DOI: https://doi.org/10.1002/sta4.70128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2501_15680.Equivalence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Universal Kriging for Intrinsic Random Functions on the Real Line

This module formalizes the universal kriging prediction theory for intrinsic random functions of
order `d` (`IRF(d)`) on `ℝ` for Jongwook Kim, *Random Processes with Stationary Increments and
Intrinsic Random Functions on the Real Line* (`arXiv:2501.15680v2`, `arXiv:2501.15680`), proved
under standard Lean axioms:

1. **Prediction error signed measure, Vandermonde design matrix, and unbiasedness**: the prediction
   error signed measure `krigingMeasure obs t₀ η = ∑_{i=1}^n η_i δ_{t_i} - δ_{t_0}`, its compact
   support, deterministic and `L²(P)` pairing identities, the `n × d` Vandermonde design matrix
   `krigingDesignMatrix d obs = Matrix.rectVandermonde obs 1 d`, the target monomial vector
   `krigingTargetVec d t₀`, the exact allowability equivalence
   `IsAllowableMeasure d (krigingMeasure obs t₀ η) ↔ (krigingDesignMatrix d obs)ᵀ *ᵥ η = q`, and
   predictor unbiasedness under polynomial drift of degree strictly less than `d`.
2. **Stochastic noiseless, companion-stationary, and noisy mean-squared error identities**: the
   generalized covariance matrix `krigingCovMatrix φ obs`, cross-covariance vector
   `krigingCovVec φ obs t₀`, quadratic objective `krigingObjective σ φ obs t₀ η`, and constrained
   Lagrangian `krigingLagrangian d σ φ obs t₀ η ρ`, together with exact identities equating the
   stochastic noiseless `IRF(d)` prediction MSE, the companion weakly stationary process MSE, and
   the noisy observation prediction MSE to `krigingObjective`.
3. **Full column rank, positive definiteness, closed-form BLUE weights, and global optimality**:
   injectivity of `(krigingDesignMatrix d obs).mulVec` whenever at least `d` observation sites are
   distinct, positive definiteness and invertibility of `Ψ + σ² I` and of the Schur matrix
   `Qᵀ (Ψ + σ² I)⁻¹ Q` for `Ψ.PosSemidef` and `σ ≠ 0`, allowability and KKT stationarity of
   `krigingWeights` and `krigingMultiplier`, exact quadratic excess formulas for both the
   unconstrained Lagrangian and allowable predictors, and unique global BLUE optimality.
4. **Rank-one outer-product design discrepancy and Gaussian `IRF(2)` kriging witness**: universal
   singularity of `(paperOuterDesignMatrix t₀)ᵀ M (paperOuterDesignMatrix t₀)` for all `d ≥ 2`,
   `t₀ : ℝ`, and `M`, paired with a quadratic-mean continuous non-stationary `IRF(2)` Gaussian
   process with independent Gaussian observation noise demonstrating simultaneously the failure of
   `paperOuterDesignMatrix` and the unique stochastic MSE optimality of `krigingWeights`.

## Main declarations

* `Papers.arxiv_2501_15680.krigingMeasure`: prediction error signed measure
  `∑ i, η i • δ_{obs i} - δ_{t₀}`.
* `Papers.arxiv_2501_15680.krigingDesignMatrix`,
  `Papers.arxiv_2501_15680.krigingTargetVec`: `n × d` Vandermonde design matrix and target
  monomial vector.
* `Papers.arxiv_2501_15680.isAllowableMeasure_krigingMeasure_iff`: exact equivalence between
  `krigingMeasure obs t₀ η ∈ Λ_d` and `(krigingDesignMatrix d obs)ᵀ *ᵥ η = krigingTargetVec d t₀`.
* `Papers.arxiv_2501_15680.krigingCovMatrix`,
  `Papers.arxiv_2501_15680.krigingCovVec`,
  `Papers.arxiv_2501_15680.krigingObjective`,
  `Papers.arxiv_2501_15680.krigingLagrangian`: universal kriging covariance arrays, objective,
  and Lagrangian.
* `Papers.arxiv_2501_15680.mse_krigingPredictor_noiseless`,
  `Papers.arxiv_2501_15680.mse_krigingPredictor_companion_stationary`,
  `Papers.arxiv_2501_15680.mse_krigingPredictor_noisy`: stochastic noiseless, companion
  stationary, and noisy prediction MSE identities.
* `Papers.arxiv_2501_15680.mulVec_injective_krigingDesignMatrix`,
  `Papers.arxiv_2501_15680.posDef_krigingSystemMatrix`,
  `Papers.arxiv_2501_15680.posDef_krigingSchurMatrix`: full column rank and positive
  definiteness of the universal kriging linear systems.
* `Papers.arxiv_2501_15680.krigingWeights`,
  `Papers.arxiv_2501_15680.krigingMultiplier`: closed-form universal kriging BLUE weights and
  Lagrange multiplier.
* `Papers.arxiv_2501_15680.isAllowableMeasure_krigingWeights`,
  `Papers.arxiv_2501_15680.kkt_stationarity_krigingWeights`,
  `Papers.arxiv_2501_15680.krigingObjective_sub_krigingWeights`,
  `Papers.arxiv_2501_15680.krigingWeights_le_of_isAllowableMeasure`,
  `Papers.arxiv_2501_15680.krigingObjective_eq_krigingWeights_iff`: allowability, KKT
  stationarity, exact quadratic excess, and unique global BLUE optimality.
* `Papers.arxiv_2501_15680.paperOuterDesignMatrix`,
  `Papers.arxiv_2501_15680.det_paperOuterSchurMatrix_eq_zero`,
  `Papers.arxiv_2501_15680.exists_irf_two_universalKriging_witness`: rank-one outer-product
  singularity for `d ≥ 2` and compiling Gaussian `IRF(2)` kriging counterexample and BLUE witness.

## Source correspondence

* Section 4.2, lines 563–566 (`λ_{t_0} = ∑_{i=1}^n η_i δ_{t_i} - δ_{t_0} ∈ Λ_d` and noiseless
  prediction error): `krigingMeasure`, `signedIntegral_krigingMeasure`,
  `coeFn_processIntegral_krigingMeasure`, `isAllowableMeasure_krigingMeasure_iff`,
  `expect_krigingPredictor_eq_of_polynomial_mean`, `mse_krigingPredictor_noiseless`.
* Section 4.2, lines 568–574 (reduction to companion weakly stationary process `Y**`):
  `mse_krigingPredictor_companion_stationary`.
* Section 4.2, lines 575–579 (noisy observation objective and Lagrangian `M(η)`):
  `krigingCovMatrix`, `krigingCovVec`, `krigingObjective`, `krigingLagrangian`,
  `mse_krigingPredictor_noisy`.
* Section 4.2, line 581 (closed-form universal kriging predictor): `krigingWeights`,
  `krigingMultiplier`, `isAllowableMeasure_krigingWeights`, `kkt_stationarity_krigingWeights`,
  `krigingObjective_sub_krigingWeights`, `krigingWeights_le_of_isAllowableMeasure`,
  `mse_noisy_krigingWeights_le`.

## Formalization Notes

* **Design matrix definition `Q = q qᵀ` in Section 4.2 (line 578 of `arXiv:2501.15680v2`)**:
  Line 578 defines the constraint matrix in the Lagrangian `M(η)` (line 576) and predictor formula
  (line 581) as the outer product `Q = q qᵀ` (with `q = {1, t, t^2, ..., t^{d-1}}ᵀ` representing
  the target monomial vector at `t = t_0`). First, `η` has length `n`, `Ψ` is `n × n`, and `q` has
  length `d`, so the products `ηᵀ Q - qᵀ` and `Qᵀ (Ψ + σ² I)⁻¹ Q` require `Q` to have dimension
  `n × d`, whereas `q qᵀ` has dimension `d × d`. Second, even when `n = d`, for every order
  `d ≥ 2` the outer product `q qᵀ` has rank at most `1`, so `(q qᵀ)ᵀ M (q qᵀ)` has determinant
  zero (`det_paperOuterSchurMatrix_eq_zero`) and is non-invertible in line 581, while the equation
  `(q qᵀ)ᵀ η = q` imposes only a single scalar projection rather than the `d` moment constraints
  `∑_{i=1}^n η_i t_i^{k-1} = t_0^{k-1}` (`1 ≤ k ≤ d`) characterizing `λ_{t_0} ∈ Λ_d`. Replacing
  `Q` by the canonical `n × d` Vandermonde design matrix `krigingDesignMatrix d obs` with entries
  `Q_{i,k} = t_i^k` (`0 ≤ k < d`) restores exact equivalence with `λ_{t_0} ∈ Λ_d`
  (`isAllowableMeasure_krigingMeasure_iff`), positive definiteness and invertibility of
  `Qᵀ (Ψ + σ² I)⁻¹ Q` whenever at least `d` observation sites are distinct
  (`posDef_krigingSchurMatrix`), and unique global BLUE optimality of line 581
  (`krigingWeights_le_of_isAllowableMeasure`, `exists_irf_two_universalKriging_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15680

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

/-! ### 1. Prediction error signed measure, Vandermonde design matrix, and unbiasedness -/

section KrigingMeasureAndDesign

/-- The universal kriging prediction error signed measure
`∑ i : Fin n, η i • δ_{obs i} - δ_{t₀}` associated with observation sites `obs : Fin n → ℝ`,
unsampled target location `t₀ : ℝ`, and linear predictor weights `η : Fin n → ℝ`. -/
def krigingMeasure {n : ℕ} (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) : SignedMeasure ℝ :=
  discreteSignedMeasure Finset.univ η obs - VectorMeasure.dirac t₀ 1

theorem krigingMeasure_def {n : ℕ} (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) :
    krigingMeasure obs t₀ η =
      discreteSignedMeasure Finset.univ η obs - VectorMeasure.dirac t₀ 1 := by rfl

/-- Set-evaluation formula for `krigingMeasure`. -/
@[simp, grind =] theorem krigingMeasure_apply {n : ℕ} (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) (s : Set ℝ) :
    krigingMeasure obs t₀ η s =
      discreteSignedMeasure Finset.univ η obs s - VectorMeasure.dirac t₀ (1 : ℝ) s := by
  rw [krigingMeasure_def, _root_.sub_apply]

/-- Every kriging prediction error signed measure has compact support on `ℝ`. -/
@[simp] theorem hasCompactSupportSignedMeasure_krigingMeasure {n : ℕ} (obs : Fin n → ℝ)
    (t₀ : ℝ) (η : Fin n → ℝ) :
    HasCompactSupportSignedMeasure (krigingMeasure obs t₀ η) := by
  rw [krigingMeasure_def]
  exact (hasCompactSupportSignedMeasure_discreteSignedMeasure Finset.univ η obs).sub
    (hasCompactSupportSignedMeasure_dirac t₀ 1)

/-- Every Banach-valued function on `ℝ` is integrable against `krigingMeasure obs t₀ η`, without
any continuity or measurability assumption. -/
@[simp] theorem integrable_krigingMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) (f : ℝ → E) :
    (krigingMeasure obs t₀ η).Integrable f := by
  rw [krigingMeasure_def]
  exact (integrable_discreteSignedMeasure Finset.univ η obs f).sub_vectorMeasure
    (integrable_dirac t₀ 1 f)

/-- Integrating any Banach-valued function `f : ℝ → E` against `krigingMeasure obs t₀ η` evaluates
the prediction discrepancy `(∑ i, η i • f (obs i)) - f t₀`. -/
@[simp, grind =] theorem signedIntegral_krigingMeasure {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) (f : ℝ → E) :
    signedIntegral (krigingMeasure obs t₀ η) f = (∑ i : Fin n, η i • f (obs i)) - f t₀ := by
  rw [krigingMeasure_def,
    signedIntegral_sub_measure (integrable_discreteSignedMeasure Finset.univ η obs f)
      (integrable_dirac t₀ 1 f),
    signedIntegral_discreteSignedMeasure, signedIntegral_dirac, one_smul]

/-- Pairing a second-order process `X` with `krigingMeasure obs t₀ η` in `Lp ℝ 2 P` yields
`(∑ i, η i • processToL2 P X (obs i)) - processToL2 P X t₀`. -/
@[simp, grind =] theorem processIntegral_krigingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) (X : ℝ → Ω → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) :
    processIntegral P X (krigingMeasure obs t₀ η) =
      (∑ i : Fin n, η i • processToL2 P X (obs i)) - processToL2 P X t₀ := by
  rw [processIntegral_def, signedIntegral_krigingMeasure]

/-- Almost-everywhere evaluation of `processIntegral P X (krigingMeasure obs t₀ η)` as the
pointwise prediction error `(∑ i, η i * X (obs i) ω) - X t₀ ω` whenever all marginals of `X`
belong to `L²(P)`. -/
theorem coeFn_processIntegral_krigingMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P) {n : ℕ} (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) :
    ⇑(processIntegral P X (krigingMeasure obs t₀ η)) =ᵐ[P]
      fun ω ↦ (∑ i : Fin n, η i * X (obs i) ω) - X t₀ ω := by
  rw [krigingMeasure_def,
    processIntegral_sub_measure
      (integrable_discreteSignedMeasure Finset.univ η obs (processToL2 P X))
      (integrable_dirac t₀ 1 (processToL2 P X)),
    processIntegral_dirac, one_smul]
  filter_upwards [Lp.coeFn_sub
      (processIntegral P X (discreteSignedMeasure Finset.univ η obs))
      (processToL2 P X t₀),
    coeFn_processIntegral_discreteSignedMeasure hX Finset.univ η obs,
    coeFn_processToL2 (hX t₀)] with ω hsub hdisc ht₀
  rw [hsub, Pi.sub_apply, hdisc, ht₀]

/-- Expectation of `processIntegral P X (krigingMeasure obs t₀ η)` equals
`(∑ i, η i * P[X (obs i)]) - P[X t₀]`. -/
theorem integral_processIntegral_krigingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {n : ℕ} (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) :
    P[processIntegral P X (krigingMeasure obs t₀ η)] =
      (∑ i : Fin n, η i * P[X (obs i)]) - P[X t₀] := by
  rw [integral_processIntegral hX (integrable_krigingMeasure obs t₀ η (processToL2 P X)),
    signedIntegral_krigingMeasure]
  simp [smul_eq_mul]

/-- The `n × d` Vandermonde design matrix associated with observation locations `obs : Fin n → ℝ`
and polynomial drift order `d`, built on `Matrix.rectVandermonde obs 1 d` with `(i, k)` entry
`obs i ^ (k : ℕ)`. -/
def krigingDesignMatrix {n : ℕ} (d : ℕ) (obs : Fin n → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.rectVandermonde obs (fun _ ↦ 1) d

theorem krigingDesignMatrix_def {n : ℕ} (d : ℕ) (obs : Fin n → ℝ) :
    krigingDesignMatrix d obs = Matrix.rectVandermonde obs (fun _ ↦ 1) d := by rfl

/-- Entry `(i, k)` of `krigingDesignMatrix d obs` is the monomial power `obs i ^ (k : ℕ)`. -/
@[simp, grind =] theorem krigingDesignMatrix_apply {n : ℕ} (d : ℕ) (obs : Fin n → ℝ)
    (i : Fin n) (k : Fin d) :
    krigingDesignMatrix d obs i k = obs i ^ (k : ℕ) := by
  simp [krigingDesignMatrix_def, Matrix.rectVandermonde_apply]

/-- When `d = n`, `krigingDesignMatrix n obs` coincides with the square Vandermonde matrix
`Matrix.vandermonde obs`. -/
theorem krigingDesignMatrix_eq_vandermonde {n : ℕ} (obs : Fin n → ℝ) :
    krigingDesignMatrix n obs = Matrix.vandermonde obs := by
  ext i k; simp [Matrix.vandermonde_apply]

/-- Selecting `d` rows of `krigingDesignMatrix d obs` along `emb : Fin d → Fin n` yields the
square Vandermonde matrix `Matrix.vandermonde (obs ∘ emb)`. -/
theorem submatrix_krigingDesignMatrix {n d : ℕ} (obs : Fin n → ℝ) (emb : Fin d → Fin n) :
    (krigingDesignMatrix d obs).submatrix emb id = Matrix.vandermonde (obs ∘ emb) := by
  ext j k; simp [Matrix.submatrix_apply, Matrix.vandermonde_apply]

/-- The `d`-dimensional monomial evaluation vector `k ↦ t₀ ^ (k : ℕ)` at target location `t₀`. -/
def krigingTargetVec (d : ℕ) (t₀ : ℝ) : Fin d → ℝ :=
  fun k ↦ t₀ ^ (k : ℕ)

theorem krigingTargetVec_def (d : ℕ) (t₀ : ℝ) :
    krigingTargetVec d t₀ = fun (k : Fin d) ↦ t₀ ^ (k : ℕ) := by rfl

@[simp, grind =] theorem krigingTargetVec_apply (d : ℕ) (t₀ : ℝ) (k : Fin d) :
    krigingTargetVec d t₀ k = t₀ ^ (k : ℕ) := by rfl

/-- Exact linear-algebraic characterization of allowable kriging prediction measures:
`krigingMeasure obs t₀ η` belongs to `Λ_d` if and only if
`(krigingDesignMatrix d obs)ᵀ *ᵥ η = krigingTargetVec d t₀`. -/
theorem isAllowableMeasure_krigingMeasure_iff {n : ℕ} (d : ℕ) (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) :
    IsAllowableMeasure d (krigingMeasure obs t₀ η) ↔
      (krigingDesignMatrix d obs)ᵀ *ᵥ η = krigingTargetVec d t₀ := by
  rw [isAllowableMeasure_iff_monomial,
    and_iff_right (hasCompactSupportSignedMeasure_krigingMeasure obs t₀ η), funext_iff]
  simp only [signedIntegral_krigingMeasure, smul_eq_mul, sub_eq_zero,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, krigingDesignMatrix_apply,
    krigingTargetVec_apply]
  refine ⟨fun h k ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
  · simpa [mul_comm] using h (k : ℕ) k.isLt
  · simpa [mul_comm] using h ⟨ℓ, hℓ⟩

/-- For any positive order `1 ≤ d`, every allowable kriging weight vector `η` has unit sum
`∑ i, η i = 1`. -/
theorem sum_weights_eq_one_of_isAllowableMeasure {n d : ℕ} (hd : 1 ≤ d) {obs : Fin n → ℝ}
    {t₀ : ℝ} {η : Fin n → ℝ} (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) :
    ∑ i : Fin n, η i = 1 := by
  have h0 := congr_fun ((isAllowableMeasure_krigingMeasure_iff d obs t₀ η).mp hallow) ⟨0, hd⟩
  simpa [Matrix.mulVec, dotProduct] using h0

/-- Unbiasedness of the linear kriging predictor from zero expectation of the allowable pairing
`processIntegral P X (krigingMeasure obs t₀ η)`. -/
theorem expect_krigingPredictor_eq_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {n : ℕ} {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hmean : P[processIntegral P X (krigingMeasure obs t₀ η)] = 0) :
    P[fun ω ↦ ∑ i : Fin n, η i * X (obs i) ω] = P[X t₀] := by
  have hpred_mean :
      P[fun ω ↦ ∑ i : Fin n, η i * X (obs i) ω] = ∑ i : Fin n, η i * P[X (obs i)] := by
    rw [integral_finsetSum Finset.univ
      fun i _ ↦ ((hX (obs i)).const_mul (η i)).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (η i) (X (obs i))
  rw [integral_processIntegral_krigingMeasure hX] at hmean
  linarith

/-- Polynomial-drift unbiasedness of universal kriging: if `krigingMeasure obs t₀ η` is allowable
of order `d` and `t ↦ P[X t]` is given by a polynomial of degree strictly less than `d`, then
`P[processIntegral P X (krigingMeasure obs t₀ η)] = 0` and
`P[fun ω ↦ ∑ i, η i * X (obs i) ω] = P[X t₀]`. -/
theorem expect_krigingPredictor_eq_of_polynomial_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {n d : ℕ} {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η))
    {p : ℝ[X]} (hp_deg : p.degree < (d : WithBot ℕ)) (hp_mean : ∀ t : ℝ, P[X t] = p.eval t) :
    P[processIntegral P X (krigingMeasure obs t₀ η)] = 0 ∧
      P[fun ω ↦ ∑ i : Fin n, η i * X (obs i) ω] = P[X t₀] := by
  have hzero : P[processIntegral P X (krigingMeasure obs t₀ η)] = 0 := by
    rw [integral_processIntegral hX (integrable_krigingMeasure obs t₀ η (processToL2 P X)),
      (funext hp_mean : (fun t : ℝ ↦ P[X t]) = p.eval)]
    exact ((isAllowableMeasure_def d _).mp hallow).2 p hp_deg
  exact ⟨hzero, expect_krigingPredictor_eq_of_mean_zero hX hzero⟩

end KrigingMeasureAndDesign

/-! ### 2. Stochastic noiseless, companion-stationary, and noisy MSE identities -/

section KrigingMSEAndLagrangian

/-- The `n × n` generalized covariance matrix `Ψ_{i,j} = φ (obs i - obs j)` at observation
locations `obs : Fin n → ℝ`. -/
def krigingCovMatrix {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ (obs i - obs j)

theorem krigingCovMatrix_def {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ) :
    krigingCovMatrix φ obs = Matrix.of fun i j ↦ φ (obs i - obs j) := by rfl

@[simp, grind =] theorem krigingCovMatrix_apply {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ)
    (i j : Fin n) :
    krigingCovMatrix φ obs i j = φ (obs i - obs j) := by rfl

/-- When `φ` is even (`∀ h, φ (-h) = φ h`), `krigingCovMatrix φ obs` is symmetric. -/
theorem isSymm_krigingCovMatrix {n : ℕ} {φ : ℝ → ℝ} (hφ : ∀ h : ℝ, φ (-h) = φ h)
    (obs : Fin n → ℝ) :
    (krigingCovMatrix φ obs).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, krigingCovMatrix_apply]
  have hneg : obs j - obs i = -(obs i - obs j) := by ring
  rw [hneg, hφ]

/-- For any weakly stationary process `Y` on a probability space, the lag-covariance matrix
`krigingCovMatrix (fun h ↦ cov[Y h, Y 0; P]) obs` is positive semi-definite. -/
theorem IsWeaklyStationary.posSemidef_krigingCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} (hY : IsWeaklyStationary P Y)
    {n : ℕ} (obs : Fin n → ℝ) :
    (krigingCovMatrix (fun h ↦ cov[Y h, Y 0; P]) obs).PosSemidef := by
  let v : Fin n → Lp ℝ 2 P :=
    fun i ↦ (hY.memLp (obs i)).toLp (Y (obs i)) -
      (memLp_const (P[Y 0])).toLp (fun _ ↦ P[Y 0])
  have hgram : krigingCovMatrix (fun h ↦ cov[Y h, Y 0; P]) obs = Matrix.gram ℝ v := by
    ext i j
    rw [krigingCovMatrix_apply, ← hY.cov_eq_sub (obs i) (obs j), Matrix.gram_apply,
      L2.inner_def, ProbabilityTheory.covariance, hY.mean_eq_zero_at (obs i),
      hY.mean_eq_zero_at (obs j)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hY.memLp (obs i)).toLp (Y (obs i)))
        ((memLp_const (P[Y 0])).toLp (fun _ ↦ P[Y 0])),
      Lp.coeFn_sub ((hY.memLp (obs j)).toLp (Y (obs j)))
        ((memLp_const (P[Y 0])).toLp (fun _ ↦ P[Y 0])),
      (hY.memLp (obs i)).coeFn_toLp, (hY.memLp (obs j)).coeFn_toLp,
      (memLp_const (P[Y 0])).coeFn_toLp] with ω hi hj hYi hYj hc
    rw [RCLike.inner_apply, conj_trivial, hi, hj, Pi.sub_apply, Pi.sub_apply,
      hYi, hYj, hc]
    simp [mul_comm]
  rw [hgram, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_gram ℝ v, fun x ↦ ?_⟩
  have hsum :
      star x ⬝ᵥ (Matrix.gram ℝ v *ᵥ x) =
        ⟪∑ i : Fin n, x i • v i, ∑ j : Fin n, x j • v j⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.gram_apply,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (v j) (v i)]
    ring
  rw [hsum]
  exact real_inner_self_nonneg

/-- The `n`-dimensional cross-covariance vector `i ↦ φ (obs i - t₀)` between the observation sites
and the unsampled target site `t₀`. -/
def krigingCovVec {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) : Fin n → ℝ :=
  fun i ↦ φ (obs i - t₀)

theorem krigingCovVec_def {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    krigingCovVec φ obs t₀ = fun i ↦ φ (obs i - t₀) := by rfl

@[simp, grind =] theorem krigingCovVec_apply {n : ℕ} (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ)
    (i : Fin n) :
    krigingCovVec φ obs t₀ i = φ (obs i - t₀) := by rfl

/-- The universal kriging quadratic mean-squared error objective
`σ ^ 2 * (η ⬝ᵥ η) + η ⬝ᵥ (Ψ *ᵥ η) - 2 * (η ⬝ᵥ φ̃) + φ 0`. -/
def krigingObjective {n : ℕ} (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) : ℝ :=
  σ ^ 2 * dotProduct η η + dotProduct η (krigingCovMatrix φ obs *ᵥ η) -
    2 * dotProduct η (krigingCovVec φ obs t₀) + φ 0

theorem krigingObjective_def {n : ℕ} (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    krigingObjective σ φ obs t₀ = fun η ↦
      σ ^ 2 * dotProduct η η + dotProduct η (krigingCovMatrix φ obs *ᵥ η) -
        2 * dotProduct η (krigingCovVec φ obs t₀) + φ 0 := by rfl

@[grind =] theorem krigingObjective_apply {n : ℕ} (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ)
    (t₀ : ℝ) (η : Fin n → ℝ) :
    krigingObjective σ φ obs t₀ η =
      σ ^ 2 * dotProduct η η + dotProduct η (krigingCovMatrix φ obs *ᵥ η) -
        2 * dotProduct η (krigingCovVec φ obs t₀) + φ 0 := by rfl

/-- Rewriting `krigingObjective` in terms of the regularized system matrix `Ψ + σ ^ 2 • 1`. -/
theorem krigingObjective_eq_system_quad {n : ℕ} (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ)
    (t₀ : ℝ) (η : Fin n → ℝ) :
    krigingObjective σ φ obs t₀ η =
      dotProduct η ((krigingCovMatrix φ obs + σ ^ 2 • 1) *ᵥ η) -
        2 * dotProduct η (krigingCovVec φ obs t₀) + φ 0 := by
  rw [krigingObjective_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- The universal kriging Lagrangian
`krigingObjective σ φ obs t₀ η + 2 * (((krigingDesignMatrix d obs)ᵀ *ᵥ η - q) ⬝ᵥ ρ)`
incorporating the allowability constraint with multiplier `ρ : Fin d → ℝ`. -/
def krigingLagrangian {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ)
    (η : Fin n → ℝ) (ρ : Fin d → ℝ) : ℝ :=
  krigingObjective σ φ obs t₀ η +
    2 * dotProduct ((krigingDesignMatrix d obs)ᵀ *ᵥ η - krigingTargetVec d t₀) ρ

theorem krigingLagrangian_def {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ)
    (t₀ : ℝ) :
    krigingLagrangian d σ φ obs t₀ = fun η ρ ↦
      krigingObjective σ φ obs t₀ η +
        2 * dotProduct ((krigingDesignMatrix d obs)ᵀ *ᵥ η - krigingTargetVec d t₀) ρ := by rfl

@[grind =] theorem krigingLagrangian_apply {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ)
    (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) (ρ : Fin d → ℝ) :
    krigingLagrangian d σ φ obs t₀ η ρ =
      krigingObjective σ φ obs t₀ η +
        2 * dotProduct ((krigingDesignMatrix d obs)ᵀ *ᵥ η - krigingTargetVec d t₀) ρ := by rfl

/-- On any allowable kriging measure `krigingMeasure obs t₀ η ∈ Λ_d`, `krigingLagrangian` agrees
with `krigingObjective` for every multiplier `ρ`. -/
theorem krigingLagrangian_eq_objective_of_isAllowableMeasure {n d : ℕ} (σ : ℝ) (φ : ℝ → ℝ)
    {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) (ρ : Fin d → ℝ) :
    krigingLagrangian d σ φ obs t₀ η ρ = krigingObjective σ φ obs t₀ η := by
  rw [krigingLagrangian_apply, (isAllowableMeasure_krigingMeasure_iff d obs t₀ η).mp hallow,
    sub_self, zero_dotProduct, mul_zero, add_zero]

private lemma signedIntegral_krigingMeasure_kernel {n : ℕ} {φ : ℝ → ℝ}
    (hφ_even : ∀ h : ℝ, φ (-h) = φ h) (obs : Fin n → ℝ) (t₀ : ℝ) (η : Fin n → ℝ) :
    signedIntegral (krigingMeasure obs t₀ η)
        (fun y ↦ signedIntegral (krigingMeasure obs t₀ η) (fun x ↦ φ (x - y))) =
      krigingObjective 0 φ obs t₀ η := by
  rw [signedIntegral_krigingMeasure]
  simp only [signedIntegral_krigingMeasure, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    sub_self]
  have hflip :
      ∑ j : Fin n, η j * φ (t₀ - obs j) = ∑ j : Fin n, η j * φ (obs j - t₀) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : t₀ - obs j = -(obs j - t₀) := by ring
    rw [hneg, hφ_even]
  have hquad :
      (∑ j : Fin n, η j * ∑ i : Fin n, η i * φ (obs i - obs j)) =
        dotProduct η (krigingCovMatrix φ obs *ᵥ η) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, krigingCovMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, hflip, krigingObjective_apply]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
  have hlin : ∑ i : Fin n, η i * φ (obs i - t₀) = dotProduct η (krigingCovVec φ obs t₀) := rfl
  rw [hlin]
  ring

/-- **Noiseless universal kriging MSE identity**: if `φ` is an even intrinsic covariance function of
order `d` for `X`, `krigingMeasure obs t₀ η ∈ Λ_d`, and `P[X(λ_{t₀})] = 0`, then the mean-squared
prediction error `∫ ω, (∑ i, η i * X (obs i) ω - X t₀ ω) ^ 2 ∂P` equals
`krigingObjective 0 φ obs t₀ η`. -/
theorem mse_krigingPredictor_noiseless {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {n d : ℕ} {φ : ℝ → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (hφ : IsIntrinsicCovarianceFn P X d φ)
    (hφ_even : ∀ h : ℝ, φ (-h) = φ h) {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η))
    (hmean : P[processIntegral P X (krigingMeasure obs t₀ η)] = 0) :
    (∫ ω, (∑ i : Fin n, η i * X (obs i) ω - X t₀ ω) ^ 2 ∂P) =
      krigingObjective 0 φ obs t₀ η := by
  let Z := processIntegral P X (krigingMeasure obs t₀ η)
  have hZ_ae := coeFn_processIntegral_krigingMeasure hX obs t₀ η
  have hsq_eq :
      (∫ ω, (∑ i : Fin n, η i * X (obs i) ω - X t₀ ω) ^ 2 ∂P) = ∫ ω, Z ω * Z ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hZ_ae] with ω hω
    rw [hω, sq]
  have hcov := covariance_eq_sub (Lp.memLp Z) (Lp.memLp Z)
  change cov[Z, Z; P] = (∫ ω, Z ω * Z ω ∂P) - P[Z] * P[Z] at hcov
  have hmeanZ : P[Z] = 0 := hmean
  rw [hmeanZ, zero_mul, sub_zero] at hcov
  rw [hsq_eq, ← hcov, hφ.cov_eq hallow hallow, signedIntegral_krigingMeasure_kernel hφ_even]

/-- **Companion stationary process MSE reduction**: if `Y` is a zero-mean weakly stationary,
quadratic-mean continuous process whose pairing with `krigingMeasure obs t₀ η ∈ Λ_d` agrees with
that of `X` in `L²(P)` and `φ h = cov[Y h, Y 0; P]`, then the prediction MSE of `X` equals the
prediction MSE of `Y`, which in turn equals `krigingObjective 0 φ obs t₀ η`. -/
theorem mse_krigingPredictor_companion_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ → Ω → ℝ} {n d : ℕ} {φ : ℝ → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (hY_stat : IsWeaklyStationary P Y)
    (hY_cont : ContinuousInQM P Y) (hY_mean : ∀ t : ℝ, P[Y t] = 0)
    {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η))
    (hXY : processIntegral P X (krigingMeasure obs t₀ η) =
      processIntegral P Y (krigingMeasure obs t₀ η))
    (hφ : ∀ h : ℝ, φ h = cov[Y h, Y 0; P]) :
    (∫ ω, (∑ i : Fin n, η i * X (obs i) ω - X t₀ ω) ^ 2 ∂P) =
        (∫ ω, (∑ i : Fin n, η i * Y (obs i) ω - Y t₀ ω) ^ 2 ∂P) ∧
      (∫ ω, (∑ i : Fin n, η i * Y (obs i) ω - Y t₀ ω) ^ 2 ∂P) =
        krigingObjective 0 φ obs t₀ η := by
  have heq_mse :
      (∫ ω, (∑ i : Fin n, η i * X (obs i) ω - X t₀ ω) ^ 2 ∂P) =
        ∫ ω, (∑ i : Fin n, η i * Y (obs i) ω - Y t₀ ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    have hX_ae := coeFn_processIntegral_krigingMeasure hX obs t₀ η
    have hY_ae := coeFn_processIntegral_krigingMeasure hY_stat.memLp obs t₀ η
    rw [hXY] at hX_ae
    filter_upwards [hX_ae, hY_ae] with ω hωX hωY
    rw [← hωX, ← hωY]
  refine ⟨heq_mse, ?_⟩
  have hφ_eq : φ = fun h ↦ cov[Y h, Y 0; P] := funext hφ
  subst hφ_eq
  have hicfY : IsIntrinsicCovarianceFn P Y d (fun h ↦ cov[Y h, Y 0; P]) :=
    hY_stat.isIntrinsicCovarianceFn hY_cont d
  have hmeanY : P[processIntegral P Y (krigingMeasure obs t₀ η)] = 0 := by
    rw [integral_processIntegral_krigingMeasure hY_stat.memLp]
    simp [hY_mean]
  exact mse_krigingPredictor_noiseless hY_stat.memLp hicfY hY_stat.cov_neg hallow hmeanY

private lemma cov_finsetSum_left {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) (hg : MemLp g 2 P) :
    cov[fun ω ↦ ∑ i ∈ s, f i ω, g; P] = ∑ i ∈ s, cov[f i, g; P] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfa : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have hfs : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      memLp_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert has]
    rw [hfn, covariance_add_left hfa hfs hg,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert has]

private lemma cov_finsetSum_right {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {f : Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : MemLp f 2 P) (hg : ∀ i ∈ s, MemLp (g i) 2 P) :
    cov[f, fun ω ↦ ∑ i ∈ s, g i ω; P] = ∑ i ∈ s, cov[f, g i; P] := by
  rw [covariance_comm, cov_finsetSum_left s hg hf]
  exact Finset.sum_congr rfl fun i _ ↦ covariance_comm _ _

/-- **Noisy universal kriging MSE identity**: if observation noise `ε : Fin n → Ω → ℝ` has zero
mean, pairwise uncorrelated marginals of variance `σ ^ 2`, and zero cross-covariance with `X` at
all observed sites and at `t₀`, then the noisy prediction MSE
`∫ ω, (∑ i, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P` equals
`krigingObjective σ φ obs t₀ η`. -/
theorem mse_krigingPredictor_noisy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (hφ : IsIntrinsicCovarianceFn P X d φ)
    (hφ_even : ∀ h : ℝ, φ (-h) = φ h) {obs : Fin n → ℝ} {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η))
    (hmean : P[processIntegral P X (krigingMeasure obs t₀ η)] = 0)
    {ε : Fin n → Ω → ℝ} (hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 P)
    (hε_mean : ∀ i : Fin n, P[ε i] = 0)
    (hε_cov : ∀ i j : Fin n, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0)
    (hXε_obs : ∀ i j : Fin n, cov[X (obs j), ε i; P] = 0)
    (hXε_target : ∀ i : Fin n, cov[X t₀, ε i; P] = 0) :
    (∫ ω, (∑ i : Fin n, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) =
      krigingObjective σ φ obs t₀ η := by
  let eX : Ω → ℝ := fun ω ↦ (∑ i : Fin n, η i * X (obs i) ω) - X t₀ ω
  let eN : Ω → ℝ := fun ω ↦ ∑ i : Fin n, η i * ε i ω
  have hmX_sum : MemLp (fun ω ↦ ∑ i : Fin n, η i * X (obs i) ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hX (obs i)).const_mul (η i)
  have hmX : MemLp eX 2 P := hmX_sum.sub (hX t₀)
  have hmN : MemLp eN 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hε_memLp i).const_mul (η i)
  have hmean_eX : P[eX] = 0 := by
    have hcongr := integral_congr_ae (coeFn_processIntegral_krigingMeasure hX obs t₀ η)
    linarith
  have hmean_eN : P[eN] = 0 := by
    change (∫ ω, ∑ i : Fin n, η i * ε i ω ∂P) = 0
    rw [integral_finsetSum Finset.univ
      fun i _ ↦ ((hε_memLp i).const_mul (η i)).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hε_mean i, mul_zero]
  have hcov_cross : cov[eX, eN; P] = 0 := by
    rw [cov_finsetSum_right Finset.univ hmX (fun i _ ↦ (hε_memLp i).const_mul (η i))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change cov[(fun ω ↦ ∑ j : Fin n, η j * X (obs j) ω) - X t₀, η i • ε i; P] = 0
    rw [covariance_smul_right,
      covariance_sub_left hmX_sum (hX t₀) (hε_memLp i),
      cov_finsetSum_left Finset.univ (fun j _ ↦ (hX (obs j)).const_mul (η j)) (hε_memLp i),
      hXε_target i, sub_zero]
    have hsum0 : (∑ j : Fin n, cov[fun ω ↦ η j * X (obs j) ω, ε i; P]) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change cov[η j • X (obs j), ε i; P] = 0
      rw [covariance_smul_left, hXε_obs i j, mul_zero]
    rw [hsum0, mul_zero]
  have hcross_int : (∫ ω, eX ω * eN ω ∂P) = 0 := by
    have hc := covariance_eq_sub hmX hmN
    change cov[eX, eN; P] = (∫ ω, eX ω * eN ω ∂P) - P[eX] * P[eN] at hc
    rw [hcov_cross, hmean_eX, zero_mul, sub_zero] at hc
    exact hc.symm
  have hnoise_sq : (∫ ω, (eN ω) ^ 2 ∂P) = σ ^ 2 * dotProduct η η := by
    have hc := covariance_eq_sub hmN hmN
    change cov[eN, eN; P] = (∫ ω, eN ω * eN ω ∂P) - P[eN] * P[eN] at hc
    rw [hmean_eN, zero_mul, sub_zero] at hc
    have hsq_N : (∫ ω, (eN ω) ^ 2 ∂P) = ∫ ω, eN ω * eN ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ sq _)
    rw [hsq_N, ← hc,
      cov_finsetSum_left Finset.univ (fun i _ ↦ (hε_memLp i).const_mul (η i)) hmN]
    have hsum :
        (∑ i : Fin n, cov[fun ω ↦ η i * ε i ω, eN; P]) =
          ∑ i : Fin n, η i * η i * σ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cov_finsetSum_right Finset.univ ((hε_memLp i).const_mul (η i))
        (fun j _ ↦ (hε_memLp j).const_mul (η j))]
      have hterm (j : Fin n) :
          cov[fun ω ↦ η i * ε i ω, fun ω ↦ η j * ε j ω; P] =
            if i = j then η i * η j * σ ^ 2 else 0 := by
        change cov[η i • ε i, η j • ε j; P] = _
        rw [covariance_smul_left, covariance_smul_right, hε_cov i j]
        split_ifs <;> ring
      simp [hterm]
    rw [hsum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit_fn :
      (fun ω ↦ (∑ i : Fin n, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2) =
        fun ω ↦ ((eX ω) ^ 2 + 2 * (eX ω * eN ω)) + (eN ω) ^ 2 := by
    ext ω
    have hlin : (∑ i : Fin n, η i * (X (obs i) ω + ε i ω)) - X t₀ ω = eX ω + eN ω := by
      simp only [eX, eN, mul_add, Finset.sum_add_distrib]; ring
    rw [hlin]; ring
  have hi_X2 : Integrable (fun ω ↦ (eX ω) ^ 2) P := hmX.integrable_sq
  have hi_N2 : Integrable (fun ω ↦ (eN ω) ^ 2) P := hmN.integrable_sq
  have hi_XN2 : Integrable (fun ω ↦ 2 * (eX ω * eN ω)) P := (hmX.integrable_mul hmN).const_mul 2
  have hi_12 : Integrable (fun ω ↦ (eX ω) ^ 2 + 2 * (eX ω * eN ω)) P := hi_X2.add hi_XN2
  rw [hsplit_fn, integral_add hi_12 hi_N2, integral_add hi_X2 hi_XN2,
    integral_const_mul, hcross_int, mul_zero, add_zero,
    mse_krigingPredictor_noiseless hX hφ hφ_even hallow hmean, hnoise_sq,
    krigingObjective_apply, krigingObjective_apply]
  ring

end KrigingMSEAndLagrangian

/-! ### 3. Full rank, positive definiteness, closed-form BLUE weights, and global optimality -/

section ClosedFormBLUE

/-- Whenever `obs : Fin n → ℝ` admits at least `d` distinct observation locations
(`∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)`), `krigingDesignMatrix d obs` has full
column rank (`Function.Injective (krigingDesignMatrix d obs).mulVec`). -/
theorem mulVec_injective_krigingDesignMatrix {n d : ℕ} {obs : Fin n → ℝ}
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) :
    Function.Injective (krigingDesignMatrix d obs).mulVec := by
  rcases hobs with ⟨emb, hemb⟩
  intro u v huv
  have hdiff : (krigingDesignMatrix d obs) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hzero : u - v = 0 := by
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hemb fun j ↦ ?_
    have hj := congr_fun hdiff (emb j)
    simpa [Matrix.mulVec, dotProduct, krigingDesignMatrix_apply] using hj
  exact sub_eq_zero.mp hzero

/-- If `krigingCovMatrix φ obs` is positive semi-definite and `σ ≠ 0`, then the regularized system
matrix `krigingCovMatrix φ obs + σ ^ 2 • 1` is positive definite. -/
theorem posDef_krigingSystemMatrix {n : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0) :
    (krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hΨ.isHermitian.eq]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, star_trivial, smul_eq_mul]
    have h1 : 0 ≤ x ⬝ᵥ (krigingCovMatrix φ obs *ᵥ x) := by
      simpa using hΨ.dotProduct_mulVec_nonneg x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hx_dot : 0 < x ⬝ᵥ x :=
      lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
    exact add_pos_of_nonneg_of_pos h1 (mul_pos (sq_pos_of_ne_zero hσ) hx_dot)

/-- Under `(krigingCovMatrix φ obs).PosSemidef` and `σ ≠ 0`, the regularized system matrix
`krigingCovMatrix φ obs + σ ^ 2 • 1` is invertible (`IsUnit`). -/
theorem isUnit_krigingSystemMatrix {n : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0) :
    IsUnit (krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_krigingSystemMatrix hΨ hσ).isUnit

/-- Under `(krigingCovMatrix φ obs).PosSemidef`, `σ ≠ 0`, and at least `d` distinct observation
locations, the `d × d` Schur matrix
`(krigingDesignMatrix d obs)ᵀ * (krigingCovMatrix φ obs + σ ^ 2 • 1)⁻¹ * krigingDesignMatrix d obs`
is positive definite. -/
theorem posDef_krigingSchurMatrix {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) :
    ((krigingDesignMatrix d obs)ᵀ *
      (krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      krigingDesignMatrix d obs).PosDef := by
  have hAinv := (posDef_krigingSystemMatrix hΨ hσ).inv
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hAinv.conjTranspose_mul_mul_same (mulVec_injective_krigingDesignMatrix hobs)

/-- Under `(krigingCovMatrix φ obs).PosSemidef`, `σ ≠ 0`, and at least `d` distinct observation
locations, the universal kriging Schur matrix is invertible (`IsUnit`). -/
theorem isUnit_krigingSchurMatrix {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) :
    IsUnit ((krigingDesignMatrix d obs)ᵀ *
      (krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      krigingDesignMatrix d obs) :=
  (posDef_krigingSchurMatrix hΨ hσ hobs).isUnit

/-- Closed-form universal kriging BLUE weight vector
`A⁻¹ *ᵥ (φ̃ + Q *ᵥ (S⁻¹ *ᵥ (q - Qᵀ *ᵥ (A⁻¹ *ᵥ φ̃))))`, where `A = Ψ + σ ^ 2 • 1`,
`Q = krigingDesignMatrix d obs`, and `S = Qᵀ * A⁻¹ * Q`. -/
def krigingWeights {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    Fin n → ℝ :=
  let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
  let Q := krigingDesignMatrix d obs;
  let S := Qᵀ * A⁻¹ * Q;
  A⁻¹ *ᵥ (krigingCovVec φ obs t₀ +
    Q *ᵥ (S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀))))

theorem krigingWeights_def {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    krigingWeights d σ φ obs t₀ =
      (let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
       let Q := krigingDesignMatrix d obs;
       let S := Qᵀ * A⁻¹ * Q;
       A⁻¹ *ᵥ (krigingCovVec φ obs t₀ +
         Q *ᵥ (S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀))))) := by
  rfl

@[grind =] theorem krigingWeights_apply {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ)
    (obs : Fin n → ℝ) (t₀ : ℝ) (i : Fin n) :
    krigingWeights d σ φ obs t₀ i =
      (let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
       let Q := krigingDesignMatrix d obs;
       let S := Qᵀ * A⁻¹ * Q;
       A⁻¹ *ᵥ (krigingCovVec φ obs t₀ +
         Q *ᵥ (S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀))))) i := by
  rfl

/-- Closed-form Lagrange multiplier vector
`ρ* = - S⁻¹ *ᵥ (q - Qᵀ *ᵥ (A⁻¹ *ᵥ φ̃))` associated with the allowability constraint in universal
kriging. -/
def krigingMultiplier {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    Fin d → ℝ :=
  let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
  let Q := krigingDesignMatrix d obs;
  let S := Qᵀ * A⁻¹ * Q;
  -(S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀)))

theorem krigingMultiplier_def {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ) (obs : Fin n → ℝ) (t₀ : ℝ) :
    krigingMultiplier d σ φ obs t₀ =
      (let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
       let Q := krigingDesignMatrix d obs;
       let S := Qᵀ * A⁻¹ * Q;
       -(S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀)))) := by
  rfl

@[grind =] theorem krigingMultiplier_apply {n : ℕ} (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ)
    (obs : Fin n → ℝ) (t₀ : ℝ) (k : Fin d) :
    krigingMultiplier d σ φ obs t₀ k =
      (let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ);
       let Q := krigingDesignMatrix d obs;
       let S := Qᵀ * A⁻¹ * Q;
       -(S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀)))) k := by
  rfl

/-- Exact moment constraint satisfaction `(krigingDesignMatrix d obs)ᵀ *ᵥ η* = q` for
`krigingWeights`. -/
theorem transpose_krigingDesignMatrix_mulVec_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ}
    {obs : Fin n → ℝ} (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) (t₀ : ℝ) :
    (krigingDesignMatrix d obs)ᵀ *ᵥ krigingWeights d σ φ obs t₀ = krigingTargetVec d t₀ := by
  let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Q := krigingDesignMatrix d obs
  let S := Qᵀ * A⁻¹ * Q
  have hS_unit : IsUnit S := isUnit_krigingSchurMatrix hΨ hσ hobs
  have hSSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  rw [krigingWeights_def]
  change Qᵀ *ᵥ (A⁻¹ *ᵥ (krigingCovVec φ obs t₀ +
      Q *ᵥ (S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀))))) =
    krigingTargetVec d t₀
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec, add_sub_cancel]

/-- The closed-form `krigingWeights` define an allowable prediction error measure of order `d`. -/
theorem isAllowableMeasure_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) (t₀ : ℝ) :
    IsAllowableMeasure d (krigingMeasure obs t₀ (krigingWeights d σ φ obs t₀)) :=
  (isAllowableMeasure_krigingMeasure_iff d obs t₀ _).mpr
    (transpose_krigingDesignMatrix_mulVec_krigingWeights hΨ hσ hobs t₀)

/-- First-order KKT stationarity equation
`(Ψ + σ ^ 2 • 1) *ᵥ η* - φ̃ + Q *ᵥ ρ* = 0` satisfied by `krigingWeights` and
`krigingMultiplier`. -/
theorem kkt_stationarity_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0) (t₀ : ℝ) :
    (krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        krigingWeights d σ φ obs t₀ -
      krigingCovVec φ obs t₀ +
      krigingDesignMatrix d obs *ᵥ krigingMultiplier d σ φ obs t₀ = 0 := by
  let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Q := krigingDesignMatrix d obs
  let S := Qᵀ * A⁻¹ * Q
  have hA_unit : IsUnit A := isUnit_krigingSystemMatrix hΨ hσ
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  rw [krigingWeights_def, krigingMultiplier_def]
  change A *ᵥ (A⁻¹ *ᵥ (krigingCovVec φ obs t₀ +
      Q *ᵥ (S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀))))) -
    krigingCovVec φ obs t₀ +
    Q *ᵥ (-(S⁻¹ *ᵥ (krigingTargetVec d t₀ - Qᵀ *ᵥ (A⁻¹ *ᵥ krigingCovVec φ obs t₀)))) = 0
  rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, Matrix.mulVec_neg]
  abel

/-- Exact quadratic excess identity for `krigingLagrangian` at the optimal multiplier `ρ*`: for
every unconstrained vector `η : Fin n → ℝ`,
`L(η, ρ*) - L(η*, ρ*) = (η - η*) ⬝ᵥ ((Ψ + σ ^ 2 • 1) *ᵥ (η - η*))`. -/
theorem krigingLagrangian_sub_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) (t₀ : ℝ)
    (η : Fin n → ℝ) :
    krigingLagrangian d σ φ obs t₀ η (krigingMultiplier d σ φ obs t₀) -
        krigingLagrangian d σ φ obs t₀ (krigingWeights d σ φ obs t₀)
          (krigingMultiplier d σ φ obs t₀) =
      dotProduct (η - krigingWeights d σ φ obs t₀)
        ((krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (η - krigingWeights d σ φ obs t₀)) := by
  let A := krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Q := krigingDesignMatrix d obs
  let ηstar := krigingWeights d σ φ obs t₀
  let ρstar := krigingMultiplier d σ φ obs t₀
  let δ := η - ηstar
  have hAsymm : Aᵀ = A := by
    have hAherm := (posDef_krigingSystemMatrix hΨ hσ).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hAherm
  have hQηstar : Qᵀ *ᵥ ηstar = krigingTargetVec d t₀ :=
    transpose_krigingDesignMatrix_mulVec_krigingWeights hΨ hσ hobs t₀
  have hkkt := kkt_stationarity_krigingWeights (d := d) hΨ hσ t₀
  have hAη_eq : A *ᵥ ηstar - krigingCovVec φ obs t₀ = -(Q *ᵥ ρstar) := by
    change A *ᵥ ηstar - krigingCovVec φ obs t₀ + Q *ᵥ ρstar = 0 at hkkt
    exact eq_neg_of_add_eq_zero_left hkkt
  have hcross_symm : dotProduct ηstar (A *ᵥ δ) = dotProduct δ (A *ᵥ ηstar) := by
    have h := (Matrix.dotProduct_transpose_mulVec A δ ηstar).symm
    rwa [hAsymm] at h
  have hη_split : η = ηstar + δ := by simp [δ]
  have hquad_diff :
      dotProduct η (A *ᵥ η) - dotProduct ηstar (A *ᵥ ηstar) =
        dotProduct δ (A *ᵥ δ) + 2 * dotProduct δ (A *ᵥ ηstar) := by
    rw [hη_split, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross_symm]
    ring
  have hlin_diff :
      dotProduct η (krigingCovVec φ obs t₀) - dotProduct ηstar (krigingCovVec φ obs t₀) =
        dotProduct δ (krigingCovVec φ obs t₀) := by
    rw [← sub_dotProduct]
  have hlag_diff :
      dotProduct (Qᵀ *ᵥ η - krigingTargetVec d t₀) ρstar =
        dotProduct δ (Q *ᵥ ρstar) := by
    have hsubQ : Qᵀ *ᵥ η - krigingTargetVec d t₀ = Qᵀ *ᵥ δ := by
      rw [← hQηstar, ← Matrix.mulVec_sub]
    rw [hsubQ, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  have hdot_kkt :
      dotProduct δ (A *ᵥ ηstar) - dotProduct δ (krigingCovVec φ obs t₀) =
        -dotProduct δ (Q *ᵥ ρstar) := by
    rw [← dotProduct_sub, hAη_eq, dotProduct_neg]
  rw [krigingLagrangian_eq_objective_of_isAllowableMeasure σ φ
      (isAllowableMeasure_krigingWeights hΨ hσ hobs t₀) ρstar,
    krigingLagrangian_apply, krigingObjective_eq_system_quad, krigingObjective_eq_system_quad,
    hlag_diff]
  change (dotProduct η (A *ᵥ η) - 2 * dotProduct η (krigingCovVec φ obs t₀) + φ 0 +
      2 * dotProduct δ (Q *ᵥ ρstar)) -
    (dotProduct ηstar (A *ᵥ ηstar) - 2 * dotProduct ηstar (krigingCovVec φ obs t₀) + φ 0) =
    dotProduct δ (A *ᵥ δ)
  linarith [hquad_diff, hlin_diff, hdot_kkt]

/-- Lagrangian global minimum property at `(η*, ρ*)`: `L(η*, ρ*) = krigingObjective σ φ obs t₀ η*`
and `L(η*, ρ*) ≤ L(η, ρ*)` for every unconstrained vector `η : Fin n → ℝ`. -/
theorem krigingLagrangian_min_at_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) (t₀ : ℝ)
    (η : Fin n → ℝ) :
    krigingLagrangian d σ φ obs t₀ (krigingWeights d σ φ obs t₀)
        (krigingMultiplier d σ φ obs t₀) =
      krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀) ∧
    krigingLagrangian d σ φ obs t₀ (krigingWeights d σ φ obs t₀)
        (krigingMultiplier d σ φ obs t₀) ≤
      krigingLagrangian d σ φ obs t₀ η (krigingMultiplier d σ φ obs t₀) := by
  refine ⟨krigingLagrangian_eq_objective_of_isAllowableMeasure σ φ
    (isAllowableMeasure_krigingWeights hΨ hσ hobs t₀) _, ?_⟩
  have hexcess := krigingLagrangian_sub_krigingWeights hΨ hσ hobs t₀ η
  have hnonneg :
      0 ≤ dotProduct (η - krigingWeights d σ φ obs t₀)
        ((krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (η - krigingWeights d σ φ obs t₀)) := by
    simpa using (posDef_krigingSystemMatrix hΨ hσ).posSemidef.dotProduct_mulVec_nonneg
      (η - krigingWeights d σ φ obs t₀)
  linarith

/-- **Exact quadratic excess over allowable predictors**: for every weight vector `η : Fin n → ℝ`
defining an allowable prediction error measure `krigingMeasure obs t₀ η ∈ Λ_d`,
`krigingObjective σ φ obs t₀ η - krigingObjective σ φ obs t₀ η*` equals the positive-definite
quadratic form `(η - η*) ⬝ᵥ ((Ψ + σ ^ 2 • 1) *ᵥ (η - η*))`. -/
theorem krigingObjective_sub_krigingWeights {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) :
    krigingObjective σ φ obs t₀ η -
        krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀) =
      dotProduct (η - krigingWeights d σ φ obs t₀)
        ((krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (η - krigingWeights d σ φ obs t₀)) := by
  have hexcess := krigingLagrangian_sub_krigingWeights hΨ hσ hobs t₀ η
  rwa [krigingLagrangian_eq_objective_of_isAllowableMeasure σ φ hallow,
    krigingLagrangian_eq_objective_of_isAllowableMeasure σ φ
      (isAllowableMeasure_krigingWeights hΨ hσ hobs t₀)] at hexcess

/-- **Global BLUE optimality**: `krigingWeights d σ φ obs t₀` minimizes
`krigingObjective σ φ obs t₀` over all allowable weight vectors `η`. -/
theorem krigingWeights_le_of_isAllowableMeasure {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) :
    krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀) ≤
      krigingObjective σ φ obs t₀ η := by
  have hexcess := krigingObjective_sub_krigingWeights hΨ hσ hobs hallow
  have hnonneg :
      0 ≤ dotProduct (η - krigingWeights d σ φ obs t₀)
        ((krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (η - krigingWeights d σ φ obs t₀)) := by
    simpa using (posDef_krigingSystemMatrix hΨ hσ).posSemidef.dotProduct_mulVec_nonneg
      (η - krigingWeights d σ φ obs t₀)
  linarith

/-- **Strict global optimality**: any allowable weight vector `η ≠ krigingWeights d σ φ obs t₀`
has strictly larger `krigingObjective`. -/
theorem krigingWeights_lt_of_isAllowableMeasure_of_ne {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ}
    {obs : Fin n → ℝ} (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η))
    (hne : η ≠ krigingWeights d σ φ obs t₀) :
    krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀) <
      krigingObjective σ φ obs t₀ η := by
  have hexcess := krigingObjective_sub_krigingWeights hΨ hσ hobs hallow
  have hpos :
      0 < dotProduct (η - krigingWeights d σ φ obs t₀)
        ((krigingCovMatrix φ obs + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (η - krigingWeights d σ φ obs t₀)) := by
    simpa using (posDef_krigingSystemMatrix hΨ hσ).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- **Unique global BLUE optimality**: among allowable weight vectors `η`, equality
`krigingObjective σ φ obs t₀ η = krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀)`
holds if and only if `η = krigingWeights d σ φ obs t₀`. -/
theorem krigingObjective_eq_krigingWeights_iff {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ} {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) {t₀ : ℝ} {η : Fin n → ℝ}
    (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) :
    krigingObjective σ φ obs t₀ η =
        krigingObjective σ φ obs t₀ (krigingWeights d σ φ obs t₀) ↔
      η = krigingWeights d σ φ obs t₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (krigingWeights_lt_of_isAllowableMeasure_of_ne hΨ hσ hobs hallow hne).ne' heq

/-- **End-to-end stochastic noisy BLUE optimality**: under the noisy `IRF(d)` universal kriging
hypotheses with `(krigingCovMatrix φ obs).PosSemidef`, `σ ≠ 0`, and at least `d` distinct
observation sites, `η* = krigingWeights d σ φ obs t₀` defines an allowable measure and uniquely
minimizes the stochastic noisy MSE `∫ ω, (∑ i, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P`
over all allowable weight vectors `η`. -/
theorem mse_noisy_krigingWeights_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {n d : ℕ} {σ : ℝ} {φ : ℝ → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (hφ : IsIntrinsicCovarianceFn P X d φ)
    (hφ_even : ∀ h : ℝ, φ (-h) = φ h) {obs : Fin n → ℝ}
    (hΨ : (krigingCovMatrix φ obs).PosSemidef) (hσ : σ ≠ 0)
    (hobs : ∃ emb : Fin d ↪ Fin n, Function.Injective (obs ∘ emb)) {t₀ : ℝ}
    (hmean_zero : ∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ →
      P[processIntegral P X μ] = 0)
    {ε : Fin n → Ω → ℝ} (hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 P)
    (hε_mean : ∀ i : Fin n, P[ε i] = 0)
    (hε_cov : ∀ i j : Fin n, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0)
    (hXε_obs : ∀ i j : Fin n, cov[X (obs j), ε i; P] = 0)
    (hXε_target : ∀ i : Fin n, cov[X t₀, ε i; P] = 0)
    {η : Fin n → ℝ} (hallow : IsAllowableMeasure d (krigingMeasure obs t₀ η)) :
    (∫ ω, (∑ i : Fin n, krigingWeights d σ φ obs t₀ i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ≤
        (∫ ω, (∑ i : Fin n, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ∧
      ((∫ ω, (∑ i : Fin n, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) =
          (∫ ω, (∑ i : Fin n,
              krigingWeights d σ φ obs t₀ i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ↔
        η = krigingWeights d σ φ obs t₀) := by
  have hallow_star := isAllowableMeasure_krigingWeights hΨ hσ hobs t₀
  rw [mse_krigingPredictor_noisy hX hφ hφ_even hallow_star (hmean_zero hallow_star)
      hε_memLp hε_mean hε_cov hXε_obs hXε_target,
    mse_krigingPredictor_noisy hX hφ hφ_even hallow (hmean_zero hallow)
      hε_memLp hε_mean hε_cov hXε_obs hXε_target]
  exact ⟨krigingWeights_le_of_isAllowableMeasure hΨ hσ hobs hallow,
    krigingObjective_eq_krigingWeights_iff hΨ hσ hobs hallow⟩

end ClosedFormBLUE

/-! ### 4. Rank-one outer-product design discrepancy and Gaussian `IRF(2)` kriging witness -/

section OuterProductDiscrepancyAndWitness

/-- The rank-one `d × d` outer-product matrix `q qᵀ = Matrix.vecMulVec q q` formed from
`q = krigingTargetVec d t₀`. -/
def paperOuterDesignMatrix {d : ℕ} (t₀ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (krigingTargetVec d t₀) (krigingTargetVec d t₀)

theorem paperOuterDesignMatrix_def {d : ℕ} (t₀ : ℝ) :
    paperOuterDesignMatrix t₀ =
      Matrix.vecMulVec (krigingTargetVec d t₀) (krigingTargetVec d t₀) := by rfl

@[simp, grind =] theorem paperOuterDesignMatrix_apply {d : ℕ} (t₀ : ℝ) (i j : Fin d) :
    paperOuterDesignMatrix t₀ i j = t₀ ^ (i : ℕ) * t₀ ^ (j : ℕ) := by
  simp [paperOuterDesignMatrix_def, Matrix.vecMulVec_apply]

/-- For every order `d ≥ 2` and target site `t₀ : ℝ`, `paperOuterDesignMatrix t₀` has determinant
zero. -/
theorem det_paperOuterDesignMatrix_eq_zero {d : ℕ} (hd : 2 ≤ d) (t₀ : ℝ) :
    (paperOuterDesignMatrix (d := d) t₀).det = 0 := by
  have : Nontrivial (Fin d) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  exact Matrix.det_vecMulVec _ _

/-- For every order `d ≥ 2`, target site `t₀ : ℝ`, and arbitrary `d × d` matrix `M`, the matrix
`(paperOuterDesignMatrix t₀)ᵀ * M * paperOuterDesignMatrix t₀` has determinant zero. -/
theorem det_paperOuterSchurMatrix_eq_zero {d : ℕ} (hd : 2 ≤ d) (t₀ : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ((paperOuterDesignMatrix (d := d) t₀)ᵀ * M * paperOuterDesignMatrix (d := d) t₀).det = 0 := by
  rw [Matrix.det_mul, det_paperOuterDesignMatrix_eq_zero hd t₀, mul_zero]

/-- For every order `d ≥ 2`, target site `t₀ : ℝ`, and arbitrary `d × d` matrix `M`, the matrix
`(paperOuterDesignMatrix t₀)ᵀ * M * paperOuterDesignMatrix t₀` is non-invertible (`¬IsUnit`). -/
theorem not_isUnit_paperOuterSchurMatrix {d : ℕ} (hd : 2 ≤ d) (t₀ : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ¬IsUnit ((paperOuterDesignMatrix (d := d) t₀)ᵀ * M * paperOuterDesignMatrix (d := d) t₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_paperOuterSchurMatrix_eq_zero hd t₀ M]
  exact not_isUnit_zero

private abbrev KrigingWitnessSpace : Type := Fin 5 → ℝ

private def krigingWitnessMeasure : Measure KrigingWitnessSpace :=
  Measure.pi fun _ : Fin 5 ↦ gaussianReal 0 1

private instance : IsProbabilityMeasure krigingWitnessMeasure := by
  unfold krigingWitnessMeasure
  infer_instance

private lemma measurePreserving_krigingCoord (k : Fin 5) :
    MeasurePreserving (Function.eval k) krigingWitnessMeasure (gaussianReal 0 1) :=
  measurePreserving_eval (μ := fun _ : Fin 5 ↦ gaussianReal 0 1) k

private lemma memLp_krigingCoord (k : Fin 5) :
    MemLp (fun ω : KrigingWitnessSpace ↦ ω k) 2 krigingWitnessMeasure :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_krigingCoord k)

private lemma integral_krigingCoord (k : Fin 5) :
    (∫ ω, ω k ∂krigingWitnessMeasure) = 0 := by
  have hmp := measurePreserving_krigingCoord k
  have hint : (∫ ω, ω k ∂krigingWitnessMeasure) =
      ∫ x, x ∂krigingWitnessMeasure.map (Function.eval k) :=
    (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint, hmp.map_eq, integral_id_gaussianReal]

private lemma cov_krigingCoord (k₁ k₂ : Fin 5) :
    cov[fun ω : KrigingWitnessSpace ↦ ω k₁, fun ω ↦ ω k₂; krigingWitnessMeasure] =
      if k₁ = k₂ then 1 else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    have hmp := measurePreserving_krigingCoord k₁
    have hcov : cov[id, id; krigingWitnessMeasure.map (Function.eval k₁)] =
        cov[fun ω : KrigingWitnessSpace ↦ ω k₁, fun ω ↦ ω k₁; krigingWitnessMeasure] :=
      covariance_map measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
        hmp.measurable.aemeasurable
    rw [← hcov, hmp.map_eq, covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
    norm_num
  · simp only [hk, ↓reduceIte]
    have hind := iIndepFun_pi (μ := fun _ : Fin 5 ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact (hind.indepFun hk).covariance_eq_zero (memLp_krigingCoord k₁) (memLp_krigingCoord k₂)

private def krigingStationaryCompanion (t : ℝ) (ω : KrigingWitnessSpace) : ℝ :=
  Real.cos t * ω 0 + Real.sin t * ω 1

private def krigingIRFTwoProcess (t : ℝ) (ω : KrigingWitnessSpace) : ℝ :=
  krigingStationaryCompanion t ω + t * ω 2 + (1 + 2 * t)

private def krigingObsNoise (i : Fin 2) (ω : KrigingWitnessSpace) : ℝ :=
  ω ⟨i.1 + 3, by omega⟩

private lemma memLp_krigingStationaryCompanion (t : ℝ) :
    MemLp (krigingStationaryCompanion t) 2 krigingWitnessMeasure :=
  ((memLp_krigingCoord 0).const_mul (Real.cos t)).add
    ((memLp_krigingCoord 1).const_mul (Real.sin t))

private lemma memLp_krigingIRFTwoProcess (t : ℝ) :
    MemLp (krigingIRFTwoProcess t) 2 krigingWitnessMeasure :=
  ((memLp_krigingStationaryCompanion t).add ((memLp_krigingCoord 2).const_mul t)).add
    (memLp_const (1 + 2 * t))

private lemma continuousInQM_krigingStationaryCompanion :
    ContinuousInQM krigingWitnessMeasure krigingStationaryCompanion := by
  refine ⟨memLp_krigingStationaryCompanion, ?_⟩
  let e₀ : Lp ℝ 2 krigingWitnessMeasure := (memLp_krigingCoord 0).toLp (fun ω ↦ ω 0)
  let e₁ : Lp ℝ 2 krigingWitnessMeasure := (memLp_krigingCoord 1).toLp (fun ω ↦ ω 1)
  have heq : processToL2 krigingWitnessMeasure krigingStationaryCompanion =
      fun t : ℝ ↦ Real.cos t • e₀ + Real.sin t • e₁ := by
    ext1 t; rw [Lp.ext_iff]
    filter_upwards [coeFn_processToL2 (memLp_krigingStationaryCompanion t),
      Lp.coeFn_add (Real.cos t • e₀) (Real.sin t • e₁),
      Lp.coeFn_smul (Real.cos t) e₀, Lp.coeFn_smul (Real.sin t) e₁,
      (memLp_krigingCoord 0).coeFn_toLp, (memLp_krigingCoord 1).coeFn_toLp]
      with ω hY ha hs0 hs1 hf0 hf1
    rw [hY, ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hf0, hf1]; rfl
  rw [heq]; fun_prop

private lemma processToL2_krigingIRFTwoProcess :
    processToL2 krigingWitnessMeasure krigingIRFTwoProcess =
      fun t : ℝ ↦
        processToL2 krigingWitnessMeasure krigingStationaryCompanion t +
          (t • (memLp_krigingCoord 2).toLp (fun ω ↦ ω 2) +
            (1 + 2 * t) • (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)) := by
  let e₂ : Lp ℝ 2 krigingWitnessMeasure := (memLp_krigingCoord 2).toLp (fun ω ↦ ω 2)
  let c₁ : Lp ℝ 2 krigingWitnessMeasure := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  ext1 t; rw [Lp.ext_iff]
  filter_upwards [coeFn_processToL2 (memLp_krigingIRFTwoProcess t),
    Lp.coeFn_add (processToL2 krigingWitnessMeasure krigingStationaryCompanion t)
      (t • e₂ + (1 + 2 * t) • c₁),
    Lp.coeFn_add (t • e₂) ((1 + 2 * t) • c₁),
    coeFn_processToL2 (memLp_krigingStationaryCompanion t),
    Lp.coeFn_smul t e₂, Lp.coeFn_smul (1 + 2 * t) c₁,
    (memLp_krigingCoord 2).coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp]
    with ω hX ha1 ha2 hY hs2 hsc hf2 hfc
  rw [hX, ha1, Pi.add_apply, ha2, Pi.add_apply, hY, hs2, hsc,
    Pi.smul_apply, Pi.smul_apply, hf2, hfc]
  simp [krigingIRFTwoProcess, add_assoc]

private lemma continuousInQM_krigingIRFTwoProcess :
    ContinuousInQM krigingWitnessMeasure krigingIRFTwoProcess := by
  refine ⟨memLp_krigingIRFTwoProcess, ?_⟩
  rw [processToL2_krigingIRFTwoProcess]
  have := continuousInQM_krigingStationaryCompanion.2
  fun_prop

private lemma integral_krigingStationaryCompanion (t : ℝ) :
    (∫ ω, krigingStationaryCompanion t ω ∂krigingWitnessMeasure) = 0 := by
  unfold krigingStationaryCompanion
  rw [integral_add (((memLp_krigingCoord 0).const_mul (Real.cos t)).integrable one_le_two)
      (((memLp_krigingCoord 1).const_mul (Real.sin t)).integrable one_le_two),
    integral_const_mul, integral_const_mul, integral_krigingCoord 0, integral_krigingCoord 1]
  ring

private lemma cov_krigingStationaryCompanion (t s : ℝ) :
    cov[krigingStationaryCompanion t, krigingStationaryCompanion s; krigingWitnessMeasure] =
      Real.cos (t - s) := by
  have hm0 := memLp_krigingCoord 0
  have hm1 := memLp_krigingCoord 1
  change cov[(Real.cos t • fun ω : KrigingWitnessSpace ↦ ω 0) +
      (Real.sin t • fun ω : KrigingWitnessSpace ↦ ω 1),
    (Real.cos s • fun ω : KrigingWitnessSpace ↦ ω 0) +
      (Real.sin s • fun ω : KrigingWitnessSpace ↦ ω 1); krigingWitnessMeasure] =
    Real.cos (t - s)
  rw [covariance_add_left (hm0.const_smul _) (hm1.const_smul _)
      ((hm0.const_smul _).add (hm1.const_smul _)),
    covariance_add_right (hm0.const_smul _) (hm0.const_smul _) (hm1.const_smul _),
    covariance_add_right (hm1.const_smul _) (hm0.const_smul _) (hm1.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right, cov_krigingCoord, Real.cos_sub]
  norm_num; ring

private lemma isWeaklyStationary_krigingStationaryCompanion :
    IsWeaklyStationary krigingWitnessMeasure krigingStationaryCompanion where
  memLp := memLp_krigingStationaryCompanion
  mean_shift t h := by simp [integral_krigingStationaryCompanion]
  cov_shift t s h := by simp only [cov_krigingStationaryCompanion]; congr 1; ring

private lemma integral_krigingIRFTwoProcess (t : ℝ) :
    (∫ ω, krigingIRFTwoProcess t ω ∂krigingWitnessMeasure) = 1 + 2 * t := by
  have hi12 : Integrable (fun ω : KrigingWitnessSpace ↦
      krigingStationaryCompanion t ω + t * ω 2) krigingWitnessMeasure :=
    ((memLp_krigingStationaryCompanion t).integrable one_le_two).add
      (((memLp_krigingCoord 2).const_mul t).integrable one_le_two)
  change (∫ ω, (krigingStationaryCompanion t ω + t * ω 2) + (1 + 2 * t)
      ∂krigingWitnessMeasure) = 1 + 2 * t
  rw [integral_add hi12 (integrable_const (1 + 2 * t)),
    integral_add ((memLp_krigingStationaryCompanion t).integrable one_le_two)
      (((memLp_krigingCoord 2).const_mul t).integrable one_le_two),
    integral_krigingStationaryCompanion, integral_const_mul, integral_krigingCoord 2,
    integral_const, probReal_univ, one_smul]
  ring

private lemma not_isWeaklyStationary_krigingIRFTwoProcess :
    ¬IsWeaklyStationary krigingWitnessMeasure krigingIRFTwoProcess := by
  intro hstat
  have hm := hstat.mean_shift 0 1
  rw [zero_add, integral_krigingIRFTwoProcess 0, integral_krigingIRFTwoProcess 1] at hm
  norm_num at hm

private lemma processIntegral_krigingIRFTwoProcess_eq_companion {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure 2 μ) :
    processIntegral krigingWitnessMeasure krigingIRFTwoProcess μ =
      processIntegral krigingWitnessMeasure krigingStationaryCompanion μ := by
  let e₂ : Lp ℝ 2 krigingWitnessMeasure := (memLp_krigingCoord 2).toLp (fun ω ↦ ω 2)
  let c₁ : Lp ℝ 2 krigingWitnessMeasure := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hμ_cs := ((isAllowableMeasure_def 2 μ).mp hμ).1
  have hmono := (isAllowableMeasure_iff_monomial 2 μ).mp hμ
  have hint0 : signedIntegral μ (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by simpa using hmono.2 0 (by norm_num)
  have hint1 : signedIntegral μ (fun t : ℝ ↦ t) = 0 := by simpa using hmono.2 1 (by norm_num)
  have hsmul_vec (g : ℝ → ℝ) (hg : Continuous g) (v : Lp ℝ 2 krigingWitnessMeasure) :
      signedIntegral μ (fun t ↦ g t • v) = signedIntegral μ g • v := by
    let L : ℝ →L[ℝ] Lp ℝ 2 krigingWitnessMeasure :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
    simpa [L] using (clm_apply_signedIntegral L (hμ_cs.integrable_of_continuous hg)).symm
  have hi_t : μ.Integrable (fun t ↦ t • e₂) := hμ_cs.integrable_of_continuous (by fun_prop)
  have hi_lin : μ.Integrable (fun t ↦ (1 + 2 * t) • c₁) :=
    hμ_cs.integrable_of_continuous (by fun_prop)
  have hi_drift : μ.Integrable (fun t ↦ t • e₂ + (1 + 2 * t) • c₁) := hi_t.add hi_lin
  have hi_1 : μ.Integrable (fun _ : ℝ ↦ (1 : ℝ)) :=
    hμ_cs.integrable_of_continuous continuous_const
  have hi_2t : μ.Integrable (fun t : ℝ ↦ 2 * t) := hμ_cs.integrable_of_continuous (by fun_prop)
  have hdrift_int : signedIntegral μ (fun t : ℝ ↦ t • e₂ + (1 + 2 * t) • c₁) = 0 := by
    rw [signedIntegral_add hi_t hi_lin, hsmul_vec (fun t ↦ t) continuous_id e₂,
      hsmul_vec (fun t ↦ 1 + 2 * t) (by fun_prop) c₁]
    have h2t : signedIntegral μ (fun t : ℝ ↦ 2 * t) = 2 * signedIntegral μ (fun t ↦ t) :=
      signedIntegral_smul μ 2 (fun t ↦ t)
    have hlin0 : signedIntegral μ (fun t : ℝ ↦ 1 + 2 * t) = 0 := by
      rw [signedIntegral_add hi_1 hi_2t, h2t, hint0, hint1]; ring
    simp [hint1, hlin0]
  rw [processIntegral_def, processIntegral_def, processToL2_krigingIRFTwoProcess,
    signedIntegral_add
      (continuousInQM_krigingStationaryCompanion.integrable_of_isAllowableMeasure hμ) hi_drift,
    hdrift_int, add_zero]

private lemma isIRF_two_krigingIRFTwoProcess :
    IsIRF krigingWitnessMeasure krigingIRFTwoProcess 2 where
  memLp := memLp_krigingIRFTwoProcess
  integrable _ hμ := continuousInQM_krigingIRFTwoProcess.integrable_of_isAllowableMeasure hμ
  mean_shift μ hμ h := by
    rw [processIntegral_krigingIRFTwoProcess_eq_companion hμ,
      processIntegral_krigingIRFTwoProcess_eq_companion (hμ.shift h)]
    exact isWeaklyStationary_krigingStationaryCompanion.mean_processIntegral_shift
      continuousInQM_krigingStationaryCompanion hμ h
  cov_shift μ₁ μ₂ hμ₁ hμ₂ h := by
    rw [processIntegral_krigingIRFTwoProcess_eq_companion hμ₁,
      processIntegral_krigingIRFTwoProcess_eq_companion hμ₂,
      processIntegral_krigingIRFTwoProcess_eq_companion (hμ₁.shift h),
      processIntegral_krigingIRFTwoProcess_eq_companion (hμ₂.shift h)]
    exact isWeaklyStationary_krigingStationaryCompanion.cov_processIntegral_shift
      continuousInQM_krigingStationaryCompanion hμ₁ hμ₂ h

private lemma isIntrinsicCovarianceFn_krigingIRFTwoProcess :
    IsIntrinsicCovarianceFn krigingWitnessMeasure krigingIRFTwoProcess 2 Real.cos := by
  refine IsIntrinsicCovarianceFn.of_continuous Real.continuous_cos fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
  rw [processIntegral_krigingIRFTwoProcess_eq_companion hμ₁,
    processIntegral_krigingIRFTwoProcess_eq_companion hμ₂]
  have hicfY := isWeaklyStationary_krigingStationaryCompanion.isIntrinsicCovarianceFn
    continuousInQM_krigingStationaryCompanion 2
  simpa [cov_krigingStationaryCompanion] using hicfY.cov_eq hμ₁ hμ₂

private lemma memLp_krigingObsNoise (i : Fin 2) :
    MemLp (krigingObsNoise i) 2 krigingWitnessMeasure :=
  memLp_krigingCoord ⟨i.1 + 3, by omega⟩

private lemma integral_krigingObsNoise (i : Fin 2) :
    (∫ ω, krigingObsNoise i ω ∂krigingWitnessMeasure) = 0 :=
  integral_krigingCoord ⟨i.1 + 3, by omega⟩

private lemma cov_krigingObsNoise (i j : Fin 2) :
    cov[krigingObsNoise i, krigingObsNoise j; krigingWitnessMeasure] =
      if i = j then (1 : ℝ) ^ 2 else 0 := by
  unfold krigingObsNoise; rw [cov_krigingCoord]; fin_cases i <;> fin_cases j <;> simp

private lemma cov_krigingIRFTwoProcess_noise (t : ℝ) (i : Fin 2) :
    cov[krigingIRFTwoProcess t, krigingObsNoise i; krigingWitnessMeasure] = 0 := by
  let k : Fin 5 := ⟨i.1 + 3, by omega⟩
  have hk0 : (0 : Fin 5) ≠ k := by intro h; exact absurd (congrArg Fin.val h) (by simp [k])
  have hk1 : (1 : Fin 5) ≠ k := by intro h; exact absurd (congrArg Fin.val h) (by simp [k])
  have hk2 : (2 : Fin 5) ≠ k := by intro h; exact absurd (congrArg Fin.val h) (by simp [k])
  have hm0 := memLp_krigingCoord 0
  have hm1 := memLp_krigingCoord 1
  have hm2 := memLp_krigingCoord 2
  have hmk := memLp_krigingCoord k
  let randPart : KrigingWitnessSpace → ℝ :=
    ((Real.cos t • fun ω : KrigingWitnessSpace ↦ ω 0) +
      (Real.sin t • fun ω : KrigingWitnessSpace ↦ ω 1)) +
      (t • fun ω : KrigingWitnessSpace ↦ ω 2)
  have hsum_fn : krigingIRFTwoProcess t = fun ω ↦ randPart ω + (1 + 2 * t) := by
    ext ω; simp [krigingIRFTwoProcess, krigingStationaryCompanion, randPart, smul_eq_mul]
  change cov[krigingIRFTwoProcess t, fun ω ↦ ω k; krigingWitnessMeasure] = 0
  rw [hsum_fn,
    covariance_add_const_left
      ((((hm0.const_smul _).add (hm1.const_smul _)).add (hm2.const_smul _)).integrable one_le_two),
    covariance_add_left ((hm0.const_smul _).add (hm1.const_smul _)) (hm2.const_smul _) hmk,
    covariance_add_left (hm0.const_smul _) (hm1.const_smul _) hmk]
  simp [covariance_smul_left, cov_krigingCoord, hk0, hk1, hk2]

/-- **Simultaneous source-discrepancy counterexample and intended-domain `IRF(2)` Gaussian
universal kriging witness** at `n = d = 2`, `obs = ![0, 1]`, `t₀ = 2`, `σ = 1`, and `φ = Real.cos`:
there exist a probability space `(Ω, P)`, a quadratic-mean continuous non-stationary `IRF(2)`
Gaussian process `X : ℝ → Ω → ℝ` with companion zero-mean stationary process `Y` and intrinsic
covariance `Real.cos`, and independent unit-variance Gaussian observation noise `ε : Fin 2 → Ω → ℝ`
such that:
1. For `Q_bad = paperOuterDesignMatrix (d := 2) 2`, the matrix
   `Q_badᵀ * (Ψ + 1 ^ 2 • 1)⁻¹ * Q_bad` is non-invertible, and `η_bad = ![1, 0]` satisfies
   `Q_badᵀ *ᵥ η_bad = krigingTargetVec 2 2` yet fails `IsAllowableMeasure 2` and produces a biased
   predictor (`P[∑ i, η_bad i * (X (obs i) + ε i)] ≠ P[X 2]`).
2. Using `krigingDesignMatrix 2 ![0, 1]`, the Schur matrix is positive definite and
   `η* = krigingWeights 2 1 Real.cos ![0, 1] 2` is allowable, unbiased, and uniquely minimizes the
   stochastic noisy prediction MSE over all allowable predictors. -/
theorem exists_irf_two_universalKriging_witness :
    let obs : Fin 2 → ℝ := ![0, 1]
    let t₀ : ℝ := 2
    let σ : ℝ := 1
    let φ : ℝ → ℝ := Real.cos
    let A : Matrix (Fin 2) (Fin 2) ℝ := krigingCovMatrix φ obs + σ ^ 2 • 1
    let Q_bad : Matrix (Fin 2) (Fin 2) ℝ := paperOuterDesignMatrix (d := 2) t₀
    let η_bad : Fin 2 → ℝ := ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := krigingDesignMatrix 2 obs
    let ηstar : Fin 2 → ℝ := krigingWeights 2 σ φ obs t₀
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℝ → Ω → ℝ) (ε : Fin 2 → Ω → ℝ),
      ContinuousInQM P X ∧ IsIRF P X 2 ∧ ¬IsWeaklyStationary P X ∧
      IsIntrinsicCovarianceFn P X 2 φ ∧ IsWeaklyStationary P Y ∧ ContinuousInQM P Y ∧
      (∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure 2 μ →
        processIntegral P X μ = processIntegral P Y μ) ∧
      ¬IsUnit (Q_badᵀ * A⁻¹ * Q_bad) ∧
      Q_badᵀ *ᵥ η_bad = krigingTargetVec 2 t₀ ∧
      ¬IsAllowableMeasure 2 (krigingMeasure obs t₀ η_bad) ∧
      P[fun ω ↦ ∑ i : Fin 2, η_bad i * (X (obs i) ω + ε i ω)] ≠ P[X t₀] ∧
      (Qᵀ * A⁻¹ * Q).PosDef ∧
      IsAllowableMeasure 2 (krigingMeasure obs t₀ ηstar) ∧
      P[fun ω ↦ ∑ i : Fin 2, ηstar i * (X (obs i) ω + ε i ω)] = P[X t₀] ∧
      ∀ η : Fin 2 → ℝ, IsAllowableMeasure 2 (krigingMeasure obs t₀ η) →
        (∫ ω, (∑ i : Fin 2, ηstar i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ≤
          (∫ ω, (∑ i : Fin 2, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ∧
        ((∫ ω, (∑ i : Fin 2, η i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) =
            (∫ ω, (∑ i : Fin 2, ηstar i * (X (obs i) ω + ε i ω) - X t₀ ω) ^ 2 ∂P) ↔
          η = ηstar) := by
  intro obs t₀ σ φ A Q_bad η_bad Q ηstar
  have hΨ : (krigingCovMatrix φ obs).PosSemidef := by
    have hcov_eq : φ = fun h ↦
        cov[krigingStationaryCompanion h, krigingStationaryCompanion 0; krigingWitnessMeasure] := by
      ext h; simp [φ, cov_krigingStationaryCompanion]
    rw [hcov_eq]
    exact isWeaklyStationary_krigingStationaryCompanion.posSemidef_krigingCovMatrix obs
  have hobs : ∃ emb : Fin 2 ↪ Fin 2, Function.Injective (obs ∘ emb) := by
    refine ⟨Function.Embedding.refl (Fin 2), fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [obs] at hij ⊢
  have hσ : σ ≠ 0 := one_ne_zero
  have hmean_zero_allow :
      ∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure 2 μ →
        (∫ ω, (processIntegral krigingWitnessMeasure krigingIRFTwoProcess μ) ω
          ∂krigingWitnessMeasure) = 0 := by
    intro μ hμ
    rw [processIntegral_krigingIRFTwoProcess_eq_companion hμ,
      integral_processIntegral memLp_krigingStationaryCompanion
        (continuousInQM_krigingStationaryCompanion.integrable_of_isAllowableMeasure hμ)]
    simp [integral_krigingStationaryCompanion]
  refine ⟨KrigingWitnessSpace, inferInstance, krigingWitnessMeasure, inferInstance,
    krigingIRFTwoProcess, krigingStationaryCompanion, krigingObsNoise,
    continuousInQM_krigingIRFTwoProcess, isIRF_two_krigingIRFTwoProcess,
    not_isWeaklyStationary_krigingIRFTwoProcess, isIntrinsicCovarianceFn_krigingIRFTwoProcess,
    isWeaklyStationary_krigingStationaryCompanion, continuousInQM_krigingStationaryCompanion,
    fun _ hμ ↦ processIntegral_krigingIRFTwoProcess_eq_companion hμ,
    not_isUnit_paperOuterSchurMatrix (by norm_num) t₀ A⁻¹,
    ?_, ?_, ?_,
    posDef_krigingSchurMatrix hΨ hσ hobs, isAllowableMeasure_krigingWeights hΨ hσ hobs t₀,
    ?_, ?_⟩
  · ext k; fin_cases k <;> simp [Q_bad, η_bad, t₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [isAllowableMeasure_krigingMeasure_iff]; intro hgood
    have h1 := congr_fun hgood 1
    simp [obs, t₀, η_bad, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  · have hsum_bad :
        (fun ω : KrigingWitnessSpace ↦
            ∑ i : Fin 2, η_bad i * (krigingIRFTwoProcess (obs i) ω + krigingObsNoise i ω)) =
          fun ω ↦ krigingIRFTwoProcess 0 ω + krigingObsNoise 0 ω := by
      ext ω; simp [Fin.sum_univ_two, η_bad, obs]
    rw [hsum_bad,
      integral_add ((memLp_krigingIRFTwoProcess 0).integrable one_le_two)
        ((memLp_krigingObsNoise 0).integrable one_le_two),
      integral_krigingIRFTwoProcess 0, integral_krigingObsNoise 0,
      integral_krigingIRFTwoProcess 2]
    norm_num
  · have hallow_star := isAllowableMeasure_krigingWeights hΨ hσ hobs t₀
    have hi_p1 : Integrable (fun ω ↦ ∑ i : Fin 2, ηstar i * krigingIRFTwoProcess (obs i) ω)
        krigingWitnessMeasure :=
      integrable_finsetSum Finset.univ fun i _ ↦
        ((memLp_krigingIRFTwoProcess (obs i)).const_mul (ηstar i)).integrable one_le_two
    have hi_p2 : Integrable (fun ω ↦ ∑ i : Fin 2, ηstar i * krigingObsNoise i ω)
        krigingWitnessMeasure :=
      integrable_finsetSum Finset.univ fun i _ ↦
        ((memLp_krigingObsNoise i).const_mul (ηstar i)).integrable one_le_two
    have hsplit :
        (fun ω : KrigingWitnessSpace ↦
            ∑ i : Fin 2, ηstar i * (krigingIRFTwoProcess (obs i) ω + krigingObsNoise i ω)) =
          fun ω ↦ (∑ i : Fin 2, ηstar i * krigingIRFTwoProcess (obs i) ω) +
            (∑ i : Fin 2, ηstar i * krigingObsNoise i ω) := by
      ext ω; simp only [mul_add, Finset.sum_add_distrib]
    have hpred_noisy :
        (∫ ω, ∑ i : Fin 2, ηstar i * (krigingIRFTwoProcess (obs i) ω + krigingObsNoise i ω)
            ∂krigingWitnessMeasure) =
          ∫ ω, ∑ i : Fin 2, ηstar i * krigingIRFTwoProcess (obs i) ω
            ∂krigingWitnessMeasure := by
      rw [hsplit, integral_add hi_p1 hi_p2]
      have hnoise0 :
          (∫ ω, ∑ i : Fin 2, ηstar i * krigingObsNoise i ω ∂krigingWitnessMeasure) = 0 := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          ((memLp_krigingObsNoise i).const_mul (ηstar i)).integrable one_le_two]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [integral_const_mul, integral_krigingObsNoise i, mul_zero]
      rw [hnoise0, add_zero]
    rw [hpred_noisy]
    exact expect_krigingPredictor_eq_of_mean_zero memLp_krigingIRFTwoProcess
      (hmean_zero_allow hallow_star)
  · intro η hallow
    exact mse_noisy_krigingWeights_le memLp_krigingIRFTwoProcess
      isIntrinsicCovarianceFn_krigingIRFTwoProcess Real.cos_neg hΨ hσ hobs hmean_zero_allow
      memLp_krigingObsNoise integral_krigingObsNoise cov_krigingObsNoise
      (fun i j ↦ cov_krigingIRFTwoProcess_noise (obs j) i)
      (fun i ↦ cov_krigingIRFTwoProcess_noise t₀ i) hallow

/-- Non-singleton allowable subspace witness at `n = 3, d = 2`, `obs = ![0, 1, 3]`, `t₀ = 2`:
there exist two distinct allowable predictor weight vectors `η₁ ≠ η₂` (`![-1, 2, 0]` and
`![1, -1, 1]`), so `krigingWeights` achieves strictly smaller objective than at least one
allowable predictor whenever `(krigingCovMatrix φ ![0, 1, 3]).PosSemidef` and `σ ≠ 0`. -/
theorem exists_strict_suboptimal_allowable_krigingPredictor {σ : ℝ} {φ : ℝ → ℝ}
    (hΨ : (krigingCovMatrix φ ![0, 1, 3]).PosSemidef) (hσ : σ ≠ 0) :
    ∃ η : Fin 3 → ℝ,
      IsAllowableMeasure 2 (krigingMeasure ![0, 1, 3] 2 η) ∧
      krigingObjective σ φ ![0, 1, 3] 2 (krigingWeights 2 σ φ ![0, 1, 3] 2) <
        krigingObjective σ φ ![0, 1, 3] 2 η := by
  let obs : Fin 3 → ℝ := ![0, 1, 3]
  let η₁ : Fin 3 → ℝ := ![-1, 2, 0]
  let η₂ : Fin 3 → ℝ := ![1, -1, 1]
  have hobs : ∃ emb : Fin 2 ↪ Fin 3, Function.Injective (obs ∘ emb) := by
    refine ⟨Fin.castLEEmb (by decide : 2 ≤ 3), fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [obs] at hij ⊢
  have hallow₁ : IsAllowableMeasure 2 (krigingMeasure obs 2 η₁) := by
    rw [isAllowableMeasure_krigingMeasure_iff]; ext k
    fin_cases k <;> simp [obs, η₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hallow₂ : IsAllowableMeasure 2 (krigingMeasure obs 2 η₂) := by
    rw [isAllowableMeasure_krigingMeasure_iff]; ext k
    fin_cases k <;> simp [obs, η₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hne₁₂ : η₁ ≠ η₂ := fun h ↦ by have h0 := congr_fun h 0; norm_num [η₁, η₂] at h0
  by_cases h1 : η₁ = krigingWeights 2 σ φ obs 2
  · exact ⟨η₂, hallow₂, krigingWeights_lt_of_isAllowableMeasure_of_ne hΨ hσ hobs hallow₂
      fun h2 ↦ hne₁₂ (h1.trans h2.symm)⟩
  · exact ⟨η₁, hallow₁, krigingWeights_lt_of_isAllowableMeasure_of_ne hΨ hσ hobs hallow₁ h1⟩

end OuterProductDiscrepancyAndWitness

end Papers.arxiv_2501_15680

end
