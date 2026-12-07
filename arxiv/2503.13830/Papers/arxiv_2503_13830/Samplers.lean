module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, "Hierarchical Gaussian Random
   Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential
   Equation and The Karhunen-Loève Decomposition", arXiv:2503.13830 (v1),
   https://arxiv.org/abs/2503.13830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Single-Level Karhunen–Loève and SPDE Gaussian Random Field Samplers

This module formalizes Section 2 of Sohail Reddy's paper (`formulation.tex`, lines 1–125):

* Covariance square-root sampling $\theta = \mathcal{C}^{1/2}\xi$ (Eq. (1)),
* Continuous infinite-series (`tsum` over `ℕ`) and finite-truncated Karhunen–Loève (KL)
  expansions (`mercerKernelInf`, `klContinuousSampleInf`, `mercerKernel`, `klContinuousSample`,
  `spectralCovMatrix`, `klDiscreteSample`) and their mean/covariance identities (Eqs. (2)–(8)),
* The SPDE normalizing constant $g$ (Eq. (10)), Matérn covariance kernel $\mathcal{C}_M$
  (Eq. (11)), and its exact $\nu = 1/2$ specialization to the decaying exponential kernel
  $\sigma^2 \exp(-\kappa\|x - y\|)$ (together with counterexamples documenting the sign
  discrepancy in Eq. (12)),
* The discrete finite-element SPDE sampler
  $\theta_h = -g \mathcal{A}_h^{-1}\mathcal{M}_h^{1/2}\xi_h$ (Eq. (16))
  and its covariance equivalence to the discrete KL sampler both for $\mathcal{M}_h = I$ and for
  general invertible symmetric mass matrices $\mathcal{M}_h$.

## Main declarations

* `Papers.arxiv_2503_13830.hasLaw_stdCovSample`: distributional law of $\mathcal{C}^{1/2}\xi$.
* `Papers.arxiv_2503_13830.integral_mercerKernelInf_mul_eigenfun`,
  `Papers.arxiv_2503_13830.klCoeff_mean`, `Papers.arxiv_2503_13830.klCoeff_cov`, and
  `Papers.arxiv_2503_13830.klContinuousSampleInf_covariance`: infinite-series continuous
  Mercer and Karhunen–Loève identities (Eqs. (2)–(6)), together with truncated finite-sum
  counterparts (`integral_mercerKernel_mul_eigenfun`, `klContinuousSample_covariance`).
* `Papers.arxiv_2503_13830.hasLaw_klDiscreteSample`: Gaussian law of the discrete KL expansion.
* `Papers.arxiv_2503_13830.maternCov_half`: exact reduction of the Matérn covariance kernel at
  $\nu = 1/2$ to $\sigma^2 \exp(-\kappa \|x - y\|)$.
* `Papers.arxiv_2503_13830.hasLaw_spdeDiscreteSample`, `Papers.arxiv_2503_13830.spde_kl_cov_eq`,
  `Papers.arxiv_2503_13830.spde_kl_cov_eq_of_mass_orthonormal`, and
  `Papers.arxiv_2503_13830.spde_kl_cov_eq_of_simultaneous`: Gaussian law of the discrete SPDE
  sampler and covariance equivalence with the discrete KL sampler.

## Source correspondence

* `formulation.tex`, Section 2 (lines 4–9): Eq. (1).
* `formulation.tex`, Section 2.1 (lines 14–63): Eqs. (2)–(8).
* `formulation.tex`, Section 2.2 (lines 68–125): Eqs. (9)–(16), Problem 1.

## Formalization Notes

* `formulation.tex`, Eq. (12) (line 84): states $\mathcal{C}_E(x,y) \propto \sigma^2
  \exp(\kappa \|x - y\|)$ with a positive exponent; evaluating Eq. (11) at $\nu = 1/2$
  yields $\sigma^2 \exp(-\kappa \|x - y\|)$ (`maternCov_half`), and the positive-sign expression
  fails positive semidefiniteness (`expCov_positive_sign_not_posSemidef`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

private lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

section StdSampling

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Sampling a centered Gaussian random vector via a square-root factor $\mathcal{C}^{1/2}$:
$\theta = \mathcal{C}^{1/2}\xi$. -/
def stdCovSample (C_sqrt : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  C_sqrt.toEuclideanLin ξ

/-- If $\xi \sim \mathcal{N}(0, I)$ and $\mathcal{C}^{1/2} (\mathcal{C}^{1/2})^T = \mathcal{C}$,
then $\mathcal{C}^{1/2} \xi \sim \mathcal{N}(0, \mathcal{C})$. -/
theorem hasLaw_stdCovSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C_sqrt C : Matrix ι ι ℝ} (hξ : HasLaw ξ (multivariateGaussian 0 1) P)
    (hfac : C_sqrt * C_sqrtᵀ = C) :
    HasLaw (fun ω ↦ stdCovSample C_sqrt (ξ ω)) (multivariateGaussian 0 C) P where
  aemeasurable :=
    C_sqrt.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable hξ.aemeasurable
  map_eq := by
    have hcomp : (fun ω ↦ stdCovSample C_sqrt (ξ ω)) =
        (⇑C_sqrt.toEuclideanLin.toContinuousLinearMap) ∘ ξ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      C_sqrt.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hξ.aemeasurable,
      hξ.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one C_sqrt 0
    simpa only [map_zero, add_zero, Matrix.mul_one, hfac,
      LinearMap.coe_toContinuousLinearMap'] using haff

/-- Specializing `hasLaw_stdCovSample` to the continuous-functional-calculus square root
`CFC.sqrt C` of a positive-semidefinite covariance matrix `C`. -/
theorem hasLaw_cfcSqrt_sample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hξ : HasLaw ξ (multivariateGaussian 0 1) P) (hC : C.PosSemidef) :
    HasLaw (fun ω ↦ stdCovSample (CFC.sqrt C) (ξ ω)) (multivariateGaussian 0 C) P :=
  hasLaw_stdCovSample hξ hC.sqrt_mul_transpose_sqrt

end StdSampling

section ContinuousKL

variable {X : Type*} [MeasurableSpace X] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Finite/truncated Mercer kernel expansion $\mathcal{C}(x, y) = \sum_{k} \lambda_k \psi_k(x)
\psi_k(y)$. -/
def mercerKernel (lam : κ → ℝ) (ψ : κ → X → ℝ) (x y : X) : ℝ :=
  ∑ k : κ, lam k * ψ k x * ψ k y

/-- The Karhunen–Loève coefficient $\zeta = \int_X \theta(x)\psi(x)\,d\mu(x)$ obtained by
projecting a centered random field $\theta$ onto an eigenfunction $\psi$. -/
def klCoeff (μ : Measure X) (θ ψ : X → ℝ) : ℝ :=
  ∫ x, θ x * ψ x ∂μ

/-- Integral eigenvalue relation $\int_X \mathcal{C}(x, y)\psi_i(x)\,d\mu(x) = \lambda_i \psi_i(y)$
for $L^2(\mu)$-orthonormal eigenfunctions $\{\psi_k\}$. -/
theorem integral_mercerKernel_mul_eigenfun {μ : Measure X} {lam : κ → ℝ} {ψ : κ → X → ℝ}
    {y : X} (hint : ∀ k i : κ, Integrable (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) μ)
    (hortho : ∀ k i : κ, ∫ x, ψ k x * ψ i x ∂μ = if k = i then 1 else 0)
    (i : κ) :
    ∫ x, mercerKernel lam ψ x y * ψ i x ∂μ = lam i * ψ i y := by
  have hsum : (fun x ↦ mercerKernel lam ψ x y * ψ i x) =
      fun x ↦ ∑ k : κ, lam k * ψ k x * ψ k y * ψ i x := by
    ext x
    simp only [mercerKernel, Finset.sum_mul]
  rw [hsum, integral_finset_sum_real _ _ (fun k _ ↦ hint k i)]
  have hterm : ∀ k : κ,
      ∫ x, lam k * ψ k x * ψ k y * ψ i x ∂μ = (lam k * ψ k y) * (if k = i then 1 else 0) := by
    intro k
    have hrew : (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) =
        fun x ↦ (lam k * ψ k y) * (ψ k x * ψ i x) := by
      ext x
      ring
    rw [hrew, integral_const_mul, hortho k i]
  simp_rw [hterm]
  simp

/-- A truncated continuous Karhunen–Loève field $\theta(x) = \sum_i \xi_i \sqrt{\lambda_i}
\psi_i(x)$. -/
def klContinuousSample (lam : κ → ℝ) (ψ : κ → X → ℝ) (ξ : κ → ℝ) (x : X) : ℝ :=
  ∑ i : κ, ξ i * Real.sqrt (lam i) * ψ i x

omit [MeasurableSpace X] in
/-- Second-moment covariance identity for `klContinuousSample`: when $\xi$ has centered
uncorrelated unit-variance coordinates and $\lambda_i \ge 0$, the covariance of $\theta(x)$ and
$\theta(y)$ equals the Mercer kernel $\mathcal{C}(x, y)$. -/
theorem klContinuousSample_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (ψ : κ → X → ℝ) {ξ : Ω → κ → ℝ}
    (hint : ∀ i j : κ, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hcov : ∀ i j : κ, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0)
    (x y : X) :
    ∫ ω, klContinuousSample lam ψ (ξ ω) x * klContinuousSample lam ψ (ξ ω) y ∂P =
      mercerKernel lam ψ x y := by
  have hexp : ∀ ω, klContinuousSample lam ψ (ξ ω) x * klContinuousSample lam ψ (ξ ω) y =
      ∑ i : κ, ∑ j : κ,
        (Real.sqrt (lam i) * Real.sqrt (lam j) * ψ i x * ψ j y) * (ξ ω i * ξ ω j) := by
    intro ω
    simp only [klContinuousSample, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finset_sum_real]
  · simp_rw [integral_finset_sum_real _ _ (fun j _ ↦ (hint _ j).const_mul _),
      integral_const_mul]
    simp_rw [hcov]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      Real.sqrt (lam i) * Real.sqrt (lam i) * ψ i x * ψ i y
          = (Real.sqrt (lam i) * Real.sqrt (lam i)) * ψ i x * ψ i y := by ring
      _ = lam i * ψ i x * ψ i y := by rw [Real.mul_self_sqrt (hlam i)]
  · intro i _
    exact integrable_finset_sum_real _ _ fun j _ ↦ (hint i j).const_mul _

end ContinuousKL

section ContinuousKLInfinite

variable {X : Type*} [MeasurableSpace X]

/-- Infinite-series Mercer kernel expansion
$\mathcal{C}(x, y) = \sum_{k=0}^\infty \lambda_k \psi_k(x) \psi_k(y)$ (Eq. (2),
`formulation.tex`, line 19). -/
def mercerKernelInf (lam : ℕ → ℝ) (ψ : ℕ → X → ℝ) (x y : X) : ℝ :=
  ∑' k : ℕ, lam k * ψ k x * ψ k y

/-- Infinite-series integral eigenvalue relation
$\int_X \mathcal{C}(x, y)\psi_i(x)\,d\mu(x) = \lambda_i \psi_i(y)$ (Eq. (5), `formulation.tex`,
lines 45–48) for $L^2(\mu)$-orthonormal eigenfunctions $\{\psi_k\}_{k \in \mathbb{N}}$. -/
theorem integral_mercerKernelInf_mul_eigenfun {μ : Measure X} {lam : ℕ → ℝ} {ψ : ℕ → X → ℝ}
    {y : X} (i : ℕ)
    (haes : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) μ)
    (hlint : ∑' k : ℕ, ∫⁻ x, ‖lam k * ψ k x * ψ k y * ψ i x‖ₑ ∂μ ≠ ⊤)
    (hortho : ∀ k j : ℕ, ∫ x, ψ k x * ψ j x ∂μ = if k = j then 1 else 0) :
    ∫ x, mercerKernelInf lam ψ x y * ψ i x ∂μ = lam i * ψ i y := by
  have hsum : (fun x ↦ mercerKernelInf lam ψ x y * ψ i x) =
      fun x ↦ ∑' k : ℕ, lam k * ψ k x * ψ k y * ψ i x := by
    ext x
    simp only [mercerKernelInf, ← tsum_mul_right]
  rw [hsum, integral_tsum haes hlint]
  have hterm : ∀ k : ℕ,
      ∫ x, lam k * ψ k x * ψ k y * ψ i x ∂μ = (lam k * ψ k y) * (if k = i then 1 else 0) := by
    intro k
    have hrew : (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) =
        fun x ↦ (lam k * ψ k y) * (ψ k x * ψ i x) := by
      ext x
      ring
    rw [hrew, integral_const_mul, hortho k i]
  simp_rw [hterm]
  simp

/-- Zero-mean property of continuous Karhunen–Loève projection coefficients $\zeta_i =
\int_X \theta(x)\psi_i(x)\,d\mu(x)$ (Eq. (3), `formulation.tex`, lines 34–35). -/
theorem klCoeff_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure X}
    [SFinite P] [SFinite μ] {θ : Ω → X → ℝ} {ψ : X → ℝ}
    (hint : Integrable (Function.uncurry fun ω x ↦ θ ω x * ψ x) (P.prod μ))
    (hmean : ∀ x, ∫ ω, θ ω x ∂P = 0) :
    ∫ ω, klCoeff μ (θ ω) ψ ∂P = 0 := by
  unfold klCoeff
  rw [integral_integral_swap hint]
  have hzero : ∀ x, ∫ ω, θ ω x * ψ x ∂P = 0 := fun x ↦ by
    rw [integral_mul_const, hmean x, zero_mul]
  simp [hzero]

/-- Covariance orthogonality of continuous Karhunen–Loève projection coefficients
$\mathbb{E}[\zeta_i \zeta_j] = \lambda_i \delta_{ij}$ (Eq. (4), `formulation.tex`,
lines 38–43) for a centered field with infinite Mercer kernel covariance $\mathcal{C}(x, y)$. -/
theorem klCoeff_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure X}
    [SFinite P] [SFinite μ] {lam : ℕ → ℝ} {ψ : ℕ → X → ℝ} {θ : Ω → X → ℝ} (i j : ℕ)
    (hjoint : Integrable
      (Function.uncurry fun ω (xy : X × X) ↦ θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2)
      (P.prod (μ.prod μ)))
    (hcov : ∀ x y, ∫ ω, θ ω x * θ ω y ∂P = mercerKernelInf lam ψ x y)
    (haes : ∀ y : X, ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) μ)
    (hlint : ∀ y, ∑' k : ℕ, ∫⁻ x, ‖lam k * ψ k x * ψ k y * ψ i x‖ₑ ∂μ ≠ ⊤)
    (hortho : ∀ k m : ℕ, ∫ x, ψ k x * ψ m x ∂μ = if k = m then 1 else 0) :
    ∫ ω, klCoeff μ (θ ω) (ψ i) * klCoeff μ (θ ω) (ψ j) ∂P =
      if i = j then lam i else 0 := by
  have hprod : ∀ ω, klCoeff μ (θ ω) (ψ i) * klCoeff μ (θ ω) (ψ j) =
      ∫ xy : X × X, θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2 ∂(μ.prod μ) := by
    intro ω
    unfold klCoeff
    rw [← integral_prod_mul (fun x ↦ θ ω x * ψ i x) (fun y ↦ θ ω y * ψ j y)]
    refine integral_congr_ae (ae_of_all (μ.prod μ) fun ⟨x, y⟩ ↦ ?_)
    ring
  simp_rw [hprod]
  rw [integral_integral_swap hjoint]
  have hinner : ∀ xy : X × X,
      ∫ ω, θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2 ∂P =
        ψ j xy.2 * (mercerKernelInf lam ψ xy.1 xy.2 * ψ i xy.1) := by
    intro ⟨x, y⟩
    have hrew : (fun ω ↦ θ ω x * θ ω y * ψ i x * ψ j y) =
        fun ω ↦ (θ ω x * θ ω y) * (ψ i x * ψ j y) := by
      ext ω
      ring
    rw [hrew, integral_mul_const, hcov x y]
    ring
  simp_rw [hinner]
  have hjoint' : Integrable
      (fun xy : X × X ↦ ψ j xy.2 * (mercerKernelInf lam ψ xy.1 xy.2 * ψ i xy.1))
      (μ.prod μ) := by
    have heq : (fun xy : X × X ↦
          ∫ ω, θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2 ∂P) =
        fun xy : X × X ↦ ψ j xy.2 * (mercerKernelInf lam ψ xy.1 xy.2 * ψ i xy.1) := by
      ext xy
      exact hinner xy
    rw [← heq]
    exact hjoint.integral_prod_right
  rw [integral_prod _ hjoint']
  have hswap : ∫ x, ∫ y, ψ j y * (mercerKernelInf lam ψ x y * ψ i x) ∂μ ∂μ =
      ∫ y, ∫ x, ψ j y * (mercerKernelInf lam ψ x y * ψ i x) ∂μ ∂μ :=
    integral_integral_swap hjoint'
  rw [hswap]
  have hy : ∀ y : X, ∫ x, ψ j y * (mercerKernelInf lam ψ x y * ψ i x) ∂μ =
      lam i * (ψ i y * ψ j y) := by
    intro y
    rw [integral_const_mul, integral_mercerKernelInf_mul_eigenfun i (haes y) (hlint y) hortho]
    ring
  simp_rw [hy, integral_const_mul, hortho i j]
  split_ifs with hij <;> simp

/-- Infinite-series continuous Karhunen–Loève field
$\theta(x) = \sum_{i=0}^\infty \xi_i \sqrt{\lambda_i}\psi_i(x)$ (Eq. (6),
`formulation.tex`, lines 50–51). -/
def klContinuousSampleInf (lam : ℕ → ℝ) (ψ : ℕ → X → ℝ) (ξ : ℕ → ℝ) (x : X) : ℝ :=
  ∑' i : ℕ, ξ i * Real.sqrt (lam i) * ψ i x

omit [MeasurableSpace X] in
/-- Second-moment covariance identity for `klContinuousSampleInf` (infinite series): when $\xi$
has centered uncorrelated unit-variance coordinates, $\lambda_i \ge 0$, and the series converges
absolutely with summable $L^1$ coordinate-product norms, the covariance of $\theta(x)$ and
$\theta(y)$ equals the infinite Mercer kernel $\mathcal{C}(x, y)$. -/
theorem klContinuousSampleInf_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (ψ : ℕ → X → ℝ) {ξ : Ω → ℕ → ℝ} (x y : X)
    (hsumm_x : ∀ ω, Summable (fun i ↦ ‖ξ ω i * Real.sqrt (lam i) * ψ i x‖))
    (hsumm_y : ∀ ω, Summable (fun j ↦ ‖ξ ω j * Real.sqrt (lam j) * ψ j y‖))
    (hint : ∀ i j : ℕ, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hsum_int : Summable (fun p : ℕ × ℕ ↦
      ∫ ω, ‖(Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
        (ξ ω p.1 * ξ ω p.2)‖ ∂P))
    (hcov : ∀ i j : ℕ, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0) :
    ∫ ω, klContinuousSampleInf lam ψ (ξ ω) x * klContinuousSampleInf lam ψ (ξ ω) y ∂P =
      mercerKernelInf lam ψ x y := by
  have hprod_sum : ∀ ω, Summable (fun p : ℕ × ℕ ↦
      (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
        (ξ ω p.1 * ξ ω p.2)) := by
    intro ω
    have hnorm : Summable (fun p : ℕ × ℕ ↦
        ‖ξ ω p.1 * Real.sqrt (lam p.1) * ψ p.1 x‖ *
          ‖ξ ω p.2 * Real.sqrt (lam p.2) * ψ p.2 y‖) :=
      (hsumm_x ω).mul_of_nonneg (hsumm_y ω) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hnorm fun p ↦ ?_
    have heq : (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
        (ξ ω p.1 * ξ ω p.2) =
        (ξ ω p.1 * Real.sqrt (lam p.1) * ψ p.1 x) *
          (ξ ω p.2 * Real.sqrt (lam p.2) * ψ p.2 y) := by
      ring
    rw [heq, norm_mul]
  have hexp : ∀ ω, klContinuousSampleInf lam ψ (ξ ω) x * klContinuousSampleInf lam ψ (ξ ω) y =
      ∑' p : ℕ × ℕ,
        (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
          (ξ ω p.1 * ξ ω p.2) := by
    intro ω
    unfold klContinuousSampleInf
    have hx := Summable.of_norm (hsumm_x ω)
    have hy := Summable.of_norm (hsumm_y ω)
    have hmul : (∑' i, ξ ω i * Real.sqrt (lam i) * ψ i x) *
        (∑' j, ξ ω j * Real.sqrt (lam j) * ψ j y) =
        ∑' p : ℕ × ℕ, (ξ ω p.1 * Real.sqrt (lam p.1) * ψ p.1 x) *
          (ξ ω p.2 * Real.sqrt (lam p.2) * ψ p.2 y) :=
      hx.tsum_mul_tsum hy (by
        convert hprod_sum ω using 1
        ext p
        ring)
    rw [hmul]
    refine tsum_congr fun p ↦ ?_
    ring
  simp_rw [hexp]
  have hF_int : ∀ p : ℕ × ℕ, Integrable (fun ω ↦
      (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
        (ξ ω p.1 * ξ ω p.2)) P := fun p ↦ (hint p.1 p.2).const_mul _
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hsum_int
  rw [← hhas.tsum_eq]
  have hterm : ∀ p : ℕ × ℕ,
      ∫ ω, (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) * ψ p.1 x * ψ p.2 y) *
        (ξ ω p.1 * ξ ω p.2) ∂P =
        if p.1 = p.2 then lam p.1 * ψ p.1 x * ψ p.1 y else 0 := by
    intro ⟨i, j⟩
    rw [integral_const_mul, hcov i j]
    split_ifs with hij
    · subst hij
      calc
        (Real.sqrt (lam i) * Real.sqrt (lam i) * ψ i x * ψ i y) * 1
            = (Real.sqrt (lam i) * Real.sqrt (lam i)) * ψ i x * ψ i y := by ring
        _ = lam i * ψ i x * ψ i y := by rw [Real.mul_self_sqrt (hlam i)]
    · simp
  have hsum_diag : Summable (fun p : ℕ × ℕ ↦
      if p.1 = p.2 then lam p.1 * ψ p.1 x * ψ p.1 y else 0) := by
    convert hhas.summable using 1
    ext p
    exact (hterm p).symm
  simp_rw [hterm]
  rw [hsum_diag.tsum_prod' (fun i ↦ summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    have hij : i ≠ j := Ne.symm (Finset.mem_singleton.not.mp hj)
    simp [hij])]
  have hrow : ∀ i : ℕ, (∑' j : ℕ, if i = j then lam i * ψ i x * ψ i y else 0) =
      lam i * ψ i x * ψ i y := fun i ↦ by
    simp_rw [@eq_comm ℕ i]
    exact tsum_ite_eq i (fun _ ↦ lam i * ψ i x * ψ i y)
  simp_rw [hrow]
  rfl

private lemma integral_Ioc_zero_one_cos_two_pi_int (n : ℤ) (hn : n ≠ 0) :
    ∫ ω in Set.Ioc (0 : ℝ) 1, Real.cos (2 * Real.pi * (n : ℝ) * ω) = 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  have hderiv : ∀ ω ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * (n : ℝ) * t) / (2 * Real.pi * (n : ℝ)))
        (Real.cos (2 * Real.pi * (n : ℝ) * ω)) ω := by
    intro ω _
    have hd := (((hasDerivAt_id ω).const_mul (2 * Real.pi * (n : ℝ))).sin).div_const
      (2 * Real.pi * (n : ℝ))
    convert hd using 1
    · ext t
      simp [mul_assoc]
    · simp only [id_eq, mul_one]
      field_simp [hc]
  have hint : IntervalIntegrable (fun ω ↦ Real.cos (2 * Real.pi * (n : ℝ) * ω)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin (2 * Real.pi * (n : ℝ) * 1) = 0 := by
    have hmul : 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hmul]
    exact Real.sin_int_mul_pi (2 * n)
  rw [h1]
  simp

/-- Non-vacuity witness for the infinite-series continuous Mercer and Karhunen–Loève theorems
(`integral_mercerKernelInf_mul_eigenfun`, `klCoeff_mean`, `klCoeff_cov`, and
`klContinuousSampleInf_covariance`) on $L^2(\mathbb{R})$ with positive summable eigenvalues
$\lambda_k = 4^{-k}$, orthonormal step eigenfunctions $\psi_k = \mathbf{1}_{[k, k+1)}$, and
centered orthonormal Fourier coordinates $\xi_k(\omega) = \sqrt{2}\cos(2\pi(k+1)\omega)$ on
$(0, 1]$. -/
theorem continuousKLInfinite_nonvacuity :
    let ψ : ℕ → ℝ → ℝ := fun k x ↦ (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun _ ↦ 1) x
    let lam : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
    let P : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ξ : ℝ → ℕ → ℝ := fun ω k ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ω)
    let θ : ℝ → ℝ → ℝ := fun ω x ↦ klContinuousSampleInf lam ψ (ξ ω) x
    IsProbabilityMeasure P ∧
    (∀ i, 0 < lam i) ∧
    (∀ k j : ℕ, ∫ x, ψ k x * ψ j x = if k = j then 1 else 0) ∧
    (∀ i j : ℕ, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0) ∧
    (∀ i : ℕ, ∫ ω, klCoeff volume (θ ω) (ψ i) ∂P = 0) ∧
    (∀ i j : ℕ, ∫ ω, klCoeff volume (θ ω) (ψ i) * klCoeff volume (θ ω) (ψ j) ∂P =
      if i = j then lam i else 0) ∧
    (∀ x y : ℝ, ∫ ω, θ ω x * θ ω y ∂P = mercerKernelInf lam ψ x y) ∧
    (∀ y : ℝ, ∀ i : ℕ, ∫ x, mercerKernelInf lam ψ x y * ψ i x = lam i * ψ i y) := by
  intro ψ lam P ξ θ
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, Real.volume_Ioc]
  have hlam_pos : ∀ i : ℕ, 0 < lam i := fun i ↦ by positivity
  have hlam : ∀ i : ℕ, 0 ≤ lam i := fun i ↦ (hlam_pos i).le
  have hdisj : ∀ {k j : ℕ}, k ≠ j → ∀ x : ℝ, ψ k x * ψ j x = 0 := by
    intro k j hkj x
    by_cases hk : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
    · have hj : x ∉ Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
        intro hj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hk.2, hj.1]
        · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hk.1, hj.2]
      simp [ψ, hj]
    · simp [ψ, hk]
  have hortho : ∀ k j : ℕ, ∫ x, ψ k x * ψ j x = if k = j then 1 else 0 := by
    intro k j
    by_cases hkj : k = j
    · subst hkj
      have hsq : (fun x ↦ ψ k x * ψ k x) =
          (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun _ ↦ 1) := by
        ext x
        by_cases hx : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) <;> simp [ψ, hx]
      simp only [↓reduceIte]
      rw [hsq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
      simp
    · simp only [hkj, ↓reduceIte]
      have hzero : (fun x ↦ ψ k x * ψ j x) = fun _ ↦ 0 := funext (hdisj hkj)
      simp [hzero]
  have hcov_ξ : ∀ i j : ℕ, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0 := by
    intro i j
    have htrig : ∀ ω : ℝ, ξ ω i * ξ ω j =
        Real.cos (2 * Real.pi * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * ω) +
          Real.cos (2 * Real.pi * (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * ω) := by
      intro ω
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      have hsub : 2 * Real.pi * ((i : ℝ) + 1) * ω - 2 * Real.pi * ((j : ℝ) + 1) * ω =
          2 * Real.pi * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * ω := by
        push_cast
        ring
      have hadd : 2 * Real.pi * ((i : ℝ) + 1) * ω + 2 * Real.pi * ((j : ℝ) + 1) * ω =
          2 * Real.pi * (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * ω := by
        push_cast
        ring
      simp only [ξ]
      have hmul : Real.sqrt 2 * Real.cos (2 * Real.pi * ((i : ℝ) + 1) * ω) *
            (Real.sqrt 2 * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ω)) =
          2 * Real.cos (2 * Real.pi * ((i : ℝ) + 1) * ω) *
            Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ω) := by
        calc
          _ = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (2 * Real.pi * ((i : ℝ) + 1) * ω) *
                  Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ω)) := by ring
          _ = 2 * Real.cos (2 * Real.pi * ((i : ℝ) + 1) * ω) *
                Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ω) := by rw [h2]; ring
      rw [hmul, Real.two_mul_cos_mul_cos, hsub, hadd, add_comm]
    simp_rw [htrig]
    have hi1 : Integrable (fun ω ↦ Real.cos (2 * Real.pi * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * ω))
        P := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    have hi2 : Integrable
        (fun ω ↦ Real.cos (2 * Real.pi * (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * ω)) P :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    rw [integral_add hi1 hi2]
    have h2zero : ∫ ω, Real.cos (2 * Real.pi * (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * ω) ∂P = 0 :=
      integral_Ioc_zero_one_cos_two_pi_int ((i : ℤ) + (j : ℤ) + 2) (by omega)
    rw [h2zero, add_zero]
    by_cases hij : i = j
    · subst hij
      simp [P]
    · simp only [hij, ↓reduceIte]
      exact integral_Ioc_zero_one_cos_two_pi_int ((i : ℤ) - (j : ℤ)) (by omega)
  have hsingle : ∀ x : ℝ, ∀ k : ℕ, k ≠ Nat.floor x → ψ k x = 0 := by
    intro x k hk
    by_cases hx : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
    · exfalso
      apply hk
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx.1)).mpr ⟨hx.1, hx.2⟩ |>.symm
    · simp [ψ, hx]
  have hθ_eval : ∀ ω x : ℝ,
      θ ω x = ξ ω (Nat.floor x) * Real.sqrt (lam (Nat.floor x)) * ψ (Nat.floor x) x := by
    intro ω x
    unfold θ klContinuousSampleInf
    refine tsum_eq_single (Nat.floor x) fun k hk ↦ ?_
    rw [hsingle x k hk, mul_zero]
  have hθ_cov : ∀ x y : ℝ, ∫ ω, θ ω x * θ ω y ∂P = mercerKernelInf lam ψ x y := by
    intro x y
    refine klContinuousSampleInf_covariance hlam ψ x y ?_ ?_ ?_ ?_ hcov_ξ
    · intro ω
      exact summable_of_ne_finset_zero (s := {Nat.floor x}) fun k hk ↦ by
        simp [hsingle x k (by simpa using hk)]
    · intro ω
      exact summable_of_ne_finset_zero (s := {Nat.floor y}) fun k hk ↦ by
        simp [hsingle y k (by simpa using hk)]
    · intro i j
      exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)
    · refine summable_of_ne_finset_zero (s := {(Nat.floor x, Nat.floor y)}) fun p hp ↦ ?_
      have hp' : p.1 ≠ Nat.floor x ∨ p.2 ≠ Nat.floor y := by
        by_contra h
        push Not at h
        exact hp (by simpa using Prod.ext h.1 h.2)
      rcases hp' with h1 | h2
      · simp [hsingle x p.1 h1]
      · simp [hsingle y p.2 h2]
  have haes_mercer_i : ∀ y : ℝ, ∀ i k : ℕ,
      AEStronglyMeasurable (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) volume := by
    intro y i k
    have hmeas_ψ : ∀ m : ℕ, Measurable (ψ m) := fun m ↦
      measurable_const.indicator measurableSet_Ico
    exact (((measurable_const.mul (hmeas_ψ k)).mul measurable_const).mul
      (hmeas_ψ i)).aestronglyMeasurable
  have hlint_mercer : ∀ y : ℝ, ∀ i : ℕ,
      ∑' k : ℕ, ∫⁻ x, ‖lam k * ψ k x * ψ k y * ψ i x‖ₑ ≠ ⊤ := by
    intro y i
    have hzero : ∀ k : ℕ, k ≠ i → ∫⁻ x, ‖lam k * ψ k x * ψ k y * ψ i x‖ₑ = 0 := by
      intro k hk
      have hfun : (fun x ↦ ‖lam k * ψ k x * ψ k y * ψ i x‖ₑ) = fun _ ↦ 0 := by
        ext x
        have hpx : ψ k x * ψ i x = 0 := hdisj hk x
        have hmul : lam k * ψ k x * ψ k y * ψ i x = (lam k * ψ k y) * (ψ k x * ψ i x) := by
          ring
        rw [hmul, hpx, mul_zero, eNorm_zero]
      rw [hfun]
      simp only [lintegral_zero]
    rw [tsum_eq_single i hzero]
    have hbd : ∀ x, ‖lam i * ψ i x * ψ i y * ψ i x‖ₑ ≤
        (Set.Ico (i : ℝ) ((i : ℝ) + 1)).indicator (fun _ ↦ ‖lam i * ψ i y‖ₑ) x := by
      intro x
      by_cases hx : x ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)
      · simp [ψ, hx]
      · simp [ψ, hx]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hbd)
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const]
    simp [Real.volume_Ico, ENNReal.mul_ne_top]
  have hint_θψ : ∀ i : ℕ,
      Integrable (Function.uncurry fun ω x ↦ θ ω x * ψ i x) (P.prod volume) := by
    intro i
    have heq : (Function.uncurry fun ω x ↦ θ ω x * ψ i x) =
        (Set.univ ×ˢ Set.Ico (i : ℝ) ((i : ℝ) + 1)).indicator
          (fun p : ℝ × ℝ ↦ ξ p.1 i * Real.sqrt (lam i)) := by
      ext ⟨ω, x⟩
      by_cases hx : x ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)
      · have hfl : Nat.floor x = i :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx.1)).mpr ⟨hx.1, hx.2⟩
        simp [Function.uncurry, hθ_eval, ψ, hx, hfl]
      · simp [Function.uncurry, ψ, hx]
    rw [heq]
    refine (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ico)).mpr ?_
    have hfin : (P.prod volume) (Set.univ ×ˢ Set.Ico (i : ℝ) ((i : ℝ) + 1)) < ⊤ := by
      rw [Measure.prod_prod]
      simp [hP.measure_univ, Real.volume_Ico]
    have : IsFiniteMeasure ((P.prod volume).restrict (Set.univ ×ˢ Set.Ico (i : ℝ) ((i : ℝ) + 1))) :=
      ⟨by simp [Measure.prod_prod]⟩
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ξ p.1 i * Real.sqrt (lam i))
        ((P.prod volume).restrict (Set.univ ×ˢ Set.Ico (i : ℝ) ((i : ℝ) + 1))) :=
      (Continuous.aestronglyMeasurable (by fun_prop))
    refine IntegrableOn.integrable ?_
    exact Integrable.of_bound hmeas (Real.sqrt 2 * Real.sqrt (lam i)) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa using mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))
  have hmean_θ : ∀ x : ℝ, ∫ ω, θ ω x ∂P = 0 := by
    intro x
    simp_rw [hθ_eval]
    rw [integral_mul_const, integral_mul_const]
    have hcos : ∫ ω, ξ ω (Nat.floor x) ∂P = 0 := by
      simp_rw [ξ]
      rw [integral_const_mul]
      have h0 : ∫ ω, Real.cos (2 * Real.pi * ((Nat.floor x : ℝ) + 1) * ω) ∂P =
          ∫ ω in Set.Ioc (0 : ℝ) 1,
            Real.cos (2 * Real.pi * (((Nat.floor x : ℤ) + 1 : ℤ) : ℝ) * ω) := by
        congr 1
        ext ω
        push_cast
        ring_nf
      rw [h0, integral_Ioc_zero_one_cos_two_pi_int ((Nat.floor x : ℤ) + 1) (by omega), mul_zero]
    rw [hcos, zero_mul, zero_mul]
  have hjoint : ∀ i j : ℕ, Integrable
      (Function.uncurry fun ω (xy : ℝ × ℝ) ↦ θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2)
      (P.prod (volume.prod volume)) := by
    intro i j
    let S : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ (Set.Ico (i : ℝ) ((i : ℝ) + 1) ×ˢ
      Set.Ico (j : ℝ) ((j : ℝ) + 1))
    have hS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)
    have heq : (Function.uncurry fun ω (xy : ℝ × ℝ) ↦
          θ ω xy.1 * θ ω xy.2 * ψ i xy.1 * ψ j xy.2) =
        S.indicator (fun p : ℝ × ℝ × ℝ ↦
          ξ p.1 i * Real.sqrt (lam i) * (ξ p.1 j * Real.sqrt (lam j))) := by
      ext ⟨ω, u, v⟩
      by_cases hmem : (ω, u, v) ∈ S
      · have hu : u ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1) := hmem.2.1
        have hv : v ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := hmem.2.2
        have hfi : Nat.floor u = i :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hu.1)).mpr ⟨hu.1, hu.2⟩
        have hfj : Nat.floor v = j :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hv.1)).mpr ⟨hv.1, hv.2⟩
        simp [Function.uncurry, S, hmem, hθ_eval, ψ, hu, hv, hfi, hfj]
      · have huv : ¬ (u ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1) ∧ v ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1)) := by
          intro h
          exact hmem ⟨Set.mem_univ _, h.1, h.2⟩
        rw [Set.indicator_of_notMem hmem]
        rcases not_and_or.mp huv with hu | hv
        · simp [Function.uncurry, ψ, hu]
        · simp [Function.uncurry, ψ, hv]
    rw [heq, integrable_indicator_iff hS]
    have hfin : (P.prod (volume.prod volume)) S < ⊤ := by
      simp only [S, Measure.prod_prod]
      simp [hP.measure_univ, Real.volume_Ico]
    have : IsFiniteMeasure ((P.prod (volume.prod volume)).restrict S) :=
      ⟨by simpa using hfin⟩
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ × ℝ ↦ ξ p.1 i * Real.sqrt (lam i) * (ξ p.1 j * Real.sqrt (lam j)))
        ((P.prod (volume.prod volume)).restrict S) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    exact Integrable.of_bound hmeas
      ((Real.sqrt 2 * Real.sqrt (lam i)) * (Real.sqrt 2 * Real.sqrt (lam j)))
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          simpa using mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          simpa using mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))
  exact ⟨hP, hlam_pos, hortho, hcov_ξ,
    fun i ↦ klCoeff_mean (hint_θψ i) hmean_θ,
    fun i j ↦ klCoeff_cov i j (hjoint i j) hθ_cov
      (fun y k ↦ haes_mercer_i y i k) (fun y ↦ hlint_mercer y i) hortho,
    hθ_cov,
    fun y i ↦ integral_mercerKernelInf_mul_eigenfun i (haes_mercer_i y i)
      (hlint_mercer y i) hortho⟩

end ContinuousKLInfinite

section DiscreteKL

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Discrete spectral covariance matrix $\mathcal{C}_h = \sum_{i=1}^m \lambda_i \hat{\psi}_i
\hat{\psi}_i^T = \hat{\Psi} \mathrm{diag}(\lambda) \hat{\Psi}^T$. -/
def spectralCovMatrix (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Psi * Matrix.diagonal lam * Psiᵀ

/-- Discrete spectral covariance square root $\mathcal{C}_h^{1/2} = \sum_{i=1}^m \sqrt{\lambda_i}
\hat{\psi}_i \hat{\psi}_i^T = \hat{\Psi} \mathrm{diag}(\sqrt{\lambda}) \hat{\Psi}^T$. -/
def spectralCovSqrt (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise expansion of `spectralCovMatrix` as a sum of rank-one outer products
$\sum_i \lambda_i \hat{\psi}_i \hat{\psi}_i^T$. -/
theorem spectralCovMatrix_apply (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) (r s : ι) :
    spectralCovMatrix lam Psi r s = ∑ i : κ, lam i * Psi r i * Psi s i := by
  simp only [spectralCovMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [DecidableEq ι] in
/-- When $\hat{\Psi}$ has orthonormal columns ($\hat{\Psi}^T \hat{\Psi} = I$) and $\lambda_i \ge 0$,
`spectralCovSqrt` squares to `spectralCovMatrix`. -/
theorem spectralCovSqrt_mul_transpose_self {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {Psi : Matrix ι κ ℝ} (hPsi : Psiᵀ * Psi = 1) :
    spectralCovSqrt lam Psi * (spectralCovSqrt lam Psi)ᵀ = spectralCovMatrix lam Psi := by
  unfold spectralCovSqrt spectralCovMatrix
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hlam i)]
    · simp [hij]
  calc
    (Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ) *
        (Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ)ᵀ
        = Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * (Psiᵀ * Psi) *
            Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = Psi * (Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) * Psiᵀ := by
          rw [hPsi, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Psi * Matrix.diagonal lam * Psiᵀ := by rw [hdiag]

omit [Fintype ι] [DecidableEq ι] in
/-- `spectralCovMatrix` is positive semidefinite whenever $\lambda_i \ge 0$. -/
theorem spectralCovMatrix_posSemidef [Finite ι] {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Psi : Matrix ι κ ℝ) : (spectralCovMatrix lam Psi).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have hdiag : (Matrix.diagonal lam).PosSemidef := Matrix.PosSemidef.diagonal hlam
  simpa only [spectralCovMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same Psi

/-- Discrete Karhunen–Loève realization $\theta_h = \sum_{i} \sqrt{\lambda_i}\langle\hat{\psi}_i,
\xi\rangle \hat{\psi}_i = \mathcal{C}_h^{1/2}\xi$. -/
def klDiscreteSample (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) (ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (spectralCovSqrt lam Psi).toEuclideanLin ξ

/-- Coordinate expansion $\theta_h(r) = \sum_i \sqrt{\lambda_i} (\sum_s \hat{\psi}_{s,i} \xi_s)
\hat{\psi}_{r,i}$. -/
theorem klDiscreteSample_apply (lam : κ → ℝ) (Psi : Matrix ι κ ℝ)
    (ξ : EuclideanSpace ℝ ι) (r : ι) :
    klDiscreteSample lam Psi ξ r =
      ∑ i : κ, Real.sqrt (lam i) * (∑ s : ι, Psi s i * ξ s) * Psi r i := by
  change ((spectralCovSqrt lam Psi) *ᵥ ξ.ofLp) r = _
  simp only [Matrix.mulVec, dotProduct, spectralCovSqrt, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  calc
    (∑ x : ι, ∑ i : κ, Psi r i * Real.sqrt (lam i) * Psi x i * ξ.ofLp x)
        = ∑ i : κ, ∑ x : ι, Psi r i * Real.sqrt (lam i) * Psi x i * ξ.ofLp x :=
      Finset.sum_comm
    _ = ∑ i : κ, Real.sqrt (lam i) * (∑ s : ι, Psi s i * ξ s) * Psi r i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring

/-- The discrete Karhunen–Loève sampler has exact law $\mathcal{N}(0, \mathcal{C}_h)$ when
$\xi \sim \mathcal{N}(0, I)$ and $\hat{\Psi}^T \hat{\Psi} = I$. -/
theorem hasLaw_klDiscreteSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Psi : Matrix ι κ ℝ} (hPsi : Psiᵀ * Psi = 1)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ klDiscreteSample lam Psi (ξ ω))
      (multivariateGaussian 0 (spectralCovMatrix lam Psi)) P :=
  hasLaw_stdCovSample hξ (spectralCovSqrt_mul_transpose_self hlam hPsi)

/-- Under a bilinear form matrix $\mathcal{M}$, the modal inner product
$(\hat{\psi}, \xi)_{\mathcal{M}} = \hat{\psi}^T \mathcal{M} \xi$ for $\xi \sim \mathcal{N}(0, I)$
has scalar normal law $\mathcal{N}(0, \|\mathcal{M}\hat{\psi}\|^2)$. -/
theorem hasLaw_modalBilinearInner {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    (M : Matrix ι ι ℝ)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) (ψ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪M.toEuclideanLin ψ, ξ ω⟫)
      (gaussianReal 0 (⟪M.toEuclideanLin ψ, M.toEuclideanLin ψ⟫).toNNReal) P where
  aemeasurable := (innerSL ℝ (M.toEuclideanLin ψ)).measurable.comp_aemeasurable hξ.aemeasurable
  map_eq := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (M.toEuclideanLin ψ)
    have hcomp : (fun ω ↦ ⟪M.toEuclideanLin ψ, ξ ω⟫) = L ∘ ξ := rfl
    have hfn : (⇑L : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ⟪M.toEuclideanLin ψ, x⟫ := by
      ext x
      simp [L]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hξ.aemeasurable,
      hξ.map_eq, hfn]
    have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (M.toEuclideanLin ψ) = M.toEuclideanLin ψ := by
      simp [Matrix.toEuclideanLin]
    have hmap := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (M.toEuclideanLin ψ) Matrix.PosSemidef.one
    simpa only [inner_zero_right, h1] using hmap

end DiscreteKL

section MaternAndSPDE

/-- The SPDE normalizing constant $g = (4\pi)^{d/4}\kappa^\nu\sqrt{\Gamma(\nu+d/2)/\Gamma(\nu)}$
imposing unit marginal variance (Eq. (10), `formulation.tex`, line 76). -/
def spdeNormConst (d : ℕ) (κ ν : ℝ) : ℝ :=
  (4 * Real.pi) ^ ((d : ℝ) / 4) * κ ^ ν *
    Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν)

/-- For $\kappa > 0$ and $\nu > 0$, the SPDE normalizing constant $g$ is strictly positive. -/
theorem spdeNormConst_pos (d : ℕ) {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    0 < spdeNormConst d κ ν := by
  unfold spdeNormConst
  have h1 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < κ ^ ν := Real.rpow_pos_of_pos hκ _
  have h3 : 0 < Real.Gamma (ν + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have h5 : 0 < Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν) :=
    Real.sqrt_pos.mpr (div_pos h3 h4)
  exact mul_pos (mul_pos h1 h2) h5

/-- Integral representation of the modified Bessel function of the second kind $K_\nu(z) =
\int_0^\infty e^{-z \cosh t} \cosh(\nu t)\,dt$ for $z > 0$. -/
def besselK (ν z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)

/-- Closed-form evaluation $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}} e^{-z}$ for $z > 0$, via the
substitution $u = \sinh(t/2)$ and the half-line Gaussian integral $\int_0^\infty e^{-2zu^2}\,du$. -/
theorem besselK_half (z : ℝ) (hz : 0 < z) :
    besselK (1 / 2) z = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by
  let _ := hz
  unfold besselK
  let f : ℝ → ℝ := fun t ↦ Real.sinh (t / 2)
  let f' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.cosh (t / 2)
  let g : ℝ → ℝ := fun u ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * u ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (Real.sinh ∘ fun s : ℝ ↦ s / 2)
        (Real.cosh (t / 2) * (1 / 2 : ℝ)) t :=
      (Real.hasDerivAt_sinh (t / 2)).comp t h1
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := fun a _ b _ hab ↦ by
    have h : a / 2 = b / 2 := Real.sinh_injective hab
    linarith
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← Real.sinh_zero]
      exact Real.sinh_strictMono (by linarith)
    · intro hu
      refine ⟨2 * Real.arsinh u, ?_, by simp [Real.sinh_arsinh]⟩
      have hpos : 0 < Real.arsinh u := by
        rw [← Real.arsinh_zero]
        exact Real.arsinh_strictMono hu
      linarith
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g
  rw [himg] at hsubst
  have hrewrite :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t)) =
      ∫ t in Set.Ioi (0 : ℝ), |f' t| • g (f t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hfpos : 0 < f' t := by
      have : 0 < Real.cosh (t / 2) := Real.cosh_pos _
      positivity
    have hcosh : Real.cosh t = 1 + 2 * (Real.sinh (t / 2)) ^ 2 := by
      have h2 := Real.cosh_two_mul (t / 2)
      have hsq : Real.cosh (t / 2) ^ 2 = 1 + Real.sinh (t / 2) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
      have hmul : 2 * (t / 2) = t := by ring
      rw [hmul] at h2
      linarith
    have hhalf : (1 / 2 : ℝ) * t = t / 2 := by ring
    have harg : -z * (1 + 2 * Real.sinh (t / 2) ^ 2) =
        -z + -(2 * z) * Real.sinh (t / 2) ^ 2 := by ring
    simp only [smul_eq_mul, abs_of_pos hfpos, f', g, f]
    rw [hcosh, hhalf, harg, Real.exp_add]
    ring
  rw [hrewrite, ← hsubst]
  have hgauss : ∫ u in Set.Ioi (0 : ℝ), g u =
      2 * Real.exp (-z) * (Real.sqrt (Real.pi / (2 * z)) / 2) := by
    simp only [g, integral_const_mul, integral_gaussian_Ioi (2 * z)]
  rw [hgauss]
  ring

/-- The Matérn covariance kernel $\mathcal{C}_M(x, y)$ with marginal variance $\sigma^2$,
inverse correlation length $\kappa > 0$, and smoothness $\nu > 0$ (Eq. (11),
`formulation.tex`, line 80). -/
def maternCov {d : ℕ} (σSq κ ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = y then σSq
  else (σSq / (2 ^ (ν - 1) * Real.Gamma ν)) * (κ * ‖x - y‖) ^ ν * besselK ν (κ * ‖x - y‖)

/-- At $\nu = 1/2$, the Matérn covariance kernel reduces identically to the decaying
exponential kernel $\sigma^2 \exp(-\kappa \|x - y\|)$. -/
theorem maternCov_half {d : ℕ} (σSq : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    maternCov σSq κ (1 / 2) x y = σSq * Real.exp (-κ * ‖x - y‖) := by
  unfold maternCov
  split_ifs with hxy
  · simp [hxy]
  · have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hz : 0 < κ * ‖x - y‖ := mul_pos hκ hdist
    rw [besselK_half (κ * ‖x - y‖) hz]
    have hgam : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    have hpow : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 2)⁻¹ := by
      have harg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
      rw [harg, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hrpow : (κ * ‖x - y‖) ^ (1 / 2 : ℝ) = Real.sqrt (κ * ‖x - y‖) :=
      (Real.sqrt_eq_rpow _).symm
    rw [hgam, hpow, hrpow, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hne3 : Real.sqrt (κ * ‖x - y‖) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have hneg : -(κ * ‖x - y‖) = -κ * ‖x - y‖ := by ring
    rw [hneg]
    field_simp [hne1, hne2, hne3]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring

/-- Source sign discrepancy witness (`formulation.tex`, Eq. (12), line 84): for $\sigma^2 > 0$,
$\kappa > 0$, and $x \neq y$, the $\nu = 1/2$ specialization $\sigma^2 \exp(-\kappa\|x - y\|)$ of
the Matérn kernel strictly disagrees with the source's positive-sign expression
$\sigma^2 \exp(\kappa \|x - y\|)$. -/
theorem maternCov_half_ne_source_expCov {d : ℕ} {σSq κ : ℝ} (hσ : 0 < σSq) (hκ : 0 < κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    maternCov σSq κ (1 / 2) x y ≠ σSq * Real.exp (κ * ‖x - y‖) := by
  rw [maternCov_half σSq hκ]
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlt : -κ * ‖x - y‖ < κ * ‖x - y‖ := by nlinarith
  exact ne_of_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) hσ)

/-- Two-point Gram matrix failure of positive semidefiniteness for the positive-sign exponential
formula $K_{\text{bad}}(x, y) = \sigma^2 \exp(\kappa \|x - y\|)$ when $\sigma^2 > 0$, $\kappa > 0$,
and $x \neq y$: evaluating the quadratic form at $(1, -1)$ yields $2\sigma^2(1 - e^{\kappa\|x-y\|})
< 0$. -/
theorem expCov_positive_sign_not_posSemidef {d : ℕ} {σSq κ : ℝ} (hσ : 0 < σSq) (hκ : 0 < κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ¬ (Matrix.of fun i j : Fin 2 ↦
        σSq * Real.exp (κ * ‖(![x, y] i) - (![x, y] j)‖)).PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero, mul_zero,
    Real.exp_zero, norm_sub_rev, star_trivial] at hnonneg
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : 1 < Real.exp (κ * ‖x - y‖) := Real.one_lt_exp_iff.mpr (mul_pos hκ hdist)
  nlinarith

section DiscreteSPDE

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Discrete SPDE right-hand side forcing vector $\zeta_h = \mathcal{M}_h^{1/2} \xi_h$. -/
def spdeForcing (M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (CFC.sqrt M).toEuclideanLin ξ

/-- Discrete SPDE spatial white noise $\mathcal{W}_h = \mathcal{M}_h^{-1} \zeta_h =
\mathcal{M}_h^{-1/2} \xi_h$. -/
def spdeWhiteNoise (M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (M⁻¹ * CFC.sqrt M).toEuclideanLin ξ

/-- Discrete SPDE GRF realization $\theta_h = -g \mathcal{A}_h^{-1} \mathcal{M}_h^{1/2} \xi_h$
(Eq. (16), `formulation.tex`, line 122). -/
def spdeDiscreteSample (g : ℝ) (A M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ((-g) • (A⁻¹ * CFC.sqrt M)).toEuclideanLin ξ

/-- For $\mathcal{M}_h \succeq 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete forcing satisfies
$\zeta_h \sim \mathcal{N}(0, \mathcal{M}_h)$. -/
theorem hasLaw_spdeForcing {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeForcing M (ξ ω)) (multivariateGaussian 0 M) P :=
  hasLaw_cfcSqrt_sample hξ hM

/-- For $\mathcal{M}_h \succ 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete white noise
satisfies $\mathcal{W}_h \sim \mathcal{N}(0, \mathcal{M}_h^{-1})$ (`formulation.tex`, line 118). -/
theorem hasLaw_spdeWhiteNoise {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeWhiteNoise M (ξ ω)) (multivariateGaussian 0 M⁻¹) P := by
  refine hasLaw_stdCovSample hξ ?_
  have hsq : CFC.sqrt M * (CFC.sqrt M)ᵀ = M := hM.posSemidef.sqrt_mul_transpose_sqrt
  have hsymm : M⁻¹ᵀ = M⁻¹ := Matrix.IsSymm.inv hM.posSemidef.isHermitian
  have hunit : IsUnit M := hM.isUnit
  calc
    (M⁻¹ * CFC.sqrt M) * (M⁻¹ * CFC.sqrt M)ᵀ
        = M⁻¹ * (CFC.sqrt M * (CFC.sqrt M)ᵀ) * M⁻¹ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M⁻¹ * M * M⁻¹ := by rw [hsq, hsymm]
    _ = M⁻¹ := by
          rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
            Matrix.one_mul]

/-- For $\mathcal{M}_h \succeq 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete SPDE sample
$\theta_h = -g\mathcal{A}_h^{-1}\mathcal{M}_h^{1/2}\xi_h$ has Gaussian law
$\mathcal{N}(0, g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T})$. -/
theorem hasLaw_spdeDiscreteSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {g : ℝ} {A M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeDiscreteSample g A M (ξ ω))
      (multivariateGaussian 0 (g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ))) P := by
  refine hasLaw_stdCovSample hξ ?_
  have hsq : CFC.sqrt M * (CFC.sqrt M)ᵀ = M := hM.sqrt_mul_transpose_sqrt
  calc
    ((-g) • (A⁻¹ * CFC.sqrt M)) * ((-g) • (A⁻¹ * CFC.sqrt M))ᵀ
        = ((-g) * (-g)) • (A⁻¹ * (CFC.sqrt M * (CFC.sqrt M)ᵀ) * A⁻¹ᵀ) := by
          simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ) := by
          rw [hsq]
          ring_nf

/-- Equivalence between discrete SPDE and discrete KL covariance laws (`formulation.tex`,
line 124): when $\mathcal{A}_h = \hat{\Psi} \mathrm{diag}(\mu) \hat{\Psi}^T$ with
orthogonal $\hat{\Psi}$ and $\mu_i \neq 0$, and $\mathcal{M}_h = I$, the SPDE covariance
$g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T}$ equals the KL covariance
$\sum_i (g / \mu_i)^2 \hat{\psi}_i \hat{\psi}_i^T$. -/
theorem spde_kl_cov_eq {g : ℝ} {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0)
    {Psi : Matrix ι ι ℝ} (hPsiL : Psiᵀ * Psi = 1) (hPsiR : Psi * Psiᵀ = 1)
    {A : Matrix ι ι ℝ} (hA : A = Psi * Matrix.diagonal μ * Psiᵀ) :
    g ^ 2 • (A⁻¹ * (1 : Matrix ι ι ℝ) * A⁻¹ᵀ) =
      spectralCovMatrix (fun i ↦ (g / μ i) ^ 2) Psi := by
  have hAinv : A⁻¹ = Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    have hdiag_inv : Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hμ i]
      · simp [hij]
    calc
      (Psi * Matrix.diagonal μ * Psiᵀ) * (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)
          = Psi * Matrix.diagonal μ * (Psiᵀ * Psi) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Psi * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Psiᵀ := by
            rw [hPsiL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hPsiR]
  have hdiag : Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) =
      Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  rw [Matrix.mul_one, hAinv]
  unfold spectralCovMatrix
  calc
    g ^ 2 • ((Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) *
        (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)ᵀ)
        = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * (Psiᵀ * Psi) *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) * Psiᵀ) := by
          rw [hPsiL, Matrix.mul_one]
          simp only [Matrix.mul_assoc, hdiag]
    _ = Psi * Matrix.diagonal (fun i ↦ (g / μ i) ^ 2) * Psiᵀ := by
          ext r s
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [div_eq_mul_inv]
          ring

/-- General mass-matrix SPDE–KL covariance equivalence in the $\mathcal{M}_h$-orthonormal
generalized eigenbasis (`formulation.tex`, lines 120–124): for any symmetric mass matrix
$\mathcal{M}_h$, if $\hat{\Psi}^T \mathcal{M}_h \hat{\Psi} = I$ and
$\mathcal{A}_h = \mathcal{M}_h \hat{\Psi} \mathrm{diag}(\mu) \hat{\Psi}^T \mathcal{M}_h$ with
$\mu_i \neq 0$, then $g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T} =
\hat{\Psi} \mathrm{diag}((g / \mu_i)^2) \hat{\Psi}^T$. -/
theorem spde_kl_cov_eq_of_mass_orthonormal {g : ℝ} {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {Psi : Matrix ι ι ℝ} (hPsiM : Psiᵀ * M * Psi = 1)
    {A : Matrix ι ι ℝ} (hA : A = M * Psi * Matrix.diagonal μ * Psiᵀ * M) :
    g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ) =
      spectralCovMatrix (fun i ↦ (g / μ i) ^ 2) Psi := by
  have hPsiR : Psi * (Psiᵀ * M) = 1 :=
    mul_eq_one_comm.mp (by simpa only [Matrix.mul_assoc] using hPsiM)
  have hMPsi : M * (Psi * Psiᵀ) = 1 := by
    have ht := congrArg Matrix.transpose hPsiR
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      hM.eq, Matrix.mul_assoc] using ht
  have hAinv : A⁻¹ = Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    have hdiag_inv : Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hμ i]
      · simp [hij]
    calc
      (M * Psi * Matrix.diagonal μ * Psiᵀ * M) *
          (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)
          = M * Psi * Matrix.diagonal μ * (Psiᵀ * M * Psi) *
              Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
            simp only [Matrix.mul_assoc]
      _ = M * Psi * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Psiᵀ := by
            rw [hPsiM, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = M * (Psi * Psiᵀ) := by
            rw [hdiag_inv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := hMPsi
  have hdiag : Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) =
      Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  rw [hAinv]
  unfold spectralCovMatrix
  calc
    g ^ 2 • ((Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) * M *
        (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)ᵀ)
        = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * (Psiᵀ * M * Psi) *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) * Psiᵀ) := by
          rw [hPsiM, Matrix.mul_one]
          simp only [Matrix.mul_assoc, hdiag]
    _ = Psi * Matrix.diagonal (fun i ↦ (g / μ i) ^ 2) * Psiᵀ := by
          ext r s
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [div_eq_mul_inv]
          ring

/-- General mass-matrix SPDE–KL covariance equivalence when $\mathcal{A}_h$ and
$\mathcal{M}_h$ share an orthogonal eigenbasis $\hat{\Psi}$ (`formulation.tex`, lines 120–124):
for $\mathcal{A}_h = \hat{\Psi} \mathrm{diag}(\mu) \hat{\Psi}^T$ ($\mu_i \neq 0$) and
$\mathcal{M}_h = \hat{\Psi} \mathrm{diag}(m) \hat{\Psi}^T$,
$g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T} =
\hat{\Psi} \mathrm{diag}(g^2 m_i / \mu_i^2) \hat{\Psi}^T$. -/
theorem spde_kl_cov_eq_of_simultaneous {g : ℝ} {μ m : ι → ℝ} (hμ : ∀ i, μ i ≠ 0)
    {Psi : Matrix ι ι ℝ} (hPsiL : Psiᵀ * Psi = 1) (hPsiR : Psi * Psiᵀ = 1)
    {A M : Matrix ι ι ℝ} (hA : A = Psi * Matrix.diagonal μ * Psiᵀ)
    (hM : M = Psi * Matrix.diagonal m * Psiᵀ) :
    g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ) =
      spectralCovMatrix (fun i ↦ g ^ 2 * m i / μ i ^ 2) Psi := by
  have hAinv : A⁻¹ = Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    have hdiag_inv : Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hμ i]
      · simp [hij]
    calc
      (Psi * Matrix.diagonal μ * Psiᵀ) * (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)
          = Psi * Matrix.diagonal μ * (Psiᵀ * Psi) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Psi * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Psiᵀ := by
            rw [hPsiL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hPsiR]
  have hdiag : Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Matrix.diagonal m *
      Matrix.diagonal (fun i ↦ (μ i)⁻¹) =
      Matrix.diagonal (fun i ↦ m i * (μ i)⁻¹ ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
      ring
    · simp [hij]
  rw [hAinv, hM]
  unfold spectralCovMatrix
  calc
    g ^ 2 • ((Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) *
        (Psi * Matrix.diagonal m * Psiᵀ) *
        (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)ᵀ)
        = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * (Psiᵀ * Psi) *
            Matrix.diagonal m * (Psiᵀ * Psi) *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = g ^ 2 • (Psi * (Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Matrix.diagonal m *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Psiᵀ) := by
          rw [hPsiL, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ m i * (μ i)⁻¹ ^ 2) * Psiᵀ) := by
          rw [hdiag]
    _ = Psi * Matrix.diagonal (fun i ↦ g ^ 2 * m i / μ i ^ 2) * Psiᵀ := by
          ext r s
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [div_eq_mul_inv, inv_pow]
          ring

end DiscreteSPDE

end MaternAndSPDE

end Papers.arxiv_2503_13830
