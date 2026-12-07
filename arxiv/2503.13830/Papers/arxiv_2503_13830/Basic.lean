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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Core Primitives for Hierarchical Gaussian Random Fields

This module defines the shared algebraic and probabilistic primitives used across the
formalization of Sohail Reddy's hierarchical Karhunen–Loève and SPDE decomposition framework:

* Spectral equivalence of covariance matrices and quadratic forms (`SpectralEquiv`),
* Linear pushforward and independent-sum laws for multivariate Gaussian random vectors on
  `EuclideanSpace ℝ ι`,
* Galerkin restriction and oblique projection operators (`galerkinRestriction`,
  `galerkinProjection`) with their idempotency and covariance-intertwining identities.

## Main declarations

* `Papers.arxiv_2503_13830.SpectralEquiv`: two-sided uniform quadratic-form equivalence of
  matrices.
* `Papers.arxiv_2503_13830.hasLaw_toEuclideanLin_multivariateGaussian`: linear pushforward of a
  centered or shifted multivariate Gaussian random vector.
* `Papers.arxiv_2503_13830.hasLaw_add_toEuclideanLin_of_indepFun`: law of a linear combination of
  two independent centered multivariate Gaussian random vectors.
* `Papers.arxiv_2503_13830.galerkinRestriction` and
  `Papers.arxiv_2503_13830.galerkinProjection`: Galerkin restriction
  $\Pi_A = A_\ell^{-1} P^T A_L$ and projection $\mathcal{Q}_L = P \Pi_A$.

## Source correspondence

* `formulation.tex`, Section 3 (lines 134–148): spectral equivalence notation $f_\ell \simeq
  g_\ell$ and bilinear form pullback $\mathcal{C}_\ell = \mathcal{I}^T \mathcal{C}_L \mathcal{I}$.
* `formulation.tex`, Section 3.1 (lines 207–216): Galerkin projection
  $\mathcal{Q}_L = P \Pi_A$ with $\Pi_A = A_\ell^{-1} P^T A_L$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

section SpectralEquiv

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Two square matrices `K₁` and `K₂` are *spectrally equivalent* (`K₁ ≃ K₂` in the paper's
notation) if there exist positive constants `c₁, c₂ > 0` bounding the quadratic form of `K₂`
two-sidedly by that of `K₁`. -/
def SpectralEquiv (K₁ K₂ : Matrix ι ι ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ x : ι → ℝ, c₁ * (x ⬝ᵥ K₁ *ᵥ x) ≤ x ⬝ᵥ K₂ *ᵥ x ∧ x ⬝ᵥ K₂ *ᵥ x ≤ c₂ * (x ⬝ᵥ K₁ *ᵥ x)

/-- Unfolding characterization of `SpectralEquiv`. -/
theorem spectralEquiv_iff {K₁ K₂ : Matrix ι ι ℝ} :
    SpectralEquiv K₁ K₂ ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ x : ι → ℝ, c₁ * (x ⬝ᵥ K₁ *ᵥ x) ≤ x ⬝ᵥ K₂ *ᵥ x ∧ x ⬝ᵥ K₂ *ᵥ x ≤ c₂ * (x ⬝ᵥ K₁ *ᵥ x) :=
  Iff.rfl

/-- Spectral equivalence is reflexive with constants `c₁ = c₂ = 1`. -/
theorem SpectralEquiv.refl (K : Matrix ι ι ℝ) : SpectralEquiv K K :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ⟨by simp, by simp⟩⟩

/-- Spectral equivalence is symmetric with inverted constants `c₂⁻¹` and `c₁⁻¹`. -/
theorem SpectralEquiv.symm {K₁ K₂ : Matrix ι ι ℝ} (h : SpectralEquiv K₁ K₂) :
    SpectralEquiv K₂ K₁ := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, hbound⟩
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_pos.mpr hc₁, fun x ↦ ⟨?_, ?_⟩⟩
  · have h2 := (hbound x).2
    calc
      c₂⁻¹ * (x ⬝ᵥ K₂ *ᵥ x) ≤ c₂⁻¹ * (c₂ * (x ⬝ᵥ K₁ *ᵥ x)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc₂.le)
      _ = x ⬝ᵥ K₁ *ᵥ x := inv_mul_cancel_left₀ hc₂.ne' _
  · have h1 := (hbound x).1
    calc
      x ⬝ᵥ K₁ *ᵥ x = c₁⁻¹ * (c₁ * (x ⬝ᵥ K₁ *ᵥ x)) := (inv_mul_cancel_left₀ hc₁.ne' _).symm
      _ ≤ c₁⁻¹ * (x ⬝ᵥ K₂ *ᵥ x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)

/-- Spectral equivalence is transitive. -/
theorem SpectralEquiv.trans {K₁ K₂ K₃ : Matrix ι ι ℝ}
    (h₁₂ : SpectralEquiv K₁ K₂) (h₂₃ : SpectralEquiv K₂ K₃) :
    SpectralEquiv K₁ K₃ := by
  rcases h₁₂ with ⟨c₁, c₂, hc₁, hc₂, hb₁₂⟩
  rcases h₂₃ with ⟨d₁, d₂, hd₁, hd₂, hb₂₃⟩
  refine ⟨d₁ * c₁, d₂ * c₂, mul_pos hd₁ hc₁, mul_pos hd₂ hc₂, fun x ↦ ⟨?_, ?_⟩⟩
  · calc
      d₁ * c₁ * (x ⬝ᵥ K₁ *ᵥ x) = d₁ * (c₁ * (x ⬝ᵥ K₁ *ᵥ x)) := by ring
      _ ≤ d₁ * (x ⬝ᵥ K₂ *ᵥ x) := mul_le_mul_of_nonneg_left (hb₁₂ x).1 hd₁.le
      _ ≤ x ⬝ᵥ K₃ *ᵥ x := (hb₂₃ x).1
  · calc
      x ⬝ᵥ K₃ *ᵥ x ≤ d₂ * (x ⬝ᵥ K₂ *ᵥ x) := (hb₂₃ x).2
      _ ≤ d₂ * (c₂ * (x ⬝ᵥ K₁ *ᵥ x)) := mul_le_mul_of_nonneg_left (hb₁₂ x).2 hd₂.le
      _ = d₂ * c₂ * (x ⬝ᵥ K₁ *ᵥ x) := by ring

/-- Quadratic form pullback along a prolongation matrix `I_mat`:
`(I_mat *ᵥ x) ⬝ᵥ C_f *ᵥ (I_mat *ᵥ x) = x ⬝ᵥ (I_matᵀ * C_f * I_mat) *ᵥ x`. -/
theorem quadForm_prolongation (C_f : Matrix ι' ι' ℝ) (I_mat : Matrix ι' ι ℝ) (x : ι → ℝ) :
    (I_mat *ᵥ x) ⬝ᵥ C_f *ᵥ (I_mat *ᵥ x) = x ⬝ᵥ (I_matᵀ * C_f * I_mat) *ᵥ x := by
  calc
    (I_mat *ᵥ x) ⬝ᵥ C_f *ᵥ (I_mat *ᵥ x)
        = (x ᵥ* I_matᵀ) ⬝ᵥ ((C_f * I_mat) *ᵥ x) := by rw [vecMul_transpose, mulVec_mulVec]
    _ = (x ᵥ* I_matᵀ ᵥ* (C_f * I_mat)) ⬝ᵥ x := by rw [dotProduct_mulVec]
    _ = (x ᵥ* (I_matᵀ * (C_f * I_mat))) ⬝ᵥ x := by rw [vecMul_vecMul]
    _ = x ⬝ᵥ (I_matᵀ * C_f * I_mat) *ᵥ x := by rw [← dotProduct_mulVec, Matrix.mul_assoc]

/-- When the prolongation operator `I_mat` satisfies `I_matᵀ * I_mat = 1`, the pushed-forward
covariance `I_mat * K_c * I_matᵀ` has identical quadratic form on prolonged vectors `I_mat *ᵥ x`
as `K_c` has on `x`, yielding spectral equivalence with constants `c₁ = c₂ = 1`. -/
theorem quadForm_pushforward_of_transpose_mul_self [DecidableEq ι]
    (K_c : Matrix ι ι ℝ) (I_mat : Matrix ι' ι ℝ) (hI : I_matᵀ * I_mat = 1) (x : ι → ℝ) :
    (I_mat *ᵥ x) ⬝ᵥ (I_mat * K_c * I_matᵀ) *ᵥ (I_mat *ᵥ x) = x ⬝ᵥ K_c *ᵥ x := by
  calc
    (I_mat *ᵥ x) ⬝ᵥ (I_mat * K_c * I_matᵀ) *ᵥ (I_mat *ᵥ x)
        = x ⬝ᵥ (I_matᵀ * (I_mat * K_c * I_matᵀ) * I_mat) *ᵥ x :=
      quadForm_prolongation (I_mat * K_c * I_matᵀ) I_mat x
    _ = x ⬝ᵥ ((I_matᵀ * I_mat) * K_c * (I_matᵀ * I_mat)) *ᵥ x := by
      simp only [Matrix.mul_assoc]
    _ = x ⬝ᵥ K_c *ᵥ x := by
      rw [hI, Matrix.one_mul, Matrix.mul_one]

end SpectralEquiv

section GaussianLinear

variable {Ω ι ι₁ ι₂ κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂]
  [Fintype κ] [DecidableEq κ]

/-- Pushing forward a multivariate Gaussian random vector `X ~ N(m, S)` by a matrix linear map
`L.toEuclideanLin` produces a multivariate Gaussian random vector with mean `L.toEuclideanLin m`
and covariance `L * S * Lᵀ`. -/
theorem hasLaw_toEuclideanLin_multivariateGaussian {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (L : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω))
      (multivariateGaussian (L.toEuclideanLin m) (L * S * Lᵀ)) P where
  aemeasurable := (L.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable
    hX.aemeasurable)
  map_eq := by
    have hcomp : (fun ω ↦ L.toEuclideanLin (X ω)) =
        (⇑L.toEuclideanLin.toContinuousLinearMap) ∘ X := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      L.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hX.aemeasurable,
      hX.map_eq]
    simpa only [add_zero, LinearMap.coe_toContinuousLinearMap'] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS L 0

/-- The sum `A *ᵥ X + B *ᵥ Y` of two independent centered multivariate Gaussian random vectors
`X ~ N(0, K₁)` and `Y ~ N(0, K₂)` is a centered multivariate Gaussian random vector with
covariance `A * K₁ * Aᵀ + B * K₂ * Bᵀ`. -/
theorem hasLaw_add_toEuclideanLin_of_indepFun {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι₁} {Y : Ω → EuclideanSpace ℝ ι₂}
    {K₁ : Matrix ι₁ ι₁ ℝ} {K₂ : Matrix ι₂ ι₂ ℝ}
    (hX : HasLaw X (multivariateGaussian 0 K₁) P) (hK₁ : K₁.PosSemidef)
    (hY : HasLaw Y (multivariateGaussian 0 K₂) P) (hK₂ : K₂.PosSemidef)
    (hXY : IndepFun X Y P) (A : Matrix κ ι₁ ℝ) (B : Matrix κ ι₂ ℝ) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω) + B.toEuclideanLin (Y ω))
      (multivariateGaussian 0 (A * K₁ * Aᵀ + B * K₂ * Bᵀ)) P := by
  let U : Ω → EuclideanSpace ℝ κ := fun ω ↦ A.toEuclideanLin (X ω)
  let V : Ω → EuclideanSpace ℝ κ := fun ω ↦ B.toEuclideanLin (Y ω)
  have hU : HasLaw U (multivariateGaussian 0 (A * K₁ * Aᵀ)) P := by
    simpa [U] using hasLaw_toEuclideanLin_multivariateGaussian hX hK₁ A
  have hV : HasLaw V (multivariateGaussian 0 (B * K₂ * Bᵀ)) P := by
    simpa [V] using hasLaw_toEuclideanLin_multivariateGaussian hY hK₂ B
  have hUG : HasGaussianLaw U P := hU.hasGaussianLaw
  have hVG : HasGaussianLaw V P := hV.hasGaussianLaw
  have hUV : IndepFun U V P :=
    hXY.comp A.toEuclideanLin.toContinuousLinearMap.measurable
      B.toEuclideanLin.toContinuousLinearMap.measurable
  have h1 : (A * K₁ * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK₁.mul_mul_conjTranspose_same A
  have h2 : (B * K₂ * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK₂.mul_mul_conjTranspose_same B
  have hsum := hUV.hasLaw_add hU hV
  have hconv : (multivariateGaussian (0 : EuclideanSpace ℝ κ) (A * K₁ * Aᵀ)) ∗
      (multivariateGaussian (0 : EuclideanSpace ℝ κ) (B * K₂ * Bᵀ)) =
      multivariateGaussian 0 (A * K₁ * Aᵀ + B * K₂ * Bᵀ) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_conv, charFun_multivariateGaussian h1, charFun_multivariateGaussian h2,
      charFun_multivariateGaussian (h1.add h2), ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Matrix.add_mulVec,
      dotProduct_add, Complex.ofReal_add]
    ring
  rw [hconv] at hsum
  exact hsum

end GaussianLinear

section GalerkinProjection

variable {ι_c ι_f : Type*} [Fintype ι_c] [DecidableEq ι_c] [Fintype ι_f]

/-- The Galerkin restriction operator $\Pi_A = A_\ell^{-1} P^T A_L$ associated with prolongation
$P$, coarse discrete operator $A_\ell$, and fine discrete operator $A_L$. -/
def galerkinRestriction (P : Matrix ι_f ι_c ℝ)
    (A_c : Matrix ι_c ι_c ℝ) (A_f : Matrix ι_f ι_f ℝ) : Matrix ι_c ι_f ℝ :=
  A_c⁻¹ * Pᵀ * A_f

/-- The Galerkin projection $\mathcal{Q}_L = P \Pi_A = P A_\ell^{-1} P^T A_L$ onto the range of
the prolongation operator $P$. -/
def galerkinProjection (P : Matrix ι_f ι_c ℝ)
    (A_c : Matrix ι_c ι_c ℝ) (A_f : Matrix ι_f ι_f ℝ) : Matrix ι_f ι_f ℝ :=
  P * galerkinRestriction P A_c A_f

/-- Definitional unfolding lemma for `galerkinRestriction`. -/
theorem galerkinRestriction_def (P : Matrix ι_f ι_c ℝ)
    (A_c : Matrix ι_c ι_c ℝ) (A_f : Matrix ι_f ι_f ℝ) :
    galerkinRestriction P A_c A_f = A_c⁻¹ * Pᵀ * A_f := by
  rw [galerkinRestriction]

/-- Definitional unfolding lemma for `galerkinProjection`. -/
theorem galerkinProjection_def (P : Matrix ι_f ι_c ℝ)
    (A_c : Matrix ι_c ι_c ℝ) (A_f : Matrix ι_f ι_f ℝ) :
    galerkinProjection P A_c A_f = P * galerkinRestriction P A_c A_f := by
  rw [galerkinProjection]

/-- Under the Galerkin relation $P^T A_L P = A_\ell$ with invertible $A_\ell$, restriction is a
left inverse to prolongation: $\Pi_A P = I$. -/
theorem galerkinRestriction_mul_prolongation {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hGalerkin : Pᵀ * A_f * P = A_c) (hAc : IsUnit A_c) :
    galerkinRestriction P A_c A_f * P = 1 := by
  unfold galerkinRestriction
  calc
    A_c⁻¹ * Pᵀ * A_f * P = A_c⁻¹ * (Pᵀ * A_f * P) := by simp only [Matrix.mul_assoc]
    _ = A_c⁻¹ * A_c := by rw [hGalerkin]
    _ = 1 := Matrix.nonsing_inv_mul A_c ((Matrix.isUnit_iff_isUnit_det A_c).mp hAc)

/-- The Galerkin projection $\mathcal{Q}_L = P \Pi_A$ is idempotent: $\mathcal{Q}_L^2 =
\mathcal{Q}_L$. -/
theorem galerkinProjection_mul_self {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hGalerkin : Pᵀ * A_f * P = A_c) (hAc : IsUnit A_c) :
    galerkinProjection P A_c A_f * galerkinProjection P A_c A_f =
      galerkinProjection P A_c A_f := by
  unfold galerkinProjection
  calc
    P * galerkinRestriction P A_c A_f * (P * galerkinRestriction P A_c A_f)
        = P * (galerkinRestriction P A_c A_f * P) * galerkinRestriction P A_c A_f := by
      simp only [Matrix.mul_assoc]
    _ = P * galerkinRestriction P A_c A_f := by
      rw [galerkinRestriction_mul_prolongation hGalerkin hAc, Matrix.mul_one]

/-- The Galerkin projection fixes prolonged coarse vectors: $\mathcal{Q}_L P = P$. -/
theorem galerkinProjection_mul_prolongation {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hGalerkin : Pᵀ * A_f * P = A_c) (hAc : IsUnit A_c) :
    galerkinProjection P A_c A_f * P = P := by
  unfold galerkinProjection
  rw [Matrix.mul_assoc, galerkinRestriction_mul_prolongation hGalerkin hAc, Matrix.mul_one]

/-- Galerkin orthogonality: for symmetric $A_L$ with $P^T A_L P = A_\ell$, the residual
$u_L - \mathcal{Q}_L u_L$ is $A_L$-orthogonal to every prolonged coarse vector $P v_\ell$. -/
theorem galerkin_orthogonality {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hGalerkin : Pᵀ * A_f * P = A_c) (hAc : IsUnit A_c)
    (v_c : ι_c → ℝ) (u_f : ι_f → ℝ) :
    (P *ᵥ v_c) ⬝ᵥ A_f *ᵥ (u_f - galerkinProjection P A_c A_f *ᵥ u_f) = 0 := by
  have hQ : Pᵀ * A_f * galerkinProjection P A_c A_f = Pᵀ * A_f := by
    unfold galerkinProjection galerkinRestriction
    calc
      Pᵀ * A_f * (P * (A_c⁻¹ * Pᵀ * A_f))
          = (Pᵀ * A_f * P) * A_c⁻¹ * (Pᵀ * A_f) := by simp only [Matrix.mul_assoc]
      _ = A_c * A_c⁻¹ * (Pᵀ * A_f) := by rw [hGalerkin]
      _ = Pᵀ * A_f := by
        rw [Matrix.mul_nonsing_inv A_c ((Matrix.isUnit_iff_isUnit_det A_c).mp hAc), Matrix.one_mul]
  calc
    (P *ᵥ v_c) ⬝ᵥ A_f *ᵥ (u_f - galerkinProjection P A_c A_f *ᵥ u_f)
        = v_c ⬝ᵥ (Pᵀ * A_f) *ᵥ u_f -
          v_c ⬝ᵥ (Pᵀ * A_f * galerkinProjection P A_c A_f) *ᵥ u_f := by
      rw [← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, dotProduct_sub,
        dotProduct_mulVec (v_c ᵥ* (Pᵀ * A_f)), vecMul_vecMul, dotProduct_mulVec,
        dotProduct_mulVec]
    _ = 0 := by rw [hQ, sub_self]

/-- Covariance intertwining on the left: $\mathcal{Q}_L A_L^{-1} = P A_\ell^{-1} P^T$. -/
theorem galerkinProjection_mul_inv [DecidableEq ι_f] {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ} (hAf : IsUnit A_f) :
    galerkinProjection P A_c A_f * A_f⁻¹ = P * A_c⁻¹ * Pᵀ := by
  unfold galerkinProjection galerkinRestriction
  calc
    P * (A_c⁻¹ * Pᵀ * A_f) * A_f⁻¹
        = P * A_c⁻¹ * Pᵀ * (A_f * A_f⁻¹) := by simp only [Matrix.mul_assoc]
    _ = P * A_c⁻¹ * Pᵀ := by
      rw [Matrix.mul_nonsing_inv A_f ((Matrix.isUnit_iff_isUnit_det A_f).mp hAf), Matrix.mul_one]

/-- Covariance intertwining on the right for symmetric $A_\ell, A_L$:
$A_L^{-1} \mathcal{Q}_L^T = P A_\ell^{-1} P^T$. -/
theorem inv_mul_galerkinProjection_transpose [DecidableEq ι_f] {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hAf : IsUnit A_f) (hSymm_c : A_c.IsSymm) (hSymm_f : A_f.IsSymm) :
    A_f⁻¹ * (galerkinProjection P A_c A_f)ᵀ = P * A_c⁻¹ * Pᵀ := by
  have hSymm_c_inv : A_c⁻¹.IsSymm := Matrix.IsSymm.inv hSymm_c
  have hSymm_f_inv : A_f⁻¹.IsSymm := Matrix.IsSymm.inv hSymm_f
  have h1 := congrArg Matrix.transpose (galerkinProjection_mul_inv (P := P) (A_c := A_c) hAf)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSymm_f_inv.eq,
    hSymm_c_inv.eq] at h1
  simpa only [Matrix.mul_assoc] using h1

/-- Two-sided covariance projection identity:
$\mathcal{Q}_L A_L^{-1} \mathcal{Q}_L^T = P A_\ell^{-1} P^T$. -/
theorem galerkinProjection_mul_inv_mul_transpose [DecidableEq ι_f] {P : Matrix ι_f ι_c ℝ}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hGalerkin : Pᵀ * A_f * P = A_c) (hAc : IsUnit A_c) (hAf : IsUnit A_f)
    (hSymm_c : A_c.IsSymm) (hSymm_f : A_f.IsSymm) :
    galerkinProjection P A_c A_f * A_f⁻¹ * (galerkinProjection P A_c A_f)ᵀ =
      P * A_c⁻¹ * Pᵀ := by
  rw [galerkinProjection_mul_inv hAf]
  have hSymm_c_inv : A_c⁻¹.IsSymm := Matrix.IsSymm.inv hSymm_c
  unfold galerkinProjection galerkinRestriction
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSymm_f.eq, hSymm_c_inv.eq]
  calc
    P * A_c⁻¹ * Pᵀ * (A_f * (P * A_c⁻¹) * Pᵀ)
        = P * A_c⁻¹ * (Pᵀ * A_f * P) * A_c⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = P * (A_c⁻¹ * A_c) * A_c⁻¹ * Pᵀ := by rw [hGalerkin]; simp only [Matrix.mul_assoc]
    _ = P * A_c⁻¹ * Pᵀ := by
      rw [Matrix.nonsing_inv_mul A_c ((Matrix.isUnit_iff_isUnit_det A_c).mp hAc), Matrix.mul_one]

end GalerkinProjection

end Papers.arxiv_2503_13830
