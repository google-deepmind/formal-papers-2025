module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2509_14585.Defs

import PaperLib.Algebra.CentralSimple.Involution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Riemannian Geometry of the Sparse GMM Parameter Manifold $\mathfrak{M}_K$

This module formalizes the Riemannian manifold geometry on the sparse Gaussian mixture model
parameter space $\mathfrak{M}_K = (\mathbb{R}^{K \times N_a})^J \times \mathbb{R}^{D_s \times K}
\times (\mathbb{S}_{++}^{D_s})^K$ for Minh Vu and Konstantinos Slavakis, *Online Reinforcement
Learning via Sparse Gaussian Mixture Model Q-Functions* (`arXiv:2509.14585v3`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14585.gmmLearnableParamCount`,
  `Papers.arxiv_2509_14585.sgmmLearnableParamCount`,
  `Papers.arxiv_2509_14585.twoLayerMLPParamCount`,
  `Papers.arxiv_2509_14585.finrank_symmMatrix`, and
  `Papers.arxiv_2509_14585.finrank_sgmmTangent`: Learnable parameter counts for dense GMMs,
  Hadamard-overparametrized S-GMMs, and two-layer MLPs, together with the exact real dimension
  $\dim_{\mathbb{R}} T_{\boldsymbol{\Omega}}\mathfrak{M}_K = J K N_a + D_s K + K
  \frac{D_s(D_s+1)}{2}$.
* `Papers.arxiv_2509_14585.SGMMRiemannianStructure`,
  `Papers.arxiv_2509_14585.tangentNormSq`, and
  `Papers.arxiv_2509_14585.tangentNorm`: Abstract Riemannian structure on $\mathfrak{M}_K$
  bundling the inner product, isometric parallel transport, and retraction, with Riesz uniqueness
  (`eq_of_inner_eq`) and induced tangent norm properties.
* `Papers.arxiv_2509_14585.weightInner`, `Papers.arxiv_2509_14585.meanInner`,
  `Papers.arxiv_2509_14585.affineInvariantCovInner`, and
  `Papers.arxiv_2509_14585.affineInvariantSGMMInner`: The affine-invariant Riemannian metric
  combining Frobenius, Euclidean, and $\mathrm{tr}(\boldsymbol{C}_k^{-1} \boldsymbol{X}_{1,k}
  \boldsymbol{C}_k^{-1} \boldsymbol{X}_{2,k})$ pairings, proved symmetric, bilinear, and
  strictly positive definite.
* `Papers.arxiv_2509_14585.spdParallelTransportMatrix`,
  `Papers.arxiv_2509_14585.spdParallelTransport`, and
  `Papers.arxiv_2509_14585.canonicalSGMMParallelTransport`: Exact Levi-Civita geodesic parallel
  transport on $\mathbb{S}_{++}^{D_s}$ and $\mathfrak{M}_K$, proved to be an exact isometry of
  the affine-invariant metric.
* `Papers.arxiv_2509_14585.spdRetraction` and
  `Papers.arxiv_2509_14585.canonicalSGMMRetraction`: Globally positive-definite second-order
  SPD retraction $R_{\boldsymbol{C}}(\boldsymbol{X}) = \boldsymbol{C} + \boldsymbol{X} +
  \frac{1}{2}\boldsymbol{X}\boldsymbol{C}^{-1}\boldsymbol{X}$ with `HasDerivAt` local rigidity
  at $\boldsymbol{0}$.
* `Papers.arxiv_2509_14585.canonicalSGMMRiemannianStructure`: Canonical instantiation of
  `SGMMRiemannianStructure` on $\mathfrak{M}_K$.
-/

public section

namespace Papers.arxiv_2509_14585

open Matrix
open scoped Matrix MatrixOrder

/-! ### Learnable Parameter Counts and Exact Tangent-Space Dimension -/

/-- Total learnable scalar parameters of a dense $K$-component GMM Q-function with state dimension
$D_s$ and action cardinality $N_a$: $K N_a + D_s K + K \frac{D_s(D_s + 1)}{2}$. -/
def gmmLearnableParamCount (Ds K Na : ℕ) : ℕ :=
  K * Na + Ds * K + K * (Ds * (Ds + 1) / 2)

theorem gmmLearnableParamCount_def (Ds K Na : ℕ) :
    gmmLearnableParamCount Ds K Na = K * Na + Ds * K + K * (Ds * (Ds + 1) / 2) := by rfl

/-- Total learnable scalar parameters of a $J$-factor Hadamard-overparametrized S-GMM Q-function
on $\mathfrak{M}_K$: $J K N_a + D_s K + K \frac{D_s(D_s + 1)}{2}$. -/
def sgmmLearnableParamCount (Ds K J Na : ℕ) : ℕ :=
  J * K * Na + Ds * K + K * (Ds * (Ds + 1) / 2)

theorem sgmmLearnableParamCount_def (Ds K J Na : ℕ) :
    sgmmLearnableParamCount Ds K J Na = J * K * Na + Ds * K + K * (Ds * (Ds + 1) / 2) := by rfl

/-- When $J = 1$, the S-GMM parameter count coincides with the dense GMM parameter count. -/
@[simp]
theorem sgmmLearnableParamCount_one (Ds K Na : ℕ) :
    sgmmLearnableParamCount Ds K 1 Na = gmmLearnableParamCount Ds K Na := by
  simp [sgmmLearnableParamCount, gmmLearnableParamCount]

/-- Total learnable scalar parameters (weights and biases) of a two-hidden-layer multilayer
perceptron with layer widths $D_{\mathrm{in}} \to H_1 \to H_2 \to D_{\mathrm{out}}$. -/
def twoLayerMLPParamCount (Din H1 H2 Dout : ℕ) : ℕ :=
  (Din + 1) * H1 + (H1 + 1) * H2 + (H2 + 1) * Dout

theorem twoLayerMLPParamCount_def (Din H1 H2 Dout : ℕ) :
    twoLayerMLPParamCount Din H1 H2 Dout =
      (Din + 1) * H1 + (H1 + 1) * H2 + (H2 + 1) * Dout := by rfl

/-- The real vector space `SymmMatrix Ds` of $D_s \times D_s$ real symmetric matrices has exact
dimension $D_s (D_s + 1) / 2$. -/
theorem finrank_symmMatrix (Ds : ℕ) :
    Module.finrank ℝ (SymmMatrix Ds) = Ds * (Ds + 1) / 2 :=
  PaperLib.Matrix.finrank_selfAdjoint (by norm_num) Ds

/-- Exact real dimension of the tangent space $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$:
$\dim_{\mathbb{R}} T_{\boldsymbol{\Omega}}\mathfrak{M}_K =
J K |\mathfrak{A}| + D_s K + K \frac{D_s (D_s + 1)}{2}$. -/
theorem finrank_sgmmTangent (Ds K J : ℕ) (A : Type*) [Fintype A] :
    Module.finrank ℝ (SGMMTangent Ds K J A) =
      sgmmLearnableParamCount Ds K J (Fintype.card A) := by
  have : Module.Finite ℝ (SymmMatrix Ds) :=
    (inferInstance : Module.Finite ℝ (selfAdjoint.submodule ℝ (Matrix (Fin Ds) (Fin Ds) ℝ)))
  rw [(SGMMTangent.toProdLinearEquiv Ds K J A).finrank_eq,
    Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, finrank_euclideanSpace_fin, finrank_symmMatrix,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, sgmmLearnableParamCount]
  ring

/-! ### Abstract Riemannian Structure and Induced Tangent Norm on $\mathfrak{M}_K$ -/

/-- A Riemannian structure on the S-GMM parameter manifold $\mathfrak{M}_K$, equipping each tangent
space $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ with a positive-definite inner product, isometric
linear parallel transport between tangent spaces, and a centered retraction back to
$\mathfrak{M}_K$.
-/
structure SGMMRiemannianStructure (Ds K J : ℕ) (A : Type*) where
  /-- Riemannian inner product $\langle \boldsymbol{\Lambda}_1 \mid \boldsymbol{\Lambda}_2
  \rangle_{\boldsymbol{\Omega}}$ on $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$. -/
  inner : SGMMParams Ds K J A → SGMMTangent Ds K J A → SGMMTangent Ds K J A → ℝ
  /-- Symmetry of the Riemannian inner product. -/
  inner_symm : ∀ Ω Λ₁ Λ₂, inner Ω Λ₁ Λ₂ = inner Ω Λ₂ Λ₁
  /-- Additivity in the first tangent argument. -/
  inner_add_left : ∀ Ω Λ₁ Λ₂ Λ₃, inner Ω (Λ₁ + Λ₂) Λ₃ = inner Ω Λ₁ Λ₃ + inner Ω Λ₂ Λ₃
  /-- Real scalar homogeneity in the first tangent argument. -/
  inner_smul_left : ∀ Ω (c : ℝ) Λ₁ Λ₂, inner Ω (c • Λ₁) Λ₂ = c * inner Ω Λ₁ Λ₂
  /-- Nonnegativity of the self inner product. -/
  inner_self_nonneg : ∀ Ω Λ, 0 ≤ inner Ω Λ Λ
  /-- Positive definiteness of the Riemannian inner product. -/
  inner_self_eq_zero : ∀ Ω Λ, inner Ω Λ Λ = 0 ↔ Λ = 0
  /-- Linear parallel transport $\varphi_{\boldsymbol{\Omega}_1 \to \boldsymbol{\Omega}_2} \colon
  T_{\boldsymbol{\Omega}_1}\mathfrak{M}_K \to T_{\boldsymbol{\Omega}_2}\mathfrak{M}_K$. -/
  parallelTransport :
    SGMMParams Ds K J A → SGMMParams Ds K J A → (SGMMTangent Ds K J A →ₗ[ℝ] SGMMTangent Ds K J A)
  /-- Parallel transport from a point to itself is the identity map. -/
  parallelTransport_self : ∀ Ω, parallelTransport Ω Ω = LinearMap.id
  /-- Parallel transport preserves the Riemannian inner product. -/
  parallelTransport_isometry :
    ∀ Ω₁ Ω₂ Λ₁ Λ₂,
      inner Ω₂ (parallelTransport Ω₁ Ω₂ Λ₁) (parallelTransport Ω₁ Ω₂ Λ₂) = inner Ω₁ Λ₁ Λ₂
  /-- Retraction mapping $R_{\boldsymbol{\Omega}} \colon T_{\boldsymbol{\Omega}}\mathfrak{M}_K \to
  \mathfrak{M}_K$. -/
  retraction : SGMMParams Ds K J A → SGMMTangent Ds K J A → SGMMParams Ds K J A
  /-- Centering property $R_{\boldsymbol{\Omega}}(\boldsymbol{0}) = \boldsymbol{\Omega}$. -/
  retraction_zero : ∀ Ω, retraction Ω 0 = Ω

namespace SGMMRiemannianStructure

variable {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)

theorem inner_add_right (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ Λ₃ : SGMMTangent Ds K J A) :
    geom.inner Ω Λ₁ (Λ₂ + Λ₃) = geom.inner Ω Λ₁ Λ₂ + geom.inner Ω Λ₁ Λ₃ := by
  rw [geom.inner_symm Ω Λ₁ (Λ₂ + Λ₃), geom.inner_add_left,
    geom.inner_symm Ω Λ₂ Λ₁, geom.inner_symm Ω Λ₃ Λ₁]

theorem inner_smul_right (Ω : SGMMParams Ds K J A) (c : ℝ) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    geom.inner Ω Λ₁ (c • Λ₂) = c * geom.inner Ω Λ₁ Λ₂ := by
  rw [geom.inner_symm Ω Λ₁ (c • Λ₂), geom.inner_smul_left, geom.inner_symm Ω Λ₂ Λ₁]

@[simp]
theorem inner_zero_left (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    geom.inner Ω 0 Λ = 0 := by
  simpa using geom.inner_smul_left Ω 0 0 Λ

@[simp]
theorem inner_zero_right (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    geom.inner Ω Λ 0 = 0 := by
  rw [geom.inner_symm, geom.inner_zero_left]

theorem inner_neg_left (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    geom.inner Ω (-Λ₁) Λ₂ = -geom.inner Ω Λ₁ Λ₂ := by
  simpa using geom.inner_smul_left Ω (-1) Λ₁ Λ₂

theorem inner_sub_left (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ Λ₃ : SGMMTangent Ds K J A) :
    geom.inner Ω (Λ₁ - Λ₂) Λ₃ = geom.inner Ω Λ₁ Λ₃ - geom.inner Ω Λ₂ Λ₃ := by
  rw [sub_eq_add_neg, geom.inner_add_left, geom.inner_neg_left, sub_eq_add_neg]

theorem inner_self_pos_of_ne_zero (Ω : SGMMParams Ds K J A) {Λ : SGMMTangent Ds K J A}
    (hΛ : Λ ≠ 0) : 0 < geom.inner Ω Λ Λ :=
  lt_of_le_of_ne (geom.inner_self_nonneg Ω Λ)
    (Ne.symm ((geom.inner_self_eq_zero Ω Λ).not.mpr hΛ))

/-- Non-degeneracy of the Riemannian inner product: two tangent vectors with identical pairings
against all tangent vectors coincide. -/
theorem eq_of_inner_eq (Ω : SGMMParams Ds K J A) {G₁ G₂ : SGMMTangent Ds K J A}
    (h : ∀ Λ, geom.inner Ω G₁ Λ = geom.inner Ω G₂ Λ) : G₁ = G₂ := by
  rw [← sub_eq_zero, ← geom.inner_self_eq_zero Ω, geom.inner_sub_left, h (G₁ - G₂), sub_self]

end SGMMRiemannianStructure

/-- Induced squared Riemannian norm $\|\boldsymbol{\Lambda}\|_{\boldsymbol{\Omega}}^2 \coloneqq
\langle \boldsymbol{\Lambda} \mid \boldsymbol{\Lambda} \rangle_{\boldsymbol{\Omega}}$ on
$T_{\boldsymbol{\Omega}}\mathfrak{M}_K$. -/
def tangentNormSq {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) : ℝ :=
  geom.inner Ω Λ Λ

theorem tangentNormSq_def {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    tangentNormSq geom Ω Λ = geom.inner Ω Λ Λ := by rfl

/-- Induced Riemannian norm $\|\boldsymbol{\Lambda}\|_{\boldsymbol{\Omega}} \coloneqq
\sqrt{\langle \boldsymbol{\Lambda} \mid \boldsymbol{\Lambda} \rangle_{\boldsymbol{\Omega}}}$ on
$T_{\boldsymbol{\Omega}}\mathfrak{M}_K$. -/
noncomputable def tangentNorm {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) : ℝ :=
  Real.sqrt (tangentNormSq geom Ω Λ)

theorem tangentNorm_def {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    tangentNorm geom Ω Λ = Real.sqrt (tangentNormSq geom Ω Λ) := by rfl

theorem tangentNormSq_nonneg {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) : 0 ≤ tangentNormSq geom Ω Λ :=
  geom.inner_self_nonneg Ω Λ

@[simp]
theorem tangentNormSq_eq_zero_iff {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (Ω : SGMMParams Ds K J A)
    (Λ : SGMMTangent Ds K J A) : tangentNormSq geom Ω Λ = 0 ↔ Λ = 0 :=
  geom.inner_self_eq_zero Ω Λ

@[simp]
theorem tangentNormSq_zero {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (Ω : SGMMParams Ds K J A) :
    tangentNormSq geom Ω 0 = 0 :=
  (tangentNormSq_eq_zero_iff geom Ω 0).mpr rfl

theorem tangentNormSq_pos_of_ne_zero {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (Ω : SGMMParams Ds K J A)
    {Λ : SGMMTangent Ds K J A} (hΛ : Λ ≠ 0) : 0 < tangentNormSq geom Ω Λ :=
  geom.inner_self_pos_of_ne_zero Ω hΛ

theorem tangentNormSq_smul {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (c : ℝ) (Λ : SGMMTangent Ds K J A) :
    tangentNormSq geom Ω (c • Λ) = c ^ 2 * tangentNormSq geom Ω Λ := by
  rw [tangentNormSq_def, tangentNormSq_def, geom.inner_smul_left, geom.inner_smul_right]
  ring

theorem tangentNorm_nonneg {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) : 0 ≤ tangentNorm geom Ω Λ :=
  Real.sqrt_nonneg _

@[simp]
theorem tangentNorm_eq_zero_iff {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (Ω : SGMMParams Ds K J A)
    (Λ : SGMMTangent Ds K J A) : tangentNorm geom Ω Λ = 0 ↔ Λ = 0 := by
  rw [tangentNorm_def, Real.sqrt_eq_zero (tangentNormSq_nonneg geom Ω Λ),
    tangentNormSq_eq_zero_iff]

@[simp]
theorem tangentNorm_zero {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) : tangentNorm geom Ω 0 = 0 :=
  (tangentNorm_eq_zero_iff geom Ω 0).mpr rfl

theorem tangentNorm_pos_of_ne_zero {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (Ω : SGMMParams Ds K J A)
    {Λ : SGMMTangent Ds K J A} (hΛ : Λ ≠ 0) : 0 < tangentNorm geom Ω Λ :=
  Real.sqrt_pos.mpr (tangentNormSq_pos_of_ne_zero geom Ω hΛ)

theorem tangentNorm_smul {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (c : ℝ) (Λ : SGMMTangent Ds K J A) :
    tangentNorm geom Ω (c • Λ) = |c| * tangentNorm geom Ω Λ := by
  rw [tangentNorm_def, tangentNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← tangentNorm_def]

@[simp]
theorem tangentNorm_sq {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    (tangentNorm geom Ω Λ) ^ 2 = tangentNormSq geom Ω Λ :=
  Real.sq_sqrt (tangentNormSq_nonneg geom Ω Λ)

/-! ### Affine-Invariant Riemannian Metric on $\mathfrak{M}_K$ -/

/-- Frobenius inner product $\mathrm{tr}(\boldsymbol{\Theta}_1^{\intercal} \boldsymbol{\Theta}_2) =
\sum_{k=1}^K \sum_{a \in \mathfrak{A}} [\boldsymbol{\Theta}_1]_{k, a}
[\boldsymbol{\Theta}_2]_{k, a}$ on weight tangent matrices. -/
def weightInner {K : ℕ} {A : Type*} [Fintype A] (Θ₁ Θ₂ : WeightMatrix K A) : ℝ :=
  ∑ k : Fin K, ∑ a : A, Θ₁ k a * Θ₂ k a

theorem weightInner_def {K : ℕ} {A : Type*} [Fintype A] (Θ₁ Θ₂ : WeightMatrix K A) :
    weightInner Θ₁ Θ₂ = ∑ k : Fin K, ∑ a : A, Θ₁ k a * Θ₂ k a := by rfl

theorem weightInner_eq_trace_transpose_mul {K : ℕ} {A : Type*} [Fintype A]
    (Θ₁ Θ₂ : WeightMatrix K A) : weightInner Θ₁ Θ₂ = Matrix.trace (Θ₁ᵀ * Θ₂) := by
  rw [weightInner_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem weightInner_self_eq_frobeniusNormSq {K : ℕ} {A : Type*} [Fintype A]
    (Θ : WeightMatrix K A) : weightInner Θ Θ = frobeniusNormSq Θ := by
  rw [weightInner_def, frobeniusNormSq_def]
  simp only [sq]

theorem weightInner_symm {K : ℕ} {A : Type*} [Fintype A] (Θ₁ Θ₂ : WeightMatrix K A) :
    weightInner Θ₁ Θ₂ = weightInner Θ₂ Θ₁ := by
  rw [weightInner_def, weightInner_def]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

theorem weightInner_add_left {K : ℕ} {A : Type*} [Fintype A]
    (Θ₁ Θ₂ Θ₃ : WeightMatrix K A) :
    weightInner (Θ₁ + Θ₂) Θ₃ = weightInner Θ₁ Θ₃ + weightInner Θ₂ Θ₃ := by
  rw [weightInner_def, weightInner_def, weightInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ add_mul (Θ₁ k a) (Θ₂ k a) (Θ₃ k a)

theorem weightInner_smul_left {K : ℕ} {A : Type*} [Fintype A] (c : ℝ)
    (Θ₁ Θ₂ : WeightMatrix K A) : weightInner (c • Θ₁) Θ₂ = c * weightInner Θ₁ Θ₂ := by
  rw [weightInner_def, weightInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ mul_assoc c (Θ₁ k a) (Θ₂ k a)

/-- Euclidean inner product $\mathrm{tr}(\boldsymbol{P}_1^{\intercal} \boldsymbol{P}_2) =
\sum_{k=1}^K \langle \boldsymbol{p}_{1, k}, \boldsymbol{p}_{2, k} \rangle_{\mathbb{R}^{D_s}}$ on
mean tangent vectors. -/
def meanInner {Ds K : ℕ} (P₁ P₂ : Fin K → StateVec Ds) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin Ds, (P₁ k).ofLp i * (P₂ k).ofLp i

theorem meanInner_def {Ds K : ℕ} (P₁ P₂ : Fin K → StateVec Ds) :
    meanInner P₁ P₂ = ∑ k : Fin K, ∑ i : Fin Ds, (P₁ k).ofLp i * (P₂ k).ofLp i := by rfl

theorem meanInner_symm {Ds K : ℕ} (P₁ P₂ : Fin K → StateVec Ds) :
    meanInner P₁ P₂ = meanInner P₂ P₁ := by
  rw [meanInner_def, meanInner_def]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem meanInner_add_left {Ds K : ℕ} (P₁ P₂ P₃ : Fin K → StateVec Ds) :
    meanInner (P₁ + P₂) P₃ = meanInner P₁ P₃ + meanInner P₂ P₃ := by
  rw [meanInner_def, meanInner_def, meanInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ add_mul ((P₁ k).ofLp i) ((P₂ k).ofLp i) ((P₃ k).ofLp i)

theorem meanInner_smul_left {Ds K : ℕ} (c : ℝ) (P₁ P₂ : Fin K → StateVec Ds) :
    meanInner (c • P₁) P₂ = c * meanInner P₁ P₂ := by
  rw [meanInner_def, meanInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc c ((P₁ k).ofLp i) ((P₂ k).ofLp i)

theorem meanInner_self_nonneg {Ds K : ℕ} (P : Fin K → StateVec Ds) : 0 ≤ meanInner P P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

@[simp]
theorem meanInner_self_eq_zero_iff {Ds K : ℕ} (P : Fin K → StateVec Ds) :
    meanInner P P = 0 ↔ P = 0 := by
  rw [meanInner_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext k i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp
      (h k (Finset.mem_univ k)) i (Finset.mem_univ i))
  · rintro rfl; intro k _; simp

/-- Affine-invariant Riemannian metric
$\langle \boldsymbol{X}_1 \mid \boldsymbol{X}_2 \rangle_{\boldsymbol{C}} \coloneqq
\mathrm{tr}(\boldsymbol{C}^{-1} \boldsymbol{X}_1 \boldsymbol{C}^{-1} \boldsymbol{X}_2)$ on
$T_{\boldsymbol{C}}\mathbb{S}_{++}^{D_s}$. -/
noncomputable def affineInvariantCovInner {Ds : ℕ} (C : PDMatrix Ds)
    (X₁ X₂ : SymmMatrix Ds) : ℝ :=
  Matrix.trace
    ((PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) *
      (PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ))

theorem affineInvariantCovInner_def {Ds : ℕ} (C : PDMatrix Ds) (X₁ X₂ : SymmMatrix Ds) :
    affineInvariantCovInner C X₁ X₂ =
      Matrix.trace
        ((PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) *
          (PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ)) := by rfl

theorem affineInvariantCovInner_symm {Ds : ℕ} (C : PDMatrix Ds) (X₁ X₂ : SymmMatrix Ds) :
    affineInvariantCovInner C X₁ X₂ = affineInvariantCovInner C X₂ X₁ := by
  rw [affineInvariantCovInner_def, affineInvariantCovInner_def]
  calc
    Matrix.trace
        ((PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) *
          (PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ))
      = Matrix.trace
          (((PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ)) *
            ((PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ))) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          (((PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ)) *
            ((PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ))) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          ((PDMatrix.toMatrix C)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ) *
            (PDMatrix.toMatrix C)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ)) := by
          simp only [Matrix.mul_assoc]

theorem affineInvariantCovInner_add_left {Ds : ℕ} (C : PDMatrix Ds)
    (X₁ X₂ X₃ : SymmMatrix Ds) :
    affineInvariantCovInner C (X₁ + X₂) X₃ =
      affineInvariantCovInner C X₁ X₃ + affineInvariantCovInner C X₂ X₃ := by
  rw [affineInvariantCovInner_def, affineInvariantCovInner_def, affineInvariantCovInner_def]
  simp only [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

theorem affineInvariantCovInner_smul_left {Ds : ℕ} (C : PDMatrix Ds) (c : ℝ)
    (X₁ X₂ : SymmMatrix Ds) :
    affineInvariantCovInner C (c • X₁) X₂ = c * affineInvariantCovInner C X₁ X₂ := by
  rw [affineInvariantCovInner_def, affineInvariantCovInner_def]
  simp only [selfAdjoint.val_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

private theorem affineInvariantCovInner_self_eq_sum_sq {Ds : ℕ} (C : PDMatrix Ds)
    (X : SymmMatrix Ds) :
    affineInvariantCovInner C X X =
      ∑ i : Fin Ds, ∑ j : Fin Ds,
        ((CFC.sqrt (PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
          CFC.sqrt (PDMatrix.toMatrix C)⁻¹) i j) ^ 2 := by
  let S := (PDMatrix.toMatrix C)⁻¹
  let M := CFC.sqrt S * (X : Matrix (Fin Ds) (Fin Ds) ℝ) * CFC.sqrt S
  have hM_symm : Mᵀ = M := (Matrix.isHermitian_sqrt_mul_mul_sqrt S X.isHermitian).eq
  have htrace : affineInvariantCovInner C X X = Matrix.trace (M * M) := by
    rw [affineInvariantCovInner_def]
    dsimp only [M, S]
    rw [C.inv_posDef.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (PDMatrix.toMatrix C)⁻¹]
    simp only [Matrix.mul_assoc]
  rw [htrace]
  change ∑ i : Fin Ds, (M * M) i i = ∑ i : Fin Ds, ∑ j : Fin Ds, (M i j) ^ 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM_symm i) j
  rw [hij, sq]

theorem affineInvariantCovInner_self_nonneg {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    0 ≤ affineInvariantCovInner C X X := by
  rw [affineInvariantCovInner_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem affineInvariantCovInner_self_eq_zero_iff {Ds : ℕ} (C : PDMatrix Ds)
    (X : SymmMatrix Ds) : affineInvariantCovInner C X X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [affineInvariantCovInner_self_eq_sum_sq] at h
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin Ds)),
        (∑ j : Fin Ds, ((CFC.sqrt (PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
          CFC.sqrt (PDMatrix.toMatrix C)⁻¹) i j) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h
    let S := (PDMatrix.toMatrix C)⁻¹
    let R := CFC.sqrt S
    have hR_unit : IsUnit R :=
      IsStrictlyPositive.isUnit_cfcSqrt _ C.inv_posDef.isStrictlyPositive
    have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    have hM0 : R * (X : Matrix (Fin Ds) (Fin Ds) ℝ) * R = 0 := by
      ext i j
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hX0 : (X : Matrix (Fin Ds) (Fin Ds) ℝ) = 0 := by
      calc
        (X : Matrix (Fin Ds) (Fin Ds) ℝ)
          = (R⁻¹ * R) * (X : Matrix (Fin Ds) (Fin Ds) ℝ) * (R * R⁻¹) := by
            rw [Matrix.nonsing_inv_mul R hR_det, Matrix.mul_nonsing_inv R hR_det,
              Matrix.one_mul, Matrix.mul_one]
        _ = R⁻¹ * (R * (X : Matrix (Fin Ds) (Fin Ds) ℝ) * R) * R⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
    exact Subtype.ext hX0
  · rintro rfl
    simp [affineInvariantCovInner_def]

/-- Canonical affine-invariant Riemannian metric on $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$:
$\langle \boldsymbol{\Lambda}_1 \mid \boldsymbol{\Lambda}_2 \rangle_{\boldsymbol{\Omega}} =
\sum_{j=1}^J \mathrm{tr}(\boldsymbol{\Theta}_{1,j}^{\intercal} \boldsymbol{\Theta}_{2,j}) +
\mathrm{tr}(\boldsymbol{P}_1^{\intercal} \boldsymbol{P}_2) +
\sum_{k=1}^K \mathrm{tr}(\boldsymbol{C}_k^{-1} \boldsymbol{X}_{1,k} \boldsymbol{C}_k^{-1}
\boldsymbol{X}_{2,k})$. -/
noncomputable def affineInvariantSGMMInner {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ : SGMMTangent Ds K J A) : ℝ :=
  (∑ j : Fin J, weightInner (Λ₁.dUpsilon j) (Λ₂.dUpsilon j)) +
    meanInner Λ₁.dMeans Λ₂.dMeans +
    ∑ k : Fin K, affineInvariantCovInner (Ω.covs k) (Λ₁.dCovs k) (Λ₂.dCovs k)

theorem affineInvariantSGMMInner_def {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω Λ₁ Λ₂ =
      (∑ j : Fin J, weightInner (Λ₁.dUpsilon j) (Λ₂.dUpsilon j)) +
        meanInner Λ₁.dMeans Λ₂.dMeans +
        ∑ k : Fin K, affineInvariantCovInner (Ω.covs k) (Λ₁.dCovs k) (Λ₂.dCovs k) := by rfl

theorem affineInvariantSGMMInner_symm {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω Λ₁ Λ₂ = affineInvariantSGMMInner Ω Λ₂ Λ₁ := by
  rw [affineInvariantSGMMInner_def, affineInvariantSGMMInner_def]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ weightInner_symm _ _
    · exact meanInner_symm _ _
  · exact Finset.sum_congr rfl fun k _ ↦ affineInvariantCovInner_symm _ _ _

theorem affineInvariantSGMMInner_add_left {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ₁ Λ₂ Λ₃ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω (Λ₁ + Λ₂) Λ₃ =
      affineInvariantSGMMInner Ω Λ₁ Λ₃ + affineInvariantSGMMInner Ω Λ₂ Λ₃ := by
  rw [affineInvariantSGMMInner_def, affineInvariantSGMMInner_def, affineInvariantSGMMInner_def]
  simp only [SGMMTangent.add_dUpsilon, SGMMTangent.add_dMeans, SGMMTangent.add_dCovs,
    Pi.add_apply, weightInner_add_left, meanInner_add_left, affineInvariantCovInner_add_left,
    Finset.sum_add_distrib]
  ring

theorem affineInvariantSGMMInner_smul_left {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (c : ℝ) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω (c • Λ₁) Λ₂ = c * affineInvariantSGMMInner Ω Λ₁ Λ₂ := by
  rw [affineInvariantSGMMInner_def, affineInvariantSGMMInner_def]
  simp only [SGMMTangent.smul_dUpsilon, SGMMTangent.smul_dMeans, SGMMTangent.smul_dCovs,
    Pi.smul_apply, weightInner_smul_left, meanInner_smul_left, affineInvariantCovInner_smul_left,
    ← Finset.mul_sum]
  ring

theorem affineInvariantSGMMInner_self_nonneg {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    0 ≤ affineInvariantSGMMInner Ω Λ Λ := by
  rw [affineInvariantSGMMInner_def]
  refine add_nonneg (add_nonneg ?_ (meanInner_self_nonneg Λ.dMeans))
    (Finset.sum_nonneg fun k _ ↦ affineInvariantCovInner_self_nonneg (Ω.covs k) (Λ.dCovs k))
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [weightInner_self_eq_frobeniusNormSq]
  exact frobeniusNormSq_nonneg (Λ.dUpsilon j)

@[simp]
theorem affineInvariantSGMMInner_self_eq_zero_iff {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω Λ Λ = 0 ↔ Λ = 0 := by
  rw [affineInvariantSGMMInner_def]
  have h1 : 0 ≤ ∑ j : Fin J, weightInner (Λ.dUpsilon j) (Λ.dUpsilon j) :=
    Finset.sum_nonneg fun j _ ↦ by
      rw [weightInner_self_eq_frobeniusNormSq]
      exact frobeniusNormSq_nonneg _
  have h2 : 0 ≤ meanInner Λ.dMeans Λ.dMeans := meanInner_self_nonneg Λ.dMeans
  have h3 : 0 ≤ ∑ k : Fin K, affineInvariantCovInner (Ω.covs k) (Λ.dCovs k) (Λ.dCovs k) :=
    Finset.sum_nonneg fun k _ ↦ affineInvariantCovInner_self_nonneg _ _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
      rw [weightInner_self_eq_frobeniusNormSq]
      exact frobeniusNormSq_nonneg _),
    meanInner_self_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ affineInvariantCovInner_self_nonneg _ _)]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hups, hmeans⟩, hcovs⟩
    have hups' : Λ.dUpsilon = 0 := funext fun j ↦ by
      have hj := hups j (Finset.mem_univ j)
      rwa [weightInner_self_eq_frobeniusNormSq, frobeniusNormSq_eq_zero_iff] at hj
    have hcovs' : Λ.dCovs = 0 := funext fun k ↦
      (affineInvariantCovInner_self_eq_zero_iff (Ω.covs k) (Λ.dCovs k)).mp
        (hcovs k (Finset.mem_univ k))
    exact SGMMTangent.ext hups' hmeans hcovs'
  · rintro rfl
    refine ⟨⟨fun j _ ↦ ?_, rfl⟩, fun k _ ↦ ?_⟩
    · rw [weightInner_self_eq_frobeniusNormSq]
      exact frobeniusNormSq_zero
    · exact (affineInvariantCovInner_self_eq_zero_iff (Ω.covs k) 0).mpr rfl

/-! ### Exact Levi-Civita Geodesic Parallel Transport on $\mathbb{S}_{++}^{D_s}$ and
$\mathfrak{M}_K$ -/

/-- The Levi-Civita geodesic parallel transport congruence factor
$\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2} \coloneqq
\boldsymbol{C}_1^{1/2} (\boldsymbol{C}_1^{-1/2} \boldsymbol{C}_2 \boldsymbol{C}_1^{-1/2})^{1/2}
\boldsymbol{C}_1^{-1/2}$ along the unique affine-invariant geodesic joining $\boldsymbol{C}_1$ to
$\boldsymbol{C}_2$ in $\mathbb{S}_{++}^{D_s}$. -/
noncomputable def spdParallelTransportMatrix {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    Matrix (Fin Ds) (Fin Ds) ℝ :=
  CFC.sqrt (PDMatrix.toMatrix C₁) *
    CFC.sqrt ((CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹ * PDMatrix.toMatrix C₂ *
      (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹) *
    (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹

theorem spdParallelTransportMatrix_def {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    spdParallelTransportMatrix C₁ C₂ =
      CFC.sqrt (PDMatrix.toMatrix C₁) *
        CFC.sqrt ((CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹ * PDMatrix.toMatrix C₂ *
          (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹) *
        (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹ := by rfl

@[simp]
theorem spdParallelTransportMatrix_self {Ds : ℕ} (C : PDMatrix Ds) :
    spdParallelTransportMatrix C C = 1 := by
  rw [spdParallelTransportMatrix_def]
  let R := CFC.sqrt (PDMatrix.toMatrix C)
  have hR_unit : IsUnit R :=
    IsStrictlyPositive.isUnit_cfcSqrt _ C.posDef.isStrictlyPositive
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_sq : R * R = PDMatrix.toMatrix C :=
    CFC.sqrt_mul_sqrt_self (PDMatrix.toMatrix C) (ha := C.posSemidef.nonneg)
  have hmid : R⁻¹ * PDMatrix.toMatrix C * R⁻¹ = 1 := by
    rw [← hR_sq]
    calc
      R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul R hR_det, Matrix.mul_nonsing_inv R hR_det,
        Matrix.one_mul]
  change R * CFC.sqrt (R⁻¹ * PDMatrix.toMatrix C * R⁻¹) * R⁻¹ = 1
  rw [hmid, (CFC.sqrt_eq_one_iff (1 : Matrix (Fin Ds) (Fin Ds) ℝ) (ha := zero_le_one)).mpr rfl,
    Matrix.mul_one, Matrix.mul_nonsing_inv R hR_det]

private lemma spdParallelTransportMatrix_middle_posDef {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    ((CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹ * PDMatrix.toMatrix C₂ *
      (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹).PosDef := by
  let R₁ := CFC.sqrt (PDMatrix.toMatrix C₁)
  have hR₁_symm : R₁ᵀ = R₁ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (PDMatrix.toMatrix C₁))).isHermitian
  have hR₁_unit : IsUnit R₁ :=
    IsStrictlyPositive.isUnit_cfcSqrt _ C₁.posDef.isStrictlyPositive
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁_unit
  have hR₁_inv_mul : R₁⁻¹ * R₁ = 1 := Matrix.nonsing_inv_mul R₁ hR₁_det
  have hR₁_inv_symm : (R₁⁻¹)ᵀ = R₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR₁_symm]
  have hinj : Function.Injective R₁⁻¹.vecMul := by
    intro v₁ v₂ hv
    have h1 : (v₁ ᵥ* R₁⁻¹) ᵥ* R₁ = (v₂ ᵥ* R₁⁻¹) ᵥ* R₁ := congrArg (· ᵥ* R₁) hv
    simpa [Matrix.vecMul_vecMul, hR₁_inv_mul] using h1
  have h := C₂.posDef.mul_mul_conjTranspose_same hinj
  simpa [R₁, Matrix.conjTranspose_eq_transpose_of_trivial, hR₁_inv_symm] using h

private lemma isUnit_spdParallelTransportMatrix {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    IsUnit (spdParallelTransportMatrix C₁ C₂) := by
  rw [spdParallelTransportMatrix_def]
  have hR₁ : IsUnit (CFC.sqrt (PDMatrix.toMatrix C₁)) :=
    IsStrictlyPositive.isUnit_cfcSqrt _ C₁.posDef.isStrictlyPositive
  have hW_pd := spdParallelTransportMatrix_middle_posDef C₁ C₂
  have hW : IsUnit (CFC.sqrt ((CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹ * PDMatrix.toMatrix C₂ *
      (CFC.sqrt (PDMatrix.toMatrix C₁))⁻¹)) :=
    IsStrictlyPositive.isUnit_cfcSqrt _ hW_pd.isStrictlyPositive
  exact (hR₁.mul hW).mul (Matrix.isUnit_nonsing_inv_iff.mpr hR₁)

/-- Congruence property of geodesic parallel transport:
$\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2} \boldsymbol{C}_1
\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2}^{\intercal} = \boldsymbol{C}_2$. -/
theorem spdParallelTransportMatrix_mul_cov_mul_transpose {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    spdParallelTransportMatrix C₁ C₂ * PDMatrix.toMatrix C₁ *
      (spdParallelTransportMatrix C₁ C₂)ᵀ = PDMatrix.toMatrix C₂ := by
  let R₁ := CFC.sqrt (PDMatrix.toMatrix C₁)
  let W := R₁⁻¹ * PDMatrix.toMatrix C₂ * R₁⁻¹
  let S := CFC.sqrt W
  have hR₁_symm : R₁ᵀ = R₁ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (PDMatrix.toMatrix C₁))).isHermitian
  have hR₁_sq : R₁ * R₁ = PDMatrix.toMatrix C₁ :=
    CFC.sqrt_mul_sqrt_self (PDMatrix.toMatrix C₁) (ha := C₁.posSemidef.nonneg)
  have hR₁_unit : IsUnit R₁ :=
    IsStrictlyPositive.isUnit_cfcSqrt _ C₁.posDef.isStrictlyPositive
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁_unit
  have hR₁_inv_mul : R₁⁻¹ * R₁ = 1 := Matrix.nonsing_inv_mul R₁ hR₁_det
  have hR₁_mul_inv : R₁ * R₁⁻¹ = 1 := Matrix.mul_nonsing_inv R₁ hR₁_det
  have hR₁_inv_symm : (R₁⁻¹)ᵀ = R₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR₁_symm]
  have hS_symm : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hS_sq : S * S = W :=
    CFC.sqrt_mul_sqrt_self W (ha :=
      (spdParallelTransportMatrix_middle_posDef C₁ C₂).posSemidef.nonneg)
  have hE : spdParallelTransportMatrix C₁ C₂ = R₁ * S * R₁⁻¹ := rfl
  have hEt : (spdParallelTransportMatrix C₁ C₂)ᵀ = R₁⁻¹ * S * R₁ := by
    rw [hE]
    simp only [Matrix.transpose_mul, hR₁_inv_symm, hS_symm, hR₁_symm, Matrix.mul_assoc]
  rw [hEt, hE, ← hR₁_sq]
  calc
    (R₁ * S * R₁⁻¹) * (R₁ * R₁) * (R₁⁻¹ * S * R₁)
      = R₁ * S * (R₁⁻¹ * R₁) * (R₁ * R₁⁻¹) * S * R₁ := by simp only [Matrix.mul_assoc]
    _ = R₁ * (S * S) * R₁ := by
        rw [hR₁_inv_mul, hR₁_mul_inv]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = R₁ * (R₁⁻¹ * PDMatrix.toMatrix C₂ * R₁⁻¹) * R₁ := by rw [hS_sq]
    _ = (R₁ * R₁⁻¹) * PDMatrix.toMatrix C₂ * (R₁⁻¹ * R₁) := by simp only [Matrix.mul_assoc]
    _ = PDMatrix.toMatrix C₂ := by rw [hR₁_mul_inv, hR₁_inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- Inverse-metric pullback identity for geodesic parallel transport:
$\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2}^{\intercal} \boldsymbol{C}_2^{-1}
\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2} = \boldsymbol{C}_1^{-1}$. -/
theorem transpose_mul_inv_mul_spdParallelTransportMatrix {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    (spdParallelTransportMatrix C₁ C₂)ᵀ * (PDMatrix.toMatrix C₂)⁻¹ *
      spdParallelTransportMatrix C₁ C₂ = (PDMatrix.toMatrix C₁)⁻¹ := by
  let E := spdParallelTransportMatrix C₁ C₂
  have hEt_det : IsUnit Eᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det E).mp (isUnit_spdParallelTransportMatrix C₁ C₂)
  have hEC₁ : E * PDMatrix.toMatrix C₁ = PDMatrix.toMatrix C₂ * (Eᵀ)⁻¹ := by
    calc
      E * PDMatrix.toMatrix C₁
        = E * PDMatrix.toMatrix C₁ * (Eᵀ * (Eᵀ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv Eᵀ hEt_det, Matrix.mul_one]
      _ = (E * PDMatrix.toMatrix C₁ * Eᵀ) * (Eᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = PDMatrix.toMatrix C₂ * (Eᵀ)⁻¹ := by rw [spdParallelTransportMatrix_mul_cov_mul_transpose]
  calc
    Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * E
      = (Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * E) *
          (PDMatrix.toMatrix C₁ * (PDMatrix.toMatrix C₁)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (PDMatrix.toMatrix C₁)
            ((Matrix.isUnit_iff_isUnit_det (PDMatrix.toMatrix C₁)).mp C₁.isUnit), Matrix.mul_one]
    _ = Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * (E * PDMatrix.toMatrix C₁) * (PDMatrix.toMatrix C₁)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * (PDMatrix.toMatrix C₂ * (Eᵀ)⁻¹) *
          (PDMatrix.toMatrix C₁)⁻¹ := by
          rw [hEC₁]
    _ = Eᵀ * ((PDMatrix.toMatrix C₂)⁻¹ * PDMatrix.toMatrix C₂) * (Eᵀ)⁻¹ *
          (PDMatrix.toMatrix C₁)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Eᵀ * (Eᵀ)⁻¹) * (PDMatrix.toMatrix C₁)⁻¹ := by
          rw [Matrix.nonsing_inv_mul (PDMatrix.toMatrix C₂)
            ((Matrix.isUnit_iff_isUnit_det (PDMatrix.toMatrix C₂)).mp C₂.isUnit), Matrix.mul_one]
    _ = (PDMatrix.toMatrix C₁)⁻¹ := by
          rw [Matrix.mul_nonsing_inv Eᵀ hEt_det, Matrix.one_mul]

/-- Geodesic parallel transport $\varphi_{\boldsymbol{C}_1 \to \boldsymbol{C}_2} \colon
T_{\boldsymbol{C}_1}\mathbb{S}_{++}^{D_s} \to T_{\boldsymbol{C}_2}\mathbb{S}_{++}^{D_s}$
acting on symmetric tangent matrices by $\boldsymbol{X} \mapsto
\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2} \boldsymbol{X}
\boldsymbol{E}_{\boldsymbol{C}_1 \to \boldsymbol{C}_2}^{\intercal}$. -/
noncomputable def spdParallelTransport {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) :
    SymmMatrix Ds →ₗ[ℝ] SymmMatrix Ds where
  toFun X :=
    SymmMatrix.ofIsSymm
      (spdParallelTransportMatrix C₁ C₂ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
        (spdParallelTransportMatrix C₁ C₂)ᵀ)
      (by
        have hX : (X : Matrix (Fin Ds) (Fin Ds) ℝ)ᵀ = X := X.isSymm.eq
        simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
          Matrix.mul_assoc])
  map_add' X₁ X₂ := by
    apply Subtype.ext
    refine (SymmMatrix.coe_ofIsSymm _ _).trans ?_
    refine Eq.trans ?_ (AddSubgroup.coe_add _ _ _).symm
    refine Eq.trans ?_
      (congrArg₂ (· + ·) (SymmMatrix.coe_ofIsSymm _ _).symm (SymmMatrix.coe_ofIsSymm _ _).symm)
    rw [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    refine (SymmMatrix.coe_ofIsSymm _ _).trans ?_
    refine Eq.trans ?_ (selfAdjoint.val_smul _ _).symm
    refine Eq.trans ?_ (congrArg (RingHom.id ℝ c • ·) (SymmMatrix.coe_ofIsSymm _ _).symm)
    rw [RingHom.id_apply, selfAdjoint.val_smul, Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem spdParallelTransport_apply {Ds : ℕ} (C₁ C₂ : PDMatrix Ds) (X : SymmMatrix Ds) :
    ((spdParallelTransport C₁ C₂ X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ) =
      spdParallelTransportMatrix C₁ C₂ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
        (spdParallelTransportMatrix C₁ C₂)ᵀ :=
  SymmMatrix.coe_ofIsSymm _ _

@[simp]
theorem spdParallelTransport_self {Ds : ℕ} (C : PDMatrix Ds) :
    spdParallelTransport C C = LinearMap.id := by
  ext X i j
  simp [spdParallelTransportMatrix_self]

/-- Geodesic parallel transport on $\mathbb{S}_{++}^{D_s}$ is an exact isometry for the
affine-invariant Riemannian metric. -/
theorem spdParallelTransport_isometry {Ds : ℕ} (C₁ C₂ : PDMatrix Ds)
    (X₁ X₂ : SymmMatrix Ds) :
    affineInvariantCovInner C₂ (spdParallelTransport C₁ C₂ X₁) (spdParallelTransport C₁ C₂ X₂) =
      affineInvariantCovInner C₁ X₁ X₂ := by
  let E := spdParallelTransportMatrix C₁ C₂
  rw [affineInvariantCovInner_def, affineInvariantCovInner_def]
  simp only [spdParallelTransport_apply]
  calc
    Matrix.trace
        ((PDMatrix.toMatrix C₂)⁻¹ * (E * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) * Eᵀ) *
          (PDMatrix.toMatrix C₂)⁻¹ * (E * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ) * Eᵀ))
      = Matrix.trace
          (((PDMatrix.toMatrix C₂)⁻¹ * (E * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) * Eᵀ) *
            (PDMatrix.toMatrix C₂)⁻¹ * (E * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ))) * Eᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          (Eᵀ * ((PDMatrix.toMatrix C₂)⁻¹ * (E * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) * Eᵀ) *
            (PDMatrix.toMatrix C₂)⁻¹ * (E * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ)))) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          ((Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * E) * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) *
            (Eᵀ * (PDMatrix.toMatrix C₂)⁻¹ * E) * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          ((PDMatrix.toMatrix C₁)⁻¹ * (X₁ : Matrix (Fin Ds) (Fin Ds) ℝ) *
            (PDMatrix.toMatrix C₁)⁻¹ * (X₂ : Matrix (Fin Ds) (Fin Ds) ℝ)) := by
          rw [transpose_mul_inv_mul_spdParallelTransportMatrix C₁ C₂]

/-- Levi-Civita geodesic parallel transport $\varphi_{\boldsymbol{\Omega}_1 \to
\boldsymbol{\Omega}_2} \colon T_{\boldsymbol{\Omega}_1}\mathfrak{M}_K \to
T_{\boldsymbol{\Omega}_2}\mathfrak{M}_K$ on the product manifold $\mathfrak{M}_K$. -/
noncomputable def canonicalSGMMParallelTransport {Ds K J : ℕ} {A : Type*}
    (Ω₁ Ω₂ : SGMMParams Ds K J A) : SGMMTangent Ds K J A →ₗ[ℝ] SGMMTangent Ds K J A where
  toFun Λ :=
    { dUpsilon := Λ.dUpsilon
      dMeans := Λ.dMeans
      dCovs := fun k ↦ spdParallelTransport (Ω₁.covs k) (Ω₂.covs k) (Λ.dCovs k) }
  map_add' Λ₁ Λ₂ := by ext <;> simp
  map_smul' c Λ := by ext <;> simp

@[simp]
theorem canonicalSGMMParallelTransport_dUpsilon {Ds K J : ℕ} {A : Type*}
    (Ω₁ Ω₂ : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    (canonicalSGMMParallelTransport Ω₁ Ω₂ Λ).dUpsilon = Λ.dUpsilon := by rfl

@[simp]
theorem canonicalSGMMParallelTransport_dMeans {Ds K J : ℕ} {A : Type*}
    (Ω₁ Ω₂ : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    (canonicalSGMMParallelTransport Ω₁ Ω₂ Λ).dMeans = Λ.dMeans := by rfl

@[simp]
theorem canonicalSGMMParallelTransport_dCovs {Ds K J : ℕ} {A : Type*}
    (Ω₁ Ω₂ : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) (k : Fin K) :
    (canonicalSGMMParallelTransport Ω₁ Ω₂ Λ).dCovs k =
      spdParallelTransport (Ω₁.covs k) (Ω₂.covs k) (Λ.dCovs k) := by rfl

@[simp]
theorem canonicalSGMMParallelTransport_self {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) :
    canonicalSGMMParallelTransport Ω Ω = LinearMap.id := by
  ext <;> simp

/-- Parallel transport on $\mathfrak{M}_K$ is an exact isometry for `affineInvariantSGMMInner`. -/
theorem canonicalSGMMParallelTransport_isometry {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω₁ Ω₂ : SGMMParams Ds K J A) (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω₂
        (canonicalSGMMParallelTransport Ω₁ Ω₂ Λ₁)
        (canonicalSGMMParallelTransport Ω₁ Ω₂ Λ₂) =
      affineInvariantSGMMInner Ω₁ Λ₁ Λ₂ := by
  rw [affineInvariantSGMMInner_def, affineInvariantSGMMInner_def]
  simp only [canonicalSGMMParallelTransport_dUpsilon, canonicalSGMMParallelTransport_dMeans,
    canonicalSGMMParallelTransport_dCovs, spdParallelTransport_isometry]

/-! ### Locally Rigid Global Second-Order SPD Retraction on $\mathbb{S}_{++}^{D_s}$ and
$\mathfrak{M}_K$ -/

private lemma posDef_spdRetraction {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    (PDMatrix.toMatrix C + (X : Matrix (Fin Ds) (Fin Ds) ℝ) +
      (1 / 2 : ℝ) • ((X : Matrix (Fin Ds) (Fin Ds) ℝ) * (PDMatrix.toMatrix C)⁻¹ *
        (X : Matrix (Fin Ds) (Fin Ds) ℝ))).PosDef := by
  let C₀ := PDMatrix.toMatrix C
  let X₀ : Matrix (Fin Ds) (Fin Ds) ℝ := X
  have hC₀_det : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp C.isUnit
  have hherm : (C₀ + X₀ + (1 / 2 : ℝ) • (X₀ * C₀⁻¹ * X₀)).IsHermitian := by
    have hquad : (X₀ * C₀⁻¹ * X₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        X.isHermitian.eq, C.inv_posDef.isHermitian.eq, Matrix.mul_assoc]
    exact (C.isHermitian.add X.isHermitian).add (hquad.smul (star_trivial (1 / 2 : ℝ)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  rw [star_trivial]
  let w := C₀ *ᵥ v + X₀ *ᵥ v
  have hCinv_w : C₀⁻¹ *ᵥ w = v + C₀⁻¹ *ᵥ (X₀ *ᵥ v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C₀ hC₀_det,
      Matrix.one_mulVec]
  have hC_symm : v ᵥ* C₀ = C₀ *ᵥ v := by
    rw [← Matrix.mulVec_transpose, C.isSymm.eq]
  have hX_symm : v ᵥ* X₀ = X₀ *ᵥ v := by
    rw [← Matrix.mulVec_transpose, X.isSymm.eq]
  have h1 : (C₀ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (C₀ *ᵥ v) := dotProduct_comm _ _
  have h2 : (C₀ *ᵥ v) ⬝ᵥ (C₀⁻¹ *ᵥ (X₀ *ᵥ v)) = v ⬝ᵥ (X₀ *ᵥ v) := by
    rw [← hC_symm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv C₀ hC₀_det, Matrix.vecMul_one]
  have h3 : (X₀ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (X₀ *ᵥ v) := dotProduct_comm _ _
  have h4 : (X₀ *ᵥ v) ⬝ᵥ (C₀⁻¹ *ᵥ (X₀ *ᵥ v)) = v ⬝ᵥ ((X₀ * C₀⁻¹ * X₀) *ᵥ v) := by
    calc
      (X₀ *ᵥ v) ⬝ᵥ (C₀⁻¹ *ᵥ (X₀ *ᵥ v))
        = (v ᵥ* X₀) ⬝ᵥ (C₀⁻¹ *ᵥ (X₀ *ᵥ v)) := by rw [hX_symm]
      _ = (v ᵥ* X₀) ⬝ᵥ ((C₀⁻¹ * X₀) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (X₀ *ᵥ ((C₀⁻¹ * X₀) *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ ((X₀ * C₀⁻¹ * X₀) *ᵥ v) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hw_quad : w ⬝ᵥ (C₀⁻¹ *ᵥ w) =
      v ⬝ᵥ (C₀ *ᵥ v) + 2 * (v ⬝ᵥ (X₀ *ᵥ v)) + v ⬝ᵥ ((X₀ * C₀⁻¹ * X₀) *ᵥ v) := by
    rw [hCinv_w, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, h3, h4]
    ring
  have hquad_id :
      v ⬝ᵥ ((C₀ + X₀ + (1 / 2 : ℝ) • (X₀ * C₀⁻¹ * X₀)) *ᵥ v) =
        (1 / 2 : ℝ) * (v ⬝ᵥ (C₀ *ᵥ v)) + (1 / 2 : ℝ) * (w ⬝ᵥ (C₀⁻¹ *ᵥ w)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hw_quad]
    ring
  rw [hquad_id]
  have hpos : 0 < v ⬝ᵥ (C₀ *ᵥ v) := by
    simpa [star_trivial] using C.posDef.dotProduct_mulVec_pos hv
  have hnonneg : 0 ≤ w ⬝ᵥ (C₀⁻¹ *ᵥ w) := by
    simpa [star_trivial] using C.inv_posDef.posSemidef.dotProduct_mulVec_nonneg w
  linarith

/-- Globally positive-definite second-order retraction on $\mathbb{S}_{++}^{D_s}$:
$R_{\boldsymbol{C}}(\boldsymbol{X}) \coloneqq \boldsymbol{C} + \boldsymbol{X} +
\frac{1}{2} \boldsymbol{X} \boldsymbol{C}^{-1} \boldsymbol{X} \in \mathbb{S}_{++}^{D_s}$. -/
noncomputable def spdRetraction {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds) : PDMatrix Ds :=
  PDMatrix.ofPosDef
    (PDMatrix.toMatrix C + (X : Matrix (Fin Ds) (Fin Ds) ℝ) +
      (1 / 2 : ℝ) • ((X : Matrix (Fin Ds) (Fin Ds) ℝ) * (PDMatrix.toMatrix C)⁻¹ *
        (X : Matrix (Fin Ds) (Fin Ds) ℝ)))
    (posDef_spdRetraction C X)

@[simp]
theorem spdRetraction_toMatrix {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    PDMatrix.toMatrix (spdRetraction C X) =
      PDMatrix.toMatrix C + (X : Matrix (Fin Ds) (Fin Ds) ℝ) +
        (1 / 2 : ℝ) • ((X : Matrix (Fin Ds) (Fin Ds) ℝ) * (PDMatrix.toMatrix C)⁻¹ *
          (X : Matrix (Fin Ds) (Fin Ds) ℝ)) := by
  simp [spdRetraction, PDMatrix.toMatrix_ofPosDef]

@[simp]
theorem spdRetraction_zero {Ds : ℕ} (C : PDMatrix Ds) : spdRetraction C 0 = C := by
  apply PDMatrix.ext
  simp

/-- Local rigidity $D R_{\boldsymbol{C}}(\boldsymbol{0}) = \mathrm{id}$ of `spdRetraction`:
$\left.\frac{d}{dt}\right|_{t=0} R_{\boldsymbol{C}}(t \boldsymbol{X}) = \boldsymbol{X}$. -/
theorem hasDerivAt_spdRetraction {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    HasDerivAt (fun t : ℝ ↦ PDMatrix.toMatrix (spdRetraction C (t • X)))
      (X : Matrix (Fin Ds) (Fin Ds) ℝ) 0 := by
  let X₀ : Matrix (Fin Ds) (Fin Ds) ℝ := X
  let Q := X₀ * (PDMatrix.toMatrix C)⁻¹ * X₀
  have hfun : (fun t : ℝ ↦ PDMatrix.toMatrix (spdRetraction C (t • X))) =
      fun t : ℝ ↦ PDMatrix.toMatrix C + t • X₀ + ((1 / 2 : ℝ) * (t * t)) • Q := by
    ext t i j
    simp [X₀, Q, smul_smul]
  rw [hfun]
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ PDMatrix.toMatrix C i j) 0 0 :=
      hasDerivAt_const 0 (PDMatrix.toMatrix C i j)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * X₀ i j) (1 * X₀ i j) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (X₀ i j)
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * t) * Q i j)
        (((1 / 2 : ℝ) * (1 * 0 + 0 * 1)) * Q i j) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (1 / 2 : ℝ)).mul_const
        (Q i j)
    have hsum := (h1.add h2).add h3
    have hderiv : 0 + 1 * X₀ i j + (1 / 2 : ℝ) * (1 * 0 + 0 * 1) * Q i j = X₀ i j := by ring
    rw [hderiv] at hsum
    exact hsum

/-- Componentwise retraction $R_{\boldsymbol{\Omega}}(\boldsymbol{\Lambda}) \in \mathfrak{M}_K$
combining Euclidean additive retractions $R_{\boldsymbol{\Upsilon}_j}(\boldsymbol{\Theta}_j) =
\boldsymbol{\Upsilon}_j + \boldsymbol{\Theta}_j$ and $R_{\boldsymbol{M}}(\boldsymbol{P}) =
\boldsymbol{M} + \boldsymbol{P}$ with the positive-definite covariance retraction
$R_{\boldsymbol{C}_k}(\boldsymbol{X}_k) \in \mathbb{S}_{++}^{D_s}$. -/
noncomputable def canonicalSGMMRetraction {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) : SGMMParams Ds K J A where
  upsilon := Ω.upsilon + Λ.dUpsilon
  means := Ω.means + Λ.dMeans
  covs := fun k ↦ spdRetraction (Ω.covs k) (Λ.dCovs k)

@[simp]
theorem canonicalSGMMRetraction_upsilon {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    (canonicalSGMMRetraction Ω Λ).upsilon = Ω.upsilon + Λ.dUpsilon := by rfl

@[simp]
theorem canonicalSGMMRetraction_means {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    (canonicalSGMMRetraction Ω Λ).means = Ω.means + Λ.dMeans := by rfl

@[simp]
theorem canonicalSGMMRetraction_covs {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) (k : Fin K) :
    (canonicalSGMMRetraction Ω Λ).covs k = spdRetraction (Ω.covs k) (Λ.dCovs k) := by rfl

@[simp]
theorem canonicalSGMMRetraction_zero {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) : canonicalSGMMRetraction Ω 0 = Ω := by
  ext <;> simp

/-! ### Canonical Affine-Invariant Riemannian Structure on $\mathfrak{M}_K$ -/

/-- Canonical affine-invariant Riemannian structure on the S-GMM parameter manifold
$\mathfrak{M}_K$, equipping $\mathfrak{M}_K$ with the affine-invariant Riemannian metric,
Levi-Civita geodesic parallel transport, and locally rigid second-order SPD retraction. -/
noncomputable def canonicalSGMMRiemannianStructure (Ds K J : ℕ) (A : Type*) [Fintype A] :
    SGMMRiemannianStructure Ds K J A where
  inner := affineInvariantSGMMInner
  inner_symm := affineInvariantSGMMInner_symm
  inner_add_left := affineInvariantSGMMInner_add_left
  inner_smul_left := affineInvariantSGMMInner_smul_left
  inner_self_nonneg := affineInvariantSGMMInner_self_nonneg
  inner_self_eq_zero := affineInvariantSGMMInner_self_eq_zero_iff
  parallelTransport := canonicalSGMMParallelTransport
  parallelTransport_self := canonicalSGMMParallelTransport_self
  parallelTransport_isometry := canonicalSGMMParallelTransport_isometry
  retraction := canonicalSGMMRetraction
  retraction_zero := canonicalSGMMRetraction_zero

@[simp]
theorem canonicalSGMMRiemannianStructure_inner (Ds K J : ℕ) (A : Type*) [Fintype A] :
    (canonicalSGMMRiemannianStructure Ds K J A).inner = affineInvariantSGMMInner := by rfl

@[simp]
theorem canonicalSGMMRiemannianStructure_parallelTransport (Ds K J : ℕ) (A : Type*) [Fintype A] :
    (canonicalSGMMRiemannianStructure Ds K J A).parallelTransport =
      canonicalSGMMParallelTransport := by rfl

@[simp]
theorem canonicalSGMMRiemannianStructure_retraction (Ds K J : ℕ) (A : Type*) [Fintype A] :
    (canonicalSGMMRiemannianStructure Ds K J A).retraction =
      canonicalSGMMRetraction := by rfl

noncomputable instance instInhabitedSGMMRiemannianStructure
    (Ds K J : ℕ) (A : Type*) [Fintype A] :
    Inhabited (SGMMRiemannianStructure Ds K J A) :=
  ⟨canonicalSGMMRiemannianStructure Ds K J A⟩

end Papers.arxiv_2509_14585
