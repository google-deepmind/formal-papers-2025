module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Ivan Markovsky, Alberto
   Padoan, Florian Dörfler, "Gaussian behaviors: representations and data-driven control",
   arXiv:2504.15838 (v2), https://arxiv.org/abs/2504.15838, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Behaviors: Core Definitions and Predictive Cost Structure

This module defines the fundamental mathematical objects for finite-length Gaussian behaviors
and Gaussian predictive control from András Sasfi, Ivan Markovsky, Alberto Padoan, and
Florian Dörfler, *"Gaussian behaviors: representations and data-driven control"*
(`arXiv:2504.15838v2`).

## Main declarations

- `Papers.arxiv_2504_15838.weightedNormSq`: Matrix-weighted quadratic form `⟪x, M x⟫ = xᵀ M x`.
- `Papers.arxiv_2504_15838.GaussianBehavior`: Finite-length Gaussian trajectory model
  `𝒩(μ, S)` on `EuclideanSpace ℝ ι` with positive-semidefinite covariance `S`.
- `Papers.arxiv_2504_15838.GaussianBehavior.IsLinear`: Linearity condition `μ ∈ im(B)` with
  `B` full column rank and `d < card ι`.
- `Papers.arxiv_2504_15838.predictiveMean`, `Papers.arxiv_2504_15838.predictiveCov`, and
  `Papers.arxiv_2504_15838.GaussianBehavior.predictive`: Conditional Gaussian predictive
  distribution `𝒩(μ_pred, S_pred)` given free trajectory variables.
- `Papers.arxiv_2504_15838.controlCost` and `Papers.arxiv_2504_15838.expectedControlCost`:
  Stage-aggregated quadratic tracking cost `J(w_f)` and its Gaussian expectation
  `𝔼_{𝒩(μ_y, S_y)}[J([u_f; y])] = ‖u_f - u_ref‖_R² + ‖μ_y - y_ref‖_Q² + tr(Q S_y)`.

## Source correspondence

- Section II.A (`main.tex:133–138`): `weightedNormSq`.
- Section II.D (`main.tex:195–201`): `controlCost`.
- Definition 1 (`\label{def:cov_model}`, `main.tex:244–255`):
  `GaussianBehavior`, `GaussianBehavior.IsLinear`.
- Section III.A (`\label{sec:pred}`,
  `main.tex:264–286`): `predictiveMean`, `predictiveCov`, `GaussianBehavior.predictive`.
- Section IV (`main.tex:415–420`, `444`): `expectedControlCost`, `expectedControlCost_eq`.

## Formalization Notes

- In `main.tex:137`, the weighted quadratic form is written `‖x‖_M = xᵀ M x` without the square
  on the left-hand side, whereas equations `(7)`, `(8)`, `(10)`, `(12)`, `(14)`, `(19)` write
  `‖x‖_M² = xᵀ M x`; `weightedNormSq M x` formalizes `xᵀ M x`.
- In `main.tex:444`, the output tracking term in the expected cost is printed as
  `‖μ̂_pred - y_ref‖_R²` instead of `‖μ̂_pred - y_ref‖_Q²`; `expectedControlCost_eq` uses `Q`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2504_15838

section QuadraticForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-weighted quadratic form `⟪x, M x⟫ = xᵀ M x` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def weightedNormSq (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, M.toEuclideanLin x⟫

/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq M x = ⟪x, M.toEuclideanLin x⟫ := rfl

/-- Coordinate dot-product representation `x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)` of `weightedNormSq`. -/
theorem weightedNormSq_eq_dotProduct (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq M x = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [weightedNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  congr 1

/-- Evaluating `weightedNormSq` at `0` gives `0`. -/
@[simp]
theorem weightedNormSq_zero_right (M : Matrix ι ι ℝ) : weightedNormSq M 0 = 0 := by
  simp [weightedNormSq_def]

/-- Evaluating `weightedNormSq` with the zero matrix gives `0`. -/
@[simp]
theorem weightedNormSq_zero_left (x : EuclideanSpace ℝ ι) : weightedNormSq 0 x = 0 := by
  simp [weightedNormSq_def]

/-- Evaluating `weightedNormSq` with the identity matrix gives `‖x‖ ^ 2`. -/
@[simp]
theorem weightedNormSq_one (x : EuclideanSpace ℝ ι) : weightedNormSq 1 x = ‖x‖ ^ 2 := by
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [weightedNormSq_def, hone, real_inner_self_eq_norm_sq]

/-- Scalar multiplication in the matrix argument pulls out of `weightedNormSq`. -/
@[simp]
theorem weightedNormSq_smul (c : ℝ) (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (c • M) x = c * weightedNormSq M x := by
  simp [weightedNormSq_def, map_smul, inner_smul_right]

/-- Matrix addition distributes over `weightedNormSq`. -/
theorem weightedNormSq_add_left (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (M + N) x = weightedNormSq M x + weightedNormSq N x := by
  simp [weightedNormSq_def, map_add, inner_add_right]

/-- Matrix subtraction distributes over `weightedNormSq`. -/
theorem weightedNormSq_sub_left (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (M - N) x = weightedNormSq M x - weightedNormSq N x := by
  simp [weightedNormSq_def, map_sub, inner_sub_right]

/-- Negating the vector argument leaves `weightedNormSq` unchanged. -/
@[simp]
theorem weightedNormSq_neg_right (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq M (-x) = weightedNormSq M x := by
  simp [weightedNormSq_def]

/-- Nonnegativity of `weightedNormSq M x` when `M` is positive semidefinite. -/
theorem Matrix.PosSemidef.weightedNormSq_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ weightedNormSq M x := by
  rw [weightedNormSq_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `weightedNormSq M x` for `x ≠ 0` when `M` is positive definite. -/
theorem Matrix.PosDef.weightedNormSq_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : 0 < weightedNormSq M x := by
  rw [weightedNormSq_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa using hM.dotProduct_mulVec_pos hx'

/-- Bilateral expansion of `weightedNormSq M (x + y)` for symmetric `M`. -/
theorem weightedNormSq_add_right_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    weightedNormSq M (x + y) =
      weightedNormSq M x + 2 * ⟪x, M.toEuclideanLin y⟫ + weightedNormSq M y := by
  have hcomm : ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫ := by
    have hsym : M.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
    exact (hsym y x).symm.trans (real_inner_comm _ _)
  simp only [weightedNormSq_def, map_add, inner_add_left, inner_add_right, hcomm]
  ring

/-- Bilateral expansion of `weightedNormSq M (x - y)` for symmetric `M`. -/
theorem weightedNormSq_sub_right_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    weightedNormSq M (x - y) =
      weightedNormSq M x - 2 * ⟪x, M.toEuclideanLin y⟫ + weightedNormSq M y := by
  have h := weightedNormSq_add_right_of_isSymm hM x (-y)
  simpa [sub_eq_add_neg, map_neg, inner_neg_right] using h

end QuadraticForm

section GaussianBehaviorDefs

/-- A finite-length Gaussian behavior on trajectory coordinates `ι`,
specifying a mean vector `mean : EuclideanSpace ℝ ι` and a positive-semidefinite covariance
matrix `cov : Matrix ι ι ℝ`. -/
@[ext]
structure GaussianBehavior (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Mean trajectory vector `μ_t^w`. -/
  mean : EuclideanSpace ℝ ι
  /-- Trajectory covariance matrix `S_t^w ∈ 𝕊_{≥ 0}`. -/
  cov : Matrix ι ι ℝ
  /-- Positive semidefiniteness of the covariance matrix. -/
  cov_posSemidef : cov.PosSemidef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multivariate Gaussian probability law `𝒩(gb.mean, gb.cov)` induced by a
`GaussianBehavior`. -/
@[expose] noncomputable def GaussianBehavior.law (gb : GaussianBehavior ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian gb.mean gb.cov

/-- Definitional unfolding of `GaussianBehavior.law`. -/
theorem GaussianBehavior.law_def (gb : GaussianBehavior ι) :
    gb.law = multivariateGaussian gb.mean gb.cov := rfl

/-- Every `GaussianBehavior` induces a probability measure on `EuclideanSpace ℝ ι`. -/
noncomputable instance GaussianBehavior.instIsProbabilityMeasure (gb : GaussianBehavior ι) :
    IsProbabilityMeasure gb.law := by
  rw [GaussianBehavior.law_def]
  infer_instance

/-- Every `GaussianBehavior` induces a Gaussian measure on `EuclideanSpace ℝ ι`. -/
instance GaussianBehavior.instIsGaussian (gb : GaussianBehavior ι) :
    IsGaussian gb.law := by
  rw [GaussianBehavior.law_def]
  infer_instance

/-- The Bochner mean of `gb.law` equals `gb.mean`. -/
@[simp]
theorem GaussianBehavior.integral_id (gb : GaussianBehavior ι) :
    ∫ w, w ∂gb.law = gb.mean :=
  integral_id_multivariateGaussian

/-- The covariance matrix of `gb.law` equals `gb.cov`. -/
@[simp]
theorem GaussianBehavior.covMatrix_law (gb : GaussianBehavior ι) :
    TauCeti.covMatrix gb.law = gb.cov :=
  TauCeti.Probability.covMatrix_multivariateGaussian gb.mean gb.cov_posSemidef

/-- A Gaussian behavior is *linear* relative to a full-column-rank
basis matrix `B : Matrix ι κ ℝ` with `card κ < card ι` if its mean lies in `im(B)`. -/
def GaussianBehavior.IsLinear {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (gb : GaussianBehavior ι) : Prop :=
  Fintype.card κ < Fintype.card ι ∧
    Function.Injective B.mulVec ∧
    gb.mean ∈ LinearMap.range B.toEuclideanLin

/-- Characterization of `GaussianBehavior.IsLinear`. -/
theorem GaussianBehavior.isLinear_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (gb : GaussianBehavior ι) :
    gb.IsLinear B ↔
      Fintype.card κ < Fintype.card ι ∧
        Function.Injective B.mulVec ∧
        gb.mean ∈ LinearMap.range B.toEuclideanLin := Iff.rfl

end GaussianBehaviorDefs

section PredictionDefs

/-- Conditional predictive mean `\label{eq:pred_mean_theory}`:
`μ_pred = μ_dep + S_df S_ff† (w_free - μ_free)`. -/
@[expose] noncomputable def predictiveMean
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    (μ_free : EuclideanSpace ℝ ι_free) (μ_dep : EuclideanSpace ℝ ι_dep)
    (S_ff : Matrix ι_free ι_free ℝ) (S_df : Matrix ι_dep ι_free ℝ)
    (w_free : EuclideanSpace ℝ ι_free) : EuclideanSpace ℝ ι_dep :=
  μ_dep + (S_df * S_ff.pinv).toEuclideanLin (w_free - μ_free)

/-- Definitional unfolding of `predictiveMean`. -/
theorem predictiveMean_def
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    (μ_free : EuclideanSpace ℝ ι_free) (μ_dep : EuclideanSpace ℝ ι_dep)
    (S_ff : Matrix ι_free ι_free ℝ) (S_df : Matrix ι_dep ι_free ℝ)
    (w_free : EuclideanSpace ℝ ι_free) :
    predictiveMean μ_free μ_dep S_ff S_df w_free =
      μ_dep + (S_df * S_ff.pinv).toEuclideanLin (w_free - μ_free) := rfl

/-- Conditional predictive covariance `\label{eq:pred_var_theory}`:
`S_pred = S_dd - S_df S_ff† S_dfᵀ`. -/
@[expose] noncomputable def predictiveCov
    {ι_free ι_dep : Type*} [Fintype ι_free]
    (S_ff : Matrix ι_free ι_free ℝ) (S_df : Matrix ι_dep ι_free ℝ)
    (S_dd : Matrix ι_dep ι_dep ℝ) : Matrix ι_dep ι_dep ℝ :=
  S_dd - S_df * S_ff.pinv * S_dfᵀ

/-- Definitional unfolding of `predictiveCov`. -/
theorem predictiveCov_def
    {ι_free ι_dep : Type*} [Fintype ι_free]
    (S_ff : Matrix ι_free ι_free ℝ) (S_df : Matrix ι_dep ι_free ℝ)
    (S_dd : Matrix ι_dep ι_dep ℝ) :
    predictiveCov S_ff S_df S_dd = S_dd - S_df * S_ff.pinv * S_dfᵀ := rfl

/-- By Albert's generalized Schur complement theorem, the conditional covariance
`S_dd - S_df S_ff† S_dfᵀ` of any positive-semidefinite joint covariance matrix is
positive semidefinite. -/
theorem predictiveCov_posSemidef_of_fromBlocks
    {ι_free ι_dep : Type*} [Fintype ι_free]
    {S_ff : Matrix ι_free ι_free ℝ} {S_df : Matrix ι_dep ι_free ℝ}
    {S_dd : Matrix ι_dep ι_dep ℝ}
    (hS : (Matrix.fromBlocks S_ff S_dfᵀ S_df S_dd).PosSemidef) :
    (predictiveCov S_ff S_df S_dd).PosSemidef := by
  classical
  exact ((Matrix.posSemidef_fromBlocks_transpose_iff_pinv₁₁ S_ff S_dfᵀ S_dd).mp hS).2.2

/-- The predictive `GaussianBehavior` of dependent variables `ι_dep` conditioned on
`w_free : EuclideanSpace ℝ ι_free`. -/
@[expose] noncomputable def GaussianBehavior.predictive
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    [Fintype ι_dep] [DecidableEq ι_dep]
    (gb : GaussianBehavior (ι_free ⊕ ι_dep))
    (w_free : EuclideanSpace ℝ ι_free) : GaussianBehavior ι_dep where
  mean := predictiveMean
    (WithLp.toLp 2 (fun i ↦ gb.mean.ofLp (Sum.inl i)))
    (WithLp.toLp 2 (fun j ↦ gb.mean.ofLp (Sum.inr j)))
    (gb.cov.toBlocks₁₁)
    (gb.cov.toBlocks₂₁)
    w_free
  cov := predictiveCov gb.cov.toBlocks₁₁ gb.cov.toBlocks₂₁ gb.cov.toBlocks₂₂
  cov_posSemidef := by
    refine predictiveCov_posSemidef_of_fromBlocks ?_
    have hsymm : gb.cov.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp gb.cov_posSemidef.isHermitian
    have h12 : gb.cov.toBlocks₁₂ = gb.cov.toBlocks₂₁ᵀ := by
      ext i j
      exact (congrFun (congrFun hsymm (Sum.inl i)) (Sum.inr j)).symm
    have hblocks : Matrix.fromBlocks gb.cov.toBlocks₁₁ gb.cov.toBlocks₂₁ᵀ
        gb.cov.toBlocks₂₁ gb.cov.toBlocks₂₂ = gb.cov := by
      rw [← h12, Matrix.fromBlocks_toBlocks]
    rw [hblocks]
    exact gb.cov_posSemidef

/-- Predictive mean accessor for `GaussianBehavior.predictive`. -/
@[simp]
theorem GaussianBehavior.predictive_mean
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    [Fintype ι_dep] [DecidableEq ι_dep]
    (gb : GaussianBehavior (ι_free ⊕ ι_dep))
    (w_free : EuclideanSpace ℝ ι_free) :
    (gb.predictive w_free).mean =
      predictiveMean
        (WithLp.toLp 2 (fun i ↦ gb.mean.ofLp (Sum.inl i)))
        (WithLp.toLp 2 (fun j ↦ gb.mean.ofLp (Sum.inr j)))
        gb.cov.toBlocks₁₁ gb.cov.toBlocks₂₁ w_free := rfl

/-- Predictive covariance accessor for `GaussianBehavior.predictive`. -/
@[simp]
theorem GaussianBehavior.predictive_cov
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    [Fintype ι_dep] [DecidableEq ι_dep]
    (gb : GaussianBehavior (ι_free ⊕ ι_dep))
    (w_free : EuclideanSpace ℝ ι_free) :
    (gb.predictive w_free).cov =
      predictiveCov gb.cov.toBlocks₁₁ gb.cov.toBlocks₂₁ gb.cov.toBlocks₂₂ := rfl

end PredictionDefs

section ControlCost

variable {ι_u ι_y : Type*} [Fintype ι_u] [DecidableEq ι_u]
  [Fintype ι_y] [DecidableEq ι_y]

/-- Stage-aggregated quadratic tracking cost
`J(w_f) = ‖u_f - u_ref‖_R² + ‖y_f - y_ref‖_Q²` (`main.tex:197`). -/
@[expose] noncomputable def controlCost
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (u_f : EuclideanSpace ℝ ι_u) (y_f : EuclideanSpace ℝ ι_y) : ℝ :=
  weightedNormSq R (u_f - u_ref) + weightedNormSq Q (y_f - y_ref)

/-- Definitional unfolding of `controlCost`. -/
theorem controlCost_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (u_f : EuclideanSpace ℝ ι_u) (y_f : EuclideanSpace ℝ ι_y) :
    controlCost R Q u_ref y_ref u_f y_f =
      weightedNormSq R (u_f - u_ref) + weightedNormSq Q (y_f - y_ref) := rfl

/-- Expected quadratic tracking cost `𝔼_{𝒩(μ_y, S_y)}[J([u_f; y])]` (`main.tex:417`, `441`). -/
@[expose] noncomputable def expectedControlCost
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (u_f : EuclideanSpace ℝ ι_u)
    (μ_y : EuclideanSpace ℝ ι_y) (S_y : Matrix ι_y ι_y ℝ) : ℝ :=
  ∫ y, controlCost R Q u_ref y_ref u_f y ∂(multivariateGaussian μ_y S_y)

/-- Definitional unfolding of `expectedControlCost`. -/
theorem expectedControlCost_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (u_f : EuclideanSpace ℝ ι_u)
    (μ_y : EuclideanSpace ℝ ι_y) (S_y : Matrix ι_y ι_y ℝ) :
    expectedControlCost R Q u_ref y_ref u_f μ_y S_y =
      ∫ y, controlCost R Q u_ref y_ref u_f y ∂(multivariateGaussian μ_y S_y) := rfl

/-- Exact closed-form decomposition of the expected Gaussian quadratic tracking cost
(`main.tex:444`, `500`) for symmetric `Q` and positive-semidefinite `S_y`:
`𝔼_{𝒩(μ_y, S_y)}[J([u_f; y])] = ‖u_f - u_ref‖_R² + ‖μ_y - y_ref‖_Q² + tr(Q S_y)`. -/
theorem expectedControlCost_eq
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (u_f : EuclideanSpace ℝ ι_u)
    (μ_y : EuclideanSpace ℝ ι_y) {S_y : Matrix ι_y ι_y ℝ} (hS : S_y.PosSemidef) :
    expectedControlCost R Q u_ref y_ref u_f μ_y S_y =
      weightedNormSq R (u_f - u_ref) + weightedNormSq Q (μ_y - y_ref) + (Q * S_y).trace := by
  let P := multivariateGaussian μ_y S_y
  have hmem : MemLp id 2 P := IsGaussian.memLp_two_id
  have hint_quad : Integrable (fun y : EuclideanSpace ℝ ι_y ↦ weightedNormSq Q (y - y_ref)) P :=
    InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hmem Q y_ref
  rw [expectedControlCost_def]
  simp_rw [controlCost_def]
  rw [integral_add (integrable_const _) hint_quad, integral_const, probReal_univ, one_smul]
  have hmoment := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hmem hQ y_ref
  change ∫ y, weightedNormSq Q (y - y_ref) ∂P =
      (Q * TauCeti.covMatrix P).trace + weightedNormSq Q ((∫ y, y ∂P) - y_ref) at hmoment
  rw [hmoment, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ_y hS]
  ring

end ControlCost

end Papers.arxiv_2504_15838
