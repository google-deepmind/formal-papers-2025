module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Julianne Chung, Matthias Chung,
   "A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization",
   arXiv:2501.14636 (v1), https://arxiv.org/abs/2501.14636v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14636.ProbabilisticMoments
public import Papers.arxiv_2501_14636.TruncatedSVD

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Autoencoders: Bayes Risk and Empirical Bayes Risk Minimization

Formalization of Section 3.1 of Hart, Chung, and Chung, *"A Paired Autoencoder Framework for
Inverse Problems via Bayes Risk Minimization"* (`arXiv:2501.14636v1`):

1. **Linear autoencoder architecture and gauge invariance**:
   - `LinearAutoencoder`, `LinearAutoencoder.eval`, `LinearAutoencoder.apply`,
     `LinearAutoencoder.gaugeTransform`, and `exists_linearAutoencoder_eval_eq_iff_rank_le`.
2. **Bayes risk minimization for linear autoencoders (Section 3.1.1)**:
   - `integral_norm_toEuclideanLin_sub_self_sq_eq_frobenius` and
     `bayesLinearAutoencoderRisk_eq_frobenius`: expected squared reconstruction error as a
     Frobenius-norm objective `‖Y * L - L‖ ^ 2`.
   - `optimalLinearAutoencoder` and `eval_optimalLinearAutoencoder`: gauge-parameterized optimal
     encoder–decoder pairs `(K⁻¹ * U_rᵀ, U_r * K)`.
   - `rank_optimalProj`, `optimalProj_frobenius_norm_sq`, `optimalProj_frobenius_norm`,
     `optimalProj_mul_eq_truncatedSVD`, `optimalProj_frobenius_sq_le`, `optimalProj_frobenius_le`,
     `optimalProj_norm_sq_le_of_minimizer`, `optimalProj_norm_le_of_minimizer`,
     `optimalProj_unique_iff`, `bayesLinearAutoencoder_fullRank_opt`, and
     `bayesLinearAutoencoder_prob_opt`: full-rank square optimality, minimal Frobenius norm among
     minimizers, exact uniqueness characterization (`r = n` or `σ_r(L) < σ_{r - 1}(L)`), and
     probabilistic Bayes risk optimality.
3. **Empirical Bayes risk minimization (Section 3.1.2)**:
   - `sampleSecondMomentMatrix` (with `_def`, `_apply`, and `sampleSecondMomentMatrix_eq_sum_cols`),
     `empiricalMatrixAutoencoderLoss_eq_frobenius`, `empiricalLinearAutoencoderLoss_eq_frobenius`,
     and `empiricalEDLoss_linearAutoencoder_eq`.
   - `empiricalProj_mul_pinv`, `empiricalProj_frobenius_sq_le`, `empiricalProj_frobenius_le`,
     `empiricalProj_norm_sq_le_of_minimizer`, `empiricalProj_norm_le_of_minimizer`,
     `empiricalLinearAutoencoder_opt`, and `empiricalLinearAutoencoder_full_opt`: rank-deficient
     sample-matrix optimality, minimal Frobenius norm via core SVD reduction, and gauge-invariant
     encoder–decoder optimality.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   - `bayesLinearAutoencoder_unique_fin_two`, `bayesLinearAutoencoder_nonunique_fin_two`,
     `linearAutoencoder_gauge_nonunique_fin_two`, and
     `empiricalLinearAutoencoder_rankDeficient_fin_two`.

## Source correspondence

- `article.tex`, Section 3.1 (`article.tex:170-297`):
  - Linear autoencoder model (Eq. (3.2), `article.tex:173-178`): `LinearAutoencoder`,
    `LinearAutoencoder.eval`, `LinearAutoencoder.apply`,
    `exists_linearAutoencoder_eval_eq_iff_rank_le`.
  - Bayes risk reformulation (Eqs. (3.3)–(3.5), `article.tex:184-209`):
    `integral_norm_toEuclideanLin_sub_self_sq_eq_frobenius`,
    `bayesLinearAutoencoderRisk_eq_frobenius`.
  - Full-rank Bayes risk optimality, minimal Frobenius norm, and uniqueness iff (Theorem 3.1,
    `article.tex:212-242`): `rank_optimalProj`, `optimalProj_frobenius_norm_sq`,
    `optimalProj_frobenius_norm`, `optimalProj_mul_eq_truncatedSVD`, `optimalProj_frobenius_sq_le`,
    `optimalProj_norm_sq_le_of_minimizer`, `optimalProj_unique_iff`,
    `bayesLinearAutoencoder_fullRank_opt`, `bayesLinearAutoencoder_prob_opt`.
  - Gauge reparameterization (Eq. (3.7), `article.tex:246-248`): `LinearAutoencoder.gaugeTransform`,
    `LinearAutoencoder.eval_gaugeTransform`, `optimalLinearAutoencoder`,
    `eval_optimalLinearAutoencoder`.
  - Empirical second moment and empirical Bayes risk (Section 3.1.2, `article.tex:251-295`,
    Eqs. (3.10)–(3.11)): `sampleSecondMomentMatrix`, `sampleSecondMomentMatrix_eq_sum_cols`,
    `empiricalMatrixAutoencoderLoss_eq_frobenius`, `empiricalLinearAutoencoderLoss_eq_frobenius`,
    `empiricalProj_mul_pinv`, `empiricalProj_frobenius_sq_le`,
    `empiricalProj_norm_sq_le_of_minimizer`, `empiricalLinearAutoencoder_opt`,
    `empiricalLinearAutoencoder_full_opt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2501_14636

/-! ### 1. Linear Autoencoder Structure and Gauge Reparameterization -/

section LinearAutoencoderStruct

/-- Linear autoencoder mapping `EuclideanSpace ℝ (Fin n)` through a latent space
`EuclideanSpace ℝ (Fin r)` via an encoder matrix `E : Matrix (Fin r) (Fin n) ℝ` and a decoder
matrix `D : Matrix (Fin n) (Fin r) ℝ`. -/
@[ext]
structure LinearAutoencoder (n r : ℕ) where
  /-- Linear encoder matrix mapping `ℝ^n` to the `r`-dimensional latent space. -/
  E : Matrix (Fin r) (Fin n) ℝ
  /-- Linear decoder matrix mapping the `r`-dimensional latent space back to `ℝ^n`. -/
  D : Matrix (Fin n) (Fin r) ℝ

/-- End-to-end linear autoencoder matrix `ae.D * ae.E : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
def LinearAutoencoder.eval {n r : ℕ} (ae : LinearAutoencoder n r) :
    Matrix (Fin n) (Fin n) ℝ :=
  ae.D * ae.E

/-- Definitional expansion of `LinearAutoencoder.eval`. -/
theorem LinearAutoencoder.eval_def {n r : ℕ} (ae : LinearAutoencoder n r) :
    ae.eval = ae.D * ae.E := rfl

/-- Entrywise evaluation of `LinearAutoencoder.eval`. -/
@[simp, grind =]
theorem LinearAutoencoder.eval_apply {n r : ℕ} (ae : LinearAutoencoder n r) (i j : Fin n) :
    ae.eval i j = (ae.D * ae.E) i j := rfl

/-- Matrix-product identity `ae.eval = ae.D * ae.E`. -/
theorem LinearAutoencoder.eval_eq_mul {n r : ℕ} (ae : LinearAutoencoder n r) :
    ae.eval = ae.D * ae.E := rfl

/-- Any linear autoencoder with latent dimension `r` induces a matrix of rank at most `r`. -/
theorem LinearAutoencoder.rank_eval_le {n r : ℕ} (ae : LinearAutoencoder n r) :
    ae.eval.rank ≤ r := by
  rw [eval_eq_mul]
  exact (Matrix.rank_mul_le_right ae.D ae.E).trans (by simpa using ae.E.rank_le_card_height)

/-- Action of a linear autoencoder `ae` on `x : EuclideanSpace ℝ (Fin n)`, defined as
`ae.D.toEuclideanLin (ae.E.toEuclideanLin x)`. -/
@[expose]
def LinearAutoencoder.apply {n r : ℕ} (ae : LinearAutoencoder n r)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ae.D.toEuclideanLin (ae.E.toEuclideanLin x)

/-- Definitional expansion of `LinearAutoencoder.apply`. -/
theorem LinearAutoencoder.apply_def {n r : ℕ} (ae : LinearAutoencoder n r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ae.apply x = ae.D.toEuclideanLin (ae.E.toEuclideanLin x) := rfl

private lemma toEuclideanLin_mul_apply {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis]
  rfl

private lemma one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Applying `ae : LinearAutoencoder n r` agrees with the Euclidean linear map of `ae.eval`. -/
@[simp, grind =]
theorem LinearAutoencoder.apply_eq_toEuclideanLin {n r : ℕ} (ae : LinearAutoencoder n r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ae.apply x = ae.eval.toEuclideanLin x := by
  rw [apply_def, eval_eq_mul, toEuclideanLin_mul_apply]

/-- Latent-space gauge transformation `(E, D) ↦ (K⁻¹ * E, D * K)` of a linear autoencoder by an
`r × r` matrix `K`. -/
@[expose]
def LinearAutoencoder.gaugeTransform {n r : ℕ} (ae : LinearAutoencoder n r)
    (K : Matrix (Fin r) (Fin r) ℝ) : LinearAutoencoder n r :=
  ⟨K⁻¹ * ae.E, ae.D * K⟩

/-- Definitional expansion of `LinearAutoencoder.gaugeTransform`. -/
theorem LinearAutoencoder.gaugeTransform_def {n r : ℕ} (ae : LinearAutoencoder n r)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    ae.gaugeTransform K = ⟨K⁻¹ * ae.E, ae.D * K⟩ := rfl

/-- Encoder factor of `ae.gaugeTransform K`. -/
@[simp, grind =]
theorem LinearAutoencoder.gaugeTransform_E {n r : ℕ} (ae : LinearAutoencoder n r)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    (ae.gaugeTransform K).E = K⁻¹ * ae.E := rfl

/-- Decoder factor of `ae.gaugeTransform K`. -/
@[simp, grind =]
theorem LinearAutoencoder.gaugeTransform_D {n r : ℕ} (ae : LinearAutoencoder n r)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    (ae.gaugeTransform K).D = ae.D * K := rfl

/-- Invertible latent-space gauge transformations preserve the end-to-end linear autoencoder map
`ae.eval`. -/
theorem LinearAutoencoder.eval_gaugeTransform {n r : ℕ} (ae : LinearAutoencoder n r)
    {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) :
    (ae.gaugeTransform K).eval = ae.eval := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  rw [eval_eq_mul, gaugeTransform_D, gaugeTransform_E, eval_eq_mul,
    show (ae.D * K) * (K⁻¹ * ae.E) = ae.D * (K * K⁻¹) * ae.E by simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv K hKdet, Matrix.mul_one]

/-- A square matrix `Y : Matrix (Fin n) (Fin n) ℝ` is realized by a rank-`r` linear autoencoder
if and only if `Y.rank ≤ r`. -/
theorem exists_linearAutoencoder_eval_eq_iff_rank_le {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    (∃ ae : LinearAutoencoder n r, ae.eval = Y) ↔ Y.rank ≤ r := by
  rw [← exists_mul_eq_iff_rank_le Y r]
  refine ⟨fun ⟨ae, hae⟩ ↦ ⟨ae.E, ae.D, hae.symm⟩, fun ⟨E, D, hY⟩ ↦ ⟨⟨E, D⟩, hY.symm⟩⟩

end LinearAutoencoderStruct

/-! ### 2. Bayes Risk Minimization for Linear Autoencoders (Section 3.1.1) -/

section BayesRiskMinimization

/-- Expected squared reconstruction error `E[‖Y X - X‖²]` expressed as the squared Frobenius norm
`‖Y * L - L‖ ^ 2` for any factor `L` satisfying `L * Lᵀ = secondMomentMatrix P X`. -/
theorem integral_norm_toEuclideanLin_sub_self_sq_eq_frobenius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {L : Matrix (Fin n) (Fin m) ℝ} (hL : L * Lᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ‖Y.toEuclideanLin (X ω) - X ω‖ ^ 2 ∂P = ‖Y * L - L‖ ^ 2 := by
  have hsub : (fun ω ↦ ‖Y.toEuclideanLin (X ω) - X ω‖ ^ 2) =
      fun ω ↦
        ‖Y.toEuclideanLin (X ω) - (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (X ω)‖ ^ 2 := by
    funext ω
    rw [one_toEuclideanLin_apply]
  rw [hsub, integral_norm_sub_mulVec_sq_eq_frobenius hX hL Y 1, Matrix.sub_mul, Matrix.one_mul]

/-- Bayes risk `E[‖ae.apply X - X‖²]` of a linear autoencoder expressed as `‖ae.eval * L - L‖ ^ 2`
for any factor `L` satisfying `L * Lᵀ = secondMomentMatrix P X`. -/
theorem bayesLinearAutoencoderRisk_eq_frobenius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m r : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {L : Matrix (Fin n) (Fin m) ℝ} (hL : L * Lᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (ae : LinearAutoencoder n r) :
    ∫ ω, ‖ae.apply (X ω) - X ω‖ ^ 2 ∂P = ‖ae.eval * L - L‖ ^ 2 := by
  simp_rw [LinearAutoencoder.apply_eq_toEuclideanLin]
  exact integral_norm_toEuclideanLin_sub_self_sq_eq_frobenius hX hL ae.eval

/-- Gauge-parameterized optimal linear autoencoder `⟨K⁻¹ * U_rᵀ, U_r * K⟩` constructed from the
leading `r` left singular vectors `U_r = leftSingularCols D hr` and gauge matrix `K`. -/
@[expose]
def optimalLinearAutoencoder {n m : ℕ} (D : Matrix.FullSVD n m) {r : ℕ} (hr : r ≤ n)
    (K : Matrix (Fin r) (Fin r) ℝ) : LinearAutoencoder n r :=
  ⟨K⁻¹ * (leftSingularCols D hr)ᵀ, leftSingularCols D hr * K⟩

/-- Definitional expansion of `optimalLinearAutoencoder`. -/
theorem optimalLinearAutoencoder_def {n m : ℕ} (D : Matrix.FullSVD n m) {r : ℕ} (hr : r ≤ n)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    optimalLinearAutoencoder D hr K = ⟨K⁻¹ * (leftSingularCols D hr)ᵀ, leftSingularCols D hr * K⟩ :=
  rfl

/-- Encoder factor of `optimalLinearAutoencoder`. -/
@[simp, grind =]
theorem optimalLinearAutoencoder_E {n m : ℕ} (D : Matrix.FullSVD n m) {r : ℕ} (hr : r ≤ n)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    (optimalLinearAutoencoder D hr K).E = K⁻¹ * (leftSingularCols D hr)ᵀ := rfl

/-- Decoder factor of `optimalLinearAutoencoder`. -/
@[simp, grind =]
theorem optimalLinearAutoencoder_D {n m : ℕ} (D : Matrix.FullSVD n m) {r : ℕ} (hr : r ≤ n)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    (optimalLinearAutoencoder D hr K).D = leftSingularCols D hr * K := rfl

/-- For any invertible gauge matrix `K`, `optimalLinearAutoencoder D hr K` realizes the orthogonal
projector `U_r * U_rᵀ`. -/
theorem eval_optimalLinearAutoencoder {n m : ℕ} (D : Matrix.FullSVD n m) {r : ℕ} (hr : r ≤ n)
    {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) :
    (optimalLinearAutoencoder D hr K).eval =
      leftSingularCols D hr * (leftSingularCols D hr)ᵀ := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  rw [LinearAutoencoder.eval_eq_mul, optimalLinearAutoencoder_D, optimalLinearAutoencoder_E,
    show (leftSingularCols D hr * K) * (K⁻¹ * (leftSingularCols D hr)ᵀ) =
      leftSingularCols D hr * (K * K⁻¹) * (leftSingularCols D hr)ᵀ by
      simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv K hKdet, Matrix.mul_one]

/-- Exact rank `r` of the optimal orthogonal projector `U_r * U_rᵀ`. -/
theorem rank_optimalProj {n m : ℕ} {D : Matrix.FullSVD n m} {A : Matrix (Fin n) (Fin m) ℝ}
    (hD : D.IsFullSVD A) {r : ℕ} (hrn : r ≤ n) :
    (leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ).rank = r :=
  rank_orthonormal_proj (leftSingularCols D hrn) (leftSingularCols_transpose_mul_self hD hrn)

/-- Rank bound `(U_r * U_rᵀ).rank ≤ r` for the optimal orthogonal projector. -/
theorem rank_optimalProj_le {n m : ℕ} {D : Matrix.FullSVD n m} {A : Matrix (Fin n) (Fin m) ℝ}
    (hD : D.IsFullSVD A) {r : ℕ} (hrn : r ≤ n) :
    (leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ).rank ≤ r :=
  (rank_optimalProj hD hrn).le

/-- Squared Frobenius norm `‖U_r * U_rᵀ‖ ^ 2 = r` of the optimal orthogonal projector. -/
theorem optimalProj_frobenius_norm_sq {n m : ℕ} {D : Matrix.FullSVD n m}
    {A : Matrix (Fin n) (Fin m) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hrn : r ≤ n) :
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ ^ 2 = (r : ℝ) :=
  frobenius_norm_sq_orthonormal_proj (leftSingularCols D hrn)
    (leftSingularCols_transpose_mul_self hD hrn)

/-- Frobenius norm `‖U_r * U_rᵀ‖ = √r` of the optimal orthogonal projector. -/
theorem optimalProj_frobenius_norm {n m : ℕ} {D : Matrix.FullSVD n m}
    {A : Matrix (Fin n) (Fin m) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hrn : r ≤ n) :
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ = Real.sqrt r :=
  frobenius_norm_orthonormal_proj (leftSingularCols D hrn)
    (leftSingularCols_transpose_mul_self hD hrn)

/-- Action of the optimal orthogonal projector on `L` recovers
`truncatedSVDMatrix D (le_min hrn hrn)`. -/
theorem optimalProj_mul_eq_truncatedSVD {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD L) {r : ℕ} (hrn : r ≤ n) :
    (leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L =
      truncatedSVDMatrix D (le_min hrn hrn) :=
  leftSingularCols_proj_mul hD (le_min hrn hrn)

/-- Global optimality of `U_r * U_rᵀ` for the squared Frobenius objective `Y ↦ ‖Y * L - L‖ ^ 2`
over matrices of rank at most `r`. -/
theorem optimalProj_frobenius_sq_le {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD L) {r : ℕ} (hrn : r ≤ n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r) :
    ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L - L‖ ^ 2 ≤ ‖Y * L - L‖ ^ 2 := by
  have hr_min : r ≤ min n n := le_min hrn hrn
  rw [optimalProj_mul_eq_truncatedSVD hD hrn, norm_sub_rev _ L, norm_sub_rev (Y * L) L]
  exact frobenius_norm_sub_truncatedSVDMatrix_sq_le_of_rank_le hD hr_min
    ((Matrix.rank_mul_le_left Y L).trans hY)

/-- Global optimality of `U_r * U_rᵀ` for the unsquared Frobenius objective `Y ↦ ‖Y * L - L‖`. -/
theorem optimalProj_frobenius_le {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD L) {r : ℕ} (hrn : r ≤ n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r) :
    ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L - L‖ ≤ ‖Y * L - L‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (optimalProj_frobenius_sq_le hD hrn hY)

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma rank_and_frobenius_norm_sq_starProjection {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    let P : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.toEuclideanLin.symm
        (W.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    P.rank = Module.finrank ℝ W ∧ ‖P‖ ^ 2 = (Module.finrank ℝ W : ℝ) := by
  intro P
  have hP_lin : P.toEuclideanLin =
      (W.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hrange : LinearMap.range P.toEuclideanLin = W := by
    rw [hP_lin]
    ext x
    refine ⟨?_, fun hx ↦ ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩⟩
    rintro ⟨y, rfl⟩
    exact W.starProjection_apply_mem y
  have hP_rank : P.rank = Module.finrank ℝ W := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange]
  refine ⟨hP_rank, ?_⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let w := stdOrthonormalBasis ℝ W
  have hP_entry (i k : Fin n) : P i k = ⟪e i, W.starProjection (e k)⟫_ℝ := by
    have h1 : (P.toEuclideanLin (e k)) i = P i k := by
      simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have h2 : (P.toEuclideanLin (e k)) i = (W.starProjection (e k)) i := by
      rw [hP_lin]
      rfl
    have h3 : ⟪e i, W.starProjection (e k)⟫_ℝ = (W.starProjection (e k)) i := by
      have hr := e.repr_apply_apply (W.starProjection (e k)) i
      simpa [e] using hr.symm
    exact h1.symm.trans (h2.trans h3.symm)
  rw [frobenius_norm_sq_eq_sum_sq]
  simp_rw [hP_entry]
  rw [Finset.sum_comm]
  have hcol (k : Fin n) :
      ∑ i : Fin n, ⟪e i, W.starProjection (e k)⟫_ℝ ^ 2 = ‖W.starProjection (e k)‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      e.sum_sq_norm_inner_right (W.starProjection (e k))
  simp_rw [hcol]
  have hproj (k : Fin n) :
      ‖W.starProjection (e k)‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ W), ⟪(w j : EuclideanSpace ℝ (Fin n)), e k⟫_ℝ ^ 2 := by
    have h1 : ‖W.starProjection (e k)‖ ^ 2 = ‖W.orthogonalProjectionOnto (e k)‖ ^ 2 := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      rfl
    rw [h1, ← w.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (e k))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        ⟪w j, W.orthogonalProjectionOnto (e k)⟫_ℝ =
          ⟪(w j : EuclideanSpace ℝ (Fin n)), e k⟫_ℝ := by
      change ⟪(w j : EuclideanSpace ℝ (Fin n)),
        (W.orthogonalProjectionOnto (e k) : EuclideanSpace ℝ (Fin n))⟫_ℝ = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (w j).2]
    rw [hinner, Real.norm_eq_abs, sq_abs]
  simp_rw [hproj]
  rw [Finset.sum_comm]
  have hunit (j : Fin (Module.finrank ℝ W)) :
      ∑ k : Fin n, ⟪(w j : EuclideanSpace ℝ (Fin n)), e k⟫_ℝ ^ 2 = 1 := by
    have hsum := e.sum_sq_norm_inner_right (w j : EuclideanSpace ℝ (Fin n))
    simp only [Real.norm_eq_abs, sq_abs] at hsum
    simp_rw [real_inner_comm]
    have hwn : ‖(w j : EuclideanSpace ℝ (Fin n))‖ = 1 := w.norm_eq_one j
    rw [hsum, hwn, one_pow]
  rw [Finset.sum_congr rfl fun j _ ↦ hunit j, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]

private lemma frobenius_norm_mul_sub_sq_eq_range_starProjection {n m : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Y.toEuclideanLin
    let P : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.toEuclideanLin.symm
        (W.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    ‖Y * L - L‖ ^ 2 = ‖(Y - P) * L‖ ^ 2 + ‖P * L - L‖ ^ 2 := by
  intro W P
  have hP_lin : P.toEuclideanLin =
      (W.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hdecomp : Y * L - L = (Y - P) * L + (P * L - L) := by
    rw [Matrix.sub_mul]
    abel
  let x : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ L i j)
  have hmul_col (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
      (M * L) i j = (M.toEuclideanLin (x j)) i := by
    simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  have horth : ⟪(Y - P) * L, P * L - L⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 (i : Fin n) :
        ((Y - P) * L) i j = (Y.toEuclideanLin (x j) - W.starProjection (x j)) i := by
      rw [Matrix.sub_mul, Matrix.sub_apply, hmul_col Y i j, hmul_col P i j, hP_lin]
      rfl
    have h2 (i : Fin n) :
        (P * L - L) i j = (W.starProjection (x j) - x j) i := by
      rw [Matrix.sub_apply, hmul_col P i j, hP_lin]
      rfl
    have hmW : Y.toEuclideanLin (x j) - W.starProjection (x j) ∈ W :=
      W.sub_mem (LinearMap.mem_range_self _ _) (W.starProjection_apply_mem _)
    have hmWo : W.starProjection (x j) - x j ∈ Wᗮ := by
      rw [← neg_sub (x j) (W.starProjection (x j))]
      exact Wᗮ.neg_mem (W.sub_starProjection_mem_orthogonal (x j))
    have hinner :
        ∑ i : Fin n, ((Y - P) * L) i j * (P * L - L) i j =
          ⟪Y.toEuclideanLin (x j) - W.starProjection (x j), W.starProjection (x j) - x j⟫_ℝ := by
      simp_rw [h1, h2, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    exact Submodule.inner_right_of_mem_orthogonal hmW hmWo
  rw [hdecomp, norm_add_sq_real, horth]
  ring

/-- Minimal Frobenius norm among minimizers: when `L` is square full-rank (`L.rank = n`) and
`1 ≤ r ≤ n`, every minimizer `Y` of `Y ↦ ‖Y * L - L‖ ^ 2` with `Y.rank ≤ r` satisfies
`‖U_r * U_rᵀ‖ ^ 2 ≤ ‖Y‖ ^ 2`. -/
theorem optimalProj_norm_sq_le_of_minimizer {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.rank = n) (hD : D.IsFullSVD L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r)
    (hmin : ‖Y * L - L‖ ^ 2 =
      ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L - L‖ ^ 2) :
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  let Y_tilde := leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Y.toEuclideanLin
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.toEuclideanLin.symm
      (W.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  obtain ⟨hP_rank, hP_norm⟩ := rank_and_frobenius_norm_sq_starProjection W
  have hP_le_Y : P.rank ≤ Y.rank := by
    rw [hP_rank, Matrix.rank_eq_finrank_range_toEuclideanLin Y]
  have hP_le_r : P.rank ≤ r := hP_le_Y.trans hY
  have hpyth := frobenius_norm_mul_sub_sq_eq_range_starProjection Y L
  change ‖Y * L - L‖ ^ 2 = ‖(Y - P) * L‖ ^ 2 + ‖P * L - L‖ ^ 2 at hpyth
  have hP_opt : ‖Y_tilde * L - L‖ ^ 2 ≤ ‖P * L - L‖ ^ 2 :=
    optimalProj_frobenius_sq_le hD hrn hP_le_r
  have hYP_sq : ‖(Y - P) * L‖ ^ 2 = 0 := by linarith [sq_nonneg ‖(Y - P) * L‖]
  have hP_min : ‖P * L - L‖ ^ 2 = ‖Y_tilde * L - L‖ ^ 2 := by linarith [sq_nonneg ‖(Y - P) * L‖]
  have hY_eq_P : Y = P := by
    have hmul0 : (Y - P) * L = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hYP_sq)
    have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_rank_eq hL)
    have hsub0 : Y - P = 0 := by
      calc Y - P
          = (Y - P) * (L * L⁻¹) := by rw [Matrix.mul_nonsing_inv L hLdet, Matrix.mul_one]
        _ = ((Y - P) * L) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hmul0, Matrix.zero_mul]
    exact sub_eq_zero.mp hsub0
  have hP_eq_r : P.rank = r := by
    by_contra hne
    have hlt : P.rank < r := lt_of_le_of_ne hP_le_r hne
    have hr'_min : r - 1 ≤ min n n := le_trans (Nat.sub_le r 1) (le_min hrn hrn)
    have hr_min : r ≤ min n n := le_min hrn hrn
    have hPL_rank : (P * L).rank ≤ r - 1 :=
      (Matrix.rank_mul_le_left P L).trans (Nat.le_pred_of_lt hlt)
    have hle_sub := frobenius_norm_sub_truncatedSVDMatrix_sq_le_of_rank_le hD hr'_min hPL_rank
    rw [norm_sub_rev L (P * L), hP_min, optimalProj_mul_eq_truncatedSVD hD hrn,
      norm_sub_rev _ L, frobenius_norm_sub_truncatedSVDMatrix_sq hD hr'_min,
      frobenius_norm_sub_truncatedSVDMatrix_sq hD hr_min] at hle_sub
    let j₀ : Fin (min n n) := ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hr_min⟩
    have hfilt :
        Finset.univ.filter (fun j : Fin (min n n) ↦ r - 1 ≤ (j : ℕ)) =
          insert j₀ (Finset.univ.filter (fun j : Fin (min n n) ↦ r ≤ (j : ℕ))) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        j₀]
      omega
    have hj₀_not_mem :
        j₀ ∉ Finset.univ.filter (fun j : Fin (min n n) ↦ r ≤ (j : ℕ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
      omega
    rw [hfilt, Finset.sum_insert hj₀_not_mem] at hle_sub
    have hsj₀_sq : D.s j₀ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hsj₀_pos : 0 < D.s j₀ := by
      have hpos := (forall_pos_sigmaTruncMatrix_iff_le_rank hD hr_min).mpr (hrn.trans hL.symm.le)
      exact hpos ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩
    exact hsj₀_pos.ne' (sq_eq_zero_iff.mp hsj₀_sq)
  rw [hY_eq_P, hP_norm, ← hP_rank, hP_eq_r, optimalProj_frobenius_norm_sq hD hrn]

/-- Unsquared minimal Frobenius norm among minimizers: `‖U_r * U_rᵀ‖ ≤ ‖Y‖`. -/
theorem optimalProj_norm_le_of_minimizer {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.rank = n) (hD : D.IsFullSVD L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r)
    (hmin : ‖Y * L - L‖ ^ 2 =
      ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L - L‖ ^ 2) :
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ ≤ ‖Y‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (optimalProj_norm_sq_le_of_minimizer hL hD hr1 hrn hY hmin)

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma frobenius_norm_sub_proj_cols_sq {n r : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD L)
    (colIdx : Fin r → Fin n) (hcol : Function.Injective colIdx) :
    let U_c : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ D.U i (colIdx j)
    ‖(U_c * U_cᵀ) * L - L‖ ^ 2 =
      ∑ a : Fin n,
        if a ∉ Set.range colIdx then D.s ⟨a.1, lt_min a.2 a.2⟩ ^ 2 else 0 := by
  intro U_c
  rcases (Matrix.FullSVD.isFullSVD_iff D L).mp hD with ⟨hU, hV, _, _, hL⟩
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hUT : D.Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hUgram
  let U_unit : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨D.Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup hUT⟩
  let V_unit : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨D.V, mem_unitaryGroup_of_mem_orthogonalGroup hV⟩
  let P_mat : Matrix (Fin n) (Fin n) ℝ := (D.Uᵀ * U_c) * (U_cᵀ * D.U)
  have hP_entry (a b : Fin n) :
      P_mat a b = if a = b ∧ a ∈ Set.range colIdx then 1 else 0 := by
    have hL_e (x : Fin n) (j : Fin r) :
        (D.Uᵀ * U_c) x j = if x = colIdx j then 1 else 0 := by
      have hij := congrFun (congrFun hUgram x) (colIdx j)
      simpa [U_c, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
    have hR_e (j : Fin r) (y : Fin n) :
        (U_cᵀ * D.U) j y = if colIdx j = y then 1 else 0 := by
      have hij := congrFun (congrFun hUgram (colIdx j)) y
      simpa [U_c, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
    dsimp only [P_mat]
    rw [Matrix.mul_apply]
    simp_rw [hL_e, hR_e]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a ∈ Set.range colIdx
      · obtain ⟨j₀, hj₀⟩ := ha
        rw [ite_eq_left ⟨rfl, ⟨j₀, hj₀⟩⟩, Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj
          have hne : a ≠ colIdx j := fun h ↦ hj (hcol (hj₀.trans h)).symm
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (fun h ↦ ha h.2)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : a ≠ colIdx j := fun h ↦ ha ⟨j, h.symm⟩
        simp [hne]
    · rw [ite_eq_right (fun h ↦ hab h.1)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases haj : a = colIdx j
      · have hjb : colIdx j ≠ b := fun h ↦ hab (haj.trans h)
        simp [haj, hjb]
      · simp [haj]
  let M : Matrix (Fin n) (Fin n) ℝ := (P_mat - 1) * D.sigmaMatrix
  have hconj : D.Uᵀ * ((U_c * U_cᵀ) * L - L) * D.V = M := by
    rw [hL, Matrix.FullSVD.eval_def]
    calc
      D.Uᵀ * ((U_c * U_cᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) - D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = P_mat * D.sigmaMatrix * (D.Vᵀ * D.V) - (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by
            simp only [P_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (P_mat - 1) * D.sigmaMatrix := by
            simp only [hVgram, hUgram, Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul]
  have hnorm : ‖(U_c * U_cᵀ) * L - L‖ = ‖M‖ := by
    rw [← hconj]
    change ‖(U_c * U_cᵀ) * L - L‖ =
      ‖(U_unit : Matrix (Fin n) (Fin n) ℝ) * ((U_c * U_cᵀ) * L - L) *
        (V_unit : Matrix (Fin n) (Fin n) ℝ)‖
    rw [Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]
  have hM_entry (a b : Fin n) :
      M a b =
        if a = b ∧ a ∉ Set.range colIdx then -D.s ⟨a.1, lt_min a.2 a.2⟩ else 0 := by
    dsimp only [M]
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [Matrix.sub_apply, hP_entry a b, Matrix.one_apply, Matrix.FullSVD.sigmaMatrix_apply,
        ↓reduceDIte]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a ∈ Set.range colIdx
        · simp [ha]
        · simp [ha]
      · simp [hab]
    · intro c _ hc
      have hne : c.1 ≠ b.1 := fun h ↦ hc (Fin.ext h)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hnorm, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp only [hM_entry a a, true_and]
    split_ifs <;> ring
  · intro b _ hb
    have hab : a ≠ b := hb.symm
    simp [hM_entry a b, hab]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Exact uniqueness characterization for full-rank Bayes risk minimization:
for full-rank `L : Matrix (Fin n) (Fin n) ℝ` and `1 ≤ r ≤ n`, the minimizer `U_r * U_rᵀ` of
`Y ↦ ‖Y * L - L‖ ^ 2` over `Y.rank ≤ r` is unique if and only if either `r = n` or
`D.s ⟨r, lt_min hr_lt hr_lt⟩ < D.s ⟨r - 1, _⟩`. -/
theorem optimalProj_unique_iff {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.rank = n) (hD : D.IsFullSVD L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.rank ≤ r →
      ‖Y * L - L‖ ^ 2 =
        ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * L - L‖ ^ 2 →
      Y = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) ↔
      r = n ∨ ∃ hr_lt : r < n,
        D.s ⟨r, lt_min hr_lt hr_lt⟩ <
          D.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (lt_min hr_lt hr_lt)⟩ := by
  let Y_tilde := leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_rank_eq hL)
  constructor
  · intro huniq
    rcases eq_or_lt_of_le hrn with rfl | hr_lt
    · exact Or.inl rfl
    · refine Or.inr ⟨hr_lt, ?_⟩
      by_contra! hge
      have hanti : Antitone D.s := ((Matrix.FullSVD.isFullSVD_iff D L).mp hD).2.2.2.1
      let hr_min : r < min n n := lt_min hr_lt hr_lt
      let idx_r : Fin (min n n) := ⟨r, hr_min⟩
      let idx_prev : Fin (min n n) :=
        ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_min⟩
      have hs_eq : D.s idx_r = D.s idx_prev :=
        le_antisymm (hanti (show idx_prev ≤ idx_r from Nat.sub_le r 1)) hge
      let p : Fin n := ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr1 Nat.zero_lt_one) hr_lt⟩
      let q : Fin n := ⟨r, hr_lt⟩
      let colIdx₀ : Fin r → Fin n := Fin.castLE hrn
      let colIdx₂ : Fin r → Fin n := Equiv.swap p q ∘ colIdx₀
      have hcol₀ : Function.Injective colIdx₀ := Fin.castLE_injective hrn
      have hcol₂ : Function.Injective colIdx₂ := (Equiv.swap p q).injective.comp hcol₀
      let U₂ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ D.U i (colIdx₂ j)
      have hUgram : D.Uᵀ * D.U = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
          ((Matrix.FullSVD.isFullSVD_iff D L).mp hD).1
      have hU₂_orth : U₂ᵀ * U₂ = 1 := by
        ext j₁ j₂
        have hij := congrFun (congrFun hUgram (colIdx₂ j₁)) (colIdx₂ j₂)
        simpa [U₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hcol₂.eq_iff]
          using hij
      have hY₂_rank : (U₂ * U₂ᵀ).rank ≤ r := (rank_orthonormal_proj U₂ hU₂_orth).le
      have hYtilde_eq : Y_tilde =
          (Matrix.of fun i j ↦ D.U i (colIdx₀ j)) *
            (Matrix.of fun i j ↦ D.U i (colIdx₀ j))ᵀ := rfl
      have hobj₀ := frobenius_norm_sub_proj_cols_sq hD colIdx₀ hcol₀
      have hobj₂ := frobenius_norm_sub_proj_cols_sq hD colIdx₂ hcol₂
      have hobj_eq : ‖(U₂ * U₂ᵀ) * L - L‖ ^ 2 = ‖Y_tilde * L - L‖ ^ 2 := by
        rw [hobj₂, hYtilde_eq, hobj₀]
        refine Fintype.sum_equiv (Equiv.swap p q) _ _ fun a ↦ ?_
        have hmem_iff : Equiv.swap p q a ∈ Set.range colIdx₀ ↔ a ∈ Set.range colIdx₂ := by
          refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
          · dsimp only [colIdx₂, Function.comp_apply]
            rw [hj, Equiv.swap_apply_self]
          · dsimp only [colIdx₂, Function.comp_apply] at hj
            rw [← hj, Equiv.swap_apply_self]
        have hs_swap :
            D.s ⟨(Equiv.swap p q a).1,
              lt_min (Equiv.swap p q a).2 (Equiv.swap p q a).2⟩ =
              D.s ⟨a.1, lt_min a.2 a.2⟩ := by
          by_cases hap : a = p
          · subst hap
            rw [Equiv.swap_apply_left]
            exact hs_eq
          · by_cases haq : a = q
            · subst haq
              rw [Equiv.swap_apply_right]
              exact hs_eq.symm
            · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
        simp only [hmem_iff, hs_swap]
      have hY_eq := huniq (U₂ * U₂ᵀ) hY₂_rank hobj_eq
      let u_r : Fin n → ℝ := fun i ↦ D.U i q
      let j_prev : Fin r := ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩
      have hj_prev : colIdx₂ j_prev = q := by
        simp [colIdx₂, colIdx₀, j_prev, p]
      have hU₂T_ur : U₂ᵀ *ᵥ u_r = Pi.single j_prev 1 := by
        ext j
        have hij := congrFun (congrFun hUgram (colIdx₂ j)) q
        rw [Matrix.mul_apply] at hij
        have hdot : (U₂ᵀ *ᵥ u_r) j = if colIdx₂ j = q then 1 else 0 := by
          simpa [U₂, u_r, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.one_apply] using hij
        rw [hdot, Pi.single_apply, eq_comm]
        simp [← hj_prev, hcol₂.eq_iff]
      have hY₂_ur : (U₂ * U₂ᵀ) *ᵥ u_r = u_r := by
        ext i
        rw [← Matrix.mulVec_mulVec, hU₂T_ur]
        simp only [Matrix.mulVec, dotProduct, U₂, Matrix.of_apply]
        rw [Finset.sum_eq_single j_prev]
        · simp [hj_prev, u_r]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hYtilde_ur : Y_tilde *ᵥ u_r = 0 := by
        have hUrT_ur : (leftSingularCols D hrn)ᵀ *ᵥ u_r = 0 := by
          ext j
          have hij := leftSingularCols_transpose_mul_U hD hrn j q
          have hjne : (j : ℕ) ≠ r := j.isLt.ne
          rw [Matrix.mul_apply] at hij
          simpa [u_r, q, Matrix.mulVec, dotProduct, hjne] using hij
        rw [show Y_tilde = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ from rfl,
          ← Matrix.mulVec_mulVec, hUrT_ur, Matrix.mulVec_zero]
      have hur0 : u_r = 0 := by
        rw [← hY₂_ur, hY_eq, hYtilde_ur]
      have h10 : (1 : ℝ) = 0 := by
        have hij := congrFun (congrFun hUgram q) q
        rw [Matrix.mul_apply] at hij
        simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at hij
        have hdot : dotProduct u_r u_r = 1 := hij
        rw [hur0, dotProduct_zero] at hdot
        exact hdot.symm
      norm_num at h10
  · rintro (hr_eq | ⟨hr_lt, hgap⟩) Y hY hmin
    · subst hr_eq
      have hU : D.U ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
        ((Matrix.FullSVD.isFullSVD_iff D L).mp hD).1
      have hYt_eq1 : leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ = 1 := by
        have hUr : leftSingularCols D hrn = D.U := leftSingularCols_eq_self D
        rw [hUr]
        exact (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
      rw [hYt_eq1, Matrix.one_mul, sub_self, norm_zero, zero_pow two_ne_zero] at hmin
      have hYL : Y * L = L := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hmin))
      calc Y = (Y * L) * L⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.mul_one]
        _ = L * L⁻¹ := by rw [hYL]
        _ = 1 := Matrix.mul_nonsing_inv L hLdet
        _ = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ := hYt_eq1.symm
    · have hr_min : r < min n n := lt_min hr_lt hr_lt
      have htr_gap : truncatedSVDMatrix D hr_min.le = L.truncatedSVD r :=
        truncatedSVDMatrix_eq_truncatedSVD_of_gap hD hr1 hr_min hgap
      have hYtL : Y_tilde * L = L.truncatedSVD r := by
        rw [optimalProj_mul_eq_truncatedSVD hD hrn]
        exact htr_gap
      have hgap_sv :
          (Matrix.toEuclideanLin L).singularValues r <
            (Matrix.toEuclideanLin L).singularValues (r - 1) := by
        rw [singularValues_eq_of_isFullSVD hD hr_min,
          singularValues_eq_of_isFullSVD hD (Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_min)]
        exact hgap
      have hnorm_le : ‖L - Y * L‖ ≤ ‖L - L.truncatedSVD r‖ := by
        rw [norm_sub_rev L (Y * L), norm_sub_rev L (L.truncatedSVD r), ← hYtL]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmin |>.le
      have hYL : Y * L = L.truncatedSVD r :=
        PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le L hr1 hgap_sv
          ((Matrix.rank_mul_le_left Y L).trans hY) hnorm_le
      calc Y = (Y * L) * L⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.mul_one]
        _ = (Y_tilde * L) * L⁻¹ := by rw [hYL, hYtL]
        _ = Y_tilde := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.mul_one]

/-- Combined full-rank square linear autoencoder optimality theorem:
for full-rank `L : Matrix (Fin n) (Fin n) ℝ`, `D.IsFullSVD L`, and `1 ≤ r ≤ n`,
`Y_tilde = U_r * U_rᵀ` has rank `r`, minimizes `Y ↦ ‖Y * L - L‖ ^ 2` over `Y.rank ≤ r`,
attains the minimal Frobenius norm `‖Y_tilde‖ = √r` among all minimizers, and is unique if and
only if `r = n` or `D.s ⟨r, lt_min hr_lt hr_lt⟩ < D.s ⟨r - 1, _⟩`. -/
theorem bayesLinearAutoencoder_fullRank_opt {n : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.rank = n) (hD : D.IsFullSVD L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let Y_tilde := leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ
    Y_tilde.rank = r ∧
      (∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.rank ≤ r → ‖Y_tilde * L - L‖ ^ 2 ≤ ‖Y * L - L‖ ^ 2) ∧
      (∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.rank ≤ r →
        ‖Y * L - L‖ ^ 2 = ‖Y_tilde * L - L‖ ^ 2 → ‖Y_tilde‖ ≤ ‖Y‖) ∧
      ((∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.rank ≤ r →
        ‖Y * L - L‖ ^ 2 = ‖Y_tilde * L - L‖ ^ 2 → Y = Y_tilde) ↔
        r = n ∨ ∃ hr_lt : r < n,
          D.s ⟨r, lt_min hr_lt hr_lt⟩ <
            D.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (lt_min hr_lt hr_lt)⟩) :=
  ⟨rank_optimalProj hD hrn,
    fun _ hY ↦ optimalProj_frobenius_sq_le hD hrn hY,
    fun _ hY hmin ↦ optimalProj_norm_le_of_minimizer hL hD hr1 hrn hY hmin,
    optimalProj_unique_iff hL hD hr1 hrn⟩

/-- Probabilistic Bayes risk optimality corollary for linear autoencoders: when
`L * Lᵀ = secondMomentMatrix P X` with `L.rank = n`, `D.IsFullSVD L`, `1 ≤ r ≤ n`, and
`IsUnit K`, `ae_opt = optimalLinearAutoencoder D hrn K` minimizes `E[‖ae.apply X - X‖²]`, has
minimal Frobenius norm `‖ae_opt.eval‖` among all risk minimizers, and has a unique end-to-end
matrix `ae_opt.eval` if and only if `r = n` or
`D.s ⟨r, lt_min hr_lt hr_lt⟩ < D.s ⟨r - 1, _⟩`. -/
theorem bayesLinearAutoencoder_prob_opt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {L : Matrix (Fin n) (Fin n) ℝ} (hLx : L * Lᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (hL : L.rank = n) {D : Matrix.FullSVD n n} (hD : D.IsFullSVD L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) :
    let ae_opt := optimalLinearAutoencoder D hrn K
    (∀ ae : LinearAutoencoder n r,
      ∫ ω, ‖ae_opt.apply (X ω) - X ω‖ ^ 2 ∂P ≤ ∫ ω, ‖ae.apply (X ω) - X ω‖ ^ 2 ∂P) ∧
    (∀ ae : LinearAutoencoder n r,
      ∫ ω, ‖ae.apply (X ω) - X ω‖ ^ 2 ∂P = ∫ ω, ‖ae_opt.apply (X ω) - X ω‖ ^ 2 ∂P →
      ‖ae_opt.eval‖ ≤ ‖ae.eval‖) ∧
    ((∀ ae : LinearAutoencoder n r,
      ∫ ω, ‖ae.apply (X ω) - X ω‖ ^ 2 ∂P = ∫ ω, ‖ae_opt.apply (X ω) - X ω‖ ^ 2 ∂P →
      ae.eval = ae_opt.eval) ↔
      r = n ∨ ∃ hr_lt : r < n,
        D.s ⟨r, lt_min hr_lt hr_lt⟩ <
          D.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (lt_min hr_lt hr_lt)⟩) := by
  intro ae_opt
  have heval : ae_opt.eval = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ :=
    eval_optimalLinearAutoencoder D hrn hK
  simp_rw [bayesLinearAutoencoderRisk_eq_frobenius hX hLx, heval]
  refine ⟨fun ae ↦ optimalProj_frobenius_sq_le hD hrn ae.rank_eval_le,
    fun ae hmin ↦ optimalProj_norm_le_of_minimizer hL hD hr1 hrn ae.rank_eval_le hmin, ?_⟩
  rw [← optimalProj_unique_iff hL hD hr1 hrn]
  refine ⟨fun hae Y hY hmin ↦ ?_, fun hY ae hmin ↦ hY ae.eval ae.rank_eval_le hmin⟩
  obtain ⟨ae, rfl⟩ := (exists_linearAutoencoder_eval_eq_iff_rank_le Y r).mpr hY
  exact hae ae hmin

end BayesRiskMinimization

/-! ### 3. Empirical Bayes Risk Minimization (Section 3.1.2) -/

section EmpiricalBayesRisk

/-- Unbiased sample second-moment matrix `(1 / (N - 1)) • (X * Xᵀ)` of a sample matrix
`X : Matrix (Fin n) (Fin N) ℝ` whose columns are realizations in `ℝ^n`. -/
@[expose]
def sampleSecondMomentMatrix {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / ((N : ℝ) - 1)) • (X * Xᵀ)

/-- Definitional expansion of `sampleSecondMomentMatrix`. -/
theorem sampleSecondMomentMatrix_def {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) :
    sampleSecondMomentMatrix X = (1 / ((N : ℝ) - 1)) • (X * Xᵀ) := rfl

/-- Entrywise evaluation of `sampleSecondMomentMatrix`. -/
@[simp, grind =]
theorem sampleSecondMomentMatrix_apply {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (i k : Fin n) :
    sampleSecondMomentMatrix X i k =
      ((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, X i j * X k j := by
  simp [sampleSecondMomentMatrix, Matrix.mul_apply, smul_eq_mul]

/-- Expansion of `sampleSecondMomentMatrix X` as the scaled sum of column outer products
`(1 / (N - 1)) • ∑ j, vecMulVec (Xᵀ j) (Xᵀ j)`. -/
theorem sampleSecondMomentMatrix_eq_sum_cols {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) :
    sampleSecondMomentMatrix X =
      (1 / ((N : ℝ) - 1)) • ∑ j : Fin N, Matrix.vecMulVec (Xᵀ j) (Xᵀ j) := by
  ext i k
  simp [sampleSecondMomentMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]

/-- Empirical reconstruction loss of a matrix `Y` across `N` sample columns of `X` expressed via
the squared Frobenius norm `(1 / N) * ‖(Y - 1) * X‖ ^ 2`. -/
theorem empiricalMatrixAutoencoderLoss_eq_frobenius {n N : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (N : ℝ)) *
        ∑ j : Fin N, ‖(Y - 1).toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 =
      (1 / (N : ℝ)) * ‖(Y - 1) * X‖ ^ 2 := by
  congr 1
  have hcol (j : Fin N) :
      ‖(Y - 1).toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 =
        ∑ i : Fin n, ((Y - (1 : Matrix (Fin n) (Fin n) ℝ)) * X) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [hcol]
  rw [Finset.sum_comm, frobenius_norm_sq_eq_sum_sq]

/-- Empirical reconstruction loss of a linear autoencoder `ae` across `N` sample columns of `X`
expressed via `(1 / N) * ‖(ae.eval - 1) * X‖ ^ 2`. -/
theorem empiricalLinearAutoencoderLoss_eq_frobenius {n N r : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (ae : LinearAutoencoder n r) :
    (1 / (N : ℝ)) *
        ∑ j : Fin N,
          ‖ae.apply (WithLp.toLp 2 (fun i ↦ X i j)) - WithLp.toLp 2 (fun i ↦ X i j)‖ ^ 2 =
      (1 / (N : ℝ)) * ‖(ae.eval - 1) * X‖ ^ 2 := by
  have hterm (j : Fin N) :
      ‖ae.apply (WithLp.toLp 2 (fun i ↦ X i j)) - WithLp.toLp 2 (fun i ↦ X i j)‖ ^ 2 =
        ‖(ae.eval - 1).toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 := by
    rw [LinearAutoencoder.apply_eq_toEuclideanLin, map_sub, LinearMap.sub_apply,
      one_toEuclideanLin_apply]
  simp_rw [hterm]
  exact empiricalMatrixAutoencoderLoss_eq_frobenius X ae.eval

/-- `empiricalEDLoss` specialized to a linear autoencoder `ae` on the columns of `X` equals
`(1 / N) * ‖(ae.eval - 1) * X‖ ^ 2`. -/
theorem empiricalEDLoss_linearAutoencoder_eq {n N r : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (ae : LinearAutoencoder n r) :
    empiricalEDLoss
        (fun (x : EuclideanSpace ℝ (Fin n)) (_ : EuclideanSpace ℝ (Fin 0)) ↦
          ae.E.toEuclideanLin x)
        (fun (z : EuclideanSpace ℝ (Fin r)) (_ : EuclideanSpace ℝ (Fin 0)) ↦
          ae.D.toEuclideanLin z)
        (fun u v ↦ ‖u - v‖ ^ 2)
        (fun j ↦ (WithLp.toLp 2 (fun i ↦ X i j), WithLp.toLp 2 (fun i ↦ X i j))) 0 0 =
      (1 / (N : ℝ)) * ‖(ae.eval - 1) * X‖ ^ 2 := by
  simpa only [empiricalEDLoss_apply, edNetwork_apply, ← LinearAutoencoder.apply_def] using
    empiricalLinearAutoencoderLoss_eq_frobenius X ae

/-- Pseudoinverse identity `U_r * U_rᵀ = truncatedSVDMatrix D hr_min * X.pinv` for `r ≤ X.rank`. -/
theorem empiricalProj_mul_pinv {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hrk : r ≤ X.rank) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    let hr_min : r ≤ min n N := hrk.trans (rank_le_min X)
    leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ =
      truncatedSVDMatrix D hr_min * X.pinv :=
  (truncatedSVDMatrix_mul_pinv_of_rank_le hD (hrk.trans (rank_le_min X)) hrk).symm

/-- Global optimality of `Y_hat = U_r * U_rᵀ` for the empirical squared Frobenius objective
`Y ↦ ‖(Y - 1) * X‖ ^ 2` over matrices of rank at most `r`. -/
theorem empiricalProj_frobenius_sq_le {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hrk : r ≤ X.rank) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ - 1) * X‖ ^ 2 ≤
      ‖(Y - 1) * X‖ ^ 2 := by
  intro hrn
  have hr_min : r ≤ min n N := hrk.trans (rank_le_min X)
  have hproj :
      (leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ) * X =
        truncatedSVDMatrix D hr_min :=
    leftSingularCols_proj_mul hD hr_min
  rw [Matrix.sub_mul, Matrix.one_mul, hproj, Matrix.sub_mul, Matrix.one_mul,
    norm_sub_rev _ X, norm_sub_rev (Y * X) X]
  exact frobenius_norm_sub_truncatedSVDMatrix_sq_le_of_rank_le hD hr_min
    ((Matrix.rank_mul_le_left Y X).trans hY)

/-- Global optimality of `Y_hat = U_r * U_rᵀ` for the unsquared empirical Frobenius objective
`Y ↦ ‖(Y - 1) * X‖`. -/
theorem empiricalProj_frobenius_le {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hrk : r ≤ X.rank) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ - 1) * X‖ ≤ ‖(Y - 1) * X‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (empiricalProj_frobenius_sq_le hD hrk hY)

private lemma rank_eq_of_isUnit_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hdet : IsUnit A.det) : A.rank = k := by
  refine le_antisymm (by simpa using A.rank_le_card_height) ?_
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (1 : Matrix (Fin k) (Fin k) ℝ).rank := Matrix.rank_one.symm
    _ = (A * A⁻¹).rank := by rw [A.mul_nonsing_inv hdet]
    _ ≤ A.rank := Matrix.rank_mul_le_left A A⁻¹

private lemma frobenius_norm_submatrix_castLE_sq {n k : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.submatrix (Fin.castLE hkn) (Fin.castLE hkn)‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.submatrix_apply]
  let f : Fin k → Fin n := Fin.castLE hkn
  have hf : Function.Injective f := Fin.castLE_injective hkn
  calc ∑ i : Fin k, ∑ j : Fin k, M (f i) (f j) ^ 2
      = ∑ i : Fin k, ∑ b ∈ Finset.univ.image f, M (f i) b ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_image (fun x _ y _ h ↦ hf h)]
    _ ≤ ∑ i : Fin k, ∑ b : Fin n, M (f i) b ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ a ∈ Finset.univ.image f, ∑ b : Fin n, M a b ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hf h)]
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, M a b ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma frobenius_norm_left_right_orthonormal_mul {n N k : ℕ}
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin N) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (B : Matrix (Fin k) (Fin k) ℝ) :
    ‖U * B * Vᵀ‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc ((U * B * Vᵀ)ᵀ * (U * B * Vᵀ)).trace
      = (V * (Bᵀ * (Uᵀ * U) * B) * Vᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (Vᵀ * (V * (Bᵀ * B))).trace := by
        rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = (Bᵀ * B).trace := by
        rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]

/-- Minimal Frobenius norm among empirical Bayes minimizers: for any `X : Matrix (Fin n) (Fin N) ℝ`
(not necessarily full row rank) with `D.IsFullSVD X` and `1 ≤ r ≤ X.rank`, any minimizer `Y` of
`Y ↦ ‖(Y - 1) * X‖ ^ 2` with `Y.rank ≤ r` satisfies `‖U_r * U_rᵀ‖ ^ 2 ≤ ‖Y‖ ^ 2`. -/
theorem empiricalProj_norm_sq_le_of_minimizer {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ X.rank) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r)
    (hmin :
      let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
      ‖(Y - 1) * X‖ ^ 2 =
        ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ - 1) * X‖ ^ 2) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  intro hrn
  dsimp only at hmin
  let k : ℕ := X.rank
  have hk_min : k ≤ min n N := rank_le_min X
  have hkn : k ≤ n := hk_min.trans (min_le_left n N)
  have hkN : k ≤ N := hk_min.trans (min_le_right n N)
  let U_k : Matrix (Fin n) (Fin k) ℝ := leftSingularCols D hkn
  let V_k : Matrix (Fin N) (Fin k) ℝ := rightSingularCols D hkN
  let S_k : Matrix (Fin k) (Fin k) ℝ := sigmaTruncMatrix D hk_min
  let Y_hat : Matrix (Fin n) (Fin n) ℝ :=
    leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ
  have hUk : U_kᵀ * U_k = 1 := leftSingularCols_transpose_mul_self hD hkn
  have hVk : V_kᵀ * V_k = 1 := rightSingularCols_transpose_mul_self hD hkN
  have hX_eq : X = U_k * S_k * V_kᵀ := eq_truncatedSVDMatrix_rank hD hk_min
  have hSk_pos : ∀ i : Fin k, 0 < D.s (Fin.castLE hk_min i) :=
    (forall_pos_sigmaTruncMatrix_iff_le_rank hD hk_min).mpr le_rfl
  have hSk_rank : S_k.rank = k :=
    rank_eq_of_isUnit_det S_k
      ((Matrix.isUnit_iff_isUnit_det S_k).mp (isUnit_sigmaTruncMatrix_of_pos D hk_min hSk_pos))
  have hk_min' : min k k ≤ min n N := le_trans (min_le_left k k) hk_min
  let D_k : Matrix.FullSVD k k := ⟨1, fun i ↦ D.s (Fin.castLE hk_min' i), 1⟩
  have hDk : D_k.IsFullSVD S_k := by
    refine (Matrix.FullSVD.isFullSVD_iff D_k S_k).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
        fun i ↦ ((Matrix.FullSVD.isFullSVD_iff D X).mp hD).2.2.1 (Fin.castLE hk_min' i),
        fun i j hij ↦ ((Matrix.FullSVD.isFullSVD_iff D X).mp hD).2.2.2.1 hij, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j
    dsimp only [S_k]
    rw [sigmaTruncMatrix_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, D_k]
      exact congrArg D.s (Fin.ext rfl)
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hUr_eq : leftSingularCols D hrn = U_k * leftSingularCols D_k hrk := by
    ext i j
    rw [leftSingularCols_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hrk j)]
    · simp only [U_k, D_k, leftSingularCols_apply, Matrix.one_apply_eq, mul_one]
      exact congrArg (D.U i) (Fin.ext rfl)
    · intro a _ ha
      simp [D_k, ha]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let Y_tilde_k : Matrix (Fin k) (Fin k) ℝ :=
    leftSingularCols D_k hrk * (leftSingularCols D_k hrk)ᵀ
  have hYhat_eq : Y_hat = U_k * Y_tilde_k * U_kᵀ := by
    simp only [Y_hat, Y_tilde_k, hUr_eq, Matrix.transpose_mul, Matrix.mul_assoc]
  let P_k : Matrix (Fin n) (Fin n) ℝ := U_k * U_kᵀ
  have hPk_idem : P_k * P_k = P_k := orthonormal_proj_mul_self U_k hUk
  have hPk_symm : P_kᵀ = P_k := orthonormal_proj_transpose U_k
  have hPkX : P_k * X = X := by
    rw [hX_eq]
    calc (U_k * U_kᵀ) * (U_k * S_k * V_kᵀ)
        = U_k * (U_kᵀ * U_k) * S_k * V_kᵀ := by simp only [Matrix.mul_assoc]
      _ = U_k * S_k * V_kᵀ := by rw [hUk, Matrix.mul_one]
  have hcore_pyth (Z : Matrix (Fin n) (Fin n) ℝ) :
      ‖(Z - 1) * X‖ ^ 2 =
        ‖(U_kᵀ * Z * U_k - 1) * S_k‖ ^ 2 + ‖(1 - P_k) * Z * X‖ ^ 2 := by
    have hdecomp : (Z - 1) * X = P_k * (Z - 1) * X + (1 - P_k) * Z * X := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPkX]
      abel
    have horth : ⟪P_k * (Z - 1) * X, (1 - P_k) * Z * X⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have hP0 : P_kᵀ * (1 - P_k) = 0 := by
        rw [hPk_symm, Matrix.mul_sub, Matrix.mul_one, hPk_idem, sub_self]
      have hzero : (P_k * (Z - 1) * X)ᵀ * ((1 - P_k) * Z * X) = 0 := by
        calc (P_k * (Z - 1) * X)ᵀ * ((1 - P_k) * Z * X)
            = (((Z - 1) * X)ᵀ * (P_kᵀ * (1 - P_k))) * (Z * X) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hP0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hzero, Matrix.trace_zero]
    have hcore_eq :
        P_k * (Z - 1) * X = U_k * ((U_kᵀ * Z * U_k - 1) * S_k) * V_kᵀ := by
      rw [hX_eq]
      calc (U_k * U_kᵀ) * (Z - 1) * (U_k * S_k * V_kᵀ)
          = U_k * (U_kᵀ * Z * U_k - U_kᵀ * U_k) * S_k * V_kᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = U_k * ((U_kᵀ * Z * U_k - 1) * S_k) * V_kᵀ := by
            rw [hUk]
            simp only [Matrix.mul_assoc]
    rw [hdecomp, norm_add_sq_real, horth, hcore_eq,
      frobenius_norm_left_right_orthonormal_mul U_k V_k hUk hVk]
    ring
  have hYhat_core : U_kᵀ * Y_hat * U_k = Y_tilde_k := by
    calc U_kᵀ * Y_hat * U_k
        = U_kᵀ * (U_k * Y_tilde_k * U_kᵀ) * U_k := by rw [hYhat_eq]
      _ = (U_kᵀ * U_k) * Y_tilde_k * (U_kᵀ * U_k) := by simp only [Matrix.mul_assoc]
      _ = Y_tilde_k := by rw [hUk, Matrix.one_mul, Matrix.mul_one]
  have hYhat_rem : (1 - P_k) * Y_hat * X = 0 := by
    have h1Uk : (1 - P_k) * U_k = 0 := by
      calc (1 - U_k * U_kᵀ) * U_k
          = U_k - U_k * (U_kᵀ * U_k) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hUk, Matrix.mul_one, sub_self]
    rw [hYhat_eq]
    calc (1 - P_k) * (U_k * Y_tilde_k * U_kᵀ) * X
        = ((1 - P_k) * U_k) * Y_tilde_k * U_kᵀ * X := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1Uk, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  let Y_k : Matrix (Fin k) (Fin k) ℝ := U_kᵀ * Y * U_k
  have hYk_rank : Y_k.rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hY)
  have hmin_k : ‖Y_k * S_k - S_k‖ ^ 2 = ‖Y_tilde_k * S_k - S_k‖ ^ 2 := by
    have h1 := hcore_pyth Y
    have h2 := hcore_pyth Y_hat
    rw [hYhat_core, hYhat_rem, norm_zero, zero_pow two_ne_zero, add_zero] at h2
    have hopt_k : ‖Y_tilde_k * S_k - S_k‖ ^ 2 ≤ ‖Y_k * S_k - S_k‖ ^ 2 :=
      optimalProj_frobenius_sq_le hDk hrk hYk_rank
    have h1' : ‖(Y - 1) * X‖ ^ 2 = ‖Y_k * S_k - S_k‖ ^ 2 + ‖(1 - P_k) * Y * X‖ ^ 2 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using h1
    have h2' : ‖(Y_hat - 1) * X‖ ^ 2 = ‖Y_tilde_k * S_k - S_k‖ ^ 2 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using h2
    linarith [sq_nonneg ‖(1 - P_k) * Y * X‖]
  have hk_norm_le : ‖Y_tilde_k‖ ^ 2 ≤ ‖Y_k‖ ^ 2 :=
    optimalProj_norm_sq_le_of_minimizer hSk_rank hDk hr1 hrk hYk_rank hmin_k
  have hYk_le_Y : ‖Y_k‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    have hU_orth : D.U ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      ((Matrix.FullSVD.isFullSVD_iff D X).mp hD).1
    have hUT : D.Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU_orth
    let U_unit : Matrix.unitaryGroup (Fin n) ℝ :=
      ⟨D.U, mem_unitaryGroup_of_mem_orthogonalGroup hU_orth⟩
    let UT_unit : Matrix.unitaryGroup (Fin n) ℝ :=
      ⟨D.Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup hUT⟩
    let M : Matrix (Fin n) (Fin n) ℝ := D.Uᵀ * Y * D.U
    have hM_norm : ‖M‖ = ‖Y‖ := by
      change ‖(UT_unit : Matrix (Fin n) (Fin n) ℝ) * Y * (U_unit : Matrix (Fin n) (Fin n) ℝ)‖ = ‖Y‖
      rw [Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]
    have hYk_sub : Y_k = M.submatrix (Fin.castLE hkn) (Fin.castLE hkn) := by
      ext i j
      simp [Y_k, M, Matrix.mul_apply, Matrix.transpose_apply, U_k]
    rw [← hM_norm, hYk_sub]
    exact frobenius_norm_submatrix_castLE_sq hkn M
  rw [optimalProj_frobenius_norm_sq hD hrn, ← optimalProj_frobenius_norm_sq hDk hrk]
  exact hk_norm_le.trans hYk_le_Y

/-- Unsquared minimal Frobenius norm among empirical Bayes minimizers: `‖U_r * U_rᵀ‖ ≤ ‖Y‖`. -/
theorem empiricalProj_norm_le_of_minimizer {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ X.rank) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.rank ≤ r)
    (hmin :
      let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
      ‖(Y - 1) * X‖ ^ 2 =
        ‖(leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ - 1) * X‖ ^ 2) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    ‖leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ‖ ≤ ‖Y‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (empiricalProj_norm_sq_le_of_minimizer hD hr1 hrk hY hmin)

/-- Gauge-invariant empirical Bayes optimality for `ae_hat = optimalLinearAutoencoder D hrn K`
(`IsUnit K`): for every `ae : LinearAutoencoder n r`, `‖(ae_hat.eval - 1) * X‖ ^ 2 ≤
‖(ae.eval - 1) * X‖ ^ 2`, and any minimizer `ae` satisfies `‖ae_hat.eval‖ ≤ ‖ae.eval‖`. -/
theorem empiricalLinearAutoencoder_opt {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ X.rank) {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    let ae_hat := optimalLinearAutoencoder D hrn K
    (∀ ae : LinearAutoencoder n r, ‖(ae_hat.eval - 1) * X‖ ^ 2 ≤ ‖(ae.eval - 1) * X‖ ^ 2) ∧
    (∀ ae : LinearAutoencoder n r,
      ‖(ae.eval - 1) * X‖ ^ 2 = ‖(ae_hat.eval - 1) * X‖ ^ 2 → ‖ae_hat.eval‖ ≤ ‖ae.eval‖) := by
  intro hrn ae_hat
  have heval : ae_hat.eval = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ :=
    eval_optimalLinearAutoencoder D hrn hK
  rw [heval]
  exact ⟨fun ae ↦ empiricalProj_frobenius_sq_le hD hrk ae.rank_eval_le,
    fun ae hmin ↦ empiricalProj_norm_le_of_minimizer hD hr1 hrk ae.rank_eval_le hmin⟩

/-- Combined empirical Bayes risk optimality theorem in terms of the sample reconstruction loss
`(1 / N) * ∑ j, ‖ae.apply x_j - x_j‖ ^ 2` for `ae_hat = optimalLinearAutoencoder D hrn K`. -/
theorem empiricalLinearAutoencoder_full_opt {n N : ℕ} {D : Matrix.FullSVD n N}
    {X : Matrix (Fin n) (Fin N) ℝ} (hD : D.IsFullSVD X)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ X.rank) {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) :
    let hrn : r ≤ n := hrk.trans (by simpa using X.rank_le_card_height)
    let ae_hat := optimalLinearAutoencoder D hrn K
    ae_hat.eval.rank = r ∧
    (∀ ae : LinearAutoencoder n r,
      (1 / (N : ℝ)) *
          ∑ j : Fin N,
            ‖ae_hat.apply (WithLp.toLp 2 (fun i ↦ X i j)) -
              WithLp.toLp 2 (fun i ↦ X i j)‖ ^ 2 ≤
        (1 / (N : ℝ)) *
          ∑ j : Fin N,
            ‖ae.apply (WithLp.toLp 2 (fun i ↦ X i j)) -
              WithLp.toLp 2 (fun i ↦ X i j)‖ ^ 2) ∧
    (∀ ae : LinearAutoencoder n r,
      ‖(ae.eval - 1) * X‖ ^ 2 = ‖(ae_hat.eval - 1) * X‖ ^ 2 →
      ‖ae_hat.eval‖ ^ 2 ≤ ‖ae.eval‖ ^ 2) := by
  intro hrn ae_hat
  have heval : ae_hat.eval = leftSingularCols D hrn * (leftSingularCols D hrn)ᵀ :=
    eval_optimalLinearAutoencoder D hrn hK
  refine ⟨?_, fun ae ↦ ?_, fun ae hmin ↦ ?_⟩
  · rw [heval]
    exact rank_optimalProj hD hrn
  · rw [empiricalLinearAutoencoderLoss_eq_frobenius X ae_hat,
      empiricalLinearAutoencoderLoss_eq_frobenius X ae, heval]
    exact mul_le_mul_of_nonneg_left
      (empiricalProj_frobenius_sq_le hD hrk ae.rank_eval_le) (by positivity)
  · rw [heval] at hmin ⊢
    exact empiricalProj_norm_sq_le_of_minimizer hD hr1 hrk ae.rank_eval_le hmin

end EmpiricalBayesRisk

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def diagFullSVD2 (d₀ d₁ : ℝ) : Matrix.FullSVD 2 2 :=
  ⟨1, ![d₀, d₁], 1⟩

private lemma isFullSVD_diagFullSVD2 {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hge : d₁ ≤ d₀) :
    (diagFullSVD2 d₀ d₁).IsFullSVD (Matrix.diagonal ![d₀, d₁]) := by
  refine (Matrix.FullSVD.isFullSVD_iff (diagFullSVD2 d₀ d₁) (Matrix.diagonal ![d₀, d₁])).mpr
    ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [diagFullSVD2, hd₀, hd₁]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [diagFullSVD2, hge] at hij ⊢
  · simp only [Matrix.FullSVD.eval_def, diagFullSVD2, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.sigmaMatrix_apply]

private lemma one_entry_castLE_zero (hr2 : 1 ≤ 2) (i : Fin 2) (j : Fin 1) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i (Fin.castLE hr2 j) = if i = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma proj_diagFullSVD2 (d₀ d₁ : ℝ) (hr2 : 1 ≤ 2) :
    leftSingularCols (diagFullSVD2 d₀ d₁) hr2 *
        (leftSingularCols (diagFullSVD2 d₀ d₁) hr2)ᵀ =
      Matrix.diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagFullSVD2, Matrix.mul_apply, Matrix.transpose_apply, one_entry_castLE_zero hr2]

/-- Non-vacuity and unique-minimizer witness on `Fin 2`: for `L = diagonal ![2, 1]`
(`σ_0 = 2 > σ_1 = 1 > 0`) and `r = 1`, `Y_tilde = diagonal ![1, 0]` is the unique rank-`≤ 1`
minimizer of `Y ↦ ‖Y * L - L‖ ^ 2`, attaining squared error `1` and squared Frobenius norm `1`. -/
theorem bayesLinearAutoencoder_unique_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Y_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    L.rank = 2 ∧
      Y_tilde.rank = 1 ∧
      ‖Y_tilde * L - L‖ ^ 2 = 1 ∧
      ‖Y_tilde‖ ^ 2 = 1 ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank ≤ 1 →
        ‖Y * L - L‖ ^ 2 = ‖Y_tilde * L - L‖ ^ 2 → Y = Y_tilde) := by
  dsimp only
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Y_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hL_rank : L.rank = 2 := by
    have hunit : IsUnit L :=
      ⟨⟨L, Matrix.diagonal ![1 / 2, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [L],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [L]⟩, rfl⟩
    exact rank_eq_of_isUnit_det L ((Matrix.isUnit_iff_isUnit_det L).mp hunit)
  let D := diagFullSVD2 2 1
  have hD : D.IsFullSVD L := isFullSVD_diagFullSVD2 (by norm_num) (by norm_num) (by norm_num)
  have hr1 : 1 ≤ 1 := le_rfl
  have hr2 : 1 ≤ 2 := by decide
  have hYt_eq : leftSingularCols D hr2 * (leftSingularCols D hr2)ᵀ = Y_tilde :=
    proj_diagFullSVD2 2 1 hr2
  obtain ⟨hrank, _, _, huniq⟩ := bayesLinearAutoencoder_fullRank_opt hL_rank hD hr1 hr2
  rw [hYt_eq] at hrank huniq
  refine ⟨hL_rank, hrank, ?_, ?_, ?_⟩
  · rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · exact huniq.mpr (Or.inr ⟨by decide, by norm_num [D, diagFullSVD2]⟩)

/-- Spectral-gap sharpness witness on `Fin 2`: when `σ_0 = σ_1 = 1` (`L = 1`), the distinct
rank-`1` orthogonal projectors `Y₁ = diagonal ![1, 0]` and `Y₂ = diagonal ![0, 1]` both attain
the minimal rank-`≤ 1` squared Frobenius risk `1`. -/
theorem bayesLinearAutoencoder_nonunique_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    Y₁ ≠ Y₂ ∧
      ‖Y₁ * L - L‖ ^ 2 = 1 ∧
      ‖Y₂ * L - L‖ ^ 2 = 1 ∧
      ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank ≤ 1 → 1 ≤ ‖Y * L - L‖ ^ 2 := by
  dsimp only
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hne : Y₁ ≠ Y₂ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Y₁, Y₂] at h00
  have h1 : ‖Y₁ * L - L‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [L, Y₁, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ‖Y₂ * L - L‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [L, Y₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hne, h1, h2, fun Y hY ↦ ?_⟩
  let D := diagFullSVD2 1 1
  have hL1 : L = Matrix.diagonal ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hD : D.IsFullSVD L :=
    hL1 ▸ isFullSVD_diagFullSVD2 zero_le_one zero_le_one le_rfl
  have hr2 : 1 ≤ 2 := by decide
  have hYt_eq : leftSingularCols D hr2 * (leftSingularCols D hr2)ᵀ = Y₁ :=
    proj_diagFullSVD2 1 1 hr2
  have hopt := optimalProj_frobenius_sq_le hD hr2 hY
  rwa [hYt_eq, h1] at hopt

/-- Gauge non-uniqueness witness on `Fin 2`: even when the optimal low-rank projector
`Y_tilde = diagonal ![1, 0]` is unique, rescaling by `K = (2 : ℝ) • 1 ≠ 1` produces distinct
optimal autoencoders `ae₁ ≠ ae₂` (`ae₂ = ae₁.gaugeTransform K`) with identical `eval`. -/
theorem linearAutoencoder_gauge_nonunique_fin_two :
    let D : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
    let hr2 : 1 ≤ 2 := by decide
    let K : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let ae₁ := optimalLinearAutoencoder D hr2 1
    let ae₂ := optimalLinearAutoencoder D hr2 K
    IsUnit K ∧ K ≠ 1 ∧ ae₂ = ae₁.gaugeTransform K ∧ ae₁ ≠ ae₂ ∧ ae₁.eval = ae₂.eval := by
  dsimp only
  let D : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
  let hr2 : 1 ≤ 2 := by decide
  let K : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let ae₁ := optimalLinearAutoencoder D hr2 1
  let ae₂ := optimalLinearAutoencoder D hr2 K
  have hKinv : K⁻¹ = (1 / 2 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [K])
  have hK : IsUnit K :=
    ⟨⟨K, (1 / 2 : ℝ) • 1,
      by ext i j; fin_cases i; fin_cases j; simp [K],
      by ext i j; fin_cases i; fin_cases j; simp [K]⟩, rfl⟩
  have hKne : K ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num [K] at h00
  have hgauge : ae₂ = ae₁.gaugeTransform K := by
    ext i j
    · simp [ae₁, ae₂, hKinv]
    · simp [ae₁, ae₂]
  have hae_ne : ae₁ ≠ ae₂ := by
    intro h
    have hD00 := congrArg (fun ae : LinearAutoencoder 2 1 ↦ ae.D 0 0) h
    simp [ae₁, ae₂, D, K, Matrix.mul_apply, one_entry_castLE_zero hr2] at hD00
  have heval : ae₁.eval = ae₂.eval := by
    rw [eval_optimalLinearAutoencoder D hr2 isUnit_one,
      eval_optimalLinearAutoencoder D hr2 hK]
  exact ⟨hK, hKne, hgauge, hae_ne, heval⟩

/-- Rank-deficient empirical Bayes witness on `Fin 2`: for `X = diagonal ![3, 0]` (`X.rank = 1`),
`Y_hat = diagonal ![1, 0]` satisfies `‖(Y_hat - 1) * X‖ ^ 2 = 0` and has minimal squared
Frobenius norm `1` among all rank-`≤ 1` minimizers. -/
theorem empiricalLinearAutoencoder_rankDeficient_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
    let Y_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    X.rank = 1 ∧
      sampleSecondMomentMatrix X = Matrix.diagonal ![9, 0] ∧
      ‖(Y_hat - 1) * X‖ ^ 2 = 0 ∧
      ‖Y_hat‖ ^ 2 = 1 ∧
      ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank ≤ 1 →
        ‖(Y - 1) * X‖ ^ 2 = 0 → 1 ≤ ‖Y‖ ^ 2 := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let Y_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let D := diagFullSVD2 3 0
  have hD : D.IsFullSVD X := isFullSVD_diagFullSVD2 (by norm_num) le_rfl (by norm_num)
  have hX_rank : X.rank = 1 := by
    have hcard := hD.toOrderedThinSVD.card_pos_eq_rank
    have hfilt :
        (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.toThin.s i) =
          {⟨0, by decide⟩} := by
      ext i
      fin_cases i <;> simp [D, diagFullSVD2]
    rw [hfilt, Finset.card_singleton] at hcard
    exact hcard.symm
  have hS : sampleSecondMomentMatrix X = Matrix.diagonal ![9, 0] := by
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [X, sampleSecondMomentMatrix_apply]); norm_num
  have hloss0 : ‖(Y_hat - 1) * X‖ ^ 2 = 0 := by
    have hmul : (Y_hat - 1) * X = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X, Y_hat, Matrix.mul_apply]
    rw [hmul, norm_zero, zero_pow two_ne_zero]
  have hnorm1 : ‖Y_hat‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Y_hat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  refine ⟨hX_rank, hS, hloss0, hnorm1, fun Y hY hY0 ↦ ?_⟩
  have hrk : 1 ≤ X.rank := hX_rank.ge
  have hr2 : 1 ≤ 2 := hrk.trans (by simpa using X.rank_le_card_height)
  have hYt_eq : leftSingularCols D hr2 * (leftSingularCols D hr2)ᵀ = Y_hat :=
    proj_diagFullSVD2 3 0 hr2
  have hmin : ‖(Y - 1) * X‖ ^ 2 =
      ‖(leftSingularCols D hr2 * (leftSingularCols D hr2)ᵀ - 1) * X‖ ^ 2 := by
    rw [hYt_eq, hloss0, hY0]
  have hnorm_le := empiricalProj_norm_sq_le_of_minimizer hD le_rfl hrk hY hmin
  dsimp only at hnorm_le
  rwa [hYt_eq, hnorm1] at hnorm_le

end Witnesses

end Papers.arxiv_2501_14636
