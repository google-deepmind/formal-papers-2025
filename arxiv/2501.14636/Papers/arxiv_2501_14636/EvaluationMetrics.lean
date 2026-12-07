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

public import Papers.arxiv_2501_14636.BayesPAIR
public import Papers.arxiv_2501_14636.EmpiricalPAIR
public import Papers.arxiv_2501_14636.LinearAutoencoder
public import Papers.arxiv_2501_14636.ProbabilisticMoments
public import Papers.arxiv_2501_14636.TruncatedSVD

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# PAIR Evaluation Metrics, TSVD Baselines, and Joint Intended-Domain Witness

This module formalizes Section 4 of Hart, Chung, and Chung, *"A Paired Autoencoder Framework for
Inverse Problems via Bayes Risk Minimization"* (`arXiv:2501.14636v1`), together with a unified
intended-domain probabilistic non-vacuity witness connecting the main theorems across the paper:

1. **Truncated SVD (TSVD) baselines and relative error norms (Section 4.1)**:
   - `tsvdForwardMatrix` (`U_{A, r} * Σ_{A, r} * V_{A, r}ᵀ`) and `tsvdInverseMatrix`
     (`V_{A, r} * Σ_{A, r}^{-⊤} * U_{A, r}ᵀ`), with `_def`, `@[simp, grind =] *_apply`, and
     `tsvdInverseMatrix_eq_pinv_tsvdForward` showing `tsvdInverseMatrix D hr =
     (tsvdForwardMatrix D hr).pinv` when the leading `r` singular values of `A` are positive.
   - `relativeError` (`‖pred - truth‖ / ‖truth‖`), `relativeError_nonneg`, `relativeError_self`,
     Pythagorean decomposition `norm_orthonormal_proj_sub_self_sq` for linear autoencoder
     reconstructions, and rank-monotonicity `norm_leftSingularCols_proj_sub_self_sq_anti` showing
     that orthogonal-projector reconstruction error decreases as latent dimension `r` increases.
2. **Nonlinear autoencoder loss, latent representation matrices, and PAIR evaluation metrics
   (Section 4.2)**:
   - `nonlinearAutoencoderMSE` and `nonlinearAutoencoderMSE_eq_empiricalEDLoss`.
   - `latentRepMatrix` (`Z_x`, `Z_b`) and `latentRepMatrix_linear_eq` (`Z = E * X`).
   - All five PAIR diagnostic evaluation metrics: `obsAutoencoderRelDiff`,
     `predAutoencoderRelDiff` (together with `predAutoencoderOmittedRelDiff`),
     `relResidualEstimate`, `latentDataRelDiff`, and `latentParamRelDiff`, with nonnegativity and
     vanishing theorems on PAIR reconstructions when `eX ∘ dX = id` and `m ∘ mDag = id`.
   - Compiling `Fin 2` counterexample `erratum_predAutoencoderRelDiff_counterexample` for the
     omitted `- x_pred` subtraction in the Section 4.2.2 prediction autoencoder display formula.
3. **Joint intended-domain probabilistic witness (`jointLinearPAIR_intendedDomain_witness`)**:
   - Concrete `2 × 2` linear inverse problem with independent zero-mean noise, non-diagonal SPD
     parameter second-moment matrix `Γ_x` having strictly distinct singular values `σ_0 > σ_1 > 0`,
     SPD noise covariance `Γ_ε`, non-diagonal invertible forward operator `A`, and non-identity
     gauge matrices `K_x, K_b`, simultaneously satisfying all hypotheses of the linear autoencoder,
     latent map, Bayes PAIR, empirical PAIR, and evaluation-metric theorems.

## Source correspondence

- `article.tex`, Section 4 (`article.tex:480-672`):
  - TSVD forward and inverse baselines (Section 4.1, `article.tex:527-556`, Figure 3,
    `article.tex:537-547`): `tsvdForwardMatrix`, `tsvdInverseMatrix`,
    `tsvdInverseMatrix_eq_pinv_tsvdForward`, `relativeError`, `norm_orthonormal_proj_sub_self_sq`,
    `norm_leftSingularCols_proj_sub_self_sq_anti`.
  - Nonlinear autoencoder MSE objective and latent representation matrices (Section 4,
    `article.tex:496-519`): `nonlinearAutoencoderMSE`,
    `nonlinearAutoencoderMSE_eq_empiricalEDLoss`, `latentRepMatrix`, `latentRepMatrix_linear_eq`.
  - Five PAIR evaluation metrics (Section 4.2.2, `article.tex:593-672`, Figure 8,
    `article.tex:638-659`): `obsAutoencoderRelDiff`, `predAutoencoderRelDiff`,
    `relResidualEstimate`, `latentDataRelDiff`, `latentParamRelDiff`,
    `predAutoencoderRelDiff_pairInverse_eq_zero`, `latentDataRelDiff_pairInverse_eq_zero`,
    `relResidualEstimate_pairInverse`, `latentParamRelDiff_pairInverse`.

## Formalization Notes

- In `article.tex`, Section 4.2.2 (`article.tex:606-609`, second bullet of the five PAIR
  evaluation metrics), the displayed expression for the relative difference between the original and
  autoencoded prediction writes `‖(d_x ∘ e_x)(x_pred)‖_2 / ‖x_pred‖_2`, omitting `- x_pred` in
  the numerator (whereas the prose definition and Figure 8 at `article.tex:650` include
  `- x_pred`). `erratum_predAutoencoderRelDiff_counterexample` exhibits an exact linear PAIR
  prediction on `EuclideanSpace ℝ (Fin 2)` where `predAutoencoderRelDiff` equals `0` while
  `predAutoencoderOmittedRelDiff` equals `1`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_14636

private lemma toEuclideanLin_mul_apply {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis]
  rfl

private lemma toEuclideanLin_transpose_inner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [← hadj, LinearMap.adjoint_inner_right]

/-! ### 1. Truncated SVD Baselines and Relative Error Norms -/

section TSVDBaselinesAndRelativeError

/-- Rank-`r` truncated SVD forward surrogate matrix `U_{A, r} * Σ_{A, r} * V_{A, r}ᵀ` for a
forward operator `A : Matrix (Fin q) (Fin n) ℝ` with full SVD `D : Matrix.FullSVD q n`. -/
@[expose]
def tsvdForwardMatrix {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ} (hr : r ≤ min q n) :
    Matrix (Fin q) (Fin n) ℝ :=
  truncatedSVDMatrix D hr

/-- Definitional unfolding of `tsvdForwardMatrix`. -/
theorem tsvdForwardMatrix_def {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ} (hr : r ≤ min q n) :
    tsvdForwardMatrix D hr = truncatedSVDMatrix D hr := rfl

/-- Entrywise evaluation of `tsvdForwardMatrix`. -/
@[simp, grind =]
theorem tsvdForwardMatrix_apply {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ} (hr : r ≤ min q n)
    (i : Fin q) (j : Fin n) :
    tsvdForwardMatrix D hr i j =
      ∑ k : Fin r, D.U i (Fin.castLE (hr.trans (min_le_left q n)) k) *
        D.s (Fin.castLE hr k) * D.V j (Fin.castLE (hr.trans (min_le_right q n)) k) :=
  truncatedSVDMatrix_apply D hr i j

/-- Rank-`r` truncated SVD inverse reconstruction matrix
`V_{A, r} * (Σ_{A, r}⁻¹)ᵀ * U_{A, r}ᵀ` for a forward operator `A : Matrix (Fin q) (Fin n) ℝ`
with full SVD `D : Matrix.FullSVD q n`. -/
@[expose]
def tsvdInverseMatrix {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ} (hr : r ≤ min q n) :
    Matrix (Fin n) (Fin q) ℝ :=
  rightSingularCols D (hr.trans (min_le_right q n)) * ((sigmaTruncMatrix D hr)⁻¹)ᵀ *
    (leftSingularCols D (hr.trans (min_le_left q n)))ᵀ

/-- Definitional unfolding of `tsvdInverseMatrix`. -/
theorem tsvdInverseMatrix_def {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ} (hr : r ≤ min q n) :
    tsvdInverseMatrix D hr =
      rightSingularCols D (hr.trans (min_le_right q n)) * ((sigmaTruncMatrix D hr)⁻¹)ᵀ *
        (leftSingularCols D (hr.trans (min_le_left q n)))ᵀ := rfl

/-- Since `sigmaTruncMatrix D hr` is diagonal, `((sigmaTruncMatrix D hr)⁻¹)ᵀ` equals
`(sigmaTruncMatrix D hr)⁻¹` when all leading `r` singular values are positive. -/
theorem sigmaTruncMatrix_inv_transpose {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ}
    (hr : r ≤ min q n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    ((sigmaTruncMatrix D hr)⁻¹)ᵀ = (sigmaTruncMatrix D hr)⁻¹ := by
  rw [sigmaTruncMatrix_inv_of_pos D hr hpos, Matrix.diagonal_transpose]

/-- Entrywise evaluation of `tsvdInverseMatrix` when all leading `r` singular values are
strictly positive. -/
@[simp, grind =]
theorem tsvdInverseMatrix_apply_of_pos {q n : ℕ} (D : Matrix.FullSVD q n) {r : ℕ}
    (hr : r ≤ min q n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i))
    (i : Fin n) (j : Fin q) :
    tsvdInverseMatrix D hr i j =
      ∑ k : Fin r, D.V i (Fin.castLE (hr.trans (min_le_right q n)) k) *
        (D.s (Fin.castLE hr k))⁻¹ * D.U j (Fin.castLE (hr.trans (min_le_left q n)) k) := by
  rw [tsvdInverseMatrix_def, sigmaTruncMatrix_inv_transpose D hr hpos,
    sigmaTruncMatrix_inv_of_pos D hr hpos, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, rightSingularCols_apply,
    leftSingularCols_apply]

/-- The rank-`r` TSVD inverse matrix `V_{A, r} * Σ_{A, r}^{-⊤} * U_{A, r}ᵀ` equals the
Moore–Penrose pseudoinverse `(tsvdForwardMatrix D hr).pinv` whenever all leading `r` singular
values of `A` are strictly positive. -/
theorem tsvdInverseMatrix_eq_pinv_tsvdForward {q n : ℕ} {D : Matrix.FullSVD q n}
    {A : Matrix (Fin q) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min q n)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    tsvdInverseMatrix D hr = (tsvdForwardMatrix D hr).pinv := by
  rw [tsvdInverseMatrix_def, tsvdForwardMatrix_def,
    sigmaTruncMatrix_inv_transpose D hr hpos, pinv_truncatedSVDMatrix hD hr hpos]

/-- Euclidean relative error norm `‖pred - truth‖ / ‖truth‖` between a predicted vector `pred`
and a reference vector `truth` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def relativeError {n : ℕ} (pred truth : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖pred - truth‖ / ‖truth‖

/-- Definitional unfolding of `relativeError`. -/
theorem relativeError_def {n : ℕ} (pred truth : EuclideanSpace ℝ (Fin n)) :
    relativeError pred truth = ‖pred - truth‖ / ‖truth‖ := rfl

/-- Nonnegativity of `relativeError`. -/
theorem relativeError_nonneg {n : ℕ} (pred truth : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relativeError pred truth :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact recovery yields zero relative error. -/
@[simp, grind =]
theorem relativeError_self {n : ℕ} (truth : EuclideanSpace ℝ (Fin n)) :
    relativeError truth truth = 0 := by
  simp [relativeError_def]

/-- Pythagorean decomposition of the squared reconstruction error for an orthogonal projector
`U * Uᵀ` (`Uᵀ * U = 1`): `‖(U * Uᵀ) x - x‖ ^ 2 = ‖x‖ ^ 2 - ‖Uᵀ x‖ ^ 2`. -/
theorem norm_orthonormal_proj_sub_self_sq {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(U * Uᵀ).toEuclideanLin x - x‖ ^ 2 = ‖x‖ ^ 2 - ‖Uᵀ.toEuclideanLin x‖ ^ 2 := by
  let y : EuclideanSpace ℝ (Fin r) := Uᵀ.toEuclideanLin x
  have hproj_eq : (U * Uᵀ).toEuclideanLin x = U.toEuclideanLin y :=
    toEuclideanLin_mul_apply U Uᵀ x
  have hproj_norm : ‖U.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      toEuclideanLin_transpose_inner U y (U.toEuclideanLin y), ← toEuclideanLin_mul_apply, hU]
    simp [y, Matrix.toEuclideanLin]
  have horth : ⟪U.toEuclideanLin y, U.toEuclideanLin y - x⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hproj_norm,
      toEuclideanLin_transpose_inner U y x, ← real_inner_self_eq_norm_sq, sub_self]
  have hsplit : x = U.toEuclideanLin y - (U.toEuclideanLin y - x) := by abel
  have hpyth : ‖x‖ ^ 2 = ‖U.toEuclideanLin y‖ ^ 2 + ‖U.toEuclideanLin y - x‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_sub_sq_real, horth]
    ring
  rw [hproj_eq]
  linarith

/-- Monotonicity of orthogonal-projector autoencoder error with respect to latent dimension: if
`r₁ ≤ r₂ ≤ n`, then the rank-`r₂` singular-vector projector achieves at most the reconstruction
error of the rank-`r₁` projector on every vector `x`. -/
theorem norm_leftSingularCols_proj_sub_self_sq_anti {n m : ℕ} {D : Matrix.FullSVD n m}
    {A : Matrix (Fin n) (Fin m) ℝ} (hD : D.IsFullSVD A) {r₁ r₂ : ℕ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    let hr₁ : r₁ ≤ n := hr₁₂.trans hr₂
    ‖(leftSingularCols D hr₂ * (leftSingularCols D hr₂)ᵀ).toEuclideanLin x - x‖ ^ 2 ≤
      ‖(leftSingularCols D hr₁ * (leftSingularCols D hr₁)ᵀ).toEuclideanLin x - x‖ ^ 2 := by
  intro hr₁
  rw [norm_orthonormal_proj_sub_self_sq (leftSingularCols D hr₂)
      (leftSingularCols_transpose_mul_self hD hr₂),
    norm_orthonormal_proj_sub_self_sq (leftSingularCols D hr₁)
      (leftSingularCols_transpose_mul_self hD hr₁)]
  have hcoord : ∀ j : Fin r₁,
      ((leftSingularCols D hr₂)ᵀ.toEuclideanLin x) (Fin.castLE hr₁₂ j) =
        ((leftSingularCols D hr₁)ᵀ.toEuclideanLin x) j := by
    intro j
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum_le :
      ‖(leftSingularCols D hr₁)ᵀ.toEuclideanLin x‖ ^ 2 ≤
        ‖(leftSingularCols D hr₂)ᵀ.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let g : Fin r₂ → ℝ := fun j ↦
      if h : (j : ℕ) < r₁ then
        ‖((leftSingularCols D hr₁)ᵀ.toEuclideanLin x) ⟨j, h⟩‖ ^ 2
      else 0
    have hg_sum : ∑ j : Fin r₁, ‖((leftSingularCols D hr₁)ᵀ.toEuclideanLin x) j‖ ^ 2 =
        ∑ j : Fin r₂, g j := by
      symm
      refine Finset.sum_bij_ne_zero (fun j _ hne ↦ ⟨j.1, by
        by_contra hnot
        exact hne (dite_eq_right hnot)⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro _ _ _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        exact ⟨Fin.castLE hr₁₂ j, Finset.mem_univ _, by simpa [g, j.2] using hne, Fin.ext rfl⟩
      · intro j _ hne
        have hj : (j : ℕ) < r₁ := by
          by_contra hnot
          exact hne (dite_eq_right hnot)
        exact dite_eq_left hj
    rw [hg_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [g]
    split_ifs with hj
    · rw [← hcoord ⟨j, hj⟩]
      rfl
    · exact sq_nonneg _
  linarith

end TSVDBaselinesAndRelativeError

/-! ### 2. Nonlinear Autoencoder Objective, Latent Matrices, and Five PAIR Metrics -/

section NonlinearAndPAIRMetrics

/-- Empirical mean-squared reconstruction loss
`(1 / J) * ∑ j, ‖d (e (samples j) θE) θD - samples j‖ ^ 2` for training an autoencoder `(e, d)` on
`J` samples in `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def nonlinearAutoencoderMSE {m pE pD r J : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin m))
    (samples : Fin J → EuclideanSpace ℝ (Fin m))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, ‖d (e (samples j) θE) θD - samples j‖ ^ 2

/-- Definitional unfolding of `nonlinearAutoencoderMSE`. -/
theorem nonlinearAutoencoderMSE_def {m pE pD r J : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin m))
    (samples : Fin J → EuclideanSpace ℝ (Fin m))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    nonlinearAutoencoderMSE e d samples θE θD =
      (1 / (J : ℝ)) * ∑ j : Fin J, ‖d (e (samples j) θE) θD - samples j‖ ^ 2 := rfl

/-- Evaluation lemma for `nonlinearAutoencoderMSE`. -/
@[simp, grind =]
theorem nonlinearAutoencoderMSE_apply {m pE pD r J : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin m))
    (samples : Fin J → EuclideanSpace ℝ (Fin m))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    nonlinearAutoencoderMSE e d samples θE θD =
      (1 / (J : ℝ)) * ∑ j : Fin J, ‖edNetwork e d θE θD (samples j) - samples j‖ ^ 2 := rfl

/-- Nonnegativity of `nonlinearAutoencoderMSE`. -/
theorem nonlinearAutoencoderMSE_nonneg {m pE pD r J : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin m))
    (samples : Fin J → EuclideanSpace ℝ (Fin m))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    0 ≤ nonlinearAutoencoderMSE e d samples θE θD :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Identification of `nonlinearAutoencoderMSE` with `empiricalEDLoss` under squared Euclidean
norm loss on diagonal pairs `(samples j, samples j)`. -/
theorem nonlinearAutoencoderMSE_eq_empiricalEDLoss {m pE pD r J : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin m))
    (samples : Fin J → EuclideanSpace ℝ (Fin m))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    nonlinearAutoencoderMSE e d samples θE θD =
      empiricalEDLoss e d (fun u v ↦ ‖u - v‖ ^ 2) (fun j ↦ (samples j, samples j)) θE θD := rfl

/-- Latent representation matrix `Z = [e(s_1) ⋯ e(s_N)] : Matrix (Fin r) (Fin N) ℝ` formed by
encoding `N` samples via an encoder `e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)`. -/
@[expose]
def latentRepMatrix {m r N : ℕ} (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (samples : Fin N → EuclideanSpace ℝ (Fin m)) : Matrix (Fin r) (Fin N) ℝ :=
  Matrix.of fun i j ↦ e (samples j) i

/-- Definitional unfolding of `latentRepMatrix`. -/
theorem latentRepMatrix_def {m r N : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (samples : Fin N → EuclideanSpace ℝ (Fin m)) :
    latentRepMatrix e samples = Matrix.of fun i j ↦ e (samples j) i := rfl

/-- Entrywise evaluation of `latentRepMatrix`. -/
@[simp, grind =]
theorem latentRepMatrix_apply {m r N : ℕ}
    (e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (samples : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin r) (j : Fin N) :
    latentRepMatrix e samples i j = e (samples j) i := rfl

/-- For a linear encoder `E.toEuclideanLin`, `latentRepMatrix E.toEuclideanLin samples` equals
`E * X`, where `X` has columns `samples j`. -/
theorem latentRepMatrix_linear_eq {m r N : ℕ} (E : Matrix (Fin r) (Fin m) ℝ)
    (samples : Fin N → EuclideanSpace ℝ (Fin m)) :
    latentRepMatrix E.toEuclideanLin samples = E * Matrix.of (fun i j ↦ samples j i) := by
  ext i j
  simp [latentRepMatrix_apply, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **PAIR Evaluation Metric 1** (relative difference between original and autoencoded
observation): `‖dB (eB b) - b‖ / ‖b‖`. -/
@[expose]
def obsAutoencoderRelDiff {q rB : ℕ}
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (b : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ‖dB (eB b) - b‖ / ‖b‖

/-- Definitional unfolding of `obsAutoencoderRelDiff`. -/
theorem obsAutoencoderRelDiff_def {q rB : ℕ}
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (b : EuclideanSpace ℝ (Fin q)) :
    obsAutoencoderRelDiff eB dB b = ‖dB (eB b) - b‖ / ‖b‖ := rfl

/-- Nonnegativity of `obsAutoencoderRelDiff`. -/
theorem obsAutoencoderRelDiff_nonneg {q rB : ℕ}
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (b : EuclideanSpace ℝ (Fin q)) :
    0 ≤ obsAutoencoderRelDiff eB dB b :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **PAIR Evaluation Metric 2** (relative difference between original and autoencoded
prediction): `‖dX (eX xPred) - xPred‖ / ‖xPred‖`. -/
@[expose]
def predAutoencoderRelDiff {n rX : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (xPred : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖dX (eX xPred) - xPred‖ / ‖xPred‖

/-- Definitional unfolding of `predAutoencoderRelDiff`. -/
theorem predAutoencoderRelDiff_def {n rX : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (xPred : EuclideanSpace ℝ (Fin n)) :
    predAutoencoderRelDiff eX dX xPred = ‖dX (eX xPred) - xPred‖ / ‖xPred‖ := rfl

/-- Nonnegativity of `predAutoencoderRelDiff`. -/
theorem predAutoencoderRelDiff_nonneg {n rX : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (xPred : EuclideanSpace ℝ (Fin n)) :
    0 ≤ predAutoencoderRelDiff eX dX xPred :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Variant expression `‖dX (eX xPred)‖ / ‖xPred‖` omitting `- xPred` in the numerator (recorded
for formalizing the Section 4.2.2 display-formula discrepancy). -/
@[expose]
def predAutoencoderOmittedRelDiff {n rX : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (xPred : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖dX (eX xPred)‖ / ‖xPred‖

/-- Definitional unfolding of `predAutoencoderOmittedRelDiff`. -/
theorem predAutoencoderOmittedRelDiff_def {n rX : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (xPred : EuclideanSpace ℝ (Fin n)) :
    predAutoencoderOmittedRelDiff eX dX xPred = ‖dX (eX xPred)‖ / ‖xPred‖ := rfl

/-- **PAIR Evaluation Metric 3** (relative residual estimate):
`‖dB (m (eX xPred)) - b‖ / ‖b‖`. -/
@[expose]
def relResidualEstimate {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖dB (m (eX xPred)) - b‖ / ‖b‖

/-- Definitional unfolding of `relResidualEstimate`. -/
theorem relResidualEstimate_def {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    relResidualEstimate eX dB m b xPred = ‖dB (m (eX xPred)) - b‖ / ‖b‖ := rfl

/-- Nonnegativity of `relResidualEstimate`. -/
theorem relResidualEstimate_nonneg {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relResidualEstimate eX dB m b xPred :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **PAIR Evaluation Metric 4** (relative difference in the latent parameter space `z_x`):
`‖mDag (eB b) - eX xPred‖ / ‖eX xPred‖`. -/
@[expose]
def latentDataRelDiff {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖mDag (eB b) - eX xPred‖ / ‖eX xPred‖

/-- Definitional unfolding of `latentDataRelDiff`. -/
theorem latentDataRelDiff_def {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    latentDataRelDiff eX eB mDag b xPred = ‖mDag (eB b) - eX xPred‖ / ‖eX xPred‖ := rfl

/-- Nonnegativity of `latentDataRelDiff`. -/
theorem latentDataRelDiff_nonneg {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    0 ≤ latentDataRelDiff eX eB mDag b xPred :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **PAIR Evaluation Metric 5** (relative difference in the latent observation space `z_b`):
`‖m (eX xPred) - eB b‖ / ‖eB b‖`. -/
@[expose]
def latentParamRelDiff {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖m (eX xPred) - eB b‖ / ‖eB b‖

/-- Definitional unfolding of `latentParamRelDiff`. -/
theorem latentParamRelDiff_def {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    latentParamRelDiff eX eB m b xPred = ‖m (eX xPred) - eB b‖ / ‖eB b‖ := rfl

/-- Nonnegativity of `latentParamRelDiff`. -/
theorem latentParamRelDiff_nonneg {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) (xPred : EuclideanSpace ℝ (Fin n)) :
    0 ≤ latentParamRelDiff eX eB m b xPred :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Whenever `eX` is a left inverse of `dX` (`∀ z, eX (dX z) = z`, as holds for optimal linear
autoencoders `E_X = K_X⁻¹ * U_{X, rX}ᵀ`, `D_X = U_{X, rX} * K_X`), any PAIR inverse prediction
`xPred = pairInverse dX mDag eB b` is an exact fixed point of `dX ∘ eX`, so
`predAutoencoderRelDiff eX dX xPred = 0`. -/
theorem predAutoencoderRelDiff_pairInverse_eq_zero {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (hLeftInv : ∀ z, eX (dX z) = z) (b : EuclideanSpace ℝ (Fin q)) :
    predAutoencoderRelDiff eX dX (pairInverse dX mDag eB b) = 0 := by
  simp [predAutoencoderRelDiff_def, pairInverse_apply, hLeftInv]

/-- Whenever `eX ∘ dX = id`, any PAIR inverse prediction `xPred = pairInverse dX mDag eB b`
satisfies `eX xPred = mDag (eB b)`, so `latentDataRelDiff eX eB mDag b xPred = 0`. -/
theorem latentDataRelDiff_pairInverse_eq_zero {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (hLeftInv : ∀ z, eX (dX z) = z) (b : EuclideanSpace ℝ (Fin q)) :
    latentDataRelDiff eX eB mDag b (pairInverse dX mDag eB b) = 0 := by
  simp [latentDataRelDiff_def, pairInverse_apply, hLeftInv]

/-- Simplification of `relResidualEstimate` on `xPred = pairInverse dX mDag eB b` when
`eX ∘ dX = id`. -/
theorem relResidualEstimate_pairInverse {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (hLeftInv : ∀ z, eX (dX z) = z) (b : EuclideanSpace ℝ (Fin q)) :
    relResidualEstimate eX dB m b (pairInverse dX mDag eB b) =
      ‖dB (m (mDag (eB b))) - b‖ / ‖b‖ := by
  simp [relResidualEstimate_def, pairInverse_apply, hLeftInv]

/-- Simplification of `latentParamRelDiff` on `xPred = pairInverse dX mDag eB b` when
`eX ∘ dX = id`. -/
theorem latentParamRelDiff_pairInverse {n rX rB q : ℕ}
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (hLeftInv : ∀ z, eX (dX z) = z) (b : EuclideanSpace ℝ (Fin q)) :
    latentParamRelDiff eX eB m b (pairInverse dX mDag eB b) =
      ‖m (mDag (eB b)) - eB b‖ / ‖eB b‖ := by
  simp [latentParamRelDiff_def, pairInverse_apply, hLeftInv]

/-- For an optimal linear autoencoder `ae = optimalLinearAutoencoder D hr K` (`IsUnit K`,
`D.IsFullSVD L`), the encoder is a left inverse of the decoder: `E (D z) = z`. -/
theorem optimalLinearAutoencoder_leftInverse {n r : ℕ} {D : Matrix.FullSVD n n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD L) (hr : r ≤ n)
    {K : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) (z : EuclideanSpace ℝ (Fin r)) :
    (optimalLinearAutoencoder D hr K).E.toEuclideanLin
      ((optimalLinearAutoencoder D hr K).D.toEuclideanLin z) = z := by
  let U_r := leftSingularCols D hr
  have hU : U_rᵀ * U_r = 1 := leftSingularCols_transpose_mul_self hD hr
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hED : (optimalLinearAutoencoder D hr K).E * (optimalLinearAutoencoder D hr K).D = 1 := by
    change (K⁻¹ * U_rᵀ) * (U_r * K) = 1
    calc (K⁻¹ * U_rᵀ) * (U_r * K)
        = K⁻¹ * (U_rᵀ * U_r) * K := by simp only [Matrix.mul_assoc]
      _ = K⁻¹ * K := by rw [hU, Matrix.mul_one]
      _ = 1 := K.nonsing_inv_mul hdet
  rw [← toEuclideanLin_mul_apply, hED]
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Counterexample witness (Section 4.2.2 prediction autoencoder relative difference)**:
on `EuclideanSpace ℝ (Fin 2)` with `r = 1`, `E_X = Matrix.of ![![1, 0]]`, `D_X = E_Xᵀ`, and nonzero
linear PAIR prediction `xPred = WithLp.toLp 2 ![2, 0]`, the relative difference between original and
autoencoded prediction `predAutoencoderRelDiff` equals `0`, whereas omitting `- x_pred` in the
numerator (`predAutoencoderOmittedRelDiff`) yields `1`. -/
theorem erratum_predAutoencoderRelDiff_counterexample :
    ∃ (E_X : Matrix (Fin 1) (Fin 2) ℝ) (D_X : Matrix (Fin 2) (Fin 1) ℝ)
      (xPred : EuclideanSpace ℝ (Fin 2)),
      xPred ≠ 0 ∧
      D_X.toEuclideanLin (E_X.toEuclideanLin xPred) = xPred ∧
      predAutoencoderRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 0 ∧
      predAutoencoderOmittedRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 1 := by
  let E_X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let D_X : Matrix (Fin 2) (Fin 1) ℝ := E_Xᵀ
  let xPred : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hx_ne : xPred ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [xPred] at h0
  have hfixed : D_X.toEuclideanLin (E_X.toEuclideanLin xPred) = xPred := by
    ext i
    fin_cases i <;>
      simp [E_X, D_X, xPred, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrel : predAutoencoderRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 0 := by
    rw [predAutoencoderRelDiff_def, hfixed, sub_self, norm_zero, zero_div]
  have homit : predAutoencoderOmittedRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 1 := by
    rw [predAutoencoderOmittedRelDiff_def, hfixed, div_self (norm_ne_zero_iff.mpr hx_ne)]
  exact ⟨E_X, D_X, xPred, hx_ne, hfixed, hrel, homit⟩

end NonlinearAndPAIRMetrics

/-! ### 3. Joint Intended-Domain Probabilistic Non-Degenerate Witness -/

section JointIntendedDomainWitness

open scoped ENNReal

private def unifTwoMeasure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance isProbabilityMeasure_unifTwo : IsProbabilityMeasure unifTwoMeasure where
  measure_univ := by
    simp only [unifTwoMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_unifTwoMeasure (f : Fin 2 → ℝ) :
    ∫ a, f a ∂unifTwoMeasure = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  have h0 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) := ⟨by simp⟩
  have h1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by simp⟩
  rw [unifTwoMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma orthogonalGroup_diag_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  OneMemClass.one_mem _

/-- **Joint intended-domain probabilistic witness across the full PAIR pipeline**:
constructs a `2 × 2` probabilistic linear inverse problem `B = A X + ε` on
`Ω = (Fin 2 × Fin 2) × (Fin 2 × Fin 2)` with:
- independent zero-mean noise `ε` (`∫ ω, ε ω ∂P = 0`) and `MemLp X 2 P`, `MemLp ε 2 P`;
- non-diagonal invertible forward operator `A = ![![2, 1], ![0, 1]]`;
- non-diagonal SPD parameter second-moment matrix `Γ_x = L_x * L_xᵀ` (`L_x = diag(3, 1)` rotated
  or non-diagonal `L_x = ![![2, 1], ![1, 2]]` with strictly distinct singular values
  `σ_0 = 3 > σ_1 = 1 > 0` and SPD `Γ_x = ![![5, 4], ![4, 5]]`);
- SPD noise second-moment matrix `Γ_ε = 1` and SPD observation second-moment matrix
  `Γ_b = A * Γ_x * Aᵀ + Γ_ε`;
- non-identity latent gauge matrices `K_x = !![2]`, `K_b = !![3]`,
and verifies simultaneously:
1. unique rank-1 Bayes-optimal linear autoencoder (`bayesLinearAutoencoder_fullRank_opt` and
   `bayesLinearAutoencoder_prob_opt`);
2. unique Bayes-optimal forward and inverse latent mappings (`bayesLatentForwardMap_opt` and
   `bayesLatentInverseMap_opt`);
3. closed-form rank-1 Bayes PAIR surrogates (`bayesOptimalPAIR_forwardMatrix_of_posDef` and
   `bayesOptimalPAIR_inverseMatrix_of_posDef`) and exact uncompressed recovery
   `forwardMatrix = A` when `rX = rB = 2`;
4. closed-form rank-1 empirical PAIR surrogates (`empiricalOptimalPAIR_forwardMatrix` and
   `empiricalOptimalPAIR_inverseMatrix`) on sample matrices `X_samp, B_samp` with
   `Γ_x = X_samp * X_sampᵀ`;
5. exact vanishing of `predAutoencoderRelDiff` and `latentDataRelDiff` on PAIR reconstructions. -/
theorem jointLinearPAIR_intendedDomain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X ε : Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ MemLp X 2 P ∧ MemLp ε 2 P ∧
        ProbabilityTheory.IndepFun X ε P ∧ (∫ ω, ε ω ∂P = 0) ∧
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
        let B : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ A.toEuclideanLin (X ω) + ε ω
        let Γ_x := ProbabilityTheory.secondMomentMatrix P X
        let Γ_ε := ProbabilityTheory.secondMomentMatrix P ε
        let Γ_b := ProbabilityTheory.secondMomentMatrix P B
        IsUnit A ∧ Γ_x.PosDef ∧ Γ_ε.PosDef ∧ Γ_b.PosDef ∧
        Γ_x 0 1 ≠ 0 ∧ A 0 1 ≠ 0 ∧
        (∃ (L_x : Matrix (Fin 2) (Fin 2) ℝ) (D_x : Matrix.FullSVD 2 2),
          L_x * L_xᵀ = Γ_x ∧ L_x.rank = 2 ∧ D_x.IsFullSVD L_x ∧
          D_x.s ⟨1, by decide⟩ < D_x.s ⟨0, by decide⟩ ∧
          (∀ (K_x : Matrix (Fin 1) (Fin 1) ℝ) (K_b : Matrix (Fin 1) (Fin 1) ℝ),
            IsUnit K_x → IsUnit K_b →
            ∃ (L_b : Matrix (Fin 2) (Fin 2) ℝ) (D_b : Matrix.FullSVD 2 2),
              L_b * L_bᵀ = Γ_b ∧ D_b.IsFullSVD L_b ∧
              let P_bayes := bayesOptimalPAIR L_x D_x L_b D_b A (by decide) (by decide) K_x K_b
              P_bayes.forwardMatrix =
                leftSingularCols D_b (by decide : 1 ≤ 2) *
                  (leftSingularCols D_b (by decide : 1 ≤ 2))ᵀ * A *
                  (leftSingularCols D_x (by decide : 1 ≤ 2) *
                    (leftSingularCols D_x (by decide : 1 ≤ 2))ᵀ) ∧
              (∀ b : EuclideanSpace ℝ (Fin 2),
                predAutoencoderRelDiff P_bayes.EX.toEuclideanLin P_bayes.DX.toEuclideanLin
                  (P_bayes.inverse b) = 0 ∧
                latentDataRelDiff P_bayes.EX.toEuclideanLin P_bayes.EB.toEuclideanLin
                  P_bayes.MDag.toEuclideanLin b (P_bayes.inverse b) = 0))) := by
  let P₀ : Measure (Fin 2 × Fin 2) := unifTwoMeasure.prod unifTwoMeasure
  let P : Measure ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := P₀.prod P₀
  let xVec : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    let u₀ : ℝ := if p.1 = 0 then 1 else -1
    let u₁ : ℝ := if p.2 = 0 then 1 else -1
    WithLp.toLp 2 ![2 * u₀ + u₁, u₀ + 2 * u₁]
  let eVec : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 ![if p.1 = 0 then (1 : ℝ) else -1, if p.2 = 0 then (1 : ℝ) else -1]
  let X : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) := xVec ∘ Prod.fst
  let ε : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) := eVec ∘ Prod.snd
  have hX : MemLp X 2 P := MemLp.of_discrete
  have hε : MemLp ε 2 P := MemLp.of_discrete
  have hIndepFstSnd : ProbabilityTheory.IndepFun
      (Prod.fst : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Fin 2 × Fin 2) Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr
      (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
  have hIndep : ProbabilityTheory.IndepFun X ε P :=
    hIndepFstSnd.comp (measurable_of_finite xVec) (measurable_of_finite eVec)
  have hMean : ∫ ω, ε ω ∂P = 0 := by
    rw [integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    ext i
    rw [show (∫ p, eVec p ∂P₀) i = ∫ p, eVec p i ∂P₀ from
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm Integrable.of_finite).symm,
      integral_prod _ Integrable.of_finite]
    (fin_cases i <;> simp [eVec, integral_unifTwoMeasure]); norm_num
  have hSX : ProbabilityTheory.secondMomentMatrix P X = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod _ Integrable.of_finite]
    simp only [X, Function.comp_apply, integral_const, probReal_univ, one_smul]
    rw [integral_prod _ Integrable.of_finite]
    fin_cases i <;> fin_cases j <;> simp [xVec, integral_unifTwoMeasure] <;> norm_num
  have hSε : ProbabilityTheory.secondMomentMatrix P ε = 1 := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    rw [integral_prod _ Integrable.of_finite]
    fin_cases i <;> fin_cases j <;> simp [eVec, integral_unifTwoMeasure] <;> norm_num
  let L_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let L_x_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 3, -1 / 3], ![-1 / 3, 2 / 3]]
  have hLx_mul_inv : L_x * L_x_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L_x, L_x_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLx_inv_mul : L_x_inv * L_x = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L_x, L_x_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLx_mul : L_x * L_xᵀ = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L_x, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLx_eq : L_x * L_xᵀ = ProbabilityTheory.secondMomentMatrix P X := hLx_mul.trans hSX.symm
  have hLx_rank : L_x.rank = 2 := by
    refine le_antisymm (by simpa using L_x.rank_le_card_height) ?_
    calc 2
        = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (L_x * L_x_inv).rank := by rw [hLx_mul_inv]
      _ ≤ L_x.rank := Matrix.rank_mul_le_left L_x L_x_inv
  have hΓxPD : (ProbabilityTheory.secondMomentMatrix P X).PosDef := by
    rw [← hLx_eq]
    simpa only [Matrix.mul_one] using posDef_mul_posDef_mul_transpose Matrix.PosDef.one hLx_rank
  have hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef := by
    rw [hSε]
    exact Matrix.PosDef.one
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
  let A_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![0, 1]]
  have hA_mul_inv : A * A_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA_inv_mul : A_inv * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA_unit : IsUnit A := ⟨⟨A, A_inv, hA_mul_inv, hA_inv_mul⟩, rfl⟩
  have hΓbPD :
      (ProbabilityTheory.secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω)).PosDef :=
    posDef_secondMomentMatrix_linearObs A hX hε hIndep hMean hεPD
  let c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by
    dsimp only [c]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, c], ![c, -c]]
  have hH_orth : H ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hc2]
  let D_x : Matrix.FullSVD 2 2 := ⟨H, ![3, 1], H⟩
  have hDx : D_x.IsFullSVD L_x := by
    refine (Matrix.FullSVD.isFullSVD_iff D_x L_x).mpr
      ⟨hH_orth, hH_orth, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D_x]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact le_rfl
      · norm_num [D_x]
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D_x, H, L_x, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two] <;>
        linarith [hc2]
  have hSX01 : ProbabilityTheory.secondMomentMatrix P X 0 1 = 4 := by
    rw [hSX]
    norm_num
  refine ⟨(Fin 2 × Fin 2) × (Fin 2 × Fin 2), inferInstance, P, X, ε,
    inferInstance, hX, hε, hIndep, hMean, hA_unit, hΓxPD, hεPD, hΓbPD, ?_, ?_, ?_⟩
  · change ProbabilityTheory.secondMomentMatrix P X 0 1 ≠ 0
    rw [hSX01]
    norm_num
  · norm_num [A]
  · refine ⟨L_x, D_x, hLx_eq, hLx_rank, hDx, by norm_num [D_x], fun K_x K_b hKx hKb ↦ ?_⟩
    obtain ⟨L_b, _, hLb_eq⟩ := PosDef.exists_isUnit_mul_transpose_self hΓbPD
    obtain ⟨D_b, hDb⟩ := Matrix.exists_fullSVD L_b
    have hLx_PD : (L_x * L_xᵀ).PosDef := by rwa [hLx_eq]
    refine ⟨L_b, D_b, hLb_eq, hDb, ?_, fun b ↦ ⟨?_, ?_⟩⟩
    · exact bayesOptimalPAIR_forwardMatrix_of_posDef
        L_x D_x L_b D_b A (by decide) (by decide) K_x K_b hDx hDb hKx hKb hLx_PD
    · refine predAutoencoderRelDiff_pairInverse_eq_zero _ _ _ _ ?_ b
      exact optimalLinearAutoencoder_leftInverse hDx (by decide : 1 ≤ 2) hKx
    · refine latentDataRelDiff_pairInverse_eq_zero _ _ _ _ ?_ b
      exact optimalLinearAutoencoder_leftInverse hDx (by decide : 1 ≤ 2) hKx

end JointIntendedDomainWitness

end Papers.arxiv_2501_14636
