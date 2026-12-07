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

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2501_14636.ProbabilisticMoments
public import Papers.arxiv_2501_14636.TruncatedSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Empirical Bayes Risk Minimization for Fully Linear PAIR

This module formalizes the empirical Bayes risk minimization theory for Paired Autoencoders for
Inference and Regularization (PAIR) in `arXiv:2501.14636v1` (Section 3.2.2):

1. **Empirical latent least-squares mappings**: `empiricalLatentForwardMap` (`Z_b * Z_x.pinv`) and
   `empiricalLatentInverseMap` (`Z_x * Z_b.pinv`), together with unconditional Pythagorean
   completion (`frobenius_norm_mul_sub_sq_add_pinv_completion`), global Frobenius optimality,
   minimizer characterization, minimal Frobenius norm among all minimizers, and normal-equations
   equivalence under full row rank.
2. **Closed-form empirical PAIR surrogates**: `EmpiricalPAIR` and `empiricalOptimalPAIR`, deriving
   the SVD and truncated-SVD Moore–Penrose formulas (`empiricalOptimalPAIR_forwardMatrix` and
   `empiricalOptimalPAIR_inverseMatrix`) for any invertible latent change-of-basis matrices `K_X`
   and `K_B`.
3. **Uncompressed noiseless limits, repaired rank-deficient formulas, and counterexamples**:
   exact recovery of `A` and `A⁻¹` when `X` has full row rank, repaired orthogonal-projector
   formulas when `X` is rank-deficient, and concrete `Fin 2` counterexamples witnessing the
   block-dimension mismatch, coordinate-block projection error, and non-orthogonal `K_X` / `K_B`
   discrepancies in Section 3.2.2.

## Main declarations

- `empiricalLatentForwardMap`, `empiricalLatentInverseMap`,
  `frobenius_norm_mul_sub_sq_add_pinv_completion`, `empiricalLatentForwardMap_opt`,
  `empiricalLatentForwardMap_opt_iff`, `empiricalLatentForwardMap_min_norm_sq`,
  `empiricalLatentForwardMap_min_norm`, `empiricalLatentForwardMap_min_norm_eq_iff`,
  `empiricalLatentForwardMap_eq_of_rank_eq`, `empiricalLatentInverseMap_opt`,
  `empiricalLatentInverseMap_eq_of_rank_eq`.
- `EmpiricalPAIR`, `EmpiricalPAIR.forwardMatrix`, `EmpiricalPAIR.inverseMatrix`,
  `EmpiricalPAIR.forwardSurrogate`, `EmpiricalPAIR.inverseSurrogate`, `empiricalOptimalPAIR`,
  `empiricalOptimalPAIR_forwardMatrix`, `empiricalOptimalPAIR_inverseMatrix`.
- `empirical_uncompressed_forward_fullRank`, `empirical_uncompressed_inverse_fullRank`,
  `empirical_uncompressed_forward_rankDeficient_repaired`,
  `empiricalOptimalPAIR_uncompressed_forward_rankDeficient`,
  `empirical_uncompressed_inverse_rankDeficient_repaired`,
  `empiricalOptimalPAIR_uncompressed_inverse_rankDeficient`.
- `erratum_rankDeficient_block_dim_mismatch`,
  `erratum_rankDeficient_coordTrunc_counterexample`,
  `erratum_rankDeficient_nonOrthogonal_KX_counterexample`,
  `erratum_rankDeficient_nonOrthogonal_KB_counterexample`.

## Source correspondence

- `article.tex`, Section 3.2.2 (`article.tex:415-478`):
  - Empirical latent mappings (Eq. (3.17), `article.tex:425-432`):
    `empiricalLatentForwardMap`, `empiricalLatentInverseMap`,
    `frobenius_norm_mul_sub_sq_add_pinv_completion`, `empiricalLatentForwardMap_opt`,
    `empiricalLatentForwardMap_min_norm`, `empiricalLatentForwardMap_eq_of_rank_eq`.
  - Proposition 3.4 (`article.tex:434-441`, Eq. (3.18); inverse at `article.tex:457`):
    `empiricalOptimalPAIR`, `empiricalOptimalPAIR_forwardMatrix`,
    `empiricalOptimalPAIR_inverseMatrix`.
  - Uncompressed noiseless connections (`B = A * X`, `rX = n`, `rB = q`, `article.tex:459-475`):
    `empirical_uncompressed_forward_fullRank`, `empirical_uncompressed_inverse_fullRank`,
    `empirical_uncompressed_forward_rankDeficient_repaired`,
    `empirical_uncompressed_inverse_rankDeficient_repaired`.

## Formalization Notes

- In `article.tex`, Section 3.2.2 (`article.tex:459-475`, uncompressed rank-deficient display
  formulas for `\widehat{P}` and `\widehat{P}^\dagger` when `\mathrm{rank}(X) = k < n`):
  1. `U_{X, k}` has dimensions `n × k`, so `U_{X, k} * U_{X, k}ᵀ` is already `n × n`; padding it
     as `[[U_{X, k} U_{X, k}ᵀ, 0], [0, 0]]` produces `(2n - k) × (2n - k)` rather than `n × n`
     (`erratum_rankDeficient_block_dim_mismatch`).
  2. Interpreting `[[U_{X, k} U_{X, k}ᵀ, 0], [0, 0]]` as the `n × n` top-left coordinate-block
     projector `[[I_k, 0], [0, 0]]` also fails whenever `col(X) ≠ span(e_1, ..., e_k)`
     (`erratum_rankDeficient_coordTrunc_counterexample`).
  3. When `r_X = n > k` (or `r_B = q > k`), `Z_X = K_X⁻¹ U_Xᵀ X` is rank-deficient, so
     `\widehat{P} = B * X.pinv` holds when `K_X` is orthogonal (`K_Xᵀ * K_X = 1`), whereas a
     general invertible `K_X` yields `\widehat{P} ≠ B * X.pinv`
     (`erratum_rankDeficient_nonOrthogonal_KX_counterexample`,
     `erratum_rankDeficient_nonOrthogonal_KB_counterexample`).
- In `article.tex`, Section 3.2.2 / Proposition 3.4 (`article.tex:419-457`, Eq. (3.18)):
  the paired latent least-squares problem `‖M Z_X - Z_B‖` requires paired sample count `Q = N`,
  and the truncated SVD factors `Σ_{X, r_X}`, `V_{X, r_X}` and `Σ_{B, r_B}`, `V_{B, r_B}` require
  `rX ≤ min n N` and `rB ≤ min q N`, made explicit in `empiricalOptimalPAIR_forwardMatrix` and
  `empiricalOptimalPAIR_inverseMatrix`. Also `article.tex:422` writes `D_b ∈ ℝ^{n × r_b}` for
  `ℝ^{q × r_b}` and `article.tex:457` writes `\widehat{P}` for `\widehat{P}^\dagger`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2501_14636

/-! ### 1. Empirical Latent Least-Squares Mappings and Frobenius Optimality -/

section EmpiricalLatentMaps

/-- Empirical Bayes optimal forward latent linear mapping `Z_b * Z_x.pinv` minimizing
`‖M * Z_x - Z_b‖` with minimal Frobenius norm. -/
@[expose]
def empiricalLatentForwardMap {rB rX N : ℕ}
    (Z_b : Matrix (Fin rB) (Fin N) ℝ) (Z_x : Matrix (Fin rX) (Fin N) ℝ) :
    Matrix (Fin rB) (Fin rX) ℝ :=
  Z_b * Z_x.pinv

/-- Definitional expansion of `empiricalLatentForwardMap`. -/
theorem empiricalLatentForwardMap_def {rB rX N : ℕ}
    (Z_b : Matrix (Fin rB) (Fin N) ℝ) (Z_x : Matrix (Fin rX) (Fin N) ℝ) :
    empiricalLatentForwardMap Z_b Z_x = Z_b * Z_x.pinv := rfl

/-- Entrywise evaluation of `empiricalLatentForwardMap`. -/
@[simp, grind =]
theorem empiricalLatentForwardMap_apply {rB rX N : ℕ}
    (Z_b : Matrix (Fin rB) (Fin N) ℝ) (Z_x : Matrix (Fin rX) (Fin N) ℝ)
    (i : Fin rB) (j : Fin rX) :
    empiricalLatentForwardMap Z_b Z_x i j = ∑ k : Fin N, Z_b i k * Z_x.pinv k j := rfl

/-- Empirical Bayes optimal inverse latent linear mapping `Z_x * Z_b.pinv` minimizing
`‖M_dag * Z_b - Z_x‖` with minimal Frobenius norm. -/
@[expose]
def empiricalLatentInverseMap {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ) :
    Matrix (Fin rX) (Fin rB) ℝ :=
  Z_x * Z_b.pinv

/-- Definitional expansion of `empiricalLatentInverseMap`. -/
theorem empiricalLatentInverseMap_def {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ) :
    empiricalLatentInverseMap Z_x Z_b = Z_x * Z_b.pinv := rfl

/-- Entrywise evaluation of `empiricalLatentInverseMap`. -/
@[simp, grind =]
theorem empiricalLatentInverseMap_apply {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (i : Fin rX) (j : Fin rB) :
    empiricalLatentInverseMap Z_x Z_b i j = ∑ k : Fin N, Z_x i k * Z_b.pinv k j := rfl

private lemma mul_pinv_mul_sub_orthog {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ⟪(Z_b * Z_x.pinv) * Z_x - Z_b, (M - Z_b * Z_x.pinv) * Z_x⟫_ℝ = 0 := by
  have hsym : (Z_x.pinv * Z_x)ᵀ = Z_x.pinv * Z_x := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul Z_x).eq
  have hZx : Z_x * ((Z_b * Z_x.pinv) * Z_x - Z_b)ᵀ = 0 := by
    calc Z_x * ((Z_b * Z_x.pinv) * Z_x - Z_b)ᵀ
        = (Z_x * (Z_x.pinv * Z_x)ᵀ - Z_x) * Z_bᵀ := by
            rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = (Z_x * Z_x.pinv * Z_x - Z_x) * Z_bᵀ := by
            rw [hsym, Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm,
    Matrix.mul_assoc (M - Z_b * Z_x.pinv) Z_x _, hZx, Matrix.mul_zero, Matrix.trace_zero]

/-- **Unconditional Pythagorean residual completion for pseudoinverse least squares**:
for arbitrary matrices `Z_x`, `Z_b`, and `M` (without full-rank assumptions),
`‖M * Z_x - Z_b‖ ^ 2 = ‖(Z_b * Z_x.pinv) * Z_x - Z_b‖ ^ 2 + ‖(M - Z_b * Z_x.pinv) * Z_x‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_add_pinv_completion {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ‖M * Z_x - Z_b‖ ^ 2 =
      ‖(Z_b * Z_x.pinv) * Z_x - Z_b‖ ^ 2 + ‖(M - Z_b * Z_x.pinv) * Z_x‖ ^ 2 := by
  have hdecomp : M * Z_x - Z_b =
      ((Z_b * Z_x.pinv) * Z_x - Z_b) + (M - Z_b * Z_x.pinv) * Z_x := by
    rw [Matrix.sub_mul]
    abel
  rw [hdecomp, norm_add_sq_real, mul_pinv_mul_sub_orthog Z_x Z_b M]
  ring

/-- Global squared-Frobenius optimality of `empiricalLatentForwardMap Z_b Z_x` for any `Z_x`
and `Z_b`. -/
theorem empiricalLatentForwardMap_sq_opt {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ ^ 2 ≤ ‖M * Z_x - Z_b‖ ^ 2 := by
  rw [empiricalLatentForwardMap_def, frobenius_norm_mul_sub_sq_add_pinv_completion Z_x Z_b M]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Global Frobenius optimality of `empiricalLatentForwardMap Z_b Z_x` for any `Z_x` and `Z_b`. -/
theorem empiricalLatentForwardMap_opt {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ ≤ ‖M * Z_x - Z_b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (empiricalLatentForwardMap_sq_opt Z_x Z_b M)

/-- Characterization of all squared-Frobenius minimizers of `M ↦ ‖M * Z_x - Z_b‖ ^ 2`. -/
theorem empiricalLatentForwardMap_sq_opt_iff {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ‖M * Z_x - Z_b‖ ^ 2 = ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ ^ 2 ↔
      M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x := by
  rw [empiricalLatentForwardMap_def, frobenius_norm_mul_sub_sq_add_pinv_completion Z_x Z_b M]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq0 : ‖(M - Z_b * Z_x.pinv) * Z_x‖ ^ 2 = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    have hmul0 : (M - Z_b * Z_x.pinv) * Z_x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact sub_eq_zero.mp (by simpa only [Matrix.sub_mul] using hmul0)
  · rw [Matrix.sub_mul, h, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Characterization of all Frobenius minimizers of `M ↦ ‖M * Z_x - Z_b‖`. -/
theorem empiricalLatentForwardMap_opt_iff {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M : Matrix (Fin rB) (Fin rX) ℝ) :
    ‖M * Z_x - Z_b‖ = ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ ↔
      M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x := by
  rw [← empiricalLatentForwardMap_sq_opt_iff Z_x Z_b M]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

private lemma pinv_orthog_sub_of_mul_eq {rB rX N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M : Matrix (Fin rB) (Fin rX) ℝ} (hM : M * Z_x = (Z_b * Z_x.pinv) * Z_x) :
    ⟪Z_b * Z_x.pinv, M - Z_b * Z_x.pinv⟫_ℝ = 0 := by
  have hsym : (Z_x * Z_x.pinv)ᵀ = Z_x * Z_x.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv Z_x).eq
  have hpinvT : Z_x.pinvᵀ = Z_x * Z_x.pinv * Z_x.pinvᵀ := by
    calc Z_x.pinvᵀ
        = (Z_x.pinv * (Z_x * Z_x.pinv))ᵀ := by
            rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = (Z_x * Z_x.pinv)ᵀ * Z_x.pinvᵀ := Matrix.transpose_mul _ _
      _ = Z_x * Z_x.pinv * Z_x.pinvᵀ := by rw [hsym]
  have hsub : (M - Z_b * Z_x.pinv) * Z_x.pinvᵀ = 0 := by
    calc (M - Z_b * Z_x.pinv) * Z_x.pinvᵀ
        = (M - Z_b * Z_x.pinv) * (Z_x * Z_x.pinv * Z_x.pinvᵀ) :=
            congrArg ((M - Z_b * Z_x.pinv) * ·) hpinvT
      _ = ((M - Z_b * Z_x.pinv) * Z_x) * (Z_x.pinv * Z_x.pinvᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (M * Z_x - (Z_b * Z_x.pinv) * Z_x) * (Z_x.pinv * Z_x.pinvᵀ) := by
            rw [Matrix.sub_mul]
      _ = 0 := by rw [hM, sub_self, Matrix.zero_mul]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm Z_x.pinvᵀ _, Matrix.mul_assoc, hsub, Matrix.mul_zero, Matrix.trace_zero]

/-- **Pythagorean minimum-norm splitting among least-squares minimizers**:
if `M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x`, then
`‖M‖ ^ 2 = ‖empiricalLatentForwardMap Z_b Z_x‖ ^ 2 +`
`‖M - empiricalLatentForwardMap Z_b Z_x‖ ^ 2`. -/
theorem empiricalLatentForwardMap_min_norm_sq {rB rX N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M : Matrix (Fin rB) (Fin rX) ℝ}
    (hM : M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x) :
    ‖M‖ ^ 2 =
      ‖empiricalLatentForwardMap Z_b Z_x‖ ^ 2 + ‖M - empiricalLatentForwardMap Z_b Z_x‖ ^ 2 := by
  have hdecomp : M =
      empiricalLatentForwardMap Z_b Z_x + (M - empiricalLatentForwardMap Z_b Z_x) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hdecomp]
  rw [empiricalLatentForwardMap_def, norm_add_sq_real, pinv_orthog_sub_of_mul_eq hM]
  ring

/-- `empiricalLatentForwardMap Z_b Z_x` attains minimal Frobenius norm among all least-squares
minimizers of `M ↦ ‖M * Z_x - Z_b‖`. -/
theorem empiricalLatentForwardMap_min_norm {rB rX N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M : Matrix (Fin rB) (Fin rX) ℝ}
    (hM : M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x) :
    ‖empiricalLatentForwardMap Z_b Z_x‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [empiricalLatentForwardMap_min_norm_sq hM]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the minimal-Frobenius-norm least-squares solution: among matrices `M` satisfying
`M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x`, equality
`‖M‖ = ‖empiricalLatentForwardMap Z_b Z_x‖` holds if and only if
`M = empiricalLatentForwardMap Z_b Z_x`. -/
theorem empiricalLatentForwardMap_min_norm_eq_iff {rB rX N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M : Matrix (Fin rB) (Fin rX) ℝ}
    (hM : M * Z_x = empiricalLatentForwardMap Z_b Z_x * Z_x) :
    ‖M‖ = ‖empiricalLatentForwardMap Z_b Z_x‖ ↔ M = empiricalLatentForwardMap Z_b Z_x := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := empiricalLatentForwardMap_min_norm_sq hM
  rw [hnorm] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- Existence and uniqueness of the minimum-norm Frobenius least-squares solution
`empiricalLatentForwardMap Z_b Z_x`. -/
theorem existsUnique_empiricalLatentForwardMap_opt {rB rX N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ) :
    ∃! M : Matrix (Fin rB) (Fin rX) ℝ,
      (∀ M', ‖M * Z_x - Z_b‖ ≤ ‖M' * Z_x - Z_b‖) ∧
        ∀ M', (∀ M'', ‖M' * Z_x - Z_b‖ ≤ ‖M'' * Z_x - Z_b‖) → ‖M‖ ≤ ‖M'‖ := by
  refine ⟨empiricalLatentForwardMap Z_b Z_x,
    ⟨empiricalLatentForwardMap_opt Z_x Z_b, fun M' hM' ↦ ?_⟩, ?_⟩
  · have heq : ‖M' * Z_x - Z_b‖ = ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ :=
      le_antisymm (hM' _) (empiricalLatentForwardMap_opt Z_x Z_b M')
    exact empiricalLatentForwardMap_min_norm
      ((empiricalLatentForwardMap_opt_iff Z_x Z_b M').mp heq)
  · rintro M ⟨hopt, hmin⟩
    have heq : ‖M * Z_x - Z_b‖ = ‖empiricalLatentForwardMap Z_b Z_x * Z_x - Z_b‖ :=
      le_antisymm (hopt _) (empiricalLatentForwardMap_opt Z_x Z_b M)
    have hmul := (empiricalLatentForwardMap_opt_iff Z_x Z_b M).mp heq
    exact (empiricalLatentForwardMap_min_norm_eq_iff hmul).mp
      (le_antisymm (hmin _ (empiricalLatentForwardMap_opt Z_x Z_b))
        (empiricalLatentForwardMap_min_norm hmul))

/-- When `Z_x : Matrix (Fin rX) (Fin N) ℝ` has full row rank `rX`, its Gram matrix `Z_x * Z_xᵀ`
is a unit. -/
theorem isUnit_mul_transpose_self_of_rank_eq {rX N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} (hZ : Z_x.rank = rX) :
    IsUnit (Z_x * Z_xᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Z_x).mpr
      (by simpa only [Fintype.card_fin] using hZ)

/-- Under full row rank `Z_x.rank = rX`, `Z_x * Z_xᵀ` is invertible and
`empiricalLatentForwardMap Z_b Z_x = Z_b * Z_xᵀ * (Z_x * Z_xᵀ)⁻¹`. -/
theorem empiricalLatentForwardMap_eq_of_rank_eq {rB rX N : ℕ}
    (Z_b : Matrix (Fin rB) (Fin N) ℝ) {Z_x : Matrix (Fin rX) (Fin N) ℝ}
    (hZ : Z_x.rank = rX) :
    IsUnit (Z_x * Z_xᵀ) ∧
      empiricalLatentForwardMap Z_b Z_x = Z_b * Z_xᵀ * (Z_x * Z_xᵀ)⁻¹ := by
  have hinj : Function.Injective Z_x.vecMul :=
    Z_x.rank_eq_card_iff_vecMul_injective.mp (by simpa using hZ)
  have hpinv : Z_x.pinv = Z_xᵀ * (Z_x * Z_xᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hinj
  exact ⟨isUnit_mul_transpose_self_of_rank_eq hZ, by
    rw [empiricalLatentForwardMap_def, hpinv, Matrix.mul_assoc]⟩

/-- Global squared-Frobenius optimality of `empiricalLatentInverseMap Z_x Z_b`. -/
theorem empiricalLatentInverseMap_sq_opt {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M_dag : Matrix (Fin rX) (Fin rB) ℝ) :
    ‖empiricalLatentInverseMap Z_x Z_b * Z_b - Z_x‖ ^ 2 ≤ ‖M_dag * Z_b - Z_x‖ ^ 2 :=
  empiricalLatentForwardMap_sq_opt Z_b Z_x M_dag

/-- Global Frobenius optimality of `empiricalLatentInverseMap Z_x Z_b`. -/
theorem empiricalLatentInverseMap_opt {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M_dag : Matrix (Fin rX) (Fin rB) ℝ) :
    ‖empiricalLatentInverseMap Z_x Z_b * Z_b - Z_x‖ ≤ ‖M_dag * Z_b - Z_x‖ :=
  empiricalLatentForwardMap_opt Z_b Z_x M_dag

/-- Characterization of all squared-Frobenius minimizers of `M_dag ↦ ‖M_dag * Z_b - Z_x‖ ^ 2`. -/
theorem empiricalLatentInverseMap_sq_opt_iff {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M_dag : Matrix (Fin rX) (Fin rB) ℝ) :
    ‖M_dag * Z_b - Z_x‖ ^ 2 = ‖empiricalLatentInverseMap Z_x Z_b * Z_b - Z_x‖ ^ 2 ↔
      M_dag * Z_b = empiricalLatentInverseMap Z_x Z_b * Z_b :=
  empiricalLatentForwardMap_sq_opt_iff Z_b Z_x M_dag

/-- Characterization of all Frobenius minimizers of `M_dag ↦ ‖M_dag * Z_b - Z_x‖`. -/
theorem empiricalLatentInverseMap_opt_iff {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ)
    (M_dag : Matrix (Fin rX) (Fin rB) ℝ) :
    ‖M_dag * Z_b - Z_x‖ = ‖empiricalLatentInverseMap Z_x Z_b * Z_b - Z_x‖ ↔
      M_dag * Z_b = empiricalLatentInverseMap Z_x Z_b * Z_b :=
  empiricalLatentForwardMap_opt_iff Z_b Z_x M_dag

/-- Pythagorean minimum-norm splitting among inverse latent least-squares minimizers. -/
theorem empiricalLatentInverseMap_min_norm_sq {rX rB N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M_dag : Matrix (Fin rX) (Fin rB) ℝ}
    (hM : M_dag * Z_b = empiricalLatentInverseMap Z_x Z_b * Z_b) :
    ‖M_dag‖ ^ 2 =
      ‖empiricalLatentInverseMap Z_x Z_b‖ ^ 2 +
        ‖M_dag - empiricalLatentInverseMap Z_x Z_b‖ ^ 2 :=
  empiricalLatentForwardMap_min_norm_sq hM

/-- `empiricalLatentInverseMap Z_x Z_b` attains minimal Frobenius norm among all inverse latent
least-squares minimizers. -/
theorem empiricalLatentInverseMap_min_norm {rX rB N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M_dag : Matrix (Fin rX) (Fin rB) ℝ}
    (hM : M_dag * Z_b = empiricalLatentInverseMap Z_x Z_b * Z_b) :
    ‖empiricalLatentInverseMap Z_x Z_b‖ ≤ ‖M_dag‖ :=
  empiricalLatentForwardMap_min_norm hM

/-- Uniqueness of the minimal-Frobenius-norm inverse latent least-squares solution. -/
theorem empiricalLatentInverseMap_min_norm_eq_iff {rX rB N : ℕ}
    {Z_x : Matrix (Fin rX) (Fin N) ℝ} {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    {M_dag : Matrix (Fin rX) (Fin rB) ℝ}
    (hM : M_dag * Z_b = empiricalLatentInverseMap Z_x Z_b * Z_b) :
    ‖M_dag‖ = ‖empiricalLatentInverseMap Z_x Z_b‖ ↔ M_dag = empiricalLatentInverseMap Z_x Z_b :=
  empiricalLatentForwardMap_min_norm_eq_iff hM

/-- Existence and uniqueness of the minimum-norm Frobenius inverse latent least-squares solution
`empiricalLatentInverseMap Z_x Z_b`. -/
theorem existsUnique_empiricalLatentInverseMap_opt {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) (Z_b : Matrix (Fin rB) (Fin N) ℝ) :
    ∃! M_dag : Matrix (Fin rX) (Fin rB) ℝ,
      (∀ M', ‖M_dag * Z_b - Z_x‖ ≤ ‖M' * Z_b - Z_x‖) ∧
        ∀ M', (∀ M'', ‖M' * Z_b - Z_x‖ ≤ ‖M'' * Z_b - Z_x‖) → ‖M_dag‖ ≤ ‖M'‖ :=
  existsUnique_empiricalLatentForwardMap_opt Z_b Z_x

/-- Under full row rank `Z_b.rank = rB`, `Z_b * Z_bᵀ` is invertible and
`empiricalLatentInverseMap Z_x Z_b = Z_x * Z_bᵀ * (Z_b * Z_bᵀ)⁻¹`. -/
theorem empiricalLatentInverseMap_eq_of_rank_eq {rX rB N : ℕ}
    (Z_x : Matrix (Fin rX) (Fin N) ℝ) {Z_b : Matrix (Fin rB) (Fin N) ℝ}
    (hZ : Z_b.rank = rB) :
    IsUnit (Z_b * Z_bᵀ) ∧
      empiricalLatentInverseMap Z_x Z_b = Z_x * Z_bᵀ * (Z_b * Z_bᵀ)⁻¹ :=
  empiricalLatentForwardMap_eq_of_rank_eq Z_x hZ

end EmpiricalLatentMaps

/-! ### 2. Empirical Optimal Linear PAIR Surrogates -/

section EmpiricalPAIRSurrogates

/-- Collection of empirical Bayes optimal linear encoders, decoders, latent sample matrices, and
latent mappings for a fully linear PAIR network with dimensions `(n, q, N, rX, rB)`. -/
@[ext]
structure EmpiricalPAIR (n q N rX rB : ℕ) where
  /-- Empirical parameter encoder `K_X⁻¹ * U_{X, r_X}ᵀ`. -/
  EXHat : Matrix (Fin rX) (Fin n) ℝ
  /-- Empirical parameter decoder `U_{X, r_X} * K_X`. -/
  DXHat : Matrix (Fin n) (Fin rX) ℝ
  /-- Empirical observation encoder `K_B⁻¹ * U_{B, r_B}ᵀ`. -/
  EBHat : Matrix (Fin rB) (Fin q) ℝ
  /-- Empirical observation decoder `U_{B, r_B} * K_B`. -/
  DBHat : Matrix (Fin q) (Fin rB) ℝ
  /-- Encoded parameter training samples `EXHat * X`. -/
  ZX : Matrix (Fin rX) (Fin N) ℝ
  /-- Encoded observation training samples `EBHat * B`. -/
  ZB : Matrix (Fin rB) (Fin N) ℝ
  /-- Optimal empirical latent forward map `ZB * ZX.pinv`. -/
  MHat : Matrix (Fin rB) (Fin rX) ℝ
  /-- Optimal empirical latent inverse map `ZX * ZB.pinv`. -/
  MDagHat : Matrix (Fin rX) (Fin rB) ℝ

/-- Forward linear PAIR surrogate matrix `P_hat = P.DBHat * P.MHat * P.EXHat`. -/
@[expose]
def EmpiricalPAIR.forwardMatrix {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    Matrix (Fin q) (Fin n) ℝ :=
  P.DBHat * P.MHat * P.EXHat

/-- Definitional expansion of `EmpiricalPAIR.forwardMatrix`. -/
theorem EmpiricalPAIR.forwardMatrix_def {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    P.forwardMatrix = P.DBHat * P.MHat * P.EXHat := rfl

/-- Entrywise evaluation of `EmpiricalPAIR.forwardMatrix`. -/
@[simp, grind =]
theorem EmpiricalPAIR.forwardMatrix_apply {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB)
    (i : Fin q) (j : Fin n) :
    P.forwardMatrix i j =
      ∑ k : Fin rX, (∑ l : Fin rB, P.DBHat i l * P.MHat l k) * P.EXHat k j := rfl

/-- Inverse linear PAIR surrogate matrix `P_dag_hat = P.DXHat * P.MDagHat * P.EBHat`. -/
@[expose]
def EmpiricalPAIR.inverseMatrix {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    Matrix (Fin n) (Fin q) ℝ :=
  P.DXHat * P.MDagHat * P.EBHat

/-- Definitional expansion of `EmpiricalPAIR.inverseMatrix`. -/
theorem EmpiricalPAIR.inverseMatrix_def {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    P.inverseMatrix = P.DXHat * P.MDagHat * P.EBHat := rfl

/-- Entrywise evaluation of `EmpiricalPAIR.inverseMatrix`. -/
@[simp, grind =]
theorem EmpiricalPAIR.inverseMatrix_apply {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB)
    (i : Fin n) (j : Fin q) :
    P.inverseMatrix i j =
      ∑ k : Fin rB, (∑ l : Fin rX, P.DXHat i l * P.MDagHat l k) * P.EBHat k j := rfl

/-- Forward linear PAIR surrogate as a Euclidean map
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)`. -/
@[expose]
def EmpiricalPAIR.forwardSurrogate {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) :=
  pairForward P.DBHat.toEuclideanLin P.MHat.toEuclideanLin P.EXHat.toEuclideanLin

/-- Definitional expansion of `EmpiricalPAIR.forwardSurrogate`. -/
theorem EmpiricalPAIR.forwardSurrogate_def {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    P.forwardSurrogate =
      pairForward P.DBHat.toEuclideanLin P.MHat.toEuclideanLin P.EXHat.toEuclideanLin := rfl

/-- Evaluation of `EmpiricalPAIR.forwardSurrogate` as `P.forwardMatrix.toEuclideanLin`. -/
@[simp, grind =]
theorem EmpiricalPAIR.forwardSurrogate_apply {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.forwardSurrogate x = P.forwardMatrix.toEuclideanLin x :=
  pairForward_toEuclideanLin P.DBHat P.MHat P.EXHat x

/-- Inverse linear PAIR surrogate as a Euclidean map
`EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def EmpiricalPAIR.inverseSurrogate {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n) :=
  pairInverse P.DXHat.toEuclideanLin P.MDagHat.toEuclideanLin P.EBHat.toEuclideanLin

/-- Definitional expansion of `EmpiricalPAIR.inverseSurrogate`. -/
theorem EmpiricalPAIR.inverseSurrogate_def {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB) :
    P.inverseSurrogate =
      pairInverse P.DXHat.toEuclideanLin P.MDagHat.toEuclideanLin P.EBHat.toEuclideanLin :=
  rfl

/-- Evaluation of `EmpiricalPAIR.inverseSurrogate` as `P.inverseMatrix.toEuclideanLin`. -/
@[simp, grind =]
theorem EmpiricalPAIR.inverseSurrogate_apply {n q N rX rB : ℕ} (P : EmpiricalPAIR n q N rX rB)
    (b : EuclideanSpace ℝ (Fin q)) :
    P.inverseSurrogate b = P.inverseMatrix.toEuclideanLin b :=
  pairInverse_toEuclideanLin P.DXHat P.MDagHat P.EBHat b

/-- Construct the empirical Bayes optimal linear PAIR system from paired data `(X, B)`, full SVDs
`(D_X, D_B)`, latent dimensions `rX ≤ n`, `rB ≤ q`, and change-of-basis matrices `K_X`, `K_B`. -/
@[expose]
def empiricalOptimalPAIR {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    EmpiricalPAIR n q N rX rB where
  EXHat := K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ
  DXHat := leftSingularCols D_X hrXn * K_X
  EBHat := K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ
  DBHat := leftSingularCols D_B hrBq * K_B
  ZX := (K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X
  ZB := (K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B
  MHat := empiricalLatentForwardMap
    ((K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B)
    ((K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X)
  MDagHat := empiricalLatentInverseMap
    ((K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X)
    ((K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B)

@[simp]
theorem empiricalOptimalPAIR_E_X_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).EXHat =
      K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ := rfl

@[simp]
theorem empiricalOptimalPAIR_D_X_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).DXHat =
      leftSingularCols D_X hrXn * K_X := rfl

@[simp]
theorem empiricalOptimalPAIR_E_B_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).EBHat =
      K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ := rfl

@[simp]
theorem empiricalOptimalPAIR_D_B_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).DBHat =
      leftSingularCols D_B hrBq * K_B := rfl

@[simp]
theorem empiricalOptimalPAIR_Z_X {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).ZX =
      (K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X := rfl

@[simp]
theorem empiricalOptimalPAIR_Z_B {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).ZB =
      (K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B := rfl

@[simp]
theorem empiricalOptimalPAIR_M_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).MHat =
      empiricalLatentForwardMap
        ((K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B)
        ((K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X) := rfl

@[simp]
theorem empiricalOptimalPAIR_M_dag_hat {n q N rX rB : ℕ}
    (X : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ)
    (D_X : Matrix.FullSVD n N) (D_B : Matrix.FullSVD q N)
    (hrXn : rX ≤ n) (hrBq : rB ≤ q)
    (K_X : Matrix (Fin rX) (Fin rX) ℝ) (K_B : Matrix (Fin rB) (Fin rB) ℝ) :
    (empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B).MDagHat =
      empiricalLatentInverseMap
        ((K_X⁻¹ * (leftSingularCols D_X hrXn)ᵀ) * X)
        ((K_B⁻¹ * (leftSingularCols D_B hrBq)ᵀ) * B) := rfl

private lemma isUnit_nonsing_inv_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, A.nonsing_inv_mul hdet, A.mul_nonsing_inv hdet⟩, rfl⟩

private lemma isUnit_transpose_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  rcases hA with ⟨⟨a, b, hab, hba⟩, rfl⟩
  exact ⟨⟨aᵀ, bᵀ, by rw [← Matrix.transpose_mul, hba, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hab, Matrix.transpose_one]⟩, rfl⟩

/-- **Closed-form empirical Bayes forward PAIR surrogate**:
when `D_X.IsFullSVD X`, `D_B.IsFullSVD B`, `K_X` and `K_B` are units, and all leading `rX`
singular values of `X` are strictly positive:
1. `P.ZX * P.ZXᵀ` is a unit and `P.MHat = P.ZB * P.ZXᵀ * (P.ZX * P.ZXᵀ)⁻¹`;
2. `P.forwardMatrix = U_{B, rB} * Σ_{B, rB} * V_{B, rB}ᵀ * V_{X, rX} * Σ_{X, rX}⁻¹ * U_{X, rX}ᵀ`;
3. `P.forwardMatrix = truncatedSVDMatrix D_B hrB_min * (truncatedSVDMatrix D_X hrX_min).pinv`. -/
theorem empiricalOptimalPAIR_forwardMatrix {n q N rX rB : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {B : Matrix (Fin q) (Fin N) ℝ}
    {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD q N}
    (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B)
    (hrX_min : rX ≤ min n N) (hrB_min : rB ≤ min q N)
    {K_X : Matrix (Fin rX) (Fin rX) ℝ} {K_B : Matrix (Fin rB) (Fin rB) ℝ}
    (hKx : IsUnit K_X) (hKb : IsUnit K_B)
    (hposX : ∀ i : Fin rX, 0 < D_X.s (Fin.castLE hrX_min i)) :
    let hrXn : rX ≤ n := hrX_min.trans (min_le_left n N)
    let hrXN : rX ≤ N := hrX_min.trans (min_le_right n N)
    let hrBq : rB ≤ q := hrB_min.trans (min_le_left q N)
    let hrBN : rB ≤ N := hrB_min.trans (min_le_right q N)
    let P := empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B
    (IsUnit (P.ZX * P.ZXᵀ) ∧ P.MHat = P.ZB * P.ZXᵀ * (P.ZX * P.ZXᵀ)⁻¹) ∧
    (P.forwardMatrix =
      leftSingularCols D_B hrBq * sigmaTruncMatrix D_B hrB_min *
        (rightSingularCols D_B hrBN)ᵀ * rightSingularCols D_X hrXN *
        (sigmaTruncMatrix D_X hrX_min)⁻¹ * (leftSingularCols D_X hrXn)ᵀ) ∧
    (P.forwardMatrix =
      truncatedSVDMatrix D_B hrB_min * (truncatedSVDMatrix D_X hrX_min).pinv) := by
  intro hrXn hrXN hrBq hrBN P
  let U_X := leftSingularCols D_X hrXn
  let V_X := rightSingularCols D_X hrXN
  let S_X := sigmaTruncMatrix D_X hrX_min
  let U_B := leftSingularCols D_B hrBq
  let V_B := rightSingularCols D_B hrBN
  let S_B := sigmaTruncMatrix D_B hrB_min
  have hZX_eq : P.ZX = K_X⁻¹ * S_X * V_Xᵀ := by
    calc P.ZX
        = K_X⁻¹ * (U_Xᵀ * X) := by
            change (K_X⁻¹ * U_Xᵀ) * X = _
            rw [Matrix.mul_assoc]
      _ = K_X⁻¹ * (S_X * V_Xᵀ) := by rw [leftSingularCols_transpose_mul hDX hrX_min]
      _ = K_X⁻¹ * S_X * V_Xᵀ := (Matrix.mul_assoc _ _ _).symm
  have hZB_eq : P.ZB = K_B⁻¹ * S_B * V_Bᵀ := by
    calc P.ZB
        = K_B⁻¹ * (U_Bᵀ * B) := by
            change (K_B⁻¹ * U_Bᵀ) * B = _
            rw [Matrix.mul_assoc]
      _ = K_B⁻¹ * (S_B * V_Bᵀ) := by rw [leftSingularCols_transpose_mul hDB hrB_min]
      _ = K_B⁻¹ * S_B * V_Bᵀ := (Matrix.mul_assoc _ _ _).symm
  have hSX_sym : S_Xᵀ = S_X := by
    simp only [S_X, sigmaTruncMatrix_def, Matrix.diagonal_transpose]
  have hZX_gram : P.ZX * P.ZXᵀ = K_X⁻¹ * S_X ^ 2 * (K_X⁻¹)ᵀ := by
    calc P.ZX * P.ZXᵀ
        = (K_X⁻¹ * S_X * V_Xᵀ) * (V_X * (S_Xᵀ * (K_X⁻¹)ᵀ)) := by
            rw [hZX_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = K_X⁻¹ * S_X * (V_Xᵀ * V_X) * S_X * (K_X⁻¹)ᵀ := by
            rw [hSX_sym]; simp only [Matrix.mul_assoc]
      _ = K_X⁻¹ * S_X ^ 2 * (K_X⁻¹)ᵀ := by
            rw [rightSingularCols_transpose_mul_self hDX hrXN, Matrix.mul_one, sq]
            simp only [Matrix.mul_assoc]
  have hSX_unit : IsUnit S_X := isUnit_sigmaTruncMatrix_of_pos D_X hrX_min hposX
  have hSX2_unit : IsUnit (S_X ^ 2) := isUnit_sigmaTruncMatrix_sq_of_pos D_X hrX_min hposX
  have hKx_inv_unit : IsUnit K_X⁻¹ := isUnit_nonsing_inv_of_isUnit hKx
  have hUnit_ZX : IsUnit (P.ZX * P.ZXᵀ) := by
    rw [hZX_gram]
    exact (hKx_inv_unit.mul hSX2_unit).mul (isUnit_transpose_of_isUnit hKx_inv_unit)
  have hrank_ZX : P.ZX.rank = rX := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card P.ZX).mp hUnit_ZX
  have hM_normal : P.MHat = P.ZB * P.ZXᵀ * (P.ZX * P.ZXᵀ)⁻¹ :=
    (empiricalLatentForwardMap_eq_of_rank_eq P.ZB hrank_ZX).2
  have hdet_Kx : IsUnit K_X.det := (Matrix.isUnit_iff_isUnit_det K_X).mp hKx
  have hdet_Kb : IsUnit K_B.det := (Matrix.isUnit_iff_isUnit_det K_B).mp hKb
  have hdet_SX : IsUnit S_X.det := (Matrix.isUnit_iff_isUnit_det S_X).mp hSX_unit
  have hdet_SX2 : IsUnit (S_X ^ 2).det := (Matrix.isUnit_iff_isUnit_det (S_X ^ 2)).mp hSX2_unit
  have hT_Kx : (K_X⁻¹)ᵀ * K_Xᵀ = 1 := by
    rw [← Matrix.transpose_mul, K_X.mul_nonsing_inv hdet_Kx, Matrix.transpose_one]
  have hinv_gram : (P.ZX * P.ZXᵀ)⁻¹ = K_Xᵀ * (S_X ^ 2)⁻¹ * K_X := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hZX_gram]
    calc (K_X⁻¹ * S_X ^ 2 * (K_X⁻¹)ᵀ) * (K_Xᵀ * (S_X ^ 2)⁻¹ * K_X)
        = K_X⁻¹ * (S_X ^ 2 * ((K_X⁻¹)ᵀ * K_Xᵀ) * (S_X ^ 2)⁻¹) * K_X := by
            simp only [Matrix.mul_assoc]
      _ = K_X⁻¹ * (S_X ^ 2 * (S_X ^ 2)⁻¹) * K_X := by rw [hT_Kx, Matrix.mul_one]
      _ = K_X⁻¹ * K_X := by rw [(S_X ^ 2).mul_nonsing_inv hdet_SX2, Matrix.mul_one]
      _ = 1 := K_X.nonsing_inv_mul hdet_Kx
  have hS_cancel : S_X * (S_X ^ 2)⁻¹ = S_X⁻¹ := by
    have hsq_inv : (S_X ^ 2)⁻¹ = S_X⁻¹ * S_X⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [sq, show (S_X * S_X) * (S_X⁻¹ * S_X⁻¹) = S_X * (S_X * S_X⁻¹) * S_X⁻¹ by
          simp only [Matrix.mul_assoc],
        S_X.mul_nonsing_inv hdet_SX, Matrix.mul_one, S_X.mul_nonsing_inv hdet_SX]
    rw [hsq_inv, ← Matrix.mul_assoc, S_X.mul_nonsing_inv hdet_SX, Matrix.one_mul]
  have hM_svd : P.MHat = K_B⁻¹ * S_B * V_Bᵀ * V_X * S_X⁻¹ * K_X := by
    rw [hM_normal, hinv_gram, hZB_eq, hZX_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSX_sym]
    calc (K_B⁻¹ * S_B * V_Bᵀ) * (V_X * (S_X * (K_X⁻¹)ᵀ)) * (K_Xᵀ * (S_X ^ 2)⁻¹ * K_X)
        = K_B⁻¹ * S_B * V_Bᵀ * V_X * (S_X * ((K_X⁻¹)ᵀ * K_Xᵀ) * (S_X ^ 2)⁻¹) * K_X := by
            simp only [Matrix.mul_assoc]
      _ = K_B⁻¹ * S_B * V_Bᵀ * V_X * (S_X * (S_X ^ 2)⁻¹) * K_X := by rw [hT_Kx, Matrix.mul_one]
      _ = K_B⁻¹ * S_B * V_Bᵀ * V_X * S_X⁻¹ * K_X := by rw [hS_cancel]
  have hfwd_svd : P.forwardMatrix = U_B * S_B * V_Bᵀ * V_X * S_X⁻¹ * U_Xᵀ := by
    rw [EmpiricalPAIR.forwardMatrix_def]
    have hP_D : P.DBHat = U_B * K_B := rfl
    have hP_E : P.EXHat = K_X⁻¹ * U_Xᵀ := rfl
    rw [hP_D, hP_E, hM_svd]
    calc (U_B * K_B) * (K_B⁻¹ * S_B * V_Bᵀ * V_X * S_X⁻¹ * K_X) * (K_X⁻¹ * U_Xᵀ)
        = U_B * (K_B * K_B⁻¹) * S_B * V_Bᵀ * V_X * S_X⁻¹ * (K_X * K_X⁻¹) * U_Xᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U_B * S_B * V_Bᵀ * V_X * S_X⁻¹ * U_Xᵀ := by
            rw [K_B.mul_nonsing_inv hdet_Kb, K_X.mul_nonsing_inv hdet_Kx,
              Matrix.mul_one, Matrix.mul_one]
  refine ⟨⟨hUnit_ZX, hM_normal⟩, hfwd_svd, ?_⟩
  rw [hfwd_svd, truncatedSVDMatrix_def D_B hrB_min, pinv_truncatedSVDMatrix hDX hrX_min hposX]
  simp only [U_B, S_B, V_B, V_X, S_X, U_X, Matrix.mul_assoc]

/-- **Closed-form empirical Bayes inverse PAIR surrogate**:
when `D_X.IsFullSVD X`, `D_B.IsFullSVD B`, `K_X` and `K_B` are units, and all leading `rB`
singular values of `B` are strictly positive:
1. `P.ZB * P.ZBᵀ` is a unit and `P.MDagHat = P.ZX * P.ZBᵀ * (P.ZB * P.ZBᵀ)⁻¹`;
2. `P.inverseMatrix = U_{X, rX} * Σ_{X, rX} * V_{X, rX}ᵀ * V_{B, rB} * Σ_{B, rB}⁻¹ * U_{B, rB}ᵀ`;
3. `P.inverseMatrix = truncatedSVDMatrix D_X hrX_min * (truncatedSVDMatrix D_B hrB_min).pinv`. -/
theorem empiricalOptimalPAIR_inverseMatrix {n q N rX rB : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {B : Matrix (Fin q) (Fin N) ℝ}
    {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD q N}
    (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B)
    (hrX_min : rX ≤ min n N) (hrB_min : rB ≤ min q N)
    {K_X : Matrix (Fin rX) (Fin rX) ℝ} {K_B : Matrix (Fin rB) (Fin rB) ℝ}
    (hKx : IsUnit K_X) (hKb : IsUnit K_B)
    (hposB : ∀ i : Fin rB, 0 < D_B.s (Fin.castLE hrB_min i)) :
    let hrXn : rX ≤ n := hrX_min.trans (min_le_left n N)
    let hrXN : rX ≤ N := hrX_min.trans (min_le_right n N)
    let hrBq : rB ≤ q := hrB_min.trans (min_le_left q N)
    let hrBN : rB ≤ N := hrB_min.trans (min_le_right q N)
    let P := empiricalOptimalPAIR X B D_X D_B hrXn hrBq K_X K_B
    (IsUnit (P.ZB * P.ZBᵀ) ∧ P.MDagHat = P.ZX * P.ZBᵀ * (P.ZB * P.ZBᵀ)⁻¹) ∧
    (P.inverseMatrix =
      leftSingularCols D_X hrXn * sigmaTruncMatrix D_X hrX_min *
        (rightSingularCols D_X hrXN)ᵀ * rightSingularCols D_B hrBN *
        (sigmaTruncMatrix D_B hrB_min)⁻¹ * (leftSingularCols D_B hrBq)ᵀ) ∧
    (P.inverseMatrix =
      truncatedSVDMatrix D_X hrX_min * (truncatedSVDMatrix D_B hrB_min).pinv) :=
  empiricalOptimalPAIR_forwardMatrix hDB hDX hrB_min hrX_min hKb hKx hposB

end EmpiricalPAIRSurrogates

/-! ### 3. Uncompressed Noiseless Connections, Repaired Rank-Deficient Theorems, and Witnesses -/

section UncompressedNoiseless

private lemma toEuclideanLin_mul_apply {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis]
  rfl

private lemma pinv_unit_mul_mul_unit {n N : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin N) ℝ} (hL : IsUnit L) (hX : X.rank = n) :
    (L * X).pinv * L = X.pinv := by
  have hXX : IsUnit (X * Xᵀ) := isUnit_mul_transpose_self_of_rank_eq hX
  have hdet_XX : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det (X * Xᵀ)).mp hXX
  have hdet_L : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hinj : Function.Injective X.vecMul :=
    X.rank_eq_card_iff_vecMul_injective.mp (hX.trans (Fintype.card_fin n).symm)
  have hpinv_X : X.pinv = Xᵀ * (X * Xᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hinj
  have hXXpinv : X * X.pinv = 1 := by
    rw [hpinv_X, ← Matrix.mul_assoc, (X * Xᵀ).mul_nonsing_inv hdet_XX]
  have hLLinv : L * L⁻¹ = 1 := L.mul_nonsing_inv hdet_L
  have hLinvL : L⁻¹ * L = 1 := L.nonsing_inv_mul hdet_L
  have hMP : Matrix.IsMoorePenroseInverse (L * X) (X.pinv * L⁻¹) := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (L * X) * (X.pinv * L⁻¹) * (L * X)
          = L * (X * X.pinv) * (L⁻¹ * L) * X := by simp only [Matrix.mul_assoc]
        _ = L * X := by rw [hXXpinv, hLinvL, Matrix.mul_one, Matrix.mul_one]
    · calc (X.pinv * L⁻¹) * (L * X) * (X.pinv * L⁻¹)
          = X.pinv * (L⁻¹ * L) * (X * X.pinv) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X.pinv * L⁻¹ := by rw [hLinvL, hXXpinv, Matrix.mul_one, Matrix.mul_one]
    · have hmul : (L * X) * (X.pinv * L⁻¹) = 1 := by
        calc (L * X) * (X.pinv * L⁻¹)
            = L * (X * X.pinv) * L⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hXXpinv, Matrix.mul_one, hLLinv]
      rw [hmul]
      exact Matrix.isHermitian_one
    · have hmul : (X.pinv * L⁻¹) * (L * X) = X.pinv * X := by
        calc (X.pinv * L⁻¹) * (L * X)
            = X.pinv * (L⁻¹ * L) * X := by simp only [Matrix.mul_assoc]
          _ = X.pinv * X := by rw [hLinvL, Matrix.mul_one]
      rw [hmul]
      exact Matrix.isHermitian_pinv_mul X
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP, Matrix.mul_assoc, hLinvL, Matrix.mul_one]

private lemma pinv_orthogonal_mul_mul_orthogonal {n N : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lᵀ * L = 1) (X : Matrix (Fin n) (Fin N) ℝ) :
    (L * X).pinv * L = X.pinv := by
  have hMP : Matrix.IsMoorePenroseInverse (L * X) (X.pinv * Lᵀ) := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (L * X) * (X.pinv * Lᵀ) * (L * X)
          = L * (X * X.pinv) * (Lᵀ * L) * X := by simp only [Matrix.mul_assoc]
        _ = L * (X * X.pinv * X) := by
            rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = L * X := by rw [Matrix.mul_pinv_mul_self]
    · calc (X.pinv * Lᵀ) * (L * X) * (X.pinv * Lᵀ)
          = X.pinv * (Lᵀ * L) * (X * X.pinv) * Lᵀ := by simp only [Matrix.mul_assoc]
        _ = (X.pinv * X * X.pinv) * Lᵀ := by
            rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = X.pinv * Lᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
    · have hmul : (L * X) * (X.pinv * Lᵀ) = L * (X * X.pinv) * Lᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmul]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose L (Matrix.isHermitian_mul_pinv X)
    · have hmul : (X.pinv * Lᵀ) * (L * X) = X.pinv * X := by
        calc (X.pinv * Lᵀ) * (L * X)
            = X.pinv * (Lᵀ * L) * X := by simp only [Matrix.mul_assoc]
          _ = X.pinv * X := by rw [hL, Matrix.mul_one]
      rw [hmul]
      exact Matrix.isHermitian_pinv_mul X
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP, Matrix.mul_assoc, hL, Matrix.mul_one]

/-- When `B = A * X` and `X` has full row rank `n`, `B * X.pinv = A`. -/
theorem mul_pinv_eq_of_mul_eq_of_rank_eq {n q N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin q) (Fin n) ℝ}
    {B : Matrix (Fin q) (Fin N) ℝ} (hB : B = A * X) (hX : X.rank = n) :
    B * X.pinv = A := by
  obtain ⟨hXX, hpinv⟩ := empiricalLatentForwardMap_eq_of_rank_eq B hX
  have hdet : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hXX
  calc B * X.pinv
      = B * Xᵀ * (X * Xᵀ)⁻¹ := hpinv
    _ = A * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by rw [hB]; simp only [Matrix.mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- **Uncompressed noiseless forward PAIR recovery (full row rank)**:
when `B = A * X` and `X` has full row rank `n`, with uncompressed latent dimensions `rX = n` and
`rB = q` and any invertible `K_X`, `K_B`, both `B * X.pinv = A` and
`(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix = A`. -/
theorem empirical_uncompressed_forward_fullRank {n q N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin q) (Fin n) ℝ}
    {B : Matrix (Fin q) (Fin N) ℝ} (hB : B = A * X) (hX : X.rank = n)
    {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD q N}
    (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B)
    {K_X : Matrix (Fin n) (Fin n) ℝ} {K_B : Matrix (Fin q) (Fin q) ℝ}
    (hKx : IsUnit K_X) (hKb : IsUnit K_B) :
    B * X.pinv = A ∧
      (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix = A := by
  have hBX : B * X.pinv = A := mul_pinv_eq_of_mul_eq_of_rank_eq hB hX
  refine ⟨hBX, ?_⟩
  set P := empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B
  have hUX_orth : D_X.Uᵀ * D_X.U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp ((Matrix.FullSVD.isFullSVD_iff D_X X).mp hDX).1
  have hUB_orth : D_B.U * D_B.Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp ((Matrix.FullSVD.isFullSVD_iff D_B B).mp hDB).1
  have hUX_unit : IsUnit D_X.U :=
    ⟨⟨D_X.U, D_X.Uᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      ((Matrix.FullSVD.isFullSVD_iff D_X X).mp hDX).1, hUX_orth⟩, rfl⟩
  have hEX_unit : IsUnit P.EXHat := by
    change IsUnit (K_X⁻¹ * (leftSingularCols D_X le_rfl)ᵀ)
    rw [leftSingularCols_eq_self]
    exact (isUnit_nonsing_inv_of_isUnit hKx).mul (isUnit_transpose_of_isUnit hUX_unit)
  have hdet_Kb : IsUnit K_B.det := (Matrix.isUnit_iff_isUnit_det K_B).mp hKb
  have hDBEB : P.DBHat * P.EBHat = 1 := by
    change (leftSingularCols D_B le_rfl * K_B) * (K_B⁻¹ * (leftSingularCols D_B le_rfl)ᵀ) = 1
    rw [leftSingularCols_eq_self]
    calc (D_B.U * K_B) * (K_B⁻¹ * D_B.Uᵀ)
        = D_B.U * (K_B * K_B⁻¹) * D_B.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D_B.U * D_B.Uᵀ := by rw [K_B.mul_nonsing_inv hdet_Kb, Matrix.mul_one]
      _ = 1 := hUB_orth
  have hZX_pinv : P.ZX.pinv * P.EXHat = X.pinv :=
    pinv_unit_mul_mul_unit hEX_unit hX
  rw [EmpiricalPAIR.forwardMatrix_def]
  calc P.DBHat * P.MHat * P.EXHat
      = (P.DBHat * P.EBHat) * B * (P.ZX.pinv * P.EXHat) := by
          simp only [P, empiricalOptimalPAIR, empiricalLatentForwardMap, Matrix.mul_assoc]
    _ = B * X.pinv := by rw [hDBEB, Matrix.one_mul, hZX_pinv]
    _ = A := hBX

/-- **Uncompressed noiseless inverse PAIR recovery (full row rank)**:
when `q = n`, `IsUnit A`, `B = A * X`, and `X.rank = n`, with uncompressed latent dimensions
`rX = n` and `rB = n` and any invertible `K_X`, `K_B`, we have `B.rank = n`, `X * B.pinv = A⁻¹`,
and `(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix = A⁻¹`. -/
theorem empirical_uncompressed_inverse_fullRank {n N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin N) ℝ} (hA : IsUnit A) (hB : B = A * X) (hX : X.rank = n)
    {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD n N}
    (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B)
    {K_X : Matrix (Fin n) (Fin n) ℝ} {K_B : Matrix (Fin n) (Fin n) ℝ}
    (hKx : IsUnit K_X) (hKb : IsUnit K_B) :
    B.rank = n ∧ X * B.pinv = A⁻¹ ∧
      (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix = A⁻¹ := by
  have hXX : IsUnit (X * Xᵀ) := isUnit_mul_transpose_self_of_rank_eq hX
  have hBB : IsUnit (B * Bᵀ) := by
    rw [hB, Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using (hA.mul hXX).mul (isUnit_transpose_of_isUnit hA)
  have hB_card : B.rank = Fintype.card (Fin n) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card B).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBB)
  have hB_rank : B.rank = n := hB_card.trans (Fintype.card_fin n)
  have hdet_A : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hX_eq : X = A⁻¹ * B := by
    rw [hB, ← Matrix.mul_assoc, A.nonsing_inv_mul hdet_A, Matrix.one_mul]
  obtain ⟨hXB, hinv⟩ :=
    empirical_uncompressed_forward_fullRank hX_eq hB_rank hDB hDX hKb hKx
  exact ⟨hB_rank, hXB, hinv⟩

/-- **Repaired rank-deficient forward formula (`B = A * X`, `k = X.rank ≤ min n N`)**:
for `U_k = leftSingularCols D_X (hk_min.trans (min_le_left n N))`:
1. `B * X.pinv = A * (U_k * U_kᵀ)`;
2. `(B * X.pinv) * X = B`;
3. for every `x` in the column space of `U_k` (`∃ c, x = U_k.toEuclideanLin c`),
   `(B * X.pinv).toEuclideanLin x = A.toEuclideanLin x`. -/
theorem empirical_uncompressed_forward_rankDeficient_repaired {n q N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin q) (Fin n) ℝ}
    {B : Matrix (Fin q) (Fin N) ℝ} {D_X : Matrix.FullSVD n N}
    (hDX : D_X.IsFullSVD X) (hB : B = A * X) (hk_min : X.rank ≤ min n N) :
    let U_k := leftSingularCols D_X (hk_min.trans (min_le_left n N))
    B * X.pinv = A * (U_k * U_kᵀ) ∧
      (B * X.pinv) * X = B ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        (∃ c : EuclideanSpace ℝ (Fin X.rank), x = U_k.toEuclideanLin c) →
        (B * X.pinv).toEuclideanLin x = A.toEuclideanLin x := by
  intro U_k
  have hXXpinv : X * X.pinv = U_k * U_kᵀ := by
    conv_lhs =>
      enter [1]
      rw [eq_truncatedSVDMatrix_rank hDX hk_min]
    exact truncatedSVDMatrix_mul_pinv_of_rank_le hDX hk_min le_rfl
  have hBXpinv : B * X.pinv = A * (U_k * U_kᵀ) := by
    rw [hB, Matrix.mul_assoc, hXXpinv]
  have hBXX : (B * X.pinv) * X = B := by
    calc (B * X.pinv) * X
        = A * (X * X.pinv * X) := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = B := by rw [Matrix.mul_pinv_mul_self, hB]
  refine ⟨hBXpinv, hBXX, ?_⟩
  rintro x ⟨c, rfl⟩
  have hUk_orth : U_kᵀ * U_k = 1 :=
    leftSingularCols_transpose_mul_self hDX (hk_min.trans (min_le_left n N))
  have hproj : (U_k * U_kᵀ) * U_k = U_k := by
    rw [Matrix.mul_assoc, hUk_orth, Matrix.mul_one]
  rw [hBXpinv, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply (U_k * U_kᵀ) U_k c, hproj]

/-- **Uncompressed rank-deficient forward PAIR surrogate under orthogonal `K_X`**:
when `rX = n`, `rB = q`, `K_Xᵀ * K_X = 1` (in particular `K_X = 1`), and `IsUnit K_B`,
`(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix` coincides with
`B * X.pinv = A * (U_k * U_kᵀ)`. -/
theorem empiricalOptimalPAIR_uncompressed_forward_rankDeficient {n q N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin q) (Fin n) ℝ}
    {B : Matrix (Fin q) (Fin N) ℝ} {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD q N}
    (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B) (hB : B = A * X)
    (hk_min : X.rank ≤ min n N)
    {K_X : Matrix (Fin n) (Fin n) ℝ} {K_B : Matrix (Fin q) (Fin q) ℝ}
    (hKx : K_Xᵀ * K_X = 1) (hKb : IsUnit K_B) :
    let U_k := leftSingularCols D_X (hk_min.trans (min_le_left n N))
    (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix = B * X.pinv ∧
      (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix =
        A * (U_k * U_kᵀ) := by
  intro U_k
  set P := empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B
  have hUX_comm : D_X.U * D_X.Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp ((Matrix.FullSVD.isFullSVD_iff D_X X).mp hDX).1
  have hUB_comm : D_B.U * D_B.Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp ((Matrix.FullSVD.isFullSVD_iff D_B B).mp hDB).1
  have hdet_Kx : IsUnit K_X.det := by
    have h1 : K_X.det * K_X.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hKx
    exact isUnit_of_mul_isUnit_left (by rw [h1]; exact isUnit_one)
  have hKx_inv : K_X⁻¹ = K_Xᵀ := Matrix.inv_eq_left_inv hKx
  have hKx_comm : K_X * K_Xᵀ = 1 := by
    rw [← hKx_inv]
    exact K_X.mul_nonsing_inv hdet_Kx
  have hEX_orth : P.EXHatᵀ * P.EXHat = 1 := by
    change (K_X⁻¹ * (leftSingularCols D_X le_rfl)ᵀ)ᵀ *
      (K_X⁻¹ * (leftSingularCols D_X le_rfl)ᵀ) = 1
    rw [leftSingularCols_eq_self, hKx_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    calc (D_X.U * K_X) * (K_Xᵀ * D_X.Uᵀ)
        = D_X.U * (K_X * K_Xᵀ) * D_X.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D_X.U * D_X.Uᵀ := by rw [hKx_comm, Matrix.mul_one]
      _ = 1 := hUX_comm
  have hdet_Kb : IsUnit K_B.det := (Matrix.isUnit_iff_isUnit_det K_B).mp hKb
  have hDBEB : P.DBHat * P.EBHat = 1 := by
    change (leftSingularCols D_B le_rfl * K_B) * (K_B⁻¹ * (leftSingularCols D_B le_rfl)ᵀ) = 1
    rw [leftSingularCols_eq_self]
    calc (D_B.U * K_B) * (K_B⁻¹ * D_B.Uᵀ)
        = D_B.U * (K_B * K_B⁻¹) * D_B.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D_B.U * D_B.Uᵀ := by rw [K_B.mul_nonsing_inv hdet_Kb, Matrix.mul_one]
      _ = 1 := hUB_comm
  have hZX_pinv : P.ZX.pinv * P.EXHat = X.pinv :=
    pinv_orthogonal_mul_mul_orthogonal hEX_orth X
  have hfwd : P.forwardMatrix = B * X.pinv := by
    rw [EmpiricalPAIR.forwardMatrix_def]
    calc P.DBHat * P.MHat * P.EXHat
        = (P.DBHat * P.EBHat) * B * (P.ZX.pinv * P.EXHat) := by
            simp only [P, empiricalOptimalPAIR, empiricalLatentForwardMap, Matrix.mul_assoc]
      _ = B * X.pinv := by rw [hDBEB, Matrix.one_mul, hZX_pinv]
  exact ⟨hfwd, hfwd.trans (empirical_uncompressed_forward_rankDeficient_repaired hDX hB hk_min).1⟩

/-- **Repaired rank-deficient inverse formula (`q = n`, `IsUnit A`, `B = A * X`,
`hkB : B.rank ≤ min n N`)**:
for `U_Bk = leftSingularCols D_B (hkB.trans (min_le_left n N))`:
1. `X * B.pinv = A⁻¹ * B * B.pinv`;
2. `A⁻¹ * B * B.pinv = A⁻¹ * (U_Bk * U_Bkᵀ)`;
3. `B.rank = X.rank`. -/
theorem empirical_uncompressed_inverse_rankDeficient_repaired {n N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin N) ℝ} {D_B : Matrix.FullSVD n N}
    (hA : IsUnit A) (hB : B = A * X) (hDB : D_B.IsFullSVD B) (hkB : B.rank ≤ min n N) :
    let U_Bk := leftSingularCols D_B (hkB.trans (min_le_left n N))
    X * B.pinv = A⁻¹ * B * B.pinv ∧
      A⁻¹ * B * B.pinv = A⁻¹ * (U_Bk * U_Bkᵀ) ∧
      B.rank = X.rank := by
  intro U_Bk
  have hdet_A : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hX_eq : X = A⁻¹ * B := by
    rw [hB, ← Matrix.mul_assoc, A.nonsing_inv_mul hdet_A, Matrix.one_mul]
  have hXB : X * B.pinv = A⁻¹ * B * B.pinv := by rw [hX_eq]
  have hBBpinv : B * B.pinv = U_Bk * U_Bkᵀ := by
    conv_lhs =>
      enter [1]
      rw [eq_truncatedSVDMatrix_rank hDB hkB]
    exact truncatedSVDMatrix_mul_pinv_of_rank_le hDB hkB le_rfl
  have hinv_eq : A⁻¹ * B * B.pinv = A⁻¹ * (U_Bk * U_Bkᵀ) := by
    rw [Matrix.mul_assoc, hBBpinv]
  have hrank : B.rank = X.rank := by
    refine le_antisymm ?_ ?_
    · rw [hB]
      exact Matrix.rank_mul_le_right A X
    · rw [hX_eq]
      exact Matrix.rank_mul_le_right A⁻¹ B
  exact ⟨hXB, hinv_eq, hrank⟩

/-- **Uncompressed rank-deficient inverse PAIR surrogate under orthogonal `K_B`**:
when `q = n`, `IsUnit A`, `B = A * X`, `rX = n`, `rB = n`, `IsUnit K_X`, and `K_Bᵀ * K_B = 1`,
`(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix` coincides with
`A⁻¹ * B * B.pinv = A⁻¹ * (U_Bk * U_Bkᵀ)`. -/
theorem empiricalOptimalPAIR_uncompressed_inverse_rankDeficient {n N : ℕ}
    {X : Matrix (Fin n) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin N) ℝ} {D_X : Matrix.FullSVD n N} {D_B : Matrix.FullSVD n N}
    (hA : IsUnit A) (hB : B = A * X) (hDX : D_X.IsFullSVD X) (hDB : D_B.IsFullSVD B)
    (hkB : B.rank ≤ min n N)
    {K_X : Matrix (Fin n) (Fin n) ℝ} {K_B : Matrix (Fin n) (Fin n) ℝ}
    (hKx : IsUnit K_X) (hKb : K_Bᵀ * K_B = 1) :
    let U_Bk := leftSingularCols D_B (hkB.trans (min_le_left n N))
    (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix =
        A⁻¹ * B * B.pinv ∧
      (empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix =
        A⁻¹ * (U_Bk * U_Bkᵀ) := by
  intro U_Bk
  have hdet_A : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hX_eq : X = A⁻¹ * B := by
    rw [hB, ← Matrix.mul_assoc, A.nonsing_inv_mul hdet_A, Matrix.one_mul]
  obtain ⟨hfwd1, hfwd2⟩ :=
    empiricalOptimalPAIR_uncompressed_forward_rankDeficient hDB hDX hX_eq hkB hKb hKx
  exact ⟨hfwd1.trans (by rw [hX_eq]), hfwd2⟩

/-! ### 4. Compiling `Fin 2` Counterexamples and Non-Vacuity Witnesses -/

private lemma finTwo_rankOne_isFullSVD :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let D_X : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
    D_X.IsFullSVD X ∧ X.rank = 1 := by
  intro X D_X
  have hD : D_X.IsFullSVD X := by
    refine (Matrix.FullSVD.isFullSVD_iff D_X X).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [D_X]
    · intro i j hij
      dsimp [D_X]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X, D_X, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : X.rank = 1 := by
    have hcard := hD.toOrderedThinSVD.card_pos_eq_rank
    have hset : Finset.univ.filter (fun i : Fin (min 2 2) ↦ 0 < D_X.s i) =
        {⟨0, by decide⟩} := by
      ext ⟨i, hi⟩
      have hi2 : i < 2 := hi
      interval_cases i
      · simp [D_X]
      · simp [D_X]
    rw [Matrix.FullSVD.toThin_s, hset, Finset.card_singleton] at hcard
    exact hcard.symm
  exact ⟨hD, hrank⟩

/-- **Counterexample witness 1 (block dimension mismatch)**: for `n = 2` and `k = 1`,
`U_k : Matrix (Fin 2) (Fin 1) ℝ` already makes `U_k * U_kᵀ` a `2 × 2` matrix
(`X * X.pinv = U_k * U_kᵀ`), whereas padding `U_k * U_kᵀ` with a `(2 - 1) × (2 - 1)` zero block
via `Matrix.fromBlocks (U_k * U_kᵀ) 0 0 0` yields a `3 × 3` matrix
(`Fintype.card (Fin 2 ⊕ Fin (2 - 1)) = 3 ≠ 2`). -/
theorem erratum_rankDeficient_block_dim_mismatch :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (D_X : Matrix.FullSVD 2 2),
      D_X.IsFullSVD X ∧ X.rank = 1 ∧
      (let hk : 1 ≤ 2 := by decide
       let U_k : Matrix (Fin 2) (Fin 1) ℝ := leftSingularCols D_X hk
       U_k * U_kᵀ = X * X.pinv ∧
       Fintype.card (Fin 2 ⊕ Fin (2 - 1)) = 3 ∧
       Fintype.card (Fin 2 ⊕ Fin (2 - 1)) ≠ 2) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let D_X : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
  obtain ⟨hD, hrank⟩ := finTwo_rankOne_isFullSVD
  refine ⟨X, D_X, hD, hrank, ?_⟩
  intro hk U_k
  have hUk : U_k * U_kᵀ = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_k, D_X, Matrix.mul_apply, Matrix.one_apply]
  have hpinv : X * X.pinv = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    rw [Matrix.pinv_fin_two_proj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hUk.trans hpinv.symm, by decide, by decide⟩

/-- **Counterexample witness 2 (coordinate-block projection failure)**: on `Fin 2` with `k = 1`,
`A = 1`, `X = Matrix.of ![![1, 0], ![1, 0]]`, and `B = A * X`, both `B * X.pinv` and
`A⁻¹ * B * B.pinv` equal `![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] = U_{X, 1} * U_{X, 1}ᵀ`, whereas
the `2 × 2` top-left coordinate-block projection
`Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0` (reindexed to `Fin 2`) equals
`![![1, 0], ![0, 0]]`, so `B * X.pinv ≠ A * P_coord` and
`A⁻¹ * B * B.pinv ≠ A⁻¹ * P_coord`. -/
theorem erratum_rankDeficient_coordTrunc_counterexample :
    ∃ (X A B : Matrix (Fin 2) (Fin 2) ℝ) (D_X : Matrix.FullSVD 2 2),
      IsUnit A ∧ B = A * X ∧ D_X.IsFullSVD X ∧ X.rank = 1 ∧
      (let hk : 1 ≤ 2 := by decide
       let U_k : Matrix (Fin 2) (Fin 1) ℝ := leftSingularCols D_X hk
       let P_coord : Matrix (Fin 2) (Fin 2) ℝ :=
         Matrix.reindex (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
           (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
           (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0)
       B * X.pinv = U_k * U_kᵀ ∧
       B * X.pinv = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] ∧
       P_coord = Matrix.of ![![1, 0], ![0, 0]] ∧
       B * X.pinv ≠ A * P_coord ∧
       A⁻¹ * B * B.pinv ≠ A⁻¹ * P_coord ∧
       (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl 1 1).forwardMatrix = B * X.pinv ∧
       (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl 1 1).inverseMatrix = A⁻¹ * B * B.pinv) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := A * X
  let c : ℝ := 1 / Real.sqrt 2
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -c], ![c, c]]
  let D_X : Matrix.FullSVD 2 2 := ⟨U, ![Real.sqrt 2, 0], 1⟩
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hc_sq : c * c = 1 / 2 := by
    dsimp [c]
    rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
  have hc_sqrt : c * Real.sqrt 2 = 1 := by
    dsimp [c]
    exact one_div_mul_cancel hsqrt_ne
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hD : D_X.IsFullSVD X := by
    refine (Matrix.FullSVD.isFullSVD_iff D_X X).mpr
      ⟨hU_orth, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact Real.sqrt_nonneg 2
      · exact le_rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact le_rfl
      · exact Real.sqrt_nonneg 2
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, Matrix.transpose_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, D_X, U, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply, Fin.sum_univ_two,
          hc_sqrt]
  have hrank : X.rank = 1 := by
    have hcard := hD.toOrderedThinSVD.card_pos_eq_rank
    have hset : Finset.univ.filter (fun i : Fin (min 2 2) ↦ 0 < D_X.s i) =
        {⟨0, by decide⟩} := by
      ext ⟨i, hi⟩
      have hi2 : i < 2 := hi
      interval_cases i
      · simp [D_X]
      · simp [D_X]
    rw [Matrix.FullSVD.toThin_s, hset, Finset.card_singleton] at hcard
    exact hcard.symm
  refine ⟨X, A, B, D_X, isUnit_one, rfl, hD, hrank, ?_⟩
  intro hk U_k P_coord
  have hXpinv : X.pinv = Matrix.of ![![1 / 2, 1 / 2], ![0, 0]] := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    have hXG : X * Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 0]] =
        Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    have hGX : Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 0]] * X =
        Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hXG]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [hGX]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hXG]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · rw [hGX]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hB_eq : B = X := Matrix.one_mul X
  have hBX : B * X.pinv = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    rw [hB_eq, hXpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hUk : U_k * U_kᵀ = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_k, D_X, U, Matrix.mul_apply, hc_sq]
  have hPcoord : P_coord = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P_coord, finSumFinEquiv, Fin.addCases]
  have hne_fwd : B * X.pinv ≠ A * P_coord := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    rw [hBX, hPcoord] at h01
    norm_num [A] at h01
  have hne_inv : A⁻¹ * B * B.pinv ≠ A⁻¹ * P_coord := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    have hinv_eq : A⁻¹ * B * B.pinv = B * X.pinv := by
      simp [A, hB_eq]
    rw [hinv_eq, hBX, hPcoord] at h01
    norm_num [A] at h01
  have hk_min : X.rank ≤ min 2 2 := by rw [hrank]; decide
  have hK1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hDB : D_X.IsFullSVD B := hB_eq.symm ▸ hD
  obtain ⟨hfwd_pair, _⟩ :=
    empiricalOptimalPAIR_uncompressed_forward_rankDeficient hD hDB (rfl : B = A * X)
      hk_min hK1 isUnit_one
  obtain ⟨hinv_pair, _⟩ :=
    empiricalOptimalPAIR_uncompressed_inverse_rankDeficient isUnit_one (rfl : B = A * X) hD hDB
      (by simpa [hB_eq] using hk_min) isUnit_one hK1
  exact ⟨hBX.trans hUk.symm, hBX, hPcoord, hne_fwd, hne_inv, hfwd_pair, hinv_pair⟩

/-- **Counterexample witness 3 (non-orthogonal `K_X` in uncompressed rank-deficient forward PAIR)**:
on `Fin 2` with `rX = 2`, `rB = 2`, `k = 1`, `X = B = Matrix.of ![![1, 0], ![0, 0]]`,
`D_X = D_B = ⟨1, ![1, 0], 1⟩`, `K_B = 1`, and non-orthogonal invertible
`K_X = Matrix.of ![![1, 1], ![0, 1]]`, we have
`(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).forwardMatrix = ![![1, -1], ![0, 0]]`,
whereas `B * X.pinv = ![![1, 0], ![0, 0]]`. -/
theorem erratum_rankDeficient_nonOrthogonal_KX_counterexample :
    ∃ (X B : Matrix (Fin 2) (Fin 2) ℝ) (D_X : Matrix.FullSVD 2 2)
      (K_X K_B : Matrix (Fin 2) (Fin 2) ℝ),
      D_X.IsFullSVD X ∧ B = 1 * X ∧ X.rank = 1 ∧ IsUnit K_X ∧ IsUnit K_B ∧
      (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl K_X K_B).forwardMatrix =
        Matrix.of ![![1, -1], ![0, 0]] ∧
      B * X.pinv = Matrix.of ![![1, 0], ![0, 0]] ∧
      (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl K_X K_B).forwardMatrix ≠ B * X.pinv := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1 * X
  let D_X : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
  let K_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let K_X_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let K_B : Matrix (Fin 2) (Fin 2) ℝ := 1
  obtain ⟨hD, hrank⟩ := finTwo_rankOne_isFullSVD
  have hKK1 : K_X * K_X_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_X, K_X_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hKK2 : K_X_inv * K_X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_X, K_X_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hKx : IsUnit K_X := ⟨⟨K_X, K_X_inv, hKK1, hKK2⟩, rfl⟩
  have hKx_inv : K_X⁻¹ = K_X_inv := Matrix.inv_eq_right_inv hKK1
  have hB_eq : B = X := Matrix.one_mul X
  have hZX : (K_X⁻¹ * (leftSingularCols D_X (le_rfl : 2 ≤ 2))ᵀ) * X = X := by
    rw [hKx_inv, leftSingularCols_eq_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_X_inv, D_X, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hBX : B * X.pinv = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [hB_eq, Matrix.pinv_fin_two_proj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hfwd :
      (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl K_X K_B).forwardMatrix =
        Matrix.of ![![1, -1], ![0, 0]] := by
    rw [EmpiricalPAIR.forwardMatrix_def]
    simp only [empiricalOptimalPAIR, empiricalLatentForwardMap]
    rw [hZX, leftSingularCols_eq_self]
    simp only [D_X, K_B, inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hB_eq, Matrix.pinv_fin_two_proj, hKx_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, K_X_inv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨X, B, D_X, K_X, K_B, hD, rfl, hrank, hKx, isUnit_one, hfwd, hBX, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  rw [hfwd, hBX] at h01
  norm_num at h01

/-- **Counterexample witness 4 (non-orthogonal `K_B` in uncompressed rank-deficient inverse PAIR)**:
on `Fin 2` with `rX = 2`, `rB = 2`, `k = 1`, `X = B = Matrix.of ![![1, 0], ![0, 0]]`,
`D_X = D_B = ⟨1, ![1, 0], 1⟩`, `K_X = 1`, and non-orthogonal invertible
`K_B = Matrix.of ![![1, 1], ![0, 1]]`, we have
`(empiricalOptimalPAIR X B D_X D_B le_rfl le_rfl K_X K_B).inverseMatrix = ![![1, -1], ![0, 0]]`,
whereas `X * B.pinv = ![![1, 0], ![0, 0]]`. -/
theorem erratum_rankDeficient_nonOrthogonal_KB_counterexample :
    ∃ (X B : Matrix (Fin 2) (Fin 2) ℝ) (D_X : Matrix.FullSVD 2 2)
      (K_X K_B : Matrix (Fin 2) (Fin 2) ℝ),
      D_X.IsFullSVD X ∧ B = 1 * X ∧ X.rank = 1 ∧ IsUnit K_X ∧ IsUnit K_B ∧
      (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl K_X K_B).inverseMatrix =
        Matrix.of ![![1, -1], ![0, 0]] ∧
      X * B.pinv = Matrix.of ![![1, 0], ![0, 0]] ∧
      (empiricalOptimalPAIR X B D_X D_X le_rfl le_rfl K_X K_B).inverseMatrix ≠ X * B.pinv := by
  obtain ⟨X, B, D_X, K_B, K_X, hD, hB, hrank, hKb, hKx, hfwd, hBX, hne⟩ :=
    erratum_rankDeficient_nonOrthogonal_KX_counterexample
  have hB_eq : B = X := by rw [hB, Matrix.one_mul]
  refine ⟨X, B, D_X, K_X, K_B, hD, hB, hrank, hKx, hKb, ?_, ?_, ?_⟩
  · simpa [EmpiricalPAIR.inverseMatrix, EmpiricalPAIR.forwardMatrix, empiricalOptimalPAIR,
      empiricalLatentInverseMap, empiricalLatentForwardMap, hB_eq] using hfwd
  · simpa [hB_eq] using hBX
  · simpa [EmpiricalPAIR.inverseMatrix, EmpiricalPAIR.forwardMatrix, empiricalOptimalPAIR,
      empiricalLatentInverseMap, empiricalLatentForwardMap, hB_eq] using hne

/-- **Compressed empirical PAIR witness**: for `n = q = N = 2` and compressed latent dimensions
`rX = rB = 1` with non-identity invertible `K_X = !![2]` and `K_B = !![3]`, all hypotheses of the
forward and inverse closed-form surrogate theorems hold simultaneously, yielding rank-1 surrogates
`P_hat = !![2, 0; 0, 0]` and `P_dag_hat = !![1 / 2, 0; 0, 0]`. -/
theorem empiricalOptimalPAIR_compressed_witness :
    ∃ (X B : Matrix (Fin 2) (Fin 2) ℝ) (D_X D_B : Matrix.FullSVD 2 2)
      (K_X K_B : Matrix (Fin 1) (Fin 1) ℝ),
      D_X.IsFullSVD X ∧ D_B.IsFullSVD B ∧ IsUnit K_X ∧ IsUnit K_B ∧
      (let hrX : 1 ≤ min 2 2 := by decide
       let hrB : 1 ≤ min 2 2 := by decide
       (∀ i : Fin 1, 0 < D_X.s (Fin.castLE hrX i)) ∧
       (∀ i : Fin 1, 0 < D_B.s (Fin.castLE hrB i)) ∧
       (empiricalOptimalPAIR X B D_X D_B (by decide) (by decide) K_X K_B).forwardMatrix =
         Matrix.of ![![2, 0], ![0, 0]] ∧
       (empiricalOptimalPAIR X B D_X D_B (by decide) (by decide) K_X K_B).inverseMatrix =
         Matrix.of ![![1 / 2, 0], ![0, 0]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![6, 0], ![0, 2]]
  let D_X : Matrix.FullSVD 2 2 := ⟨1, ![3, 1], 1⟩
  let D_B : Matrix.FullSVD 2 2 := ⟨1, ![6, 2], 1⟩
  let K_X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let K_B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
  have hDX : D_X.IsFullSVD X := by
    refine (Matrix.FullSVD.isFullSVD_iff D_X X).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [D_X]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact le_rfl
      · norm_num [D_X]
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X, D_X, Matrix.FullSVD.sigmaMatrix_apply]
  have hDB : D_B.IsFullSVD B := by
    refine (Matrix.FullSVD.isFullSVD_iff D_B B).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [D_B]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact le_rfl
      · norm_num [D_B]
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, D_B, Matrix.FullSVD.sigmaMatrix_apply]
  have hKx : IsUnit K_X := by
    refine ⟨⟨K_X, Matrix.of ![![1 / 2]], ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i; fin_cases j; simp [K_X]
  have hKb : IsUnit K_B := by
    refine ⟨⟨K_B, Matrix.of ![![1 / 3]], ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i; fin_cases j; simp [K_B]
  refine ⟨X, B, D_X, D_B, K_X, K_B, hDX, hDB, hKx, hKb, ?_⟩
  intro hrX hrB
  have hposX : ∀ i : Fin 1, 0 < D_X.s (Fin.castLE hrX i) := by
    intro i; fin_cases i; norm_num [D_X]
  have hposB : ∀ i : Fin 1, 0 < D_B.s (Fin.castLE hrB i) := by
    intro i; fin_cases i; norm_num [D_B]
  have hfwd_svd :=
    (empiricalOptimalPAIR_forwardMatrix hDX hDB hrX hrB hKx hKb hposX).2.1
  have hinv_svd :=
    (empiricalOptimalPAIR_inverseMatrix hDX hDB hrX hrB hKx hKb hposB).2.1
  refine ⟨hposX, hposB, ?_, ?_⟩
  · rw [hfwd_svd]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [D_X, D_B, sigmaTruncMatrix_def, Matrix.mul_apply, Matrix.one_apply]); norm_num
  · rw [hinv_svd]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [D_X, D_B, sigmaTruncMatrix_def, Matrix.mul_apply, Matrix.one_apply]); norm_num

end UncompressedNoiseless

end Papers.arxiv_2501_14636
