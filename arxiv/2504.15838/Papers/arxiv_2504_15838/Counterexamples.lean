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

public import Papers.arxiv_2504_15838.Control
public import Papers.arxiv_2504_15838.Identification
public import Papers.arxiv_2504_15838.SystemRepresentations

/-!
# Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

This module provides concrete intended-domain inhabitation checks verifying that the main
hypotheses of `Papers.arxiv_2504_15838` are jointly satisfied on non-degenerate dynamical and
control objects, together with explicit compiling counterexamples for the four typographical
discrepancies in `main.tex` (`arXiv:2504.15838v2`).

## Main declarations

- `Papers.arxiv_2504_15838.nonvacuous_linear_gaussian_behavior`: Concrete 2-dimensional linear
  Gaussian behavior with non-diagonal positive-definite covariance `[[2, 1], [1, 2]]`.
- `Papers.arxiv_2504_15838.nonvacuous_drc_joint_hypotheses`: Concrete non-degenerate control
  parameters jointly satisfying every hypothesis of `thm_final`,
  `drc_final_opt_eq_final_cvx`, `drc_final_cvx_quadratic_hessian`, and `convexOn_drc_final_cvx`.
- `Papers.arxiv_2504_15838.erratum_weighted_norm_not_homogeneous`: Counterexample showing
  `x ↦ xᵀ M x` (`main.tex:137`) is quadratic rather than positively homogeneous of degree `1`.
- `Papers.arxiv_2504_15838.erratum_pred_estim_cov_projector_order`: Counterexample showing
  `(1 / D) W_dep (I - W_free W_free†) W_depᵀ` (`main.tex:397`) disagrees with the true
  predictive covariance `(1 / D) W_dep (I - W_free† W_free) W_depᵀ` even when `W_free` is square.
- `Papers.arxiv_2504_15838.erratum_expected_cost_output_weight`: Counterexample showing the
  expected tracking cost (`main.tex:444`) uses output weight `Q` rather than input weight `R`.
- `Papers.arxiv_2504_15838.erratum_drc_worst_case_mean_missing_half`: Counterexample showing
  omitting the `1 / 2` KL factor in `μ⋆` (`main.tex:578`) fails to maximize the inner Lagrangian.

## Source correspondence

- Section II.A (`main.tex:137`): `erratum_weighted_norm_not_homogeneous`.
- Definition 1 (`\label{def:cov_model}`, `main.tex:244–255`):
  `nonvacuous_linear_gaussian_behavior`.
- Lemma 2 (`\label{lemma:pred_estim}`, `main.tex:397`):
  `erratum_pred_estim_cov_projector_order`.
- Section IV.A (`main.tex:444`): `erratum_expected_cost_output_weight`.
- Theorem 2 (`\label{thm:final}`, `main.tex:570–611`): `nonvacuous_drc_joint_hypotheses`,
  `erratum_drc_worst_case_mean_missing_half`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2504_15838

section NonVacuity

/-- Concrete non-degenerate 2-dimensional linear `GaussianBehavior` with full-rank non-diagonal
covariance `[[2, 1], [1, 2]]` and mean `[1, 0] ∈ im([1; 0])`. -/
theorem nonvacuous_linear_gaussian_behavior :
    ∃ (gb : GaussianBehavior (Fin 2)) (B : Matrix (Fin 2) (Fin 1) ℝ),
      gb.cov.PosDef ∧ gb.cov 0 1 ≠ 0 ∧ gb.IsLinear B := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  have hS_herm : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun x hx ↦ ?_⟩
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    have hquad : star x ⬝ᵥ (S *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hx' with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let gb : GaussianBehavior (Fin 2) := ⟨μ, S, hS_pd.posSemidef⟩
  refine ⟨gb, B, hS_pd, by simp [gb, S], ?_⟩
  rw [GaussianBehavior.isLinear_iff]
  refine ⟨by simp, ?_, ?_⟩
  · intro v₁ v₂ hv
    ext j
    fin_cases j
    have h0 := congrFun hv 0
    simpa [B, mulVec, dotProduct] using h0
  · refine ⟨WithLp.toLp 2 ![1], ?_⟩
    ext i
    fin_cases i <;> simp [gb, μ, B, Matrix.toEuclideanLin]

/-- Concrete non-degenerate control instance jointly satisfying every hypothesis of `thm_final`,
`drc_final_opt_eq_final_cvx`, `drc_final_cvx_quadratic_hessian`, and `convexOn_drc_final_cvx`. -/
theorem nonvacuous_drc_joint_hypotheses :
    ∃ (R Q S_pred S_hat_pred M_hat_u : Matrix (Fin 1) (Fin 1) ℝ) (lam₀ lam : ℝ),
      Q.IsHermitian ∧ S_pred.PosDef ∧ S_hat_pred.PosDef ∧
      0 < lam₀ ∧ ((lam₀ / 2) • S_hat_pred⁻¹ - Q).PosDef ∧ lam₀ ≤ lam ∧
      (drcRobustHessian R Q S_hat_pred M_hat_u lam).PosSemidef := by
  refine ⟨1, 1, 1, 1, 1, 4, 6,
    Matrix.isHermitian_one, Matrix.PosDef.one, Matrix.PosDef.one,
    by norm_num, ?_, by norm_num, ?_⟩
  · have heq : ((4 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ - 1) = (1 : ℝ) • 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
      norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul zero_lt_one
  · have hM_eq : ((6 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ - 1) = (2 : ℝ) • 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
      norm_num
    have hM_inv :
        ((6 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ - 1)⁻¹ =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hM_eq]
      ext i j
      fin_cases i; fin_cases j
      simp
    have hH_eq :
        drcRobustHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 6 =
          (5 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [drcRobustHessian_def, hM_inv]
      ext i j
      fin_cases i; fin_cases j
      simp
      norm_num
    rw [hH_eq]
    exact Matrix.PosSemidef.one.smul (by norm_num)

end NonVacuity

section ErrataCounterexamples

/-- **Counterexample to `main.tex:137` (Erratum 1)**:
The paper writes `‖x‖_M = xᵀ M x` (omitting the square on the left-hand side) while calling it
the `M`-weighted norm of `x`. On `M = I₁` and `x = [1]`, `weightedNormSq M (2 • x) = 4 ≠ 2`,
so `x ↦ xᵀ M x` is quadratic rather than positively homogeneous of degree `1`. -/
theorem erratum_weighted_norm_not_homogeneous :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    weightedNormSq M (2 • x) ≠ 2 * weightedNormSq M x := by
  intro M x
  have h1 : weightedNormSq M x = 1 := by
    rw [weightedNormSq_eq_dotProduct]
    simp [M, x, dotProduct, mulVec]
  have h2 : weightedNormSq M (2 • x) = 4 := by
    have hsmul : (2 : ℕ) • x = (2 : ℝ) • x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 x]
      norm_num
    rw [hsmul, weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← weightedNormSq_def, h1]
    norm_num
  rw [h1, h2]
  norm_num

/-- **Counterexample to `main.tex:397` / eq. `(6)` (Erratum 2)**:
Lemma 2 prints `Σ̂_pred = (1 / D) W_dep (I - W_free W_free†) W_depᵀ` instead of
`(1 / D) W_dep (I_D - W_free† W_free) W_depᵀ`. Even when `W_free` is square (`2 × 2`, `D = 2`)
with `W_free = [[1, 0], [1, 0]]` and `W_dep = [[1, 0]]`, the true conditional covariance from
`lemma_pred_estim_cov` vanishes identically (`0`), whereas the printed formula evaluates to
`(1 / 4) • 1 ≠ 0`. -/
theorem erratum_pred_estim_cov_projector_order :
    let W_free : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let W_dep : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    predictiveCov (empCov W_free) (((1 : ℝ) / 2) • (W_dep * W_freeᵀ)) (empCov W_dep) = 0 ∧
      ((1 : ℝ) / 2) • (W_dep * (1 - W_free * W_free.pinv) * W_depᵀ) ≠ 0 := by
  intro W_free W_dep
  have hpinv : W_free.pinv = Matrix.of fun i _ ↦ if i = 0 then (1 / 2 : ℝ) else 0 := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [W_free, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [W_free, Matrix.mul_apply]
    · refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [W_free, Matrix.mul_apply]
    · refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [W_free, Matrix.mul_apply]
  have hpred := lemma_pred_estim_cov (by norm_num : 0 < 2) W_free W_dep
  norm_num at hpred
  refine ⟨?_, ?_⟩
  · rw [empCov_eq, empCov_eq]
    norm_num
    rw [hpred, hpinv]
    ext i j
    fin_cases i; fin_cases j
    simp [W_free, W_dep, Matrix.mul_apply]
  · intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [hpinv] at h00
    simp [W_free, W_dep, Matrix.mul_apply] at h00
    norm_num at h00

/-- **Counterexample to `main.tex:444` (Erratum 3)**:
Section IV.A prints `‖u_f - u_ref‖_R² + ‖μ̂_pred - y_ref‖_R² + tr(Q Σ̂_pred)` with `R` instead
of `Q` on the output tracking term. For `R = I₁`, `Q = 2 I₁`, `u_f = u_ref = 0`, `μ̂_pred = [1]`,
`y_ref = 0`, and `Σ̂_pred = I₁`, the true expected cost is `4`, whereas substituting `R` for `Q`
yields `3 ≠ 4`. -/
theorem erratum_expected_cost_output_weight :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ_y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let y_ref : EuclideanSpace ℝ (Fin 1) := 0
    let S_y : Matrix (Fin 1) (Fin 1) ℝ := 1
    expectedControlCost R Q u₀ y_ref u₀ μ_y S_y = 4 ∧
      weightedNormSq R (u₀ - u₀) + weightedNormSq R (μ_y - y_ref) + (Q * S_y).trace = 3 := by
  intro R Q u₀ μ_y y_ref S_y
  have hQ_herm : Q.IsHermitian :=
    Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)
  have hμ_sq : weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) μ_y = 1 := by
    rw [weightedNormSq_eq_dotProduct]
    simp [μ_y, dotProduct, mulVec]
  have htr : (Q * S_y).trace = 2 := by
    simp [Q, S_y, Matrix.trace]
  refine ⟨?_, ?_⟩
  · rw [expectedControlCost_eq R hQ_herm u₀ y_ref u₀ μ_y Matrix.PosDef.one.posSemidef]
    simp only [y_ref, sub_self, weightedNormSq_zero_right, sub_zero, zero_add]
    rw [show Q = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl, weightedNormSq_smul,
      hμ_sq, htr]
    norm_num
  · simp only [R, y_ref, sub_self, weightedNormSq_zero_right, sub_zero, zero_add, hμ_sq, htr]
    norm_num

/-- **Counterexample to `main.tex:578` (Erratum 4)**:
In Theorem 2, differentiating
`ℒ(μ, λ) = 𝔼[J̃(u_f)] - λ (D_KL(𝒩(μ, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred)) - ε)`
requires the `1 / 2` factor from `D_KL = (1 / 2) ‖μ - μ̂_pred‖_{Ŝ_pred⁻¹}² + c`. For scalar
`R = Q = S_pred = Ŝ_pred = I₁`, `u_f = u_ref = y_ref = 0`, `μ̂_pred = [1]`, `λ = 4`, `ε = 0`,
the true maximizer `μ⋆ = [2]` achieves `ℒ = 3`, whereas
`(λ Ŝ_pred⁻¹ - Q)⁻¹ (λ Ŝ_pred⁻¹ μ̂_pred - Q y_ref) = [4 / 3]` achieves only `23 / 9 < 3`. -/
theorem erratum_drc_worst_case_mean_missing_half :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_pred : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_hat_pred : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y_ref : EuclideanSpace ℝ (Fin 1) := 0
    let μ_hat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let μ_printed : EuclideanSpace ℝ (Fin 1) :=
      (((4 : ℝ) • S_hat_pred⁻¹ - Q)⁻¹).toEuclideanLin
        (((4 : ℝ) • S_hat_pred⁻¹).toEuclideanLin μ_hat - Q.toEuclideanLin y_ref)
    drcInnerLagrangian R Q u₀ y_ref S_pred S_hat_pred 0 4 u₀ μ_hat
        (drcWorstCaseMean Q y_ref S_hat_pred 4 μ_hat) = 3 ∧
      drcInnerLagrangian R Q u₀ y_ref S_pred S_hat_pred 0 4 u₀ μ_hat μ_printed = 23 / 9 := by
  intro R Q S_pred S_hat_pred u₀ y_ref μ_hat μ_printed
  have hM_eq : ((4 / 2 : ℝ) • S_hat_pred⁻¹ - Q) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S_hat_pred, Q]; norm_num
  have hstar_eq : drcWorstCaseMean Q y_ref S_hat_pred 4 μ_hat = WithLp.toLp 2 ![2] := by
    rw [drcWorstCaseMean_def, hM_eq, inv_one]
    ext i
    fin_cases i
    simp [Q, y_ref, μ_hat, Matrix.toEuclideanLin]
    norm_num
  have hprinted_eq : μ_printed = WithLp.toLp 2 ![4 / 3] := by
    ext i
    fin_cases i
    have hinv : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ - 1)⁻¹ = (1 / 3 : ℝ) • 1 := by
      ext a b; fin_cases a; fin_cases b; simp; norm_num
    simp only [μ_printed, S_hat_pred, Q, y_ref, μ_hat, hinv]
    simp [Matrix.toEuclideanLin]
    norm_num
  have hkl_zero : ∀ ν : EuclideanSpace ℝ (Fin 1),
      (InformationTheory.klDiv (multivariateGaussian ν S_pred)
        (multivariateGaussian μ_hat S_hat_pred)).toReal =
      2⁻¹ * weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) (ν - μ_hat) := by
    intro ν
    rw [InformationTheory.toReal_klDiv_multivariateGaussian ν μ_hat
      Matrix.PosDef.one Matrix.PosDef.one]
    simp [norm_sub_rev]
  refine ⟨?_, ?_⟩
  · rw [drcInnerLagrangian_def, hstar_eq,
      expectedControlCost_eq R Matrix.isHermitian_one u₀ y_ref u₀ _
        Matrix.PosDef.one.posSemidef, hkl_zero]
    simp [R, u₀, y_ref, μ_hat, weightedNormSq_eq_dotProduct, mulVec, dotProduct]
    norm_num
  · rw [drcInnerLagrangian_def, hprinted_eq,
      expectedControlCost_eq R Matrix.isHermitian_one u₀ y_ref u₀ _
        Matrix.PosDef.one.posSemidef, hkl_zero]
    simp [R, u₀, y_ref, μ_hat, weightedNormSq_eq_dotProduct, mulVec, dotProduct]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2504_15838
