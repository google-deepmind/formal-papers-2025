module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.Defs

/-!
# Dynamic Programming, Sub-Optimality of Affine Policies, and Optimal Nonlinear Control

Formalization of Section 3.1 (Eq. `(3.3)`, Theorem 1, Theorem 2) and Sections 4.1, 4.2, and 4.4 of
Sattar, Choi, Jedra, Fazel, and Dean (`arXiv:2504.11555v2`):

1. **Last-stage Bellman optimality and stage-$(T-2)$ DP decomposition (Section 4.4 & Eq. `(3.3)`)**:
   completion-of-squares optimality of $u_{T-1}^\star = u_{T-1}^{\mathrm{LQG}}$ at stage $T-1$
   (`newfile.tex:1580-1587`), Woodbury precision covariance $\Sigma_{T-1|T-2}(u_{T-2})$
   (`newfile.tex:1607-1612`), and
   $J_{T-2}(\hat{x}, \Sigma, u) = f_{\mathrm{LQG}}(u) + g(u) + c_0(\hat{x}, \Sigma)$
   (Eq. `(3.3)` / `newfile.tex:1621-1624`).
2. **Non-optimality of affine policies and the separation principle (Theorem 1 & Section 4.1)**:
   scalar 1D reduction `scalarTwoStepObj` (Eq. `(4.11)`), exact first derivative and 5th-order
   stationary polynomial `scalarStationaryPoly` (Eq. `(4.15)`), polynomial-coefficient contradiction
   (Eqs. `(4.17)`–`(4.26)`), absence of affine global minimizers, and a concrete well-posed witness
   where every affine policy is strictly sub-optimal.
3. **Analytical nonlinear optimal controller for $T = 2$ (Theorem 2 & Section 4.2)**:
   closed-form $1 \times 1$ Riccati recursion (Eq. `(3.5)`), second derivative test showing
   $u_0^{\mathrm{LQG}}$ is a strict local maximizer when $\alpha \kappa^2 < \gamma C_1^2$, and
   dual-branch nonlinear global minimizers $u_{0,\pm}^\star$ (Eq. `(3.4)`) via an exact
   sum-of-squares factorization.

## Main declarations

- Last-stage Bellman & Eq. `(3.3)`: `lastStageStepValue`, `lastStageValue`,
  `lastStageStepValue_eq_add_quad`, `lastStageValue_le_lastStageStepValue`,
  `lastStageStepValue_eq_lastStageValue_iff`, `bilinearKalmanCovStep_eq_woodbury`,
  `bellmanTwoStepLQGPart`, `bellmanTwoStepInfoPart`, `bellmanTwoStepConst`,
  `bellmanTwoStepObj`, `bellmanTwoStepObj_eq_add`.
- Scalar reduction & Theorem 1: `finOneMat`, `posDef_finOneMat`, `scalarTwoStepObj`,
  `bellmanTwoStepObj_finOne_eq_scalarTwoStepObj`, `hasDerivAt_scalarTwoStepObj`,
  `scalarStationaryPoly`, `hasDerivAt_scalarTwoStepObj_eq_zero_iff`,
  `affine_policy_stationary_poly_contradiction`, `exists_no_affine_minimizer_scalarTwoStepObj`,
  `separation_principle_suboptimal`.
- Analytical nonlinear controller & Theorem 2: `scalar_twoStep_riccati_and_stage1`,
  `hasDerivAt_deriv_scalarTwoStepObj`, `scalarTwoStepObj_lqg_strict_local_max`,
  `scalarNonlinearOptPlus`, `scalarNonlinearOptMinus`, `scalarNonlinearOpt_eq_factored`,
  `scalarTwoStepObj_eq_add_sq`, `scalarTwoStepObj_nonlinear_minimizers`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Eq. `(3.3)` (`newfile.tex:1324`) & Sec. 4.4 (`newfile.tex:1577-1624`): `lastStageStepValue`,
  `lastStageValue`, `bilinearKalmanCovStep_eq_woodbury`, `bellmanTwoStepObj`,
  `bellmanTwoStepObj_eq_add`.
- Theorem 1 (`newfile.tex:1337-1339`) & Sec. 4.1 (`newfile.tex:1401-1495`): `scalarTwoStepObj`,
  `scalarStationaryPoly`, `affine_policy_stationary_poly_contradiction`,
  `exists_no_affine_minimizer_scalarTwoStepObj`, `separation_principle_suboptimal`.
- Theorem 2 (`newfile.tex:1342-1356`) & Sec. 4.2 (`newfile.tex:1497-1551`):
  `scalar_twoStep_riccati_and_stage1`, `scalarTwoStepObj_lqg_strict_local_max`,
  `scalarNonlinearOptPlus`, `scalarNonlinearOptMinus`, `scalarNonlinearOpt_eq_factored`,
  `scalarTwoStepObj_nonlinear_minimizers`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_11555

/-! ### Section 1: Last-stage Bellman optimality and stage-$(T-2)$ DP decomposition -/

section LastStageBellman

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Expected stage-$(T-1)$ quadratic cost-to-go given posterior mean
$\hat{x} = \hat{x}_{T-1|T-2}$, error covariance $\Sigma = \Sigma_{T-1|T-2}$, and control
input $u = u_{T-1}$. -/
noncomputable def lastStageStepValue (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) : ℝ :=
  (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace +
    u ⬝ᵥ (R *ᵥ u) +
    (A *ᵥ xhat + B *ᵥ u) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat + B *ᵥ u)) +
    (Q_T * (A * covX * Aᵀ)).trace +
    (Q_T * covW).trace

/-- Definitional formula for `lastStageStepValue`. -/
lemma lastStageStepValue_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    lastStageStepValue A B Q Q_T R covW xhat covX u =
      (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ xhat + B *ᵥ u) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat + B *ᵥ u)) +
        (Q_T * (A * covX * Aᵀ)).trace + (Q_T * covW).trace := by rfl

variable [DecidableEq p]

/-- Optimal stage-$(T-1)$ Bellman value
$J_{T-1}^\star(\hat{x}, \Sigma) = \hat{x}^\top K_{T-1} \hat{x} + \mathrm{tr}(Q_T \Sigma_w) +
\mathrm{tr}((K_{T-1} + P_{T-1}) \Sigma)$ (`newfile.tex:1584-1587`). -/
noncomputable def lastStageValue (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (T : ℕ) (xhat : n → ℝ) (covX : Matrix n n ℝ) : ℝ :=
  xhat ⬝ᵥ (lqgRiccatiK A B Q Q_T R T (T - 1) *ᵥ xhat) +
    (Q_T * covW).trace +
    ((lqgRiccatiK A B Q Q_T R T (T - 1) + lqgRiccatiP A B Q Q_T R T (T - 1)) * covX).trace

/-- Definitional formula for `lastStageValue`. -/
lemma lastStageValue_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (T : ℕ) (xhat : n → ℝ) (covX : Matrix n n ℝ) :
    lastStageValue A B Q Q_T R covW T xhat covX =
      xhat ⬝ᵥ (lqgRiccatiK A B Q Q_T R T (T - 1) *ᵥ xhat) + (Q_T * covW).trace +
        ((lqgRiccatiK A B Q Q_T R T (T - 1) +
          lqgRiccatiP A B Q Q_T R T (T - 1)) * covX).trace := by rfl

/-- Completion-of-squares decomposition of the stage-$(T-1)$ expected cost-to-go around the
separation-principle LQG input $u_{T-1}^{\mathrm{LQG}}$ for $T \ge 1$. -/
theorem lastStageStepValue_eq_add_quad (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (covW : Matrix n n ℝ)
    {T : ℕ} (hT : 1 ≤ T) (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    lastStageStepValue A B Q Q_T R covW xhat covX u =
      lastStageValue A B Q Q_T R covW T xhat covX +
        (u - lqgPolicyInput A B Q Q_T R T (T - 1) xhat) ⬝ᵥ
          (Matrix.lqrControlHessian B R Q_T *ᵥ
            (u - lqgPolicyInput A B Q Q_T R T (T - 1) xhat)) := by
  have hTm1 : T - 1 < T := by omega
  have hTm1_succ : T - 1 + 1 = T := by omega
  have hCost' := isWellPosedCostMatrices_iff.mp hCost
  have hK : lqgRiccatiK A B Q Q_T R T (T - 1) = Matrix.riccatiStep A B Q R Q_T := by
    rw [lqgRiccatiK_of_lt A B Q Q_T R hTm1, hTm1_succ, lqgRiccatiK_self]
  have hKP :
      lqgRiccatiK A B Q Q_T R T (T - 1) + lqgRiccatiP A B Q Q_T R T (T - 1) =
        Q + Aᵀ * Q_T * A := by
    rw [lqgRiccatiK_eq_sub_lqgRiccatiP A B Q Q_T R hTm1, hTm1_succ, lqgRiccatiK_self]; abel
  have hL :
      u - lqgPolicyInput A B Q Q_T R T (T - 1) xhat = u + Matrix.lqrGain A B R Q_T *ᵥ xhat := by
    rw [lqgPolicyInput_def, lqgGain_def, hTm1_succ, lqgRiccatiK_self, Matrix.neg_mulVec,
      sub_neg_eq_add]
  have htr : (Q_T * (A * covX * Aᵀ)).trace = ((Aᵀ * Q_T * A) * covX).trace := by
    calc (Q_T * (A * covX * Aᵀ)).trace
        = ((Q_T * A * covX) * Aᵀ).trace := by congr 1; simp only [Matrix.mul_assoc]
      _ = (Aᵀ * (Q_T * A * covX)).trace := Matrix.trace_mul_comm _ _
      _ = ((Aᵀ * Q_T * A) * covX).trace := by congr 1; simp only [Matrix.mul_assoc]
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hCost'.2.2 hCost'.1.posSemidef xhat u
  rw [lastStageStepValue_def, lastStageValue_def, ProbabilityTheory.trace_mul_secondMomentMatrix,
    hKP, Matrix.add_mul, Matrix.trace_add, htr, hK, hL]
  linarith

/-- Lower bound $J_{T-1}^\star(\hat{x}, \Sigma) \le J_{T-1}(\hat{x}, \Sigma, u)$ for every
control input $u \in \mathbb{R}^p$. -/
theorem lastStageValue_le_lastStageStepValue (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (covW : Matrix n n ℝ)
    {T : ℕ} (hT : 1 ≤ T) (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    lastStageValue A B Q Q_T R covW T xhat covX ≤
      lastStageStepValue A B Q Q_T R covW xhat covX u := by
  rw [lastStageStepValue_eq_add_quad A B hCost covW hT xhat covX u]
  have hCost' := isWellPosedCostMatrices_iff.mp hCost
  have hS := (Matrix.posDef_lqrControlHessian B hCost'.2.2 hCost'.1.posSemidef).posSemidef
  exact le_add_of_nonneg_right (by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg _)

/-- Unique optimality of $u_{T-1}^\star = u_{T-1}^{\mathrm{LQG}}$ at stage $T-1$
(`newfile.tex:1580-1583`). -/
theorem lastStageStepValue_eq_lastStageValue_iff (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (covW : Matrix n n ℝ)
    {T : ℕ} (hT : 1 ≤ T) (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    lastStageStepValue A B Q Q_T R covW xhat covX u =
      lastStageValue A B Q Q_T R covW T xhat covX ↔
        u = lqgPolicyInput A B Q Q_T R T (T - 1) xhat := by
  rw [lastStageStepValue_eq_add_quad A B hCost covW hT xhat covX u, add_eq_left]
  have hCost' := isWellPosedCostMatrices_iff.mp hCost
  have hS := Matrix.posDef_lqrControlHessian B hCost'.2.2 hCost'.1.posSemidef
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv :
      Matrix.lqrControlHessian B R Q_T *ᵥ (u - lqgPolicyInput A B Q Q_T R T (T - 1) xhat) = 0 :=
    hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact sub_eq_zero.mp (hS.mulVec_injective (by simpa using hSv))

end LastStageBellman

section WoodburyCovariance

variable {m n p : Type*} [Fintype n] [Fintype p] [Fintype m] [DecidableEq m] [DecidableEq n]

/-- Sherman–Morrison–Woodbury precision representation of the one-step bilinear Kalman error
covariance $\Sigma_{T-1|T-2}(u)$ (`newfile.tex:1607-1612`). -/
theorem bilinearKalmanCovStep_eq_woodbury (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) {covZ : Matrix m m ℝ} {covX : Matrix n n ℝ}
    (hCovZ : covZ.PosDef) (hCovX : covX.PosDef) (u : p → ℝ) :
    bilinearKalmanCovStep A C₀ C covW covZ covX u =
      A * (covX⁻¹ + (bilinearObsMatrix C₀ C u)ᵀ * covZ⁻¹ * bilinearObsMatrix C₀ C u)⁻¹ * Aᵀ +
        covW := by
  rw [bilinearKalmanCovStep_def, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision (bilinearObsMatrix C₀ C u) hCovX hCovZ]

end WoodburyCovariance

section TwoStageBellman

variable {m n p : Type*} [Fintype n] [Fintype p] [Fintype m] [DecidableEq p] [DecidableEq m]

/-- Quadratic LQG component $f_{\mathrm{LQG}}(u) = u^\top \mathcal{A} u +
2 \hat{x}^\top \mathcal{B}^\top u$ in Eq. `(3.3)` with $\mathcal{A} = B^\top K_{T-1} B + R$ and
$\mathcal{B} = B^\top K_{T-1} A$. -/
noncomputable def bellmanTwoStepLQGPart (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ) (xhat : n → ℝ) (u : p → ℝ) : ℝ :=
  let K := lqgRiccatiK A B Q Q_T R T (T - 1)
  u ⬝ᵥ (Matrix.lqrControlHessian B R K *ᵥ u) + 2 * (xhat ⬝ᵥ ((Bᵀ * K * A)ᵀ *ᵥ u))

/-- Definitional formula for `bellmanTwoStepLQGPart`. -/
lemma bellmanTwoStepLQGPart_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ) (xhat : n → ℝ) (u : p → ℝ) :
    bellmanTwoStepLQGPart A B Q Q_T R T xhat u =
      u ⬝ᵥ (Matrix.lqrControlHessian B R (lqgRiccatiK A B Q Q_T R T (T - 1)) *ᵥ u) +
        2 * (xhat ⬝ᵥ ((Bᵀ * lqgRiccatiK A B Q Q_T R T (T - 1) * A)ᵀ *ᵥ u)) := by rfl

/-- Information-gathering estimation-error cost
$g(u) = \mathrm{tr}(\mathcal{G} (\Sigma^{-1} + C(u)^\top \Sigma_z^{-1} C(u))^{-1})$ in Eq. `(3.3)`
with $\mathcal{G} = A^\top P_{T-1} A$. -/
noncomputable def bellmanTwoStepInfoPart [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covZ : Matrix m m ℝ) (T : ℕ) (covX : Matrix n n ℝ) (u : p → ℝ) : ℝ :=
  let G := Aᵀ * lqgRiccatiP A B Q Q_T R T (T - 1) * A
  (G * (covX⁻¹ + (bilinearObsMatrix C₀ C u)ᵀ * covZ⁻¹ * bilinearObsMatrix C₀ C u)⁻¹).trace

/-- Definitional formula for `bellmanTwoStepInfoPart`. -/
lemma bellmanTwoStepInfoPart_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covZ : Matrix m m ℝ) (T : ℕ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    bellmanTwoStepInfoPart A B C₀ C Q Q_T R covZ T covX u =
      ((Aᵀ * lqgRiccatiP A B Q Q_T R T (T - 1) * A) *
        (covX⁻¹ + (bilinearObsMatrix C₀ C u)ᵀ * covZ⁻¹ *
          bilinearObsMatrix C₀ C u)⁻¹).trace := by rfl

/-- Control-independent additive constant $c_0(\hat{x}, \Sigma)$ in the stage-$(T-2)$ Bellman
expected cost-to-go decomposition. -/
noncomputable def bellmanTwoStepConst (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (T : ℕ) (xhat : n → ℝ) (covX : Matrix n n ℝ) : ℝ :=
  let K := lqgRiccatiK A B Q Q_T R T (T - 1)
  let P := lqgRiccatiP A B Q Q_T R T (T - 1)
  (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace +
    xhat ⬝ᵥ ((Aᵀ * K * A) *ᵥ xhat) +
    (K * (A * covX * Aᵀ + covW)).trace +
    ((Q_T + P) * covW).trace

/-- Definitional formula for `bellmanTwoStepConst`. -/
lemma bellmanTwoStepConst_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ)
    (T : ℕ) (xhat : n → ℝ) (covX : Matrix n n ℝ) :
    bellmanTwoStepConst A B Q Q_T R covW T xhat covX =
      (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace +
        xhat ⬝ᵥ ((Aᵀ * lqgRiccatiK A B Q Q_T R T (T - 1) * A) *ᵥ xhat) +
        (lqgRiccatiK A B Q Q_T R T (T - 1) * (A * covX * Aᵀ + covW)).trace +
        ((Q_T + lqgRiccatiP A B Q Q_T R T (T - 1)) * covW).trace := by rfl

/-- Stage-$(T-2)$ Bellman expected cost-to-go $J_{T-2}(\hat{x}, \Sigma, u)$ obtained by
substituting the optimal stage-$(T-1)$ value $J_{T-1}^\star$ into the two-stage dynamic
programming recursion (Eq. `(4.46)`). -/
noncomputable def bellmanTwoStepObj (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (T : ℕ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) : ℝ :=
  let K := lqgRiccatiK A B Q Q_T R T (T - 1)
  let covNext := bilinearKalmanCovStep A C₀ C covW covZ covX u
  (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace +
    u ⬝ᵥ (R *ᵥ u) +
    (K * ProbabilityTheory.secondMomentMatrix (A *ᵥ xhat + B *ᵥ u)
      (A * covX * Aᵀ + covW - covNext)).trace +
    (Q_T * covW).trace +
    ((K + lqgRiccatiP A B Q Q_T R T (T - 1)) * covNext).trace

/-- Definitional formula for `bellmanTwoStepObj`. -/
lemma bellmanTwoStepObj_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (T : ℕ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ T xhat covX u =
      (Q * ProbabilityTheory.secondMomentMatrix xhat covX).trace +
        u ⬝ᵥ (R *ᵥ u) +
        (lqgRiccatiK A B Q Q_T R T (T - 1) *
          ProbabilityTheory.secondMomentMatrix (A *ᵥ xhat + B *ᵥ u)
            (A * covX * Aᵀ + covW - bilinearKalmanCovStep A C₀ C covW covZ covX u)).trace +
        (Q_T * covW).trace +
        ((lqgRiccatiK A B Q Q_T R T (T - 1) + lqgRiccatiP A B Q Q_T R T (T - 1)) *
          bilinearKalmanCovStep A C₀ C covW covZ covX u).trace := by rfl

private lemma dotProduct_mulVec_add_symm {K : Matrix n n ℝ} (hK : K.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (K *ᵥ (x + y)) = x ⬝ᵥ (K *ᵥ x) + 2 * (x ⬝ᵥ (K *ᵥ y)) + y ⬝ᵥ (K *ᵥ y) := by
  have hxy : y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hK.eq, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hxy]; ring

private lemma mulVec_dotProduct_mulVec {k : Type*} [Fintype k]
    (A : Matrix k n ℝ) (K : Matrix k k ℝ) (x : n → ℝ) (y : k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ ((Aᵀ * K) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

/-- Stage-$(T-2)$ Bellman decomposition $J_{T-2}(\hat{x}, \Sigma, u) =
f_{\mathrm{LQG}}(u) + g(u) + c_0(\hat{x}, \Sigma)$ (Eq. `(3.3)` / `newfile.tex:1621-1624`). -/
theorem bellmanTwoStepObj_eq_add [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (covW : Matrix n n ℝ)
    {covZ : Matrix m m ℝ} {covX : Matrix n n ℝ}
    (hCovZ : covZ.PosDef) (hCovX : covX.PosDef) (T : ℕ) (xhat : n → ℝ) (u : p → ℝ) :
    bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ T xhat covX u =
      bellmanTwoStepLQGPart A B Q Q_T R T xhat u +
        bellmanTwoStepInfoPart A B C₀ C Q Q_T R covZ T covX u +
        bellmanTwoStepConst A B Q Q_T R covW T xhat covX := by
  set K := lqgRiccatiK A B Q Q_T R T (T - 1)
  set P := lqgRiccatiP A B Q Q_T R T (T - 1)
  set covNext := bilinearKalmanCovStep A C₀ C covW covZ covX u
  set M := (covX⁻¹ + (bilinearObsMatrix C₀ C u)ᵀ * covZ⁻¹ * bilinearObsMatrix C₀ C u)⁻¹
  have hKsymm : K.IsSymm := (posSemidef_lqgRiccatiK A B hCost T (T - 1)).isHermitian.isSymm
  have hBT : (Bᵀ * K * A)ᵀ = Aᵀ * K * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hKsymm.eq,
      ← Matrix.mul_assoc]
  have hquad :
      u ⬝ᵥ (R *ᵥ u) + (A *ᵥ xhat + B *ᵥ u) ⬝ᵥ (K *ᵥ (A *ᵥ xhat + B *ᵥ u)) =
        bellmanTwoStepLQGPart A B Q Q_T R T xhat u + xhat ⬝ᵥ ((Aᵀ * K * A) *ᵥ xhat) := by
    rw [dotProduct_mulVec_add_symm hKsymm, mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec,
      mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      bellmanTwoStepLQGPart_def, Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add]
    dsimp only [K] at hBT ⊢; rw [hBT]; ring
  have hPcov :
      (P * covNext).trace = bellmanTwoStepInfoPart A B C₀ C Q Q_T R covZ T covX u +
        (P * covW).trace := by
    have htr : (P * (A * M * Aᵀ)).trace = ((Aᵀ * P * A) * M).trace := by
      calc (P * (A * M * Aᵀ)).trace
          = ((P * A * M) * Aᵀ).trace := by congr 1; simp only [Matrix.mul_assoc]
        _ = (Aᵀ * (P * A * M)).trace := Matrix.trace_mul_comm _ _
        _ = ((Aᵀ * P * A) * M).trace := by congr 1; simp only [Matrix.mul_assoc]
    dsimp only [covNext]
    rw [bilinearKalmanCovStep_eq_woodbury A C₀ C covW hCovZ hCovX u, Matrix.mul_add,
      Matrix.trace_add, htr, bellmanTwoStepInfoPart_def]
  rw [bellmanTwoStepObj_def, bellmanTwoStepConst_def]
  dsimp only [covNext, K, P] at hquad hPcov ⊢
  simp only [ProbabilityTheory.trace_mul_secondMomentMatrix, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.add_mul, Matrix.trace_add]
  linarith

end TwoStageBellman

/-! ### Section 2: Scalar 1D reduction and non-optimality of affine policies (Theorem 1) -/

section ScalarReductionAndTheorem1

/-- Constant $1 \times 1$ real matrix with entry `x`. -/
noncomputable def finOneMat (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ x

/-- Definitional formula for `finOneMat`. -/
lemma finOneMat_def (x : ℝ) : finOneMat x = fun _ _ ↦ x := by rfl

/-- Entry `(i, j)` of the constant $1 \times 1$ matrix `finOneMat x`. -/
@[simp, grind =]
lemma finOneMat_apply (x : ℝ) (i j : Fin 1) : finOneMat x i j = x := by rfl

private lemma inv_finOneMat {x : ℝ} (hx : x ≠ 0) : (finOneMat x)⁻¹ = finOneMat x⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [finOneMat_apply, Matrix.mul_apply, inv_mul_cancel₀ hx]

/-- Scalar 1D stage-$(T-2)$ objective
$f_{T-2}(u) = \alpha u^2 + 2 \beta \hat{x} u + \frac{\gamma}{(C_0 + C_1 u)^2 + \kappa}$
(Eq. `(4.11)`). -/
noncomputable def scalarTwoStepObj (α β γ κ C₀ C₁ xhat u : ℝ) : ℝ :=
  α * u ^ 2 + 2 * β * xhat * u + γ / ((C₀ + C₁ * u) ^ 2 + κ)

/-- Definitional formula for `scalarTwoStepObj`. -/
lemma scalarTwoStepObj_def (α β γ κ C₀ C₁ xhat u : ℝ) :
    scalarTwoStepObj α β γ κ C₀ C₁ xhat u =
      α * u ^ 2 + 2 * β * xhat * u + γ / ((C₀ + C₁ * u) ^ 2 + κ) := by rfl

/-- Exact equivalence between the control-dependent part of `bellmanTwoStepObj` in dimension
$n = m = p = 1$ and `scalarTwoStepObj` (Eq. `(4.11)`). -/
theorem bellmanTwoStepObj_finOne_eq_scalarTwoStepObj (A B C₀ C₁ Q Q_T R covZ covX : ℝ)
    (hCovZ : 0 < covZ) (hCovX : 0 < covX) (T : ℕ) (xhat u : ℝ) :
    let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
    let QTM := finOneMat Q_T; let RM := finOneMat R
    let K := lqgRiccatiK AM BM QM QTM RM T (T - 1) 0 0
    let P := lqgRiccatiP AM BM QM QTM RM T (T - 1) 0 0
    bellmanTwoStepLQGPart AM BM QM QTM RM T (fun _ : Fin 1 ↦ xhat) (fun _ : Fin 1 ↦ u) +
      bellmanTwoStepInfoPart AM BM (finOneMat C₀) (fun _ : Fin 1 ↦ finOneMat C₁) QM QTM RM
        (finOneMat covZ) T (finOneMat covX) (fun _ : Fin 1 ↦ u) =
      scalarTwoStepObj (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P) (covZ * covX⁻¹)
        C₀ C₁ xhat u := by
  intro AM BM QM QTM RM K P
  have hobs :
      bilinearObsMatrix (finOneMat C₀) (fun _ : Fin 1 ↦ finOneMat C₁) (fun _ : Fin 1 ↦ u) =
        finOneMat (C₀ + C₁ * u) := by
    ext i j; fin_cases i; fin_cases j
    rw [bilinearObsMatrix_def]; simp [mul_comm]
  have hden_pos : 0 < covX⁻¹ + (C₀ + C₁ * u) * covZ⁻¹ * (C₀ + C₁ * u) := by
    have h1 : 0 < covX⁻¹ := inv_pos.mpr hCovX
    have h2 : 0 ≤ (C₀ + C₁ * u) ^ 2 * covZ⁻¹ := by positivity
    linarith [show (C₀ + C₁ * u) * covZ⁻¹ * (C₀ + C₁ * u) = (C₀ + C₁ * u) ^ 2 * covZ⁻¹ by ring]
  have hprec :
      (finOneMat covX)⁻¹ +
        (bilinearObsMatrix (finOneMat C₀) (fun _ : Fin 1 ↦ finOneMat C₁)
          (fun _ : Fin 1 ↦ u))ᵀ * (finOneMat covZ)⁻¹ *
          bilinearObsMatrix (finOneMat C₀) (fun _ : Fin 1 ↦ finOneMat C₁) (fun _ : Fin 1 ↦ u) =
        finOneMat (covX⁻¹ + (C₀ + C₁ * u) * covZ⁻¹ * (C₀ + C₁ * u)) := by
    rw [inv_finOneMat hCovX.ne', inv_finOneMat hCovZ.ne', hobs]
    ext i j; fin_cases i; fin_cases j
    simp [finOneMat_apply, Matrix.mul_apply]
  have hinfo :
      bellmanTwoStepInfoPart AM BM (finOneMat C₀) (fun _ : Fin 1 ↦ finOneMat C₁) QM QTM RM
        (finOneMat covZ) T (finOneMat covX) (fun _ : Fin 1 ↦ u) =
        (covZ * A ^ 2 * P) / ((C₀ + C₁ * u) ^ 2 + covZ * covX⁻¹) := by
    rw [bellmanTwoStepInfoPart_def, hprec, inv_finOneMat hden_pos.ne']
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, AM, finOneMat_apply]
    change A * P * A * (covX⁻¹ + (C₀ + C₁ * u) * covZ⁻¹ * (C₀ + C₁ * u))⁻¹ =
      covZ * A ^ 2 * P / ((C₀ + C₁ * u) ^ 2 + covZ * covX⁻¹)
    have hne1 : covX⁻¹ + (C₀ + C₁ * u) * covZ⁻¹ * (C₀ + C₁ * u) ≠ 0 := hden_pos.ne'
    have hne2 : (C₀ + C₁ * u) ^ 2 + covZ * covX⁻¹ ≠ 0 := by positivity
    field_simp [hne1, hne2, hCovZ.ne', hCovX.ne']; ring
  have hlqg :
      bellmanTwoStepLQGPart AM BM QM QTM RM T (fun _ : Fin 1 ↦ xhat) (fun _ : Fin 1 ↦ u) =
        (B ^ 2 * K + R) * u ^ 2 + 2 * (B * K * A) * xhat * u := by
    simp only [bellmanTwoStepLQGPart_def, Matrix.lqrControlHessian_def, dotProduct, Matrix.mulVec,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, AM, BM, RM, finOneMat_apply]
    change u * ((R + B * K * B) * u) + 2 * (xhat * (B * K * A * u)) =
      (B ^ 2 * K + R) * u ^ 2 + 2 * (B * K * A) * xhat * u
    ring
  rw [hlqg, hinfo, scalarTwoStepObj_def]

/-- First derivative of `scalarTwoStepObj α β γ κ C₀ C₁ xhat` with respect to $u$. -/
theorem hasDerivAt_scalarTwoStepObj (α β γ : ℝ) {κ : ℝ} (hκ : 0 < κ) (C₀ C₁ xhat u : ℝ) :
    HasDerivAt (scalarTwoStepObj α β γ κ C₀ C₁ xhat)
      (2 * α * u + 2 * β * xhat -
        2 * γ * C₁ * (C₀ + C₁ * u) / ((C₀ + C₁ * u) ^ 2 + κ) ^ 2) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ α * v ^ 2) (2 * α * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul α using 1; ring
  have h2 : HasDerivAt (fun v : ℝ ↦ 2 * β * xhat * v) (2 * β * xhat) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * β * xhat)
  have hlin : HasDerivAt (fun v : ℝ ↦ C₀ + C₁ * v) C₁ u := by
    simpa using ((hasDerivAt_id u).const_mul C₁).const_add C₀
  have hden : HasDerivAt (fun v : ℝ ↦ (C₀ + C₁ * v) ^ 2 + κ) (2 * (C₀ + C₁ * u) * C₁) u := by
    convert (hlin.pow 2).add_const κ using 1; ring
  have hne : (C₀ + C₁ * u) ^ 2 + κ ≠ 0 := by positivity
  have hfrac :
      HasDerivAt (fun v : ℝ ↦ γ / ((C₀ + C₁ * v) ^ 2 + κ))
        (-2 * γ * C₁ * (C₀ + C₁ * u) / ((C₀ + C₁ * u) ^ 2 + κ) ^ 2) u := by
    convert (hasDerivAt_const u γ).div hden hne using 1; ring
  have hsum :
      (fun v : ℝ ↦ α * v ^ 2 + 2 * β * xhat * v + γ / ((C₀ + C₁ * v) ^ 2 + κ)) =
        scalarTwoStepObj α β γ κ C₀ C₁ xhat := rfl
  rw [← hsum]
  convert (h1.add h2).add hfrac using 1; ring

/-- Left-hand side of the 5th-order stationary polynomial equation in $\bar{u} = C_0 + C_1 u$
(Eq. `(4.15)`). -/
def scalarStationaryPoly (α β γ κ C₀ C₁ xhat ubar : ℝ) : ℝ :=
  α * ubar ^ 5 + (C₁ * β * xhat - C₀ * α) * ubar ^ 4 + 2 * κ * α * ubar ^ 3 +
    2 * κ * (C₁ * β * xhat - C₀ * α) * ubar ^ 2 + (α * κ ^ 2 - γ * C₁ ^ 2) * ubar +
    κ ^ 2 * (C₁ * β * xhat - C₀ * α)

/-- Definitional formula for `scalarStationaryPoly`. -/
lemma scalarStationaryPoly_def (α β γ κ C₀ C₁ xhat ubar : ℝ) :
    scalarStationaryPoly α β γ κ C₀ C₁ xhat ubar =
      α * ubar ^ 5 + (C₁ * β * xhat - C₀ * α) * ubar ^ 4 + 2 * κ * α * ubar ^ 3 +
        2 * κ * (C₁ * β * xhat - C₀ * α) * ubar ^ 2 + (α * κ ^ 2 - γ * C₁ ^ 2) * ubar +
        κ ^ 2 * (C₁ * β * xhat - C₀ * α) := by rfl

/-- Equivalence between $f'_{T-2}(u) = 0$ and the 5th-order polynomial equation in
$\bar{u} = C_0 + C_1 u$ (Eq. `(4.15)`). -/
theorem hasDerivAt_scalarTwoStepObj_eq_zero_iff (α β γ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (C₀ xhat u : ℝ) :
    2 * α * u + 2 * β * xhat - 2 * γ * C₁ * (C₀ + C₁ * u) / ((C₀ + C₁ * u) ^ 2 + κ) ^ 2 = 0 ↔
      scalarStationaryPoly α β γ κ C₀ C₁ xhat (C₀ + C₁ * u) = 0 := by
  set ubar := C₀ + C₁ * u
  have hden : (ubar ^ 2 + κ) ^ 2 ≠ 0 := by positivity
  have hrel :
      C₁ * ((2 * α * u + 2 * β * xhat) * (ubar ^ 2 + κ) ^ 2 - 2 * γ * C₁ * ubar) =
        2 * scalarStationaryPoly α β γ κ C₀ C₁ xhat ubar := by
    dsimp only [ubar]; rw [scalarStationaryPoly_def]; ring
  constructor
  · intro h
    have hmul : (2 * α * u + 2 * β * xhat) * (ubar ^ 2 + κ) ^ 2 - 2 * γ * C₁ * ubar = 0 := by
      have h' := congrArg (· * (ubar ^ 2 + κ) ^ 2) h
      simp only [zero_mul, sub_mul, div_mul_cancel₀ _ hden] at h'; exact h'
    linarith [show 2 * scalarStationaryPoly α β γ κ C₀ C₁ xhat ubar = 0 by
      rw [← hrel, hmul, mul_zero]]
  · intro h
    have hmul : (2 * α * u + 2 * β * xhat) * (ubar ^ 2 + κ) ^ 2 - 2 * γ * C₁ * ubar = 0 :=
      (mul_eq_zero.mp (by rw [hrel, h, mul_zero])).resolve_left hC₁
    rw [sub_eq_zero] at hmul ⊢
    exact ((div_eq_iff hden).mpr hmul.symm).symm

private def affinePolyCoeff5 (α β C₁ Lbar : ℝ) : ℝ :=
  α * Lbar ^ 5 + C₁ * β * Lbar ^ 4

private def affinePolyCoeff4 (α β C₀ C₁ Lbar dbar : ℝ) : ℝ :=
  5 * α * dbar * Lbar ^ 4 - C₀ * α * Lbar ^ 4 + 4 * C₁ * β * dbar * Lbar ^ 3

private def affinePolyCoeff1 (α β γ κ C₀ C₁ Lbar dbar : ℝ) : ℝ :=
  5 * α * Lbar * dbar ^ 4 + C₁ * β * dbar ^ 4 - 4 * C₀ * α * Lbar * dbar ^ 3 +
    6 * κ * α * Lbar * dbar ^ 2 + 2 * κ * C₁ * β * dbar ^ 2 - 4 * κ * C₀ * α * Lbar * dbar +
    (α * κ ^ 2 - γ * C₁ ^ 2) * Lbar + κ ^ 2 * C₁ * β

private lemma scalarStationaryPoly_affine_expand (α β γ κ C₀ C₁ Lbar dbar xhat : ℝ) :
    scalarStationaryPoly α β γ κ C₀ C₁ xhat (Lbar * xhat + dbar) =
      affinePolyCoeff5 α β C₁ Lbar * xhat ^ 5 +
        affinePolyCoeff4 α β C₀ C₁ Lbar dbar * xhat ^ 4 +
        (10 * α * dbar ^ 2 * Lbar ^ 3 - 4 * C₀ * α * dbar * Lbar ^ 3 +
          6 * C₁ * β * dbar ^ 2 * Lbar ^ 2 + 2 * κ * α * Lbar ^ 3 +
          2 * κ * C₁ * β * Lbar ^ 2) * xhat ^ 3 +
        (10 * α * dbar ^ 3 * Lbar ^ 2 - 6 * C₀ * α * dbar ^ 2 * Lbar ^ 2 +
          4 * C₁ * β * dbar ^ 3 * Lbar + 6 * κ * α * dbar * Lbar ^ 2 -
          2 * κ * C₀ * α * Lbar ^ 2 + 4 * κ * C₁ * β * dbar * Lbar) * xhat ^ 2 +
        affinePolyCoeff1 α β γ κ C₀ C₁ Lbar dbar * xhat +
        (α * dbar ^ 5 - α * C₀ * dbar ^ 4 + 2 * κ * α * dbar ^ 3 -
          2 * κ * α * C₀ * dbar ^ 2 + κ ^ 2 * α * dbar - κ ^ 2 * α * C₀ - C₁ ^ 2 * dbar * γ) := by
  dsimp only [scalarStationaryPoly, affinePolyCoeff5, affinePolyCoeff4, affinePolyCoeff1]; ring

/-- Polynomial-coefficient contradiction for Theorem 1 (Eqs. `(4.17)`–`(4.26)`): when $\alpha > 0$,
$\beta \neq 0$, $\gamma > 0$, $\kappa > 0$, and $C_1 \neq 0$, no affine law
$\bar{u}(\hat{x}) = \bar{L}\hat{x} + \bar{d}$ satisfies Eq. `(4.15)` for all
$\hat{x} \in \mathbb{R}$. -/
theorem affine_policy_stationary_poly_contradiction {α β γ κ C₀ C₁ : ℝ}
    (hα : 0 < α) (hβ : β ≠ 0) (hγ : 0 < γ) (hκ : 0 < κ) (hC₁ : C₁ ≠ 0)
    (Lbar dbar : ℝ) :
    ¬ ∀ xhat : ℝ, scalarStationaryPoly α β γ κ C₀ C₁ xhat (Lbar * xhat + dbar) = 0 := by
  intro hall
  have hev (x : ℝ) := hall x
  simp_rw [scalarStationaryPoly_affine_expand] at hev
  have h0 := hev 0; have h1 := hev 1; have hm1 := hev (-1)
  have h2 := hev 2; have hm2 := hev (-2); have h3 := hev 3
  ring_nf at h0 h1 hm1 h2 hm2 h3
  have hc5 : affinePolyCoeff5 α β C₁ Lbar = 0 := by linarith
  have hc4 : affinePolyCoeff4 α β C₀ C₁ Lbar dbar = 0 := by linarith
  have hc1 : affinePolyCoeff1 α β γ κ C₀ C₁ Lbar dbar = 0 := by linarith
  by_cases hL0 : Lbar = 0
  · subst hL0
    have hlin : C₁ * β * (dbar ^ 2 + κ) ^ 2 = 0 := by
      rwa [show affinePolyCoeff1 α β γ κ C₀ C₁ 0 dbar = C₁ * β * (dbar ^ 2 + κ) ^ 2 by
        dsimp only [affinePolyCoeff1]; ring] at hc1
    exact mul_ne_zero (mul_ne_zero hC₁ hβ) (by positivity) hlin
  · have hLbar : Lbar = -(C₁ * β) / α := by
      have hfac : Lbar ^ 4 * (α * Lbar + C₁ * β) = 0 := by
        rwa [show affinePolyCoeff5 α β C₁ Lbar = Lbar ^ 4 * (α * Lbar + C₁ * β) by
          dsimp only [affinePolyCoeff5]; ring] at hc5
      have hsum : α * Lbar + C₁ * β = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 4 hL0)
      exact eq_div_of_mul_eq hα.ne' (by linarith)
    have hdbar : dbar = C₀ := by
      have hid :
          affinePolyCoeff4 α β C₀ C₁ Lbar dbar =
            Lbar ^ 3 * (C₁ * β * (C₀ - dbar)) +
              (5 * dbar - C₀) * Lbar ^ 3 * (α * Lbar + C₁ * β) := by
        dsimp only [affinePolyCoeff4]; ring
      have hsum : α * Lbar + C₁ * β = 0 := by rw [hLbar, mul_div_cancel₀ _ hα.ne']; ring
      rw [hid, hsum, mul_zero, add_zero] at hc4
      have hdiff : C₀ - dbar = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hc4).resolve_left (pow_ne_zero 3 hL0))).resolve_left
          (mul_ne_zero hC₁ hβ)
      linarith
    have hc1_val : γ * C₁ ^ 3 * β / α = 0 := by
      rwa [show affinePolyCoeff1 α β γ κ C₀ C₁ Lbar dbar = γ * C₁ ^ 3 * β / α by
        rw [hdbar, hLbar]; dsimp only [affinePolyCoeff1]; field_simp [hα.ne']; ring] at hc1
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hγ.ne' (pow_ne_zero 3 hC₁)) hβ) hα.ne' hc1_val

/-- Theorem 1 (scalar stationary form): no affine control law $u(\hat{x}) = L \hat{x} + d$
globally minimizes $f_{T-2}(u)$ across $\hat{x} \in \mathbb{R}$. -/
theorem exists_no_affine_minimizer_scalarTwoStepObj {α β γ κ C₀ C₁ : ℝ}
    (hα : 0 < α) (hβ : β ≠ 0) (hγ : 0 < γ) (hκ : 0 < κ) (hC₁ : C₁ ≠ 0) :
    ¬ ∃ L d : ℝ, ∀ xhat u : ℝ,
      scalarTwoStepObj α β γ κ C₀ C₁ xhat (L * xhat + d) ≤
        scalarTwoStepObj α β γ κ C₀ C₁ xhat u := by
  rintro ⟨L, d, hmin⟩
  refine affine_policy_stationary_poly_contradiction (C₀ := C₀) hα hβ hγ hκ hC₁
    (C₁ * L) (C₀ + C₁ * d) fun xhat ↦ ?_
  have hloc : IsLocalMin (scalarTwoStepObj α β γ κ C₀ C₁ xhat) (L * xhat + d) :=
    Filter.Eventually.of_forall fun u ↦ hmin xhat u
  have hderiv := hloc.hasDerivAt_eq_zero
    (hasDerivAt_scalarTwoStepObj α β γ hκ C₀ C₁ xhat (L * xhat + d))
  rw [← show C₀ + C₁ * (L * xhat + d) = C₁ * L * xhat + (C₀ + C₁ * d) by ring]
  exact (hasDerivAt_scalarTwoStepObj_eq_zero_iff α β γ hκ hC₁ C₀ xhat (L * xhat + d)).mp hderiv

/-- Positive definiteness of the $1 \times 1$ constant matrix `finOneMat c` for $c > 0$. -/
theorem posDef_finOneMat {c : ℝ} (hc : 0 < c) : (finOneMat c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
    fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, finOneMat_apply]
  rw [← mul_assoc, mul_comm (v 0) c, mul_assoc]
  exact mul_pos hc (mul_self_pos.mpr hv0)

/-- Concrete witness for Theorem 1 (`newfile.tex:1337-1339`): on a well-posed scalar
$\mathrm{LDS\text{-}BO}$ with $T = 2$ ($A = B = Q = Q_T = R = \Sigma_0 = \Sigma_w = C_1 = 1$,
$C_0 = 0$, $\Sigma_z = 1/10$), every affine policy $u_0(\hat{x}_0) = L \hat{x}_0 + d$ is strictly
sub-optimal for the stage-$0$ Bellman cost-to-go. -/
theorem separation_principle_suboptimal (L d : ℝ) :
    let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
    let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
    ∃ xhat₀ u₀ : ℝ,
      bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM 2 (fun _ ↦ xhat₀) cov₀M (fun _ ↦ u₀) <
        bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM 2 (fun _ ↦ xhat₀) cov₀M
          (fun _ ↦ L * xhat₀ + d) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M
  have hpos1 : (finOneMat 1).PosDef := posDef_finOneMat zero_lt_one
  have hCost : IsWellPosedCostMatrices QM QTM RM :=
    isWellPosedCostMatrices_iff.mpr ⟨hpos1, hpos1, hpos1⟩
  have hCovZ : covZM.PosDef := posDef_finOneMat (by norm_num)
  have hS : Matrix.lqrControlHessian BM RM QTM = finOneMat 2 := by
    ext i j; fin_cases i; fin_cases j
    simp [BM, RM, QTM, finOneMat_apply, Matrix.mul_apply]; norm_num
  set K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
  set P := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
  have hK_val : K = 3 / 2 := by
    have hK1 : lqgRiccatiK AM BM QM QTM RM 2 1 = Matrix.riccatiStep AM BM QM RM QTM := by
      rw [lqgRiccatiK_of_lt AM BM QM QTM RM (by omega : 1 < 2), lqgRiccatiK_self]
    dsimp only [K]; rw [hK1, Matrix.riccatiStep_def, hS, inv_finOneMat (by norm_num)]
    simp [AM, BM, QM, QTM, finOneMat_apply, Matrix.mul_apply]; norm_num
  have hP_val : P = 1 / 2 := by
    dsimp only [P]; rw [lqgRiccatiP_def, lqgRiccatiK_self, hS, inv_finOneMat (by norm_num)]
    simp [AM, BM, QTM, finOneMat_apply, Matrix.mul_apply]
  have hno := exists_no_affine_minimizer_scalarTwoStepObj
    (α := 1 ^ 2 * K + 1) (β := 1 * K * 1) (γ := (1 / 10 : ℝ) * 1 ^ 2 * P)
    (κ := (1 / 10 : ℝ) * (1 : ℝ)⁻¹) (C₀ := 0) (C₁ := 1)
    (by rw [hK_val]; norm_num) (by rw [hK_val]; norm_num) (by rw [hP_val]; norm_num)
    (by norm_num) one_ne_zero
  push Not at hno
  obtain ⟨xhat₀, u₀, hu₀⟩ := hno L d
  refine ⟨xhat₀, u₀, ?_⟩
  rw [bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM hCovZ hpos1 2
      (fun _ ↦ xhat₀) (fun _ ↦ u₀),
    bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM hCovZ hpos1 2
      (fun _ ↦ xhat₀) (fun _ ↦ L * xhat₀ + d)]
  have hred₀ := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj 1 1 0 1 1 1 1 (1 / 10) 1
    (by norm_num) zero_lt_one 2 xhat₀ u₀
  have hredL := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj 1 1 0 1 1 1 1 (1 / 10) 1
    (by norm_num) zero_lt_one 2 xhat₀ (L * xhat₀ + d)
  dsimp only at hred₀ hredL; linarith

end ScalarReductionAndTheorem1

/-! ### Section 3: Analytical nonlinear optimal controller for $T = 2$ (Theorem 2) -/

section NonlinearSpecialCaseTheorem2

/-- Closed-form $1 \times 1$ Riccati matrices $P_1, K_1$ and optimal stage-$1$ input
$u_1^\star = u_1^{\mathrm{LQG}}$ for $T = 2$ (Theorem 2, Eq. `(3.5)`). -/
theorem scalar_twoStep_riccati_and_stage1 (A B Q Q_T R xhat₁ : ℝ)
    (hden : B ^ 2 * Q_T + R ≠ 0) :
    let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
    let QTM := finOneMat Q_T; let RM := finOneMat R
    lqgRiccatiP AM BM QM QTM RM 2 1 0 0 = A ^ 2 * B ^ 2 * Q_T ^ 2 / (B ^ 2 * Q_T + R) ∧
      lqgRiccatiK AM BM QM QTM RM 2 1 0 0 = A ^ 2 * R * Q_T / (B ^ 2 * Q_T + R) + Q ∧
      lqgPolicyInput AM BM QM QTM RM 2 1 (fun _ : Fin 1 ↦ xhat₁) 0 =
        -(A * Q_T * B / (B ^ 2 * Q_T + R)) * xhat₁ := by
  intro AM BM QM QTM RM
  have hden' : Q_T * B ^ 2 + R ≠ 0 := by rwa [mul_comm Q_T (B ^ 2)]
  have hS : Matrix.lqrControlHessian BM RM QTM = finOneMat (B ^ 2 * Q_T + R) := by
    ext i j; fin_cases i; fin_cases j
    simp [BM, RM, QTM, finOneMat_apply, Matrix.mul_apply]; ring
  have hK1 : lqgRiccatiK AM BM QM QTM RM 2 1 = Matrix.riccatiStep AM BM QM RM QTM := by
    rw [lqgRiccatiK_of_lt AM BM QM QTM RM (by omega : 1 < 2), lqgRiccatiK_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [lqgRiccatiP_def, lqgRiccatiK_self, hS, inv_finOneMat hden]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.transpose_apply, AM, BM, QTM, finOneMat_apply]; field_simp [hden]
  · rw [hK1, Matrix.riccatiStep_def, hS, inv_finOneMat hden]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply, AM, BM, QM, QTM,
      finOneMat_apply]; field_simp [hden, hden']; ring
  · rw [lqgPolicyInput_def, lqgGain_def, lqgRiccatiK_self, Matrix.lqrGain_def, hS,
      inv_finOneMat hden]
    simp only [Matrix.neg_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply, AM, BM, QTM,
      finOneMat_apply]; field_simp [hden]

/-- Second derivative of `scalarTwoStepObj α β γ κ C₀ C₁ xhat` with respect to $u$. -/
theorem hasDerivAt_deriv_scalarTwoStepObj (α β γ : ℝ) {κ : ℝ} (hκ : 0 < κ) (C₀ C₁ xhat u : ℝ) :
    HasDerivAt (deriv (scalarTwoStepObj α β γ κ C₀ C₁ xhat))
      (2 * α + 2 * γ * C₁ ^ 2 * (3 * (C₀ + C₁ * u) ^ 2 - κ) / ((C₀ + C₁ * u) ^ 2 + κ) ^ 3) u := by
  have hfn :
      deriv (scalarTwoStepObj α β γ κ C₀ C₁ xhat) =
        fun v : ℝ ↦ 2 * α * v + 2 * β * xhat -
          2 * γ * C₁ * (C₀ + C₁ * v) / ((C₀ + C₁ * v) ^ 2 + κ) ^ 2 := by
    funext v; exact (hasDerivAt_scalarTwoStepObj α β γ hκ C₀ C₁ xhat v).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 * α * v + 2 * β * xhat) (2 * α) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * α)).add_const (2 * β * xhat)
  have hlin : HasDerivAt (fun v : ℝ ↦ C₀ + C₁ * v) C₁ u := by
    simpa using ((hasDerivAt_id u).const_mul C₁).const_add C₀
  have hnum : HasDerivAt (fun v : ℝ ↦ 2 * γ * C₁ * (C₀ + C₁ * v)) (2 * γ * C₁ ^ 2) u := by
    convert hlin.const_mul (2 * γ * C₁) using 1; ring
  have hden :
      HasDerivAt (fun v : ℝ ↦ ((C₀ + C₁ * v) ^ 2 + κ) ^ 2)
        (4 * (C₀ + C₁ * u) * C₁ * ((C₀ + C₁ * u) ^ 2 + κ)) u := by
    have hq : HasDerivAt (fun v : ℝ ↦ (C₀ + C₁ * v) ^ 2 + κ) (2 * (C₀ + C₁ * u) * C₁) u := by
      convert (hlin.pow 2).add_const κ using 1; ring
    convert hq.pow 2 using 1; ring
  have hden_ne : ((C₀ + C₁ * u) ^ 2 + κ) ^ 2 ≠ 0 := by positivity
  have hbase_ne : (C₀ + C₁ * u) ^ 2 + κ ≠ 0 := by positivity
  convert h1.sub (hnum.div hden hden_ne) using 1
  field_simp [hden_ne, hbase_ne]; ring

/-- Theorem 2(a): when $C_0 = -u_0^{\mathrm{LQG}} C_1 = \frac{\beta \hat{x}_0}{\alpha} C_1$ and
$\alpha \kappa^2 < \gamma C_1^2$, $u_0^{\mathrm{LQG}} = -\frac{\beta \hat{x}_0}{\alpha}$ is a
stationary point with strictly negative second derivative $f_0''(u_0^{\mathrm{LQG}}) =
2(\alpha \kappa^2 - \gamma C_1^2)/\kappa^2 < 0$, and therefore a strict local maximizer of
$f_0(u)$. -/
theorem scalarTwoStepObj_lqg_strict_local_max {α β γ κ C₀ C₁ xhat₀ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hC₁ : C₁ ≠ 0)
    (hC₀ : C₀ = (β * xhat₀ / α) * C₁) (hreg : α * κ ^ 2 < γ * C₁ ^ 2) :
    let uLQG := -(β * xhat₀ / α)
    HasDerivAt (scalarTwoStepObj α β γ κ C₀ C₁ xhat₀) 0 uLQG ∧
      HasDerivAt (deriv (scalarTwoStepObj α β γ κ C₀ C₁ xhat₀))
        (2 * (α * κ ^ 2 - γ * C₁ ^ 2) / κ ^ 2) uLQG ∧
      2 * (α * κ ^ 2 - γ * C₁ ^ 2) / κ ^ 2 < 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < |u - uLQG| → |u - uLQG| < δ →
        scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ u < scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ uLQG := by
  intro uLQG
  have hubar0 : C₀ + C₁ * uLQG = 0 := by
    dsimp only [uLQG]; rw [hC₀]; field_simp [hα.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_scalarTwoStepObj α β γ hκ C₀ C₁ xhat₀ uLQG using 1
    rw [hubar0]; dsimp only [uLQG]; field_simp [hα.ne']; ring
  · convert hasDerivAt_deriv_scalarTwoStepObj α β γ hκ C₀ C₁ xhat₀ uLQG using 1
    rw [hubar0]; field_simp [hκ.ne']; ring
  · exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hκ)
  · have hnum_pos : 0 < γ * C₁ ^ 2 - α * κ ^ 2 := by linarith
    have hden_pos : 0 < α * κ * C₁ ^ 2 := by positivity
    set δ := Real.sqrt ((γ * C₁ ^ 2 - α * κ ^ 2) / (α * κ * C₁ ^ 2))
    refine ⟨δ, Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos), fun u hne hlt ↦ ?_⟩
    have hsq_pos : 0 < (u - uLQG) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hne)
    have hsq_lt : (u - uLQG) ^ 2 < (γ * C₁ ^ 2 - α * κ ^ 2) / (α * κ * C₁ ^ 2) := by
      simpa only [← sq, sq_abs, δ, Real.sq_sqrt (div_nonneg hnum_pos.le hden_pos.le)] using
        mul_self_lt_mul_self (abs_nonneg _) hlt
    have hfac_neg : α * κ * C₁ ^ 2 * (u - uLQG) ^ 2 - (γ * C₁ ^ 2 - α * κ ^ 2) < 0 := by
      linarith [(lt_div_iff₀' hden_pos).mp hsq_lt]
    have hubar_u : C₀ + C₁ * u = C₁ * (u - uLQG) := by
      dsimp only [uLQG]; rw [hC₀]; field_simp [hα.ne']; ring
    have hdiff :
        scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ u - scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ uLQG =
          (u - uLQG) ^ 2 * (α * κ * C₁ ^ 2 * (u - uLQG) ^ 2 - (γ * C₁ ^ 2 - α * κ ^ 2)) /
            (κ * ((C₀ + C₁ * u) ^ 2 + κ)) := by
      rw [scalarTwoStepObj_def, scalarTwoStepObj_def, hubar0, hubar_u]
      have hpos1 : (C₁ * (u - uLQG)) ^ 2 + κ ≠ 0 := by positivity
      dsimp only [uLQG]; field_simp [hα.ne', hκ.ne', hpos1]; ring
    have hdenom_pos : 0 < κ * ((C₀ + C₁ * u) ^ 2 + κ) := by positivity
    rw [← sub_lt_zero, hdiff]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsq_pos hfac_neg) hdenom_pos

/-- Positive-branch analytical nonlinear optimal control $u_{0,+}^\star =
-\frac{\beta \hat{x}_0}{\alpha} + \frac{1}{C_1}\sqrt{-\kappa + |C_1| \sqrt{\gamma / \alpha}}$
(Theorem 2(b), generalized from $C_1 > 0$ to all $C_1 \neq 0$). -/
noncomputable def scalarNonlinearOptPlus (α β γ κ C₁ xhat₀ : ℝ) : ℝ :=
  -(β * xhat₀ / α) + (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α))

/-- Definitional formula for `scalarNonlinearOptPlus`. -/
lemma scalarNonlinearOptPlus_def (α β γ κ C₁ xhat₀ : ℝ) :
    scalarNonlinearOptPlus α β γ κ C₁ xhat₀ =
      -(β * xhat₀ / α) + (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α)) := by rfl

/-- Negative-branch analytical nonlinear optimal control $u_{0,-}^\star =
-\frac{\beta \hat{x}_0}{\alpha} - \frac{1}{C_1}\sqrt{-\kappa + |C_1| \sqrt{\gamma / \alpha}}$
(Theorem 2(b), generalized from $C_1 > 0$ to all $C_1 \neq 0$). -/
noncomputable def scalarNonlinearOptMinus (α β γ κ C₁ xhat₀ : ℝ) : ℝ :=
  -(β * xhat₀ / α) - (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α))

/-- Definitional formula for `scalarNonlinearOptMinus`. -/
lemma scalarNonlinearOptMinus_def (α β γ κ C₁ xhat₀ : ℝ) :
    scalarNonlinearOptMinus α β γ κ C₁ xhat₀ =
      -(β * xhat₀ / α) - (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α)) := by rfl

/-- Equivalence of `scalarNonlinearOptPlus` and `scalarNonlinearOptMinus` with the paper's
literal $C_0$-factored representation (Eq. `(3.4)`) when $C_0 = \frac{\beta \hat{x}_0}{\alpha} C_1$,
$C_1 > 0$, and $\alpha, \beta, \hat{x}_0 \neq 0$ (since Eq. `(3.4)` omits $|C_1|$ and divides by
$C_0$, $\beta$, and $\hat{x}_0$). -/
theorem scalarNonlinearOpt_eq_factored {α β γ κ C₀ C₁ xhat₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hxhat₀ : xhat₀ ≠ 0) (hC₁ : 0 < C₁)
    (hC₀ : C₀ = (β * xhat₀ / α) * C₁) :
    scalarNonlinearOptPlus α β γ κ C₁ xhat₀ =
      -(β * xhat₀ / α) *
        (1 - (1 / C₀) * Real.sqrt (-κ + (α * C₀ / (β * xhat₀)) * Real.sqrt (γ / α))) ∧
    scalarNonlinearOptMinus α β γ κ C₁ xhat₀ =
      -(β * xhat₀ / α) *
        (1 + (1 / C₀) * Real.sqrt (-κ + (α * C₀ / (β * xhat₀)) * Real.sqrt (γ / α))) := by
  have hinner : α * C₀ / (β * xhat₀) = C₁ := by
    rw [hC₀]; field_simp [hα, hβ, hxhat₀]
  rw [scalarNonlinearOptPlus_def, scalarNonlinearOptMinus_def, abs_of_pos hC₁, hinner, hC₀]
  constructor <;> · field_simp [hα, hβ, hxhat₀, hC₁.ne']; ring

/-- Exact sum-of-squares global optimality identity for `scalarTwoStepObj` around the nonlinear
optimal inputs $u_{0,\pm}^\star$ in the regime $\alpha \kappa^2 < \gamma C_1^2$ with
$C_1 \neq 0$. -/
theorem scalarTwoStepObj_eq_add_sq {α β γ κ C₀ C₁ xhat₀ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hC₁ : C₁ ≠ 0)
    (hC₀ : C₀ = (β * xhat₀ / α) * C₁) (hreg : α * κ ^ 2 < γ * C₁ ^ 2) (u : ℝ) :
    let uplus := scalarNonlinearOptPlus α β γ κ C₁ xhat₀
    let uminus := scalarNonlinearOptMinus α β γ κ C₁ xhat₀
    scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ u =
      scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ uplus +
        α * C₁ ^ 2 / ((C₀ + C₁ * u) ^ 2 + κ) * (u - uplus) ^ 2 * (u - uminus) ^ 2 := by
  intro uplus uminus
  have hγ : 0 < γ := pos_of_mul_pos_left (lt_trans (by positivity) hreg) (by positivity)
  have hγα : 0 ≤ γ / α := div_nonneg hγ.le hα.le
  set r := |C₁| * Real.sqrt (γ / α)
  have hr_pos : 0 < r := mul_pos (abs_pos.mpr hC₁) (Real.sqrt_pos.mpr (div_pos hγ hα))
  have hr_sq : r ^ 2 = C₁ ^ 2 * γ / α := by
    dsimp only [r]; rw [mul_pow, sq_abs, Real.sq_sqrt hγα]; ring
  have hκ_lt_r : κ < r :=
    lt_of_pow_lt_pow_left₀ 2 hr_pos.le (by rw [hr_sq, lt_div_iff₀ hα]; nlinarith)
  set ustar := Real.sqrt (-κ + r)
  have hustar_sq : ustar ^ 2 = -κ + r := Real.sq_sqrt (by linarith)
  have hplus_lin : C₀ + C₁ * uplus = ustar := by
    dsimp only [uplus, ustar, r]; rw [scalarNonlinearOptPlus_def, hC₀]
    field_simp [hα.ne', hC₁]; ring
  have hminus_lin : C₀ + C₁ * uminus = -ustar := by
    dsimp only [uminus, ustar, r]; rw [scalarNonlinearOptMinus_def, hC₀]
    field_simp [hα.ne', hC₁]; ring
  have hden_pos : (C₀ + C₁ * u) ^ 2 + κ ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hr_pos.ne'
  rw [scalarTwoStepObj_def, scalarTwoStepObj_def, hplus_lin]
  have hquad_u :
      α * u ^ 2 + 2 * β * xhat₀ * u = α / C₁ ^ 2 * (C₀ + C₁ * u) ^ 2 - β ^ 2 * xhat₀ ^ 2 / α := by
    rw [hC₀]; field_simp [hα.ne', hC₁]; ring
  have hquad_opt :
      α * uplus ^ 2 + 2 * β * xhat₀ * uplus = α / C₁ ^ 2 * ustar ^ 2 - β ^ 2 * xhat₀ ^ 2 / α := by
    dsimp only [uplus, ustar, r]; rw [scalarNonlinearOptPlus_def]
    field_simp [hα.ne', hC₁]; ring
  have hprod :
      C₁ ^ 2 * (u - uplus) ^ 2 * (u - uminus) ^ 2 =
        1 / C₁ ^ 2 * ((C₀ + C₁ * u) ^ 2 - ustar ^ 2) ^ 2 := by
    have h1 : C₁ ^ 2 * (u - uplus) ^ 2 * (u - uminus) ^ 2 =
        1 / C₁ ^ 2 * ((C₁ * (u - uplus)) * (C₁ * (u - uminus))) ^ 2 := by field_simp [hC₁]
    rw [h1, show C₁ * (u - uplus) = (C₀ + C₁ * u) - ustar by linarith [hplus_lin],
      show C₁ * (u - uminus) = (C₀ + C₁ * u) + ustar by linarith [hminus_lin]]
    ring
  have hγ_eq : γ = α * r ^ 2 / C₁ ^ 2 := by rw [hr_sq]; field_simp [hα.ne', hC₁]
  have hfac :
      α * C₁ ^ 2 / ((C₀ + C₁ * u) ^ 2 + κ) * (u - uplus) ^ 2 * (u - uminus) ^ 2 =
        α / ((C₀ + C₁ * u) ^ 2 + κ) * (1 / C₁ ^ 2 * ((C₀ + C₁ * u) ^ 2 - ustar ^ 2) ^ 2) := by
    rw [← hprod]; ring
  rw [hquad_u, hquad_opt, hfac, hustar_sq, hγ_eq]
  field_simp [hα.ne', hC₁, hden_pos, hr_ne]; ring

/-- Theorem 2(b): in the regime $\alpha \kappa^2 < \gamma C_1^2$ with $C_1 \neq 0$, the two
nonlinear control inputs $u_{0,+}^\star \neq u_{0,-}^\star$ are distinct and form the exact global
minimizers of $f_0(u)$ over all $u \in \mathbb{R}$. -/
theorem scalarTwoStepObj_nonlinear_minimizers {α β γ κ C₀ C₁ xhat₀ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hC₁ : C₁ ≠ 0)
    (hC₀ : C₀ = (β * xhat₀ / α) * C₁) (hreg : α * κ ^ 2 < γ * C₁ ^ 2) :
    let uplus := scalarNonlinearOptPlus α β γ κ C₁ xhat₀
    let uminus := scalarNonlinearOptMinus α β γ κ C₁ xhat₀
    uplus ≠ uminus ∧
      (∀ u : ℝ,
        scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ uplus ≤ scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ u) ∧
      (∀ u : ℝ,
        scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ u = scalarTwoStepObj α β γ κ C₀ C₁ xhat₀ uplus ↔
          u = uplus ∨ u = uminus) := by
  intro uplus uminus
  have hγ : 0 < γ := pos_of_mul_pos_left (lt_trans (by positivity) hreg) (by positivity)
  have hγα : 0 ≤ γ / α := div_nonneg hγ.le hα.le
  have hrad_pos : 0 < -κ + |C₁| * Real.sqrt (γ / α) := by
    have hmul : κ ^ 2 * α < C₁ ^ 2 * γ := by nlinarith
    have hsq : κ ^ 2 < (|C₁| * Real.sqrt (γ / α)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hγα, ← mul_div_assoc]; exact (lt_div_iff₀ hα).mpr hmul
    have hpos : 0 < |C₁| * Real.sqrt (γ / α) :=
      mul_pos (abs_pos.mpr hC₁) (Real.sqrt_pos.mpr (div_pos hγ hα))
    linarith [lt_of_pow_lt_pow_left₀ 2 hpos.le hsq]
  have hne : uplus ≠ uminus := by
    intro heq
    have hdiff : uplus - uminus = 2 * (1 / C₁) * Real.sqrt (-κ + |C₁| * Real.sqrt (γ / α)) := by
      dsimp only [uplus, uminus]
      rw [scalarNonlinearOptPlus_def, scalarNonlinearOptMinus_def]; ring
    rw [heq, sub_self] at hdiff
    exact mul_ne_zero (mul_ne_zero (by norm_num) (one_div_ne_zero hC₁))
      (Real.sqrt_pos.mpr hrad_pos).ne' hdiff.symm
  refine ⟨hne, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [scalarTwoStepObj_eq_add_sq hα hκ hC₁ hC₀ hreg u]
    exact le_add_of_nonneg_right (by positivity)
  · rw [scalarTwoStepObj_eq_add_sq hα hκ hC₁ hC₀ hreg u, add_eq_left, mul_eq_zero, mul_eq_zero]
    have hcoeff_ne : α * C₁ ^ 2 / ((C₀ + C₁ * u) ^ 2 + κ) ≠ 0 := by positivity
    simp only [hcoeff_ne, false_or, sq_eq_zero_iff, sub_eq_zero]; rfl
end NonlinearSpecialCaseTheorem2
end Papers.arxiv_2504_11555
