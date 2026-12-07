module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Huang, Xianchao Xiu, "Federated
   Structured Sparse PCA for Anomaly Detection in IoT Networks", arXiv:2503.23981 (v3),
   https://arxiv.org/abs/2503.23981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.NonconvexProximal.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Federated Structured Sparse PCA (FedSSP): Formulations and Evaluation Metrics

Formalization under standard Lean axioms of the optimization problem formulations, variable-
splitting penalty reformulations, Stiefel-manifold subproblem objectives, PCA reconstruction
anomaly score, and binary anomaly detection evaluation metrics from Chenyi Huang and Xianchao Xiu,
*"Federated Structured Sparse PCA for Anomaly Detection in IoT Networks"* (`arXiv:2503.23981v3`).

## Main declarations

- **Optimization objectives**:
  - `Papers.«arxiv-2503.23981».distributedPCAObj`: centralized distributed PCA objective.
  - `Papers.«arxiv-2503.23981».fedPGObj`: federated Grassmann PCA (FedPG) objective.
  - `Papers.«arxiv-2503.23981».fedSSPObj`: centralized federated structured sparse PCA (FedSSP)
    objective combining Frobenius reconstruction error with row-wise $\ell_{2,p}$ and
    element-wise $\ell_q$ nonconvex sparsity penalties.
  - `Papers.«arxiv-2503.23981».fedSSPConsensusObj`: local-variable consensus FedSSP objective.
  - `Papers.«arxiv-2503.23981».fedSSPSplittingObj`: variable-splitting FedSSP objective with
    auxiliary local variables $(W_t, U_t, V_t)$.
  - `Papers.«arxiv-2503.23981».stiefelIndicator`: extended-real characteristic indicator of the
    Stiefel constraint $W^\top W = I_m$.
  - `Papers.«arxiv-2503.23981».fedSSPLocalPenaltyObj`,
    `Papers.«arxiv-2503.23981».fedSSPPenaltyObj`,
    `Papers.«arxiv-2503.23981».fedSSPPenaltyExtendedObj`: quadratic penalty and extended-real
    unconstrained FedSSP objectives.
  - `Papers.«arxiv-2503.23981».wSubproblemObj`: proximal alternating minimization subproblem
    objective for updating the Stiefel frame $W_t$.
- **Formulation equivalences and penalty bounds**:
  - `Papers.«arxiv-2503.23981».fedPGObj_eq_distributedPCAObj_of_consensus`,
    `Papers.«arxiv-2503.23981».fedSSPObj_zero_reg_eq_distributedPCAObj`,
    `Papers.«arxiv-2503.23981».fedSSPConsensusObj_eq_scaled`,
    `Papers.«arxiv-2503.23981».fedSSPConsensusObj_div_eq`,
    `Papers.«arxiv-2503.23981».fedSSPSplittingObj_eq_consensus`,
    `Papers.«arxiv-2503.23981».fedSSPPenaltyObj_eq_splitting_of_feasible`,
    `Papers.«arxiv-2503.23981».fedSSPSplittingObj_le_fedSSPPenaltyObj`,
    `Papers.«arxiv-2503.23981».fedSSPPenaltyExtendedObj_eq_coe_of_stiefel`,
    `Papers.«arxiv-2503.23981».fedSSPPenaltyExtendedObj_eq_top_of_not_stiefel`.
- **Anomaly detection score and classification metrics**:
  - `Papers.«arxiv-2503.23981».anomalyReconScore`,
    `Papers.«arxiv-2503.23981».anomalyReconScore_eq_norm_sq_sub`,
    `Papers.«arxiv-2503.23981».anomalyReconScore_mul_orthogonal`.
  - `Papers.«arxiv-2503.23981».binaryAccuracy`, `Papers.«arxiv-2503.23981».binaryPrecision`,
    `Papers.«arxiv-2503.23981».binaryRecall`, `Papers.«arxiv-2503.23981».binaryFNR`,
    `Papers.«arxiv-2503.23981».binaryF1`,
    `Papers.«arxiv-2503.23981».binaryRecall_add_binaryFNR_eq_one`,
    `Papers.«arxiv-2503.23981».binaryF1_eq_two_mul_div`, and `[0, 1]` bounds.

## Source correspondence

Anchored to `FedSSP.tex` (`arXiv:2503.23981v3`):

- **Section 1 (Introduction)**: distributed PCA model (`distributedPCAObj`), FedPG model
  (`fedPGObj`), and bi-sparse FedSSP model (`fedSSPObj`).
- **Section 2 (Optimization Algorithm)**: consensus reformulation (`fedSSPConsensusObj`),
  auxiliary-variable splitting (`fedSSPSplittingObj`), Stiefel indicator (`stiefelIndicator`),
  penalty and extended-real objectives (`fedSSPLocalPenaltyObj`, `fedSSPPenaltyObj`,
  `fedSSPPenaltyExtendedObj`), and local Stiefel-frame update objective (`wSubproblemObj`).
- **Section 3 (Case Studies)**: PCA reconstruction error score (`anomalyReconScore`), subspace
  energy identity and orthogonal invariance, and binary intrusion detection evaluation metrics
  (`binaryAccuracy`, `binaryPrecision`, `binaryRecall`, `binaryFNR`, `binaryF1`).
-/

@[expose] public section

namespace Papers.arxiv_2503_23981

open scoped Matrix

/-! ### 1. Problem formulations and penalty objectives -/

section OptimizationObjectives

open scoped Matrix.Norms.Frobenius

/-- Centralized distributed PCA reconstruction objective
$\sum_{t=1}^N \|(I - W W^\top) X_t\|_{\mathrm{F}}^2$ across $N$ local gateways. -/
noncomputable def distributedPCAObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N, ‖(1 - W * Wᵀ) * X t‖ ^ 2

/-- Definitional unfolding of `distributedPCAObj`. -/
theorem distributedPCAObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) :
    distributedPCAObj X W = ∑ t : Fin N, ‖(1 - W * Wᵀ) * X t‖ ^ 2 := rfl

/-- Nonnegativity of `distributedPCAObj`. -/
theorem distributedPCAObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ distributedPCAObj X W := by
  rw [distributedPCAObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Federated Grassmann PCA (FedPG) objective with local variables $W_t$:
$\sum_{t=1}^N \|(I - W_t W_t^\top) X_t\|_{\mathrm{F}}^2$. -/
noncomputable def fedPGObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N, ‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2

/-- Definitional unfolding of `fedPGObj`. -/
theorem fedPGObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    fedPGObj X W = ∑ t : Fin N, ‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 := rfl

/-- Nonnegativity of `fedPGObj`. -/
theorem fedPGObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedPGObj X W := by
  rw [fedPGObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Centralized FedSSP bi-sparse objective
$\sum_{t=1}^N \|(I - W W^\top) X_t\|_{\mathrm{F}}^2 +
\lambda_1 \|W\|_{2,p}^p + \lambda_2 \|W\|_q^q$. -/
noncomputable def fedSSPObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N, ‖(1 - W * Wᵀ) * X t‖ ^ 2 +
    lam1 * W.nonconvexRowL2pPenalty p + lam2 * W.nonconvexEntryLqPenalty q

/-- Definitional unfolding of `fedSSPObj`. -/
theorem fedSSPObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPObj X lam1 lam2 p q W =
      ∑ t : Fin N, ‖(1 - W * Wᵀ) * X t‖ ^ 2 +
        lam1 * W.nonconvexRowL2pPenalty p + lam2 * W.nonconvexEntryLqPenalty q := rfl

/-- Nonnegativity of `fedSSPObj` when `0 ≤ lam1` and `0 ≤ lam2`. -/
theorem fedSSPObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (p q : ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedSSPObj X lam1 lam2 p q W := by
  rw [fedSSPObj_def]
  have hrec : 0 ≤ ∑ t : Fin N, ‖(1 - W * Wᵀ) * X t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrow : 0 ≤ lam1 * W.nonconvexRowL2pPenalty p :=
    mul_nonneg hlam1 (Matrix.nonconvexRowL2pPenalty_nonneg p W)
  have hent : 0 ≤ lam2 * W.nonconvexEntryLqPenalty q :=
    mul_nonneg hlam2 (Matrix.nonconvexEntryLqPenalty_nonneg q W)
  linarith

/-- Local-gateway consensus FedSSP objective
$\sum_{t=1}^N \bigl(\|(I - W_t W_t^\top) X_t\|_{\mathrm{F}}^2 +
\lambda_1 \|W_t\|_{2,p}^p + \lambda_2 \|W_t\|_q^q\bigr)$. -/
noncomputable def fedSSPConsensusObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N,
    (‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 +
      lam1 * (W t).nonconvexRowL2pPenalty p +
      lam2 * (W t).nonconvexEntryLqPenalty q)

/-- Definitional unfolding of `fedSSPConsensusObj`. -/
theorem fedSSPConsensusObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    fedSSPConsensusObj X lam1 lam2 p q W =
      ∑ t : Fin N,
        (‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 +
          lam1 * (W t).nonconvexRowL2pPenalty p +
          lam2 * (W t).nonconvexEntryLqPenalty q) := rfl

/-- Nonnegativity of `fedSSPConsensusObj` when `0 ≤ lam1` and `0 ≤ lam2`. -/
theorem fedSSPConsensusObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (p q : ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedSSPConsensusObj X lam1 lam2 p q W := by
  rw [fedSSPConsensusObj_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hrec : 0 ≤ ‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 := sq_nonneg _
  have hrow : 0 ≤ lam1 * (W t).nonconvexRowL2pPenalty p :=
    mul_nonneg hlam1 (Matrix.nonconvexRowL2pPenalty_nonneg p (W t))
  have hent : 0 ≤ lam2 * (W t).nonconvexEntryLqPenalty q :=
    mul_nonneg hlam2 (Matrix.nonconvexEntryLqPenalty_nonneg q (W t))
  linarith

/-- Auxiliary-variable splitting FedSSP objective
$\sum_{t=1}^N \bigl(\|(I - W_t W_t^\top) X_t\|_{\mathrm{F}}^2 +
\lambda_1 \|V_t\|_{2,p}^p + \lambda_2 \|U_t\|_q^q\bigr)$. -/
noncomputable def fedSSPSplittingObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N,
    (‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 +
      lam1 * (V t).nonconvexRowL2pPenalty p +
      lam2 * (U t).nonconvexEntryLqPenalty q)

/-- Definitional unfolding of `fedSSPSplittingObj`. -/
theorem fedSSPSplittingObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    fedSSPSplittingObj X lam1 lam2 p q W U V =
      ∑ t : Fin N,
        (‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 +
          lam1 * (V t).nonconvexRowL2pPenalty p +
          lam2 * (U t).nonconvexEntryLqPenalty q) := rfl

/-- Nonnegativity of `fedSSPSplittingObj` when `0 ≤ lam1` and `0 ≤ lam2`. -/
theorem fedSSPSplittingObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (p q : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedSSPSplittingObj X lam1 lam2 p q W U V := by
  rw [fedSSPSplittingObj_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hrec : 0 ≤ ‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 := sq_nonneg _
  have hrow : 0 ≤ lam1 * (V t).nonconvexRowL2pPenalty p :=
    mul_nonneg hlam1 (Matrix.nonconvexRowL2pPenalty_nonneg p (V t))
  have hent : 0 ≤ lam2 * (U t).nonconvexEntryLqPenalty q :=
    mul_nonneg hlam2 (Matrix.nonconvexEntryLqPenalty_nonneg q (U t))
  linarith

/-- Extended-real characteristic indicator of the Stiefel manifold
$\{W \in \mathbb{R}^{d \times m} \mid W^\top W = I_m\}$, taking value `0` on
`Matrix.stiefelMatrixSet (Fin d) (Fin m)` and `⊤` outside it. -/
noncomputable def stiefelIndicator (d m : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) : EReal := by
  classical exact if W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) then 0 else ⊤

/-- Definitional unfolding of `stiefelIndicator`. -/
theorem stiefelIndicator_def (d m : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    stiefelIndicator d m W =
      (by classical exact if W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) then 0 else ⊤) := rfl

/-- Evaluation of `stiefelIndicator` on a Stiefel matrix. -/
@[simp, grind =]
theorem stiefelIndicator_of_mem {d m : ℕ} {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    stiefelIndicator d m W = 0 := by
  classical simp [stiefelIndicator_def, hW]

/-- Evaluation of `stiefelIndicator` outside the Stiefel manifold. -/
@[simp, grind =]
theorem stiefelIndicator_of_notMem {d m : ℕ} {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∉ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    stiefelIndicator d m W = ⊤ := by
  classical simp [stiefelIndicator_def, hW]

/-- Nonnegativity of `stiefelIndicator` in `EReal`. -/
theorem stiefelIndicator_nonneg (d m : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ stiefelIndicator d m W := by
  by_cases hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)
  · simp [hW]
  · simp [hW]

/-- `stiefelIndicator` never takes the value `⊥`. -/
theorem stiefelIndicator_ne_bot (d m : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    stiefelIndicator d m W ≠ ⊥ := by
  by_cases hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)
  · simp [hW]
  · simp [hW]

/-- Local gateway quadratic penalty objective for FedSSP:
$\|(I - W_t W_t^\top) X_t\|_{\mathrm{F}}^2 + \lambda_1 \|V_t\|_{2,p}^p + \lambda_2 \|U_t\|_q^q +
\frac{\beta_1}{2}\|W_t - U_t\|_{\mathrm{F}}^2 + \frac{\beta_2}{2}\|W_t - V_t\|_{\mathrm{F}}^2 +
\frac{\beta_3}{2}\|W_t - Z\|_{\mathrm{F}}^2$. -/
noncomputable def fedSSPLocalPenaltyObj {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (Wt Ut Vt Z : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖(1 - Wt * Wtᵀ) * Xt‖ ^ 2 +
    lam1 * Vt.nonconvexRowL2pPenalty p +
    lam2 * Ut.nonconvexEntryLqPenalty q +
    (beta1 / 2) * ‖Wt - Ut‖ ^ 2 +
    (beta2 / 2) * ‖Wt - Vt‖ ^ 2 +
    (beta3 / 2) * ‖Wt - Z‖ ^ 2

/-- Definitional unfolding of `fedSSPLocalPenaltyObj`. -/
theorem fedSSPLocalPenaltyObj_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (Wt Ut Vt Z : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPLocalPenaltyObj Xt lam1 lam2 p q beta1 beta2 beta3 Wt Ut Vt Z =
      ‖(1 - Wt * Wtᵀ) * Xt‖ ^ 2 +
        lam1 * Vt.nonconvexRowL2pPenalty p +
        lam2 * Ut.nonconvexEntryLqPenalty q +
        (beta1 / 2) * ‖Wt - Ut‖ ^ 2 +
        (beta2 / 2) * ‖Wt - Vt‖ ^ 2 +
        (beta3 / 2) * ‖Wt - Z‖ ^ 2 := rfl

/-- Nonnegativity of `fedSSPLocalPenaltyObj` for nonnegative regularization and penalty
parameters. -/
theorem fedSSPLocalPenaltyObj_nonneg {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (p q : ℝ)
    {beta1 beta2 beta3 : ℝ} (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3)
    (Wt Ut Vt Z : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedSSPLocalPenaltyObj Xt lam1 lam2 p q beta1 beta2 beta3 Wt Ut Vt Z := by
  rw [fedSSPLocalPenaltyObj_def]
  have hrec : 0 ≤ ‖(1 - Wt * Wtᵀ) * Xt‖ ^ 2 := sq_nonneg _
  have hrow : 0 ≤ lam1 * Vt.nonconvexRowL2pPenalty p :=
    mul_nonneg hlam1 (Matrix.nonconvexRowL2pPenalty_nonneg p Vt)
  have hent : 0 ≤ lam2 * Ut.nonconvexEntryLqPenalty q :=
    mul_nonneg hlam2 (Matrix.nonconvexEntryLqPenalty_nonneg q Ut)
  have hq1 : 0 ≤ (beta1 / 2) * ‖Wt - Ut‖ ^ 2 := by positivity
  have hq2 : 0 ≤ (beta2 / 2) * ‖Wt - Vt‖ ^ 2 := by positivity
  have hq3 : 0 ≤ (beta3 / 2) * ‖Wt - Z‖ ^ 2 := by positivity
  linarith

/-- Global quadratic penalty objective for FedSSP summed over all $N$ gateways. -/
noncomputable def fedSSPPenaltyObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N,
    fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W t) (U t) (V t) Z

/-- Definitional unfolding of `fedSSPPenaltyObj`. -/
theorem fedSSPPenaltyObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z =
      ∑ t : Fin N,
        fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W t) (U t) (V t) Z := rfl

/-- Nonnegativity of `fedSSPPenaltyObj` for nonnegative regularization and penalty parameters. -/
theorem fedSSPPenaltyObj_nonneg {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (p q : ℝ)
    {beta1 beta2 beta3 : ℝ} (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z := by
  rw [fedSSPPenaltyObj_def]
  exact Finset.sum_nonneg fun t _ ↦
    fedSSPLocalPenaltyObj_nonneg (X t) hlam1 hlam2 p q hb1 hb2 hb3 (W t) (U t) (V t) Z

/-- Extended-real unconstrained FedSSP objective adding the Stiefel manifold indicator sum
$\sum_{t=1}^N \Phi(W_t)$ to `fedSSPPenaltyObj`. -/
noncomputable def fedSSPPenaltyExtendedObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) : EReal :=
  (fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z : EReal) +
    ∑ t : Fin N, stiefelIndicator d m (W t)

/-- Definitional unfolding of `fedSSPPenaltyExtendedObj`. -/
theorem fedSSPPenaltyExtendedObj_def {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPPenaltyExtendedObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z =
      (fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z : EReal) +
        ∑ t : Fin N, stiefelIndicator d m (W t) := rfl

/-- Proximal alternating minimization $W_t$-subproblem objective on the Stiefel manifold:
$\|(I - W W^\top) X_t\|_{\mathrm{F}}^2 + \frac{\beta_1}{2}\|W - U_k\|_{\mathrm{F}}^2 +
\frac{\beta_2}{2}\|W - V_k\|_{\mathrm{F}}^2 + \frac{\beta_3}{2}\|W - Z_k\|_{\mathrm{F}}^2 +
\frac{\tau_1}{2}\|W - W_k\|_{\mathrm{F}}^2$. -/
noncomputable def wSubproblemObj {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖(1 - W * Wᵀ) * Xt‖ ^ 2 +
    (beta1 / 2) * ‖W - Uk‖ ^ 2 +
    (beta2 / 2) * ‖W - Vk‖ ^ 2 +
    (beta3 / 2) * ‖W - Zk‖ ^ 2 +
    (tau1 / 2) * ‖W - Wk‖ ^ 2

/-- Definitional unfolding of `wSubproblemObj`. -/
theorem wSubproblemObj_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      ‖(1 - W * Wᵀ) * Xt‖ ^ 2 +
        (beta1 / 2) * ‖W - Uk‖ ^ 2 +
        (beta2 / 2) * ‖W - Vk‖ ^ 2 +
        (beta3 / 2) * ‖W - Zk‖ ^ 2 +
        (tau1 / 2) * ‖W - Wk‖ ^ 2 := rfl

/-- Nonnegativity of `wSubproblemObj` when `0 ≤ beta1, beta2, beta3, tau1`. -/
theorem wSubproblemObj_nonneg {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    {beta1 beta2 beta3 tau1 : ℝ}
    (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3) (htau1 : 0 ≤ tau1)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W := by
  rw [wSubproblemObj_def]
  positivity

end OptimizationObjectives

/-! ### 2. Exact formulation equivalences and penalty relations -/

section FormulationEquivalences

open scoped Matrix.Norms.Frobenius

/-- Under consensus `∀ t, W t = Z`, the FedPG objective reduces to `distributedPCAObj`. -/
theorem fedPGObj_eq_distributedPCAObj_of_consensus {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) (hW : ∀ t : Fin N, W t = Z) :
    fedPGObj X W = distributedPCAObj X Z := by
  rw [fedPGObj_def, distributedPCAObj_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hW t]

/-- When both sparsity parameters vanish (`lam1 = 0` and `lam2 = 0`), `fedSSPObj` reduces to
`distributedPCAObj`. -/
theorem fedSSPObj_zero_reg_eq_distributedPCAObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (p q : ℝ)
    (W : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPObj X 0 0 p q W = distributedPCAObj X W := by
  simp [fedSSPObj_def, distributedPCAObj_def]

/-- Under consensus `∀ t, W t = Z`, `fedSSPConsensusObj` equals `fedSSPObj` with regularization
weights scaled by `(N : ℝ)`. -/
theorem fedSSPConsensusObj_eq_scaled {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) (hW : ∀ t : Fin N, W t = Z) :
    fedSSPConsensusObj X lam1 lam2 p q W =
      fedSSPObj X ((N : ℝ) * lam1) ((N : ℝ) * lam2) p q Z := by
  rw [fedSSPConsensusObj_def, fedSSPObj_def]
  have hcongr :
      ∑ t : Fin N,
        (‖(1 - W t * (W t)ᵀ) * X t‖ ^ 2 +
          lam1 * (W t).nonconvexRowL2pPenalty p +
          lam2 * (W t).nonconvexEntryLqPenalty q) =
      ∑ t : Fin N,
        (‖(1 - Z * Zᵀ) * X t‖ ^ 2 +
          lam1 * Z.nonconvexRowL2pPenalty p +
          lam2 * Z.nonconvexEntryLqPenalty q) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hW t]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- For nonzero `N`, `fedSSPConsensusObj` with normalized weights `lam1 / N` and `lam2 / N`
equals `fedSSPObj X lam1 lam2 p q Z` under consensus `∀ t, W t = Z`. -/
theorem fedSSPConsensusObj_div_eq {N d m n : ℕ} (hN : N ≠ 0)
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) (hW : ∀ t : Fin N, W t = Z) :
    fedSSPConsensusObj X (lam1 / N) (lam2 / N) p q W =
      fedSSPObj X lam1 lam2 p q Z := by
  rw [fedSSPConsensusObj_eq_scaled X (lam1 / N) (lam2 / N) p q W Z hW]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mul_div_cancel₀ lam1 hN', mul_div_cancel₀ lam2 hN']

/-- When the auxiliary splitting variables satisfy `∀ t, U t = W t` and `∀ t, V t = W t`,
`fedSSPSplittingObj` equals `fedSSPConsensusObj`. -/
theorem fedSSPSplittingObj_eq_consensus {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (hU : ∀ t : Fin N, U t = W t) (hV : ∀ t : Fin N, V t = W t) :
    fedSSPSplittingObj X lam1 lam2 p q W U V =
      fedSSPConsensusObj X lam1 lam2 p q W := by
  rw [fedSSPSplittingObj_def, fedSSPConsensusObj_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hU t, hV t]

/-- When all splitting and consensus constraints hold (`U t = W t`, `V t = W t`, `W t = Z`),
the quadratic penalty objective `fedSSPPenaltyObj` equals `fedSSPSplittingObj`. -/
theorem fedSSPPenaltyObj_eq_splitting_of_feasible {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ)
    (hU : ∀ t : Fin N, U t = W t) (hV : ∀ t : Fin N, V t = W t)
    (hZ : ∀ t : Fin N, W t = Z) :
    fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z =
      fedSSPSplittingObj X lam1 lam2 p q W U V := by
  rw [fedSSPPenaltyObj_def, fedSSPSplittingObj_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [fedSSPLocalPenaltyObj_def, hU t, hV t, hZ t, sub_self, norm_zero]
  ring

/-- For nonnegative penalty weights `beta1, beta2, beta3 ≥ 0`, `fedSSPPenaltyObj` globally
majorizes `fedSSPSplittingObj`. -/
theorem fedSSPSplittingObj_le_fedSSPPenaltyObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) :
    fedSSPSplittingObj X lam1 lam2 p q W U V ≤
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z := by
  rw [fedSSPSplittingObj_def, fedSSPPenaltyObj_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [fedSSPLocalPenaltyObj_def]
  have hq1 : 0 ≤ (beta1 / 2) * ‖W t - U t‖ ^ 2 := by positivity
  have hq2 : 0 ≤ (beta2 / 2) * ‖W t - V t‖ ^ 2 := by positivity
  have hq3 : 0 ≤ (beta3 / 2) * ‖W t - Z‖ ^ 2 := by positivity
  linarith

/-- On the Stiefel feasible locus `∀ t, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)`, the
extended-real objective `fedSSPPenaltyExtendedObj` coincides with the real penalty objective
`fedSSPPenaltyObj`. -/
theorem fedSSPPenaltyExtendedObj_eq_coe_of_stiefel {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ)
    (hW : ∀ t : Fin N, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    fedSSPPenaltyExtendedObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z =
      (fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z : EReal) := by
  rw [fedSSPPenaltyExtendedObj_def]
  have hsum : (∑ t : Fin N, stiefelIndicator d m (W t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    exact stiefelIndicator_of_mem (hW t)
  rw [hsum, add_zero]

/-- Whenever at least one local matrix `W t` violates the Stiefel constraint,
`fedSSPPenaltyExtendedObj` evaluates to `⊤`. -/
theorem fedSSPPenaltyExtendedObj_eq_top_of_not_stiefel {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ)
    (hW : ¬ ∀ t : Fin N, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    fedSSPPenaltyExtendedObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z = ⊤ := by
  obtain ⟨t₀, ht₀⟩ := not_forall.mp hW
  rw [fedSSPPenaltyExtendedObj_def]
  have hle : (⊤ : EReal) ≤ ∑ t : Fin N, stiefelIndicator d m (W t) := by
    calc
      (⊤ : EReal) = stiefelIndicator d m (W t₀) := (stiefelIndicator_of_notMem ht₀).symm
      _ ≤ ∑ t : Fin N, stiefelIndicator d m (W t) :=
        Finset.single_le_sum (fun t _ ↦ stiefelIndicator_nonneg d m (W t)) (Finset.mem_univ t₀)
  have hsum : (∑ t : Fin N, stiefelIndicator d m (W t)) = ⊤ := top_le_iff.mp hle
  rw [hsum, EReal.coe_add_top]

/-- On the full consensus-splitting feasible locus with
`Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)`, `fedSSPPenaltyExtendedObj` coincides with the real
splitting objective `fedSSPSplittingObj`. -/
theorem fedSSPPenaltyExtendedObj_eq_coe_splitting_of_feasible {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ)
    (hZ_stiefel : Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hU : ∀ t : Fin N, U t = W t) (hV : ∀ t : Fin N, V t = W t)
    (hZ : ∀ t : Fin N, W t = Z) :
    fedSSPPenaltyExtendedObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z =
      (fedSSPSplittingObj X lam1 lam2 p q W U V : EReal) := by
  have hW : ∀ t : Fin N, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) := fun t ↦ by
    rw [hZ t]
    exact hZ_stiefel
  rw [fedSSPPenaltyExtendedObj_eq_coe_of_stiefel X lam1 lam2 p q beta1 beta2 beta3 W U V Z hW,
    fedSSPPenaltyObj_eq_splitting_of_feasible X lam1 lam2 p q beta1 beta2 beta3 W U V Z hU hV hZ]

/-- For nonnegative penalty weights `beta1, beta2, beta3 ≥ 0`, the extended-real objective
`fedSSPPenaltyExtendedObj` globally majorizes `(fedSSPSplittingObj ... : EReal)`. -/
theorem fedSSPSplittingObj_coe_le_fedSSPPenaltyExtendedObj {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 : ℝ)
    (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : Matrix (Fin d) (Fin m) ℝ) :
    (fedSSPSplittingObj X lam1 lam2 p q W U V : EReal) ≤
      fedSSPPenaltyExtendedObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z := by
  by_cases hW : ∀ t : Fin N, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)
  · rw [fedSSPPenaltyExtendedObj_eq_coe_of_stiefel X lam1 lam2 p q beta1 beta2 beta3 W U V Z hW,
      EReal.coe_le_coe_iff]
    exact fedSSPSplittingObj_le_fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3
      hb1 hb2 hb3 W U V Z
  · rw [fedSSPPenaltyExtendedObj_eq_top_of_not_stiefel X lam1 lam2 p q beta1 beta2 beta3
      W U V Z hW]
    exact le_top

/-- Relation between `wSubproblemObj` and `fedSSPLocalPenaltyObj` with zero sparsity weights. -/
theorem wSubproblemObj_eq_fedSSPLocalPenaltyObj_add {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      fedSSPLocalPenaltyObj Xt 0 0 0 0 beta1 beta2 beta3 W Uk Vk Zk +
        (tau1 / 2) * ‖W - Wk‖ ^ 2 := by
  rw [wSubproblemObj_def, fedSSPLocalPenaltyObj_def]
  ring

end FormulationEquivalences

/-! ### 3. PCA reconstruction anomaly score and evaluation metrics -/

section AnomalyScoreAndMetrics

private lemma euclidean_norm_sq_toLp {k : ℕ} (v : Fin k → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private lemma euclidean_norm_sq_ofLp {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private lemma dotProduct_right_mulVec {k l : ℕ} (u : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin l) ℝ) (w : Fin l → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_self {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (w : Fin l → ℝ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ((Aᵀ * A) *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

/-- PCA reconstruction anomaly score $\|(I - Z Z^\top) x\|_2^2$ of an observation
$x \in \mathbb{R}^d$ under projection matrix $Z \in \mathbb{R}^{d \times m}$. -/
noncomputable def anomalyReconScore {d m : ℕ}
    (Z : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp 2 ((1 - Z * Zᵀ) *ᵥ x.ofLp)‖ ^ 2

/-- Definitional unfolding of `anomalyReconScore`. -/
theorem anomalyReconScore_def {d m : ℕ}
    (Z : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    anomalyReconScore Z x = ‖WithLp.toLp 2 ((1 - Z * Zᵀ) *ᵥ x.ofLp)‖ ^ 2 := rfl

/-- Nonnegativity of `anomalyReconScore`. -/
theorem anomalyReconScore_nonneg {d m : ℕ}
    (Z : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ anomalyReconScore Z x :=
  sq_nonneg _

/-- Pythagorean subspace decomposition: when $Z \in \mathbb{R}^{d \times m}$ has orthonormal
columns ($Z^\top Z = I_m$), the reconstruction anomaly score equals
$\|x\|_2^2 - \|Z^\top x\|_2^2$. -/
theorem anomalyReconScore_eq_norm_sq_sub {d m : ℕ}
    {Z : Matrix (Fin d) (Fin m) ℝ}
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    anomalyReconScore Z x = ‖x‖ ^ 2 - ‖WithLp.toLp 2 (Zᵀ *ᵥ x.ofLp)‖ ^ 2 := by
  have hZZ : Zᵀ * Z = 1 :=
    Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hZ)
  rw [anomalyReconScore_def, euclidean_norm_sq_toLp, euclidean_norm_sq_ofLp,
    euclidean_norm_sq_toLp]
  have hvec : (1 - Z * Zᵀ) *ᵥ x.ofLp = x.ofLp - Z *ᵥ (Zᵀ *ᵥ x.ofLp) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [hvec, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  set y : Fin m → ℝ := Zᵀ *ᵥ x.ofLp
  have hcross1 : x.ofLp ⬝ᵥ (Z *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_right_mulVec]
  have hcross2 : (Z *ᵥ y) ⬝ᵥ x.ofLp = y ⬝ᵥ y := by
    rw [dotProduct_comm, hcross1]
  have hquad : (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec_self, hZZ, Matrix.one_mulVec]
  rw [hcross1, hcross2, hquad]
  ring

/-- Right orthogonal invariance of `anomalyReconScore`: for any orthogonal matrix
$Q \in O(m)$, `anomalyReconScore (Z * Q) x = anomalyReconScore Z x`. -/
theorem anomalyReconScore_mul_orthogonal {d m : ℕ}
    (Z : Matrix (Fin d) (Fin m) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    anomalyReconScore (Z * Q) x = anomalyReconScore Z x := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  have hproj : (Z * Q) * (Z * Q)ᵀ = Z * Zᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc Z Q (Qᵀ * Zᵀ),
      ← Matrix.mul_assoc Q Qᵀ Zᵀ, hQQ, Matrix.one_mul]
  rw [anomalyReconScore_def, anomalyReconScore_def, hproj]

/-- Binary classification accuracy: $(\mathrm{TP} + \mathrm{TN}) /
(\mathrm{TP} + \mathrm{FP} + \mathrm{FN} + \mathrm{TN})$. -/
noncomputable def binaryAccuracy (tp fp fn tn : ℕ) : ℝ :=
  ((tp + tn : ℕ) : ℝ) / ((tp + fp + fn + tn : ℕ) : ℝ)

/-- Definitional unfolding of `binaryAccuracy`. -/
theorem binaryAccuracy_def (tp fp fn tn : ℕ) :
    binaryAccuracy tp fp fn tn =
      ((tp + tn : ℕ) : ℝ) / ((tp + fp + fn + tn : ℕ) : ℝ) := rfl

/-- Nonnegativity of `binaryAccuracy`. -/
theorem binaryAccuracy_nonneg (tp fp fn tn : ℕ) :
    0 ≤ binaryAccuracy tp fp fn tn := by
  rw [binaryAccuracy_def]
  positivity

/-- Upper bound `binaryAccuracy tp fp fn tn ≤ 1`. -/
theorem binaryAccuracy_le_one (tp fp fn tn : ℕ) :
    binaryAccuracy tp fp fn tn ≤ 1 := by
  rw [binaryAccuracy_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

/-- Binary classification precision: $\mathrm{TP} / (\mathrm{TP} + \mathrm{FP})$. -/
noncomputable def binaryPrecision (tp fp : ℕ) : ℝ :=
  (tp : ℝ) / ((tp + fp : ℕ) : ℝ)

/-- Definitional unfolding of `binaryPrecision`. -/
theorem binaryPrecision_def (tp fp : ℕ) :
    binaryPrecision tp fp = (tp : ℝ) / ((tp + fp : ℕ) : ℝ) := rfl

/-- Nonnegativity of `binaryPrecision`. -/
theorem binaryPrecision_nonneg (tp fp : ℕ) :
    0 ≤ binaryPrecision tp fp := by
  rw [binaryPrecision_def]
  positivity

/-- Upper bound `binaryPrecision tp fp ≤ 1`. -/
theorem binaryPrecision_le_one (tp fp : ℕ) :
    binaryPrecision tp fp ≤ 1 := by
  rw [binaryPrecision_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

/-- Binary classification recall (true positive rate):
$\mathrm{TP} / (\mathrm{TP} + \mathrm{FN})$. -/
noncomputable def binaryRecall (tp fn : ℕ) : ℝ :=
  (tp : ℝ) / ((tp + fn : ℕ) : ℝ)

/-- Definitional unfolding of `binaryRecall`. -/
theorem binaryRecall_def (tp fn : ℕ) :
    binaryRecall tp fn = (tp : ℝ) / ((tp + fn : ℕ) : ℝ) := rfl

/-- Nonnegativity of `binaryRecall`. -/
theorem binaryRecall_nonneg (tp fn : ℕ) :
    0 ≤ binaryRecall tp fn := by
  rw [binaryRecall_def]
  positivity

/-- Upper bound `binaryRecall tp fn ≤ 1`. -/
theorem binaryRecall_le_one (tp fn : ℕ) :
    binaryRecall tp fn ≤ 1 := by
  rw [binaryRecall_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

/-- Binary classification false negative rate (FNR):
$\mathrm{FN} / (\mathrm{TP} + \mathrm{FN})$. -/
noncomputable def binaryFNR (tp fn : ℕ) : ℝ :=
  (fn : ℝ) / ((tp + fn : ℕ) : ℝ)

/-- Definitional unfolding of `binaryFNR`. -/
theorem binaryFNR_def (tp fn : ℕ) :
    binaryFNR tp fn = (fn : ℝ) / ((tp + fn : ℕ) : ℝ) := rfl

/-- Nonnegativity of `binaryFNR`. -/
theorem binaryFNR_nonneg (tp fn : ℕ) :
    0 ≤ binaryFNR tp fn := by
  rw [binaryFNR_def]
  positivity

/-- Upper bound `binaryFNR tp fn ≤ 1`. -/
theorem binaryFNR_le_one (tp fn : ℕ) :
    binaryFNR tp fn ≤ 1 := by
  rw [binaryFNR_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

/-- Binary classification $\mathrm{F}_1$ score: harmonic mean of precision and recall,
$2 \cdot \mathrm{Pre} \cdot \mathrm{Recall} / (\mathrm{Pre} + \mathrm{Recall})$. -/
noncomputable def binaryF1 (tp fp fn : ℕ) : ℝ :=
  (2 : ℝ) * binaryPrecision tp fp * binaryRecall tp fn /
    (binaryPrecision tp fp + binaryRecall tp fn)

/-- Definitional unfolding of `binaryF1`. -/
theorem binaryF1_def (tp fp fn : ℕ) :
    binaryF1 tp fp fn =
      (2 : ℝ) * binaryPrecision tp fp * binaryRecall tp fn /
        (binaryPrecision tp fp + binaryRecall tp fn) := rfl

/-- Nonnegativity of `binaryF1`. -/
theorem binaryF1_nonneg (tp fp fn : ℕ) :
    0 ≤ binaryF1 tp fp fn := by
  rw [binaryF1_def]
  have hP : 0 ≤ binaryPrecision tp fp := binaryPrecision_nonneg tp fp
  have hR : 0 ≤ binaryRecall tp fn := binaryRecall_nonneg tp fn
  positivity

/-- Upper bound `binaryF1 tp fp fn ≤ 1`. -/
theorem binaryF1_le_one (tp fp fn : ℕ) :
    binaryF1 tp fp fn ≤ 1 := by
  rw [binaryF1_def]
  have hP0 : 0 ≤ binaryPrecision tp fp := binaryPrecision_nonneg tp fp
  have hP1 : binaryPrecision tp fp ≤ 1 := binaryPrecision_le_one tp fp
  have hR0 : 0 ≤ binaryRecall tp fn := binaryRecall_nonneg tp fn
  have hR1 : binaryRecall tp fn ≤ 1 := binaryRecall_le_one tp fn
  refine div_le_one_of_le₀ ?_ (add_nonneg hP0 hR0)
  nlinarith

/-- Complementarity identity `binaryRecall tp fn + binaryFNR tp fn = 1` whenever
`0 < tp + fn`. -/
theorem binaryRecall_add_binaryFNR_eq_one {tp fn : ℕ} (h : 0 < tp + fn) :
    binaryRecall tp fn + binaryFNR tp fn = 1 := by
  rw [binaryRecall_def, binaryFNR_def]
  have hne : ((tp + fn : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  push_cast at hne ⊢
  field_simp [hne]

/-- Simplified confusion-matrix expression for `binaryF1`:
`binaryF1 tp fp fn = (2 * tp : ℝ) / (2 * tp + fp + fn : ℝ)` when `0 < tp + fp` and
`0 < tp + fn`. -/
theorem binaryF1_eq_two_mul_div {tp fp fn : ℕ}
    (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) :
    binaryF1 tp fp fn = (2 * tp : ℝ) / (2 * tp + fp + fn : ℝ) := by
  rw [binaryF1_def, binaryPrecision_def, binaryRecall_def]
  rcases Nat.eq_zero_or_pos tp with rfl | htp
  · simp
  · have hpf : ((tp + fp : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
    have hpn : ((tp + fn : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
    have hden : (2 * tp + fp + fn : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpf, hpn, hden]
    ring

/-- Non-vacuity benchmark witness on the non-square Stiefel manifold $\mathrm{St}(3, 2)$: the
canonical coordinate frame `Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.1 = j.1 then 1 else 0`
belongs to `Matrix.stiefelMatrixSet (Fin 3) (Fin 2)`, and its PCA reconstruction anomaly score on
any $x \in \mathbb{R}^3$ equals the squared residual coordinate $(x_2)^2$. -/
theorem exists_stiefel_benchmark_anomalyReconScore :
    ∃ Z : Matrix (Fin 3) (Fin 2) ℝ,
      Z ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), anomalyReconScore Z x = (x 2) ^ 2 := by
  let Z₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  have hZ : Z₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [Z₀, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Z₀, hZ, fun x ↦ ?_⟩
  rw [anomalyReconScore_eq_norm_sq_sub hZ, euclidean_norm_sq_ofLp, euclidean_norm_sq_toLp]
  simp [Z₀, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  ring

end AnomalyScoreAndMetrics

end Papers.arxiv_2503_23981
