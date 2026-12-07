module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Optimization.FirstOrder.AndersonAcceleration
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2508_08062.PDHGState

/-!
# Symmetric PDHG Metric Operator, Monotone Inclusion, KKT Equivalence, and Residual Convergence

Formalization of the symmetric Chambolle–Pock PDHG metric operator, monotone-inclusion
characterization, fixed-point / KKT solution equivalence, metric firm non-expansiveness, and
vanilla PDHG residual convergence (Theorem 1, `INFORMS-IJOC-Template.tex:489–496`, and
Supplementary Material Section 0.3, `INFORMS-IJOC-Template.tex:1532–1555`) from Section 3 of
Zhou–Cipolla–Vuong, *"Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP"*
(`arXiv:2508.08062`, dated 2026-07-10).

## Main declarations

- **Symmetric preconditioner and paper matrix**: `LPBoxProblem.pdhgMetricOp`,
  `LPBoxProblem.pdhgMetricMatrix`, `LPBoxProblem.paperMetricMatrix`,
  `LPBoxProblem.pdhgMetricLowerBound`, `LPBoxProblem.pdhgMetricUpperBound`,
  `LPBoxProblem.isMetricOperator_pdhgMetricOp`.
- **Monotone inclusion and firm non-expansiveness**: `LPBoxProblem.pdhgMonotoneOp`,
  `LPBoxProblem.pdhgOp_eq_iff_mem_pdhgMonotoneOp`, `LPBoxProblem.monotone_pdhgMonotoneOp`,
  `LPBoxProblem.isMetricFirmlyNonexpansive_pdhgOp`.
- **KKT equivalence and Theorem 1**:
  `LPBoxProblem.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution`,
  `LPBoxProblem.tendsto_pdhg_residual_zero`.

## Formalization Notes

In Eq. (11) (`INFORMS-IJOC-Template.tex:359–381`), the block matrix
`M = [[I, τ Kᵀ], [σ K, I]]` is unsymmetric and fails to be positive definite under
`σ τ ‖K‖² < 1` when `τ ≠ σ`; the symmetric preconditioner
`M̃ = diag(τ⁻¹ I, σ⁻¹ I) M = [[τ⁻¹ I, Kᵀ], [K, σ⁻¹ I]]` (`LPBoxProblem.pdhgMetricOp`) yields the
exact same PDHG fixed-point operator `T`, is symmetric positive definite whenever `τ, σ > 0` and
`σ τ ‖K‖² < 1`, and coincides with `τ⁻¹ M` when `τ = σ`. Similarly, the lower-right block of
the monotone operator matching Eq. (8b) (`INFORMS-IJOC-Template.tex:330`) is
`N_Y(y) - q = -B̄⁻¹(-y)`. Theorems also state explicitly the paper's tacit standing assumptions
`P.IsBoxWellPosed` (`X` nonempty), `0 < τ`, `0 < σ`, and
`(Function.fixedPoints (P.pdhgOp τ σ)).Nonempty`. See `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2508_08062

namespace LPBoxProblem

/-! ### 4. Symmetric PDHG Metric Operator, Monotone Inclusion, and Firm Non-Expansiveness -/

section MetricAndConvergence

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

private lemma toEuclideanLin_apply_coord {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (M.toEuclideanLin x).ofLp i = (M *ᵥ x.ofLp) i := rfl

private lemma inner_K_toEuclideanLin (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    ⟪P.K.toEuclideanLin x, y⟫_ℝ = ⟪x, P.Kᵀ.toEuclideanLin y⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint P.K
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj]
  exact (LinearMap.adjoint_inner_right P.K.toEuclideanLin x y).symm

/-- Symmetric Chambolle–Pock PDHG metric operator
`M̃(x, y) = (τ⁻¹ x + Kᵀ y, K x + σ⁻¹ y)` on `PDState m₁ m₂ n`. -/
noncomputable def pdhgMetricOp (τ σ : ℝ) : PDState m₁ m₂ n →L[ℝ] PDState m₁ m₂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        pdPair (τ⁻¹ • pdPrimal u + P.Kᵀ.toEuclideanLin (pdDual u))
          (P.K.toEuclideanLin (pdPrimal u) + σ⁻¹ • pdDual u)
      map_add' := fun u v ↦ pdState_ext
        (by simp [smul_add, map_add]; abel)
        (by simp [smul_add, map_add]; abel)
      map_smul' := fun r u ↦ pdState_ext
        (by simp [smul_add, smul_comm r τ⁻¹])
        (by simp [smul_add, smul_comm r σ⁻¹]) }

@[simp]
theorem pdPrimal_pdhgMetricOp (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    pdPrimal (P.pdhgMetricOp τ σ u) = τ⁻¹ • pdPrimal u + P.Kᵀ.toEuclideanLin (pdDual u) := by
  rw [pdhgMetricOp]; simp

@[simp]
theorem pdDual_pdhgMetricOp (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    pdDual (P.pdhgMetricOp τ σ u) = P.K.toEuclideanLin (pdPrimal u) + σ⁻¹ • pdDual u := by
  rw [pdhgMetricOp]; simp

/-- Explicit matrix representation `[[τ⁻¹ I, Kᵀ], [K, σ⁻¹ I]]` of `P.pdhgMetricOp τ σ`. -/
noncomputable def pdhgMetricMatrix (τ σ : ℝ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  Matrix.of fun r c ↦
    match (pdIndexEquiv m₁ m₂ n).symm r, (pdIndexEquiv m₁ m₂ n).symm c with
    | .inl i, .inl j => if i = j then τ⁻¹ else 0
    | .inl i, .inr j => P.K j i
    | .inr i, .inl j => P.K i j
    | .inr i, .inr j => if i = j then σ⁻¹ else 0

theorem pdhgMetricMatrix_def (τ σ : ℝ) :
    P.pdhgMetricMatrix τ σ =
      Matrix.of fun r c ↦
        match (pdIndexEquiv m₁ m₂ n).symm r, (pdIndexEquiv m₁ m₂ n).symm c with
        | .inl i, .inl j => if i = j then τ⁻¹ else 0
        | .inl i, .inr j => P.K j i
        | .inr i, .inl j => P.K i j
        | .inr i, .inr j => if i = j then σ⁻¹ else 0 := by rfl

/-- Raw (unsymmetrized) block matrix `M = [[I, τ Kᵀ], [σ K, I]]` associated with primal–dual
step sizes `τ` and `σ`. -/
def paperMetricMatrix (τ σ : ℝ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  Matrix.of fun r c ↦
    match (pdIndexEquiv m₁ m₂ n).symm r, (pdIndexEquiv m₁ m₂ n).symm c with
    | .inl i, .inl j => if i = j then 1 else 0
    | .inl i, .inr j => τ * P.K j i
    | .inr i, .inl j => σ * P.K i j
    | .inr i, .inr j => if i = j then 1 else 0

theorem paperMetricMatrix_def (τ σ : ℝ) :
    P.paperMetricMatrix τ σ =
      Matrix.of fun r c ↦
        match (pdIndexEquiv m₁ m₂ n).symm r, (pdIndexEquiv m₁ m₂ n).symm c with
        | .inl i, .inl j => if i = j then 1 else 0
        | .inl i, .inr j => τ * P.K j i
        | .inr i, .inl j => σ * P.K i j
        | .inr i, .inr j => if i = j then 1 else 0 := by rfl

theorem pdhgMetricMatrix_isSymm (τ σ : ℝ) : (P.pdhgMetricMatrix τ σ).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, pdhgMetricMatrix, Matrix.of_apply]
  cases (pdIndexEquiv m₁ m₂ n).symm c <;> cases (pdIndexEquiv m₁ m₂ n).symm r <;>
    simp [eq_comm]

/-- When `τ = σ ≠ 0`, the unsymmetrized block matrix `M = [[I, τ Kᵀ], [τ K, I]]` equals
`τ • P.pdhgMetricMatrix τ τ`. -/
theorem paperMetricMatrix_eq_smul_pdhgMetricMatrix_of_eq {τ : ℝ} (hτ : τ ≠ 0) :
    P.paperMetricMatrix τ τ = τ • P.pdhgMetricMatrix τ τ := by
  ext r c
  simp only [paperMetricMatrix, pdhgMetricMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  cases (pdIndexEquiv m₁ m₂ n).symm r <;> cases (pdIndexEquiv m₁ m₂ n).symm c <;>
    simp [mul_inv_cancel₀ hτ]

/-- `P.pdhgMetricMatrix τ σ` represents `P.pdhgMetricOp τ σ` on `PDState m₁ m₂ n`. -/
theorem toEuclideanLin_pdhgMetricMatrix (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    (P.pdhgMetricMatrix τ σ).toEuclideanLin u = P.pdhgMetricOp τ σ u := by
  refine pdState_ext ?_ ?_
  · ext i
    rw [pdPrimal_pdhgMetricOp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pdPrimal_apply, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    change ∑ c : Fin (n + (m₁ + m₂)), P.pdhgMetricMatrix τ σ (pdIndexEquiv m₁ m₂ n (.inl i)) c *
      u c = τ⁻¹ * pdPrimal u i + ∑ j : Fin m₁ ⊕ Fin m₂, P.Kᵀ i j * pdDual u j
    rw [← Equiv.sum_comp (pdIndexEquiv m₁ m₂ n), Fintype.sum_sum_type]
    simp [pdhgMetricMatrix, pdPrimal_apply, pdDual_apply, Matrix.transpose_apply]
  · ext i
    rw [pdDual_pdhgMetricOp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pdDual_apply, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    change ∑ c : Fin (n + (m₁ + m₂)), P.pdhgMetricMatrix τ σ (pdIndexEquiv m₁ m₂ n (.inr i)) c *
      u c = (∑ j : Fin n, P.K i j * pdPrimal u j) + σ⁻¹ * pdDual u i
    rw [← Equiv.sum_comp (pdIndexEquiv m₁ m₂ n), Fintype.sum_sum_type]
    simp [pdhgMetricMatrix, pdPrimal_apply, pdDual_apply]

/-- Explicit lower spectral bound `(1 - √(στ) ‖K‖₂) * min(τ⁻¹, σ⁻¹)` for `P.pdhgMetricOp τ σ`. -/
noncomputable def pdhgMetricLowerBound (τ σ : ℝ) : ℝ :=
  (1 - Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖)) * min τ⁻¹ σ⁻¹

theorem pdhgMetricLowerBound_def (τ σ : ℝ) :
    P.pdhgMetricLowerBound τ σ =
      (1 - Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖)) * min τ⁻¹ σ⁻¹ := by
  rfl

/-- Explicit upper spectral bound `(1 + √(στ) ‖K‖₂) * max(τ⁻¹, σ⁻¹)` for `P.pdhgMetricOp τ σ`. -/
noncomputable def pdhgMetricUpperBound (τ σ : ℝ) : ℝ :=
  (1 + Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖)) * max τ⁻¹ σ⁻¹

theorem pdhgMetricUpperBound_def (τ σ : ℝ) :
    P.pdhgMetricUpperBound τ σ =
      (1 + Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖)) * max τ⁻¹ σ⁻¹ := by
  rfl

/-- Whenever `0 < τ`, `0 < σ`, and `σ τ ‖K‖₂² < 1`, `P.pdhgMetricOp τ σ` is a symmetric
positive-definite metric operator (`MonotoneOperator.IsMetricOperator`). -/
theorem isMetricOperator_pdhgMetricOp {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1) :
    MonotoneOperator.IsMetricOperator (P.pdhgMetricOp τ σ)
      (P.pdhgMetricLowerBound τ σ) (P.pdhgMetricUpperBound τ σ) := by
  set α : ℝ := Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖)
  have hα_nn : 0 ≤ α := by
    open scoped Matrix.Norms.L2Operator in positivity
  have hα_sq : α ^ 2 = σ * τ * (open scoped Matrix.Norms.L2Operator in ‖P.K‖) ^ 2 := by
    dsimp only [α]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hσ.le hτ.le)]
  have hα_lt : α < 1 := by
    have : α ^ 2 < 1 ^ 2 := by rw [one_pow, hα_sq]; exact hstep
    nlinarith
  have hsymm : (P.pdhgMetricOp τ σ).toLinearMap.IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_eq_inner_pdPrimal_add_pdDual (P.pdhgMetricOp τ σ u) v,
      inner_eq_inner_pdPrimal_add_pdDual u (P.pdhgMetricOp τ σ v),
      pdPrimal_pdhgMetricOp, pdDual_pdhgMetricOp, pdPrimal_pdhgMetricOp, pdDual_pdhgMetricOp]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [P.inner_K_toEuclideanLin (pdPrimal u) (pdDual v),
      real_inner_comm (P.K.toEuclideanLin (pdPrimal v)) (pdDual u),
      P.inner_K_toEuclideanLin (pdPrimal v) (pdDual u),
      real_inner_comm (pdPrimal v) (P.Kᵀ.toEuclideanLin (pdDual u))]
    ring
  have hquad : ∀ u : PDState m₁ m₂ n,
      ⟪u, P.pdhgMetricOp τ σ u⟫_ℝ =
        τ⁻¹ * ‖pdPrimal u‖ ^ 2 + 2 * ⟪P.K.toEuclideanLin (pdPrimal u), pdDual u⟫_ℝ +
          σ⁻¹ * ‖pdDual u‖ ^ 2 := fun u ↦ by
    rw [inner_eq_inner_pdPrimal_add_pdDual, pdPrimal_pdhgMetricOp, pdDual_pdhgMetricOp]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← P.inner_K_toEuclideanLin (pdPrimal u) (pdDual u),
      real_inner_comm (pdDual u) (P.K.toEuclideanLin (pdPrimal u))]
    ring
  have hcross : ∀ u : PDState m₁ m₂ n,
      |2 * ⟪P.K.toEuclideanLin (pdPrimal u), pdDual u⟫_ℝ| ≤
        α * (τ⁻¹ * ‖pdPrimal u‖ ^ 2 + σ⁻¹ * ‖pdDual u‖ ^ 2) := fun u ↦ by
    have hK : ‖P.K.toEuclideanLin (pdPrimal u)‖ ≤
        (open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖ := by
      open scoped Matrix.Norms.L2Operator in
      have hmul := Matrix.l2_opNorm_mulVec P.K (pdPrimal u)
      have heq : (EuclideanSpace.equiv (Fin m₁ ⊕ Fin m₂) ℝ).symm (P.K *ᵥ (pdPrimal u).ofLp) =
          P.K.toEuclideanLin (pdPrimal u) := by
        ext j; rfl
      rwa [heq] at hmul
    have hcs : |⟪P.K.toEuclideanLin (pdPrimal u), pdDual u⟫_ℝ| ≤
        (open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖ * ‖pdDual u‖ := by
      calc |⟪P.K.toEuclideanLin (pdPrimal u), pdDual u⟫_ℝ|
          ≤ ‖P.K.toEuclideanLin (pdPrimal u)‖ * ‖pdDual u‖ := abs_real_inner_le_norm _ _
        _ ≤ ((open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖) * ‖pdDual u‖ :=
            mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    have hamgm : 2 * (‖pdPrimal u‖ / Real.sqrt τ) * (‖pdDual u‖ / Real.sqrt σ) ≤
        τ⁻¹ * ‖pdPrimal u‖ ^ 2 + σ⁻¹ * ‖pdDual u‖ ^ 2 := by
      have hsq : 0 ≤ (‖pdPrimal u‖ / Real.sqrt τ - ‖pdDual u‖ / Real.sqrt σ) ^ 2 := sq_nonneg _
      have hτsq : (‖pdPrimal u‖ / Real.sqrt τ) ^ 2 = τ⁻¹ * ‖pdPrimal u‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hτ.le, div_eq_inv_mul]
      have hσsq : (‖pdDual u‖ / Real.sqrt σ) ^ 2 = σ⁻¹ * ‖pdDual u‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hσ.le, div_eq_inv_mul]
      nlinarith
    have hsqrt : Real.sqrt (σ * τ) * (‖pdPrimal u‖ / Real.sqrt τ * (‖pdDual u‖ / Real.sqrt σ)) =
        ‖pdPrimal u‖ * ‖pdDual u‖ := by
      rw [Real.sqrt_mul hσ.le]
      field_simp [(Real.sqrt_pos.mpr hτ).ne', (Real.sqrt_pos.mpr hσ).ne']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod : 2 * ((open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖ * ‖pdDual u‖) =
        α * (2 * (‖pdPrimal u‖ / Real.sqrt τ) * (‖pdDual u‖ / Real.sqrt σ)) := by
      dsimp only [α]
      calc 2 * ((open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖ * ‖pdDual u‖)
          = 2 * (open scoped Matrix.Norms.L2Operator in ‖P.K‖) * (‖pdPrimal u‖ * ‖pdDual u‖) := by
              ring
        _ = 2 * (open scoped Matrix.Norms.L2Operator in ‖P.K‖) *
              (Real.sqrt (σ * τ) * (‖pdPrimal u‖ / Real.sqrt τ * (‖pdDual u‖ / Real.sqrt σ))) := by
              rw [hsqrt]
        _ = Real.sqrt (σ * τ) * (open scoped Matrix.Norms.L2Operator in ‖P.K‖) *
              (2 * (‖pdPrimal u‖ / Real.sqrt τ) * (‖pdDual u‖ / Real.sqrt σ)) := by ring
    calc 2 * |⟪P.K.toEuclideanLin (pdPrimal u), pdDual u⟫_ℝ|
        ≤ 2 * ((open scoped Matrix.Norms.L2Operator in ‖P.K‖) * ‖pdPrimal u‖ * ‖pdDual u‖) := by
            linarith
      _ = α * (2 * (‖pdPrimal u‖ / Real.sqrt τ) * (‖pdDual u‖ / Real.sqrt σ)) := hprod
      _ ≤ α * (τ⁻¹ * ‖pdPrimal u‖ ^ 2 + σ⁻¹ * ‖pdDual u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hamgm hα_nn
  refine
    { isSymmetric := hsymm
      pos_lower := mul_pos (sub_pos.mpr hα_lt) (lt_min (inv_pos.mpr hτ) (inv_pos.mpr hσ))
      lower_le := fun u ↦ ?_
      le_upper := fun u ↦ ?_ }
  · rw [pdhgMetricLowerBound_def, norm_sq_eq_pdPrimal_add_pdDual u, hquad u]
    have hlow_ab := (abs_le.mp (hcross u)).1
    have hmin_x : min τ⁻¹ σ⁻¹ * ‖pdPrimal u‖ ^ 2 ≤ τ⁻¹ * ‖pdPrimal u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hmin_y : min τ⁻¹ σ⁻¹ * ‖pdDual u‖ ^ 2 ≤ σ⁻¹ * ‖pdDual u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h1 : (1 - α) * (min τ⁻¹ σ⁻¹ * (‖pdPrimal u‖ ^ 2 + ‖pdDual u‖ ^ 2)) ≤
        (1 - α) * (τ⁻¹ * ‖pdPrimal u‖ ^ 2 + σ⁻¹ * ‖pdDual u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hα_lt.le)
    nlinarith
  · rw [pdhgMetricUpperBound_def, norm_sq_eq_pdPrimal_add_pdDual u, hquad u]
    have hup_ab := (abs_le.mp (hcross u)).2
    have hmax_x : τ⁻¹ * ‖pdPrimal u‖ ^ 2 ≤ max τ⁻¹ σ⁻¹ * ‖pdPrimal u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hmax_y : σ⁻¹ * ‖pdDual u‖ ^ 2 ≤ max τ⁻¹ σ⁻¹ * ‖pdDual u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have h1 : (1 + α) * (τ⁻¹ * ‖pdPrimal u‖ ^ 2 + σ⁻¹ * ‖pdDual u‖ ^ 2) ≤
        (1 + α) * (max τ⁻¹ σ⁻¹ * (‖pdPrimal u‖ ^ 2 + ‖pdDual u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

/-- Primal–dual monotone KKT operator
`Ã(x, y) = (c + N_X(x) - Kᵀ y, K x + N_Y(y) - q)` on `PDState m₁ m₂ n`. -/
def pdhgMonotoneOp (u : PDState m₁ m₂ n) : Set (PDState m₁ m₂ n) :=
  {v | pdPrimal v + P.Kᵀ.toEuclideanLin (pdDual u) - WithLp.toLp 2 P.c ∈
        VariationalAnalysis.convexNormalCone P.primalBox (pdPrimal u) ∧
      pdDual v - P.K.toEuclideanLin (pdPrimal u) + WithLp.toLp 2 P.q ∈
        VariationalAnalysis.convexNormalCone P.dualCone (pdDual u)}

theorem pdhgMonotoneOp_def (u : PDState m₁ m₂ n) :
    P.pdhgMonotoneOp u =
      {v | pdPrimal v + P.Kᵀ.toEuclideanLin (pdDual u) - WithLp.toLp 2 P.c ∈
            VariationalAnalysis.convexNormalCone P.primalBox (pdPrimal u) ∧
          pdDual v - P.K.toEuclideanLin (pdPrimal u) + WithLp.toLp 2 P.q ∈
            VariationalAnalysis.convexNormalCone P.dualCone (pdDual u)} := by rfl

@[simp, grind =]
theorem mem_pdhgMonotoneOp_iff {u v : PDState m₁ m₂ n} :
    v ∈ P.pdhgMonotoneOp u ↔
      pdPrimal v + P.Kᵀ.toEuclideanLin (pdDual u) - WithLp.toLp 2 P.c ∈
          VariationalAnalysis.convexNormalCone P.primalBox (pdPrimal u) ∧
        pdDual v - P.K.toEuclideanLin (pdPrimal u) + WithLp.toLp 2 P.q ∈
          VariationalAnalysis.convexNormalCone P.dualCone (pdDual u) := by
  exact Iff.rfl

private lemma smul_mem_convexNormalCone_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {x v : E} {α : ℝ} (hα : 0 < α) :
    α • v ∈ VariationalAnalysis.convexNormalCone C x ↔
      v ∈ VariationalAnalysis.convexNormalCone C x := by
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, inner_smul_left, conj_trivial]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  constructor
  · intro h; nlinarith
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos hα.le h

/-- Exact preconditioned-resolvent equivalence `uNext = T u ↔ M̃(u - uNext) ∈ Ã(uNext)`. -/
theorem pdhgOp_eq_iff_mem_pdhgMonotoneOp (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) {u uNext : PDState m₁ m₂ n} :
    uNext = P.pdhgOp τ σ u ↔ P.pdhgMetricOp τ σ (u - uNext) ∈ P.pdhgMonotoneOp uNext := by
  rw [P.mem_pdhgMonotoneOp_iff, pdPrimal_pdhgMetricOp, pdDual_pdhgMetricOp, pdPrimal_sub,
    pdDual_sub]
  have hprimal :
      pdPrimal uNext = P.pdhgXUpdate τ (pdPrimal u) (pdDual u) ↔
        τ⁻¹ • (pdPrimal u - pdPrimal uNext) + P.Kᵀ.toEuclideanLin (pdDual u - pdDual uNext) +
            P.Kᵀ.toEuclideanLin (pdDual uNext) - WithLp.toLp 2 P.c ∈
          VariationalAnalysis.convexNormalCone P.primalBox (pdPrimal uNext) := by
    rw [pdhgXUpdate_def, P.eq_projPrimal_iff_mem_convexNormalCone hBox]
    have heq :
        τ • (τ⁻¹ • (pdPrimal u - pdPrimal uNext) + P.Kᵀ.toEuclideanLin (pdDual u - pdDual uNext) +
            P.Kᵀ.toEuclideanLin (pdDual uNext) - WithLp.toLp 2 P.c) =
          pdPrimal u - τ • WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ (pdDual u).ofLp) - pdPrimal uNext := by
      have hKadd : P.Kᵀ.toEuclideanLin (pdDual u - pdDual uNext) +
          P.Kᵀ.toEuclideanLin (pdDual uNext) = P.Kᵀ.toEuclideanLin (pdDual u) := by
        rw [← map_add, sub_add_cancel]
      have hre :
          τ⁻¹ • (pdPrimal u - pdPrimal uNext) + P.Kᵀ.toEuclideanLin (pdDual u - pdDual uNext) +
            P.Kᵀ.toEuclideanLin (pdDual uNext) - WithLp.toLp 2 P.c =
          τ⁻¹ • (pdPrimal u - pdPrimal uNext) + P.Kᵀ.toEuclideanLin (pdDual u) -
            WithLp.toLp 2 P.c := by
        rw [add_assoc (τ⁻¹ • (pdPrimal u - pdPrimal uNext)), hKadd]
      rw [hre]
      ext i
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
        toEuclideanLin_apply_coord, Pi.sub_apply]
      field_simp [hτ.ne']
      ring
    rw [← heq, smul_mem_convexNormalCone_iff hτ]
  have hdual :
      pdDual uNext = P.pdhgYUpdate σ (pdPrimal u) (pdPrimal uNext) (pdDual u) ↔
        P.K.toEuclideanLin (pdPrimal u - pdPrimal uNext) + σ⁻¹ • (pdDual u - pdDual uNext) -
            P.K.toEuclideanLin (pdPrimal uNext) + WithLp.toLp 2 P.q ∈
          VariationalAnalysis.convexNormalCone P.dualCone (pdDual uNext) := by
    rw [pdhgYUpdate_def, P.eq_projDual_iff_mem_convexNormalCone]
    have heq :
        σ • (P.K.toEuclideanLin (pdPrimal u - pdPrimal uNext) + σ⁻¹ • (pdDual u - pdDual uNext) -
            P.K.toEuclideanLin (pdPrimal uNext) + WithLp.toLp 2 P.q) =
          pdDual u + σ • WithLp.toLp 2 (P.q - P.K *ᵥ ((2 : ℝ) • pdPrimal uNext - pdPrimal u).ofLp) -
            pdDual uNext := by
      have hKlin : P.K.toEuclideanLin (pdPrimal u - pdPrimal uNext) -
          P.K.toEuclideanLin (pdPrimal uNext) =
            -P.K.toEuclideanLin ((2 : ℝ) • pdPrimal uNext - pdPrimal u) := by
        rw [← map_sub, ← map_neg]
        congr 1
        rw [two_smul]
        abel
      have hre : P.K.toEuclideanLin (pdPrimal u - pdPrimal uNext) +
          σ⁻¹ • (pdDual u - pdDual uNext) - P.K.toEuclideanLin (pdPrimal uNext) +
          WithLp.toLp 2 P.q =
          -P.K.toEuclideanLin ((2 : ℝ) • pdPrimal uNext - pdPrimal u) +
            σ⁻¹ • (pdDual u - pdDual uNext) + WithLp.toLp 2 P.q := by
        rw [← hKlin]; abel
      rw [hre]
      ext j
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
        toEuclideanLin_apply_coord, Pi.sub_apply]
      field_simp [hσ.ne']
      ring
    rw [← heq, smul_mem_convexNormalCone_iff hσ]
  constructor
  · intro h
    have hx : pdPrimal uNext = P.pdhgXUpdate τ (pdPrimal u) (pdDual u) := by
      rw [h, pdPrimal_pdhgOp]
    have hy : pdDual uNext = P.pdhgYUpdate σ (pdPrimal u) (pdPrimal uNext) (pdDual u) := by
      rw [hx, h, pdDual_pdhgOp]
    exact ⟨hprimal.mp hx, hdual.mp hy⟩
  · rintro ⟨hp, hd⟩
    have hx := hprimal.mpr hp
    have hy := hdual.mpr hd
    refine pdState_ext ?_ ?_
    · rw [pdPrimal_pdhgOp]; exact hx
    · rw [pdDual_pdhgOp, ← hx]; exact hy

/-- Monotonicity of `P.pdhgMonotoneOp`: for `v₁ ∈ Ã(u₁)` and `v₂ ∈ Ã(u₂)`,
`0 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ`. -/
theorem monotone_pdhgMonotoneOp {u₁ u₂ v₁ v₂ : PDState m₁ m₂ n}
    (h₁ : v₁ ∈ P.pdhgMonotoneOp u₁) (h₂ : v₂ ∈ P.pdhgMonotoneOp u₂) :
    0 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ := by
  obtain ⟨hp1, hd1⟩ := P.mem_pdhgMonotoneOp_iff.mp h₁
  obtain ⟨hp2, hd2⟩ := P.mem_pdhgMonotoneOp_iff.mp h₂
  have hp_mem1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp1).1
  have hp_mem2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp2).1
  have hd_mem1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd1).1
  have hd_mem2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd2).1
  have hpx1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp1).2 (pdPrimal u₂) hp_mem2
  have hpx2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp2).2 (pdPrimal u₁) hp_mem1
  have hdy1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd1).2 (pdDual u₂) hd_mem2
  have hdy2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd2).2 (pdDual u₁) hd_mem1
  have hp_mono : 0 ≤ ⟪pdPrimal (v₁ - v₂) + P.Kᵀ.toEuclideanLin (pdDual (u₁ - u₂)),
      pdPrimal (u₁ - u₂)⟫_ℝ := by
    have hsum : ⟪(pdPrimal v₁ + P.Kᵀ.toEuclideanLin (pdDual u₁) - WithLp.toLp 2 P.c) -
          (pdPrimal v₂ + P.Kᵀ.toEuclideanLin (pdDual u₂) - WithLp.toLp 2 P.c),
        pdPrimal u₁ - pdPrimal u₂⟫_ℝ ≥ 0 := by
      rw [inner_sub_left, show pdPrimal u₁ - pdPrimal u₂ = -(pdPrimal u₂ - pdPrimal u₁) by abel,
        inner_neg_right]
      have hneg2 : ⟪pdPrimal v₂ + P.Kᵀ.toEuclideanLin (pdDual u₂) - WithLp.toLp 2 P.c,
          -(pdPrimal u₂ - pdPrimal u₁)⟫_ℝ =
          ⟪pdPrimal v₂ + P.Kᵀ.toEuclideanLin (pdDual u₂) - WithLp.toLp 2 P.c,
            pdPrimal u₁ - pdPrimal u₂⟫_ℝ := by
        rw [neg_sub]
      linarith
    have hEq : (pdPrimal v₁ + P.Kᵀ.toEuclideanLin (pdDual u₁) - WithLp.toLp 2 P.c) -
        (pdPrimal v₂ + P.Kᵀ.toEuclideanLin (pdDual u₂) - WithLp.toLp 2 P.c) =
        pdPrimal (v₁ - v₂) + P.Kᵀ.toEuclideanLin (pdDual (u₁ - u₂)) := by
      rw [pdPrimal_sub, pdDual_sub, map_sub]; abel
    rwa [hEq, ← pdPrimal_sub] at hsum
  have hd_mono : 0 ≤ ⟪pdDual (v₁ - v₂) - P.K.toEuclideanLin (pdPrimal (u₁ - u₂)),
      pdDual (u₁ - u₂)⟫_ℝ := by
    have hsum : ⟪(pdDual v₁ - P.K.toEuclideanLin (pdPrimal u₁) + WithLp.toLp 2 P.q) -
          (pdDual v₂ - P.K.toEuclideanLin (pdPrimal u₂) + WithLp.toLp 2 P.q),
        pdDual u₁ - pdDual u₂⟫_ℝ ≥ 0 := by
      rw [inner_sub_left, show pdDual u₁ - pdDual u₂ = -(pdDual u₂ - pdDual u₁) by abel,
        inner_neg_right]
      have hneg2 : ⟪pdDual v₂ - P.K.toEuclideanLin (pdPrimal u₂) + WithLp.toLp 2 P.q,
          -(pdDual u₂ - pdDual u₁)⟫_ℝ =
          ⟪pdDual v₂ - P.K.toEuclideanLin (pdPrimal u₂) + WithLp.toLp 2 P.q,
            pdDual u₁ - pdDual u₂⟫_ℝ := by
        rw [neg_sub]
      linarith
    have hEq : (pdDual v₁ - P.K.toEuclideanLin (pdPrimal u₁) + WithLp.toLp 2 P.q) -
        (pdDual v₂ - P.K.toEuclideanLin (pdPrimal u₂) + WithLp.toLp 2 P.q) =
        pdDual (v₁ - v₂) - P.K.toEuclideanLin (pdPrimal (u₁ - u₂)) := by
      rw [pdDual_sub, pdPrimal_sub, map_sub]; abel
    rwa [hEq, ← pdDual_sub] at hsum
  rw [inner_add_left] at hp_mono
  rw [inner_sub_left] at hd_mono
  rw [inner_eq_inner_pdPrimal_add_pdDual]
  have hcancel : ⟪P.Kᵀ.toEuclideanLin (pdDual (u₁ - u₂)), pdPrimal (u₁ - u₂)⟫_ℝ =
      ⟪P.K.toEuclideanLin (pdPrimal (u₁ - u₂)), pdDual (u₁ - u₂)⟫_ℝ := by
    rw [real_inner_comm, ← P.inner_K_toEuclideanLin]
  linarith

/-- Whenever `P.IsBoxWellPosed`, `0 < τ`, `0 < σ`, and `σ τ ‖K‖₂² < 1`, the PDHG operator
`P.pdhgOp τ σ` is `P.pdhgMetricOp τ σ`-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_pdhgOp (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1) :
    Optimization.IsMetricFirmlyNonexpansive (P.pdhgMetricOp τ σ) (P.pdhgOp τ σ) := by
  have hM := P.isMetricOperator_pdhgMetricOp hτ hσ hstep
  rw [Optimization.isMetricFirmlyNonexpansive_iff]
  intro u₁ u₂
  have h1 : P.pdhgMetricOp τ σ (u₁ - P.pdhgOp τ σ u₁) ∈ P.pdhgMonotoneOp (P.pdhgOp τ σ u₁) :=
    (P.pdhgOp_eq_iff_mem_pdhgMonotoneOp hBox hτ hσ).mp rfl
  have h2 : P.pdhgMetricOp τ σ (u₂ - P.pdhgOp τ σ u₂) ∈ P.pdhgMonotoneOp (P.pdhgOp τ σ u₂) :=
    (P.pdhgOp_eq_iff_mem_pdhgMonotoneOp hBox hτ hσ).mp rfl
  have hmono := P.monotone_pdhgMonotoneOp h1 h2
  have hdiff : P.pdhgMetricOp τ σ (u₁ - P.pdhgOp τ σ u₁) -
      P.pdhgMetricOp τ σ (u₂ - P.pdhgOp τ σ u₂) =
      P.pdhgMetricOp τ σ (u₁ - u₂) - P.pdhgMetricOp τ σ (P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂) := by
    simp only [← map_sub]
    congr 1
    abel
  rw [hdiff, inner_sub_left] at hmono
  have hc1 : ⟪P.pdhgMetricOp τ σ (u₁ - u₂), P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂⟫_ℝ =
      ⟪P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂, P.pdhgMetricOp τ σ (u₁ - u₂)⟫_ℝ :=
    real_inner_comm _ _
  have hc2 : ⟪P.pdhgMetricOp τ σ (P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂),
      P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂⟫_ℝ =
      ⟪P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂,
        P.pdhgMetricOp τ σ (P.pdhgOp τ σ u₁ - P.pdhgOp τ σ u₂)⟫_ℝ :=
    real_inner_comm _ _
  rw [MonotoneOperator.metricNorm_sq hM]
  linarith

/-- Fixed points of `P.pdhgOp τ σ` are precisely the zeros of `P.pdhgMonotoneOp`. -/
theorem mem_fixedPoints_pdhgOp_iff_zero_mem_pdhgMonotoneOp (hBox : P.IsBoxWellPosed) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) {u : PDState m₁ m₂ n} :
    u ∈ Function.fixedPoints (P.pdhgOp τ σ) ↔ (0 : PDState m₁ m₂ n) ∈ P.pdhgMonotoneOp u := by
  rw [Function.mem_fixedPoints_iff, eq_comm, P.pdhgOp_eq_iff_mem_pdhgMonotoneOp hBox hτ hσ,
    sub_self, map_zero]

/-- Exact equivalence between fixed points of `P.pdhgOp τ σ` and KKT solutions of `P`:
`u ∈ Fix(T)` iff `(pdPrimal u, pdDual u)` extends to a KKT optimal solution `(x, y, λ⁺, λ⁻)`. -/
theorem mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution (hBox : P.IsBoxWellPosed) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) {u : PDState m₁ m₂ n} :
    u ∈ Function.fixedPoints (P.pdhgOp τ σ) ↔
      ∃ lamPlus lamMinus : Fin n → ℝ, P.IsKKTSolution (pdPrimal u) (pdDual u) lamPlus lamMinus := by
  rw [P.mem_fixedPoints_pdhgOp_iff_zero_mem_pdhgMonotoneOp hBox hτ hσ, P.mem_pdhgMonotoneOp_iff]
  simp only [pdPrimal_zero, pdDual_zero, zero_add, zero_sub]
  constructor
  · rintro ⟨hp, hd⟩
    set x := pdPrimal u
    set y := pdDual u
    set lam : Fin n → ℝ := P.c - P.Kᵀ *ᵥ y.ofLp
    let lamPlus : Fin n → ℝ := fun i ↦ max (lam i) 0
    let lamMinus : Fin n → ℝ := fun i ↦ max (-lam i) 0
    have hx_mem : x ∈ P.primalBox := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp).1
    have hy_mem : y ∈ P.dualCone := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd).1
    have hneg_lam : -(WithLp.toLp 2 lam) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal P.primalBox) x := by
      rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone]
      have hEq : -(WithLp.toLp 2 lam) = P.Kᵀ.toEuclideanLin y - WithLp.toLp 2 P.c := by
        ext i; simp [lam, toEuclideanLin_apply_coord]
      rwa [hEq]
    have hlam_cone : WithLp.toLp 2 lam ∈ P.dualBoundCone :=
      P.mem_dualBoundCone_of_neg_mem_subdifferential_indicator_primalBox hx_mem hneg_lam
    have hd_all := (VariationalAnalysis.mem_convexNormalCone_iff.mp hd).2
    have hG_feas : ∀ i : Fin m₁, P.h i ≤ (P.G *ᵥ x.ofLp) i := fun i ↦ by
      classical
      let z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
        WithLp.toLp 2 fun j ↦ if j = .inl i then y (.inl i) + 1 else y j
      have hz : z ∈ P.dualCone := P.mem_dualCone_iff.mpr fun k ↦ by
        change (if Sum.inl k = Sum.inl i then y (.inl i) + 1 else y (.inl k)) ≥ 0
        split_ifs
        · linarith [P.mem_dualCone_iff.mp hy_mem i]
        · exact P.mem_dualCone_iff.mp hy_mem k
      have hineq := hd_all z hz
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial] at hineq
      rw [Finset.sum_eq_single (Sum.inl i)] at hineq
      · simp only [z, ite_true, add_sub_cancel_left, one_mul, toEuclideanLin_apply_coord,
          P.K_mulVec_inl, P.q_inl] at hineq
        linarith
      · intro j _ hj; simp [z, hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hA_feas : P.A *ᵥ x.ofLp = P.b := by
      classical
      ext i
      have hle : (P.A *ᵥ x.ofLp) i ≤ P.b i := by
        let z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
          WithLp.toLp 2 fun j ↦ if j = .inr i then y (.inr i) - 1 else y j
        have hz : z ∈ P.dualCone := P.mem_dualCone_iff.mpr fun k ↦ by
          change (if Sum.inl k = Sum.inr i then y (.inr i) - 1 else y (.inl k)) ≥ 0
          simp [P.mem_dualCone_iff.mp hy_mem k]
        have hineq := hd_all z hz
        simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
          RCLike.inner_apply, conj_trivial] at hineq
        rw [Finset.sum_eq_single (Sum.inr i)] at hineq
        · simp only [z, ite_true, sub_sub_cancel_left, neg_mul, one_mul, toEuclideanLin_apply_coord,
            P.K_mulVec_inr, P.q_inr] at hineq
          linarith
        · intro j _ hj; simp [z, hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hge : P.b i ≤ (P.A *ᵥ x.ofLp) i := by
        let z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
          WithLp.toLp 2 fun j ↦ if j = .inr i then y (.inr i) + 1 else y j
        have hz : z ∈ P.dualCone := P.mem_dualCone_iff.mpr fun k ↦ by
          change (if Sum.inl k = Sum.inr i then y (.inr i) + 1 else y (.inl k)) ≥ 0
          simp [P.mem_dualCone_iff.mp hy_mem k]
        have hineq := hd_all z hz
        simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
          RCLike.inner_apply, conj_trivial] at hineq
        rw [Finset.sum_eq_single (Sum.inr i)] at hineq
        · simp only [z, ite_true, add_sub_cancel_left, one_mul, toEuclideanLin_apply_coord,
            P.K_mulVec_inr, P.q_inr] at hineq
          linarith
        · intro j _ hj; simp [z, hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      linarith
    have hcomp_ineq : ∀ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0 := fun i ↦ by
      classical
      let z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
        WithLp.toLp 2 fun j ↦ if j = .inl i then 0 else y j
      have hz : z ∈ P.dualCone := P.mem_dualCone_iff.mpr fun k ↦ by
        change (if Sum.inl k = Sum.inl i then 0 else y (.inl k)) ≥ 0
        split_ifs
        · exact le_rfl
        · exact P.mem_dualCone_iff.mp hy_mem k
      have hineq := hd_all z hz
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial] at hineq
      rw [Finset.sum_eq_single (Sum.inl i)] at hineq
      · simp only [z, ite_true, zero_sub, toEuclideanLin_apply_coord,
          P.K_mulVec_inl, P.q_inl] at hineq
        have hnn : 0 ≤ y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) :=
          mul_nonneg (P.mem_dualCone_iff.mp hy_mem i) (sub_nonneg.mpr (hG_feas i))
        linarith
      · intro j _ hj; simp [z, hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hsub_coord := (P.mem_subdifferential_indicatorEReal_primalBox_iff.mp hneg_lam).2
    refine ⟨lamPlus, lamMinus, P.isKKTSolution_iff.mpr ⟨P.isPrimalFeasible_iff.mpr
      ⟨hG_feas, hA_feas, hx_mem⟩, ?_, hcomp_ineq, ?_, ?_⟩⟩
    · refine IsDualFeasible.mk' hy_mem (fun i ↦ ⟨le_max_right _ 0, le_max_right _ 0⟩)
        (fun i hli ↦ ?_) (fun i hui ↦ ?_) (funext fun i ↦ ?_)
      · have hle0 := (mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hlam_cone i)).1 hli
        exact max_eq_right hle0
      · have hge0 := (mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hlam_cone i)).2 hui
        exact max_eq_right (by linarith)
      · dsimp only [Pi.sub_apply, lamPlus, lamMinus]
        rcases le_total 0 (lam i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]; rfl
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]; rfl
    · intro i hli
      have hbox_i := P.isBoxWellPosed_iff.mp hBox i
      have htop : P.l i ≠ ⊤ := hbox_i.2.1
      have hlt_mem : (P.l i).toReal ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) := by
        rw [BoxProjection.mem_extendedScalarInterval_iff, EReal.coe_toReal htop hli]
        exact ⟨le_rfl, hbox_i.1⟩
      have hle_x : (P.l i).toReal ≤ x i := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hli]
        exact (P.mem_primalBox_iff.mp hx_mem i).1
      have hineq := (VariationalAnalysis.mem_convexNormalCone_iff.mp (hsub_coord i)).2
        (P.l i).toReal hlt_mem
      simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply] at hineq
      by_cases hpos : 0 < lam i
      · have hzero : x i - (P.l i).toReal = 0 := by nlinarith
        rw [hzero, mul_zero]
      · rw [show lamPlus i = 0 from max_eq_right (not_lt.mp hpos), zero_mul]
    · intro i hui
      have hbox_i := P.isBoxWellPosed_iff.mp hBox i
      have hbot : P.u i ≠ ⊥ := hbox_i.2.2
      have hut_mem : (P.u i).toReal ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) := by
        rw [BoxProjection.mem_extendedScalarInterval_iff, EReal.coe_toReal hui hbot]
        exact ⟨hbox_i.1, le_rfl⟩
      have hx_le : x i ≤ (P.u i).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hui hbot]
        exact (P.mem_primalBox_iff.mp hx_mem i).2
      have hineq := (VariationalAnalysis.mem_convexNormalCone_iff.mp (hsub_coord i)).2
        (P.u i).toReal hut_mem
      simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply] at hineq
      by_cases hneg : lam i < 0
      · have hzero : (P.u i).toReal - x i = 0 := by nlinarith
        rw [hzero, mul_zero]
      · rw [show lamMinus i = 0 from max_eq_right (by linarith [not_lt.mp hneg]), zero_mul]
  · rintro ⟨lamPlus, lamMinus, hKKT⟩
    refine ⟨?_, ?_⟩
    · have hsub := hKKT.neg_lam_mem_subdifferential_indicator_primalBox hBox
      rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone] at hsub
      have hEq : P.Kᵀ.toEuclideanLin (pdDual u) - WithLp.toLp 2 P.c =
          WithLp.toLp 2 (-(lamPlus - lamMinus)) := by
        ext i
        have hstat := congrFun hKKT.isDualFeasible.transpose_mulVec_sub_eq i
        simp only [Pi.sub_apply] at hstat
        simp only [PiLp.sub_apply, Pi.neg_apply, Pi.sub_apply, toEuclideanLin_apply_coord]
        linarith
      rwa [hEq]
    · rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨hKKT.isDualFeasible.mem_dualCone, fun z hz ↦ ?_⟩
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, toEuclideanLin_apply_coord,
        P.K_mulVec_inl, P.K_mulVec_inr, P.q_inl, P.q_inr]
      have h1 : ∑ i : Fin m₁, (z (.inl i) - pdDual u (.inl i)) *
          (-(P.G *ᵥ (pdPrimal u).ofLp) i + P.h i) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have hcomp := hKKT.compSlack_ineq i
        have hge := hKKT.isPrimalFeasible.ge_h i
        have hzi := P.mem_dualCone_iff.mp hz i
        have hmul : z (.inl i) * (-(P.G *ᵥ (pdPrimal u).ofLp) i + P.h i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hzi (by linarith)
        linarith
      have h2 : ∑ i : Fin m₂, (z (.inr i) - pdDual u (.inr i)) *
          (-(P.A *ᵥ (pdPrimal u).ofLp) i + P.b i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [congrFun hKKT.isPrimalFeasible.A_mulVec_eq i]; ring
      linarith

/-- Vanilla PDHG fixed-point residual convergence: if `{u^k}` satisfies `u^{k+1} = T u^k` with
well-posed box bounds, `0 < τ`, `0 < σ`, `σ τ ‖K‖₂² < 1`, and nonempty fixed-point set, then the
fixed-point residual vanishes: `‖T u^k - u^k‖ → 0`. -/
theorem tendsto_pdhg_residual_zero (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    {u : ℕ → PDState m₁ m₂ n} (hu : ∀ k : ℕ, u (k + 1) = P.pdhgOp τ σ (u k)) :
    Tendsto (fun k : ℕ ↦ ‖P.pdhgOp τ σ (u k) - u k‖) atTop (𝓝 0) :=
  (Optimization.tendsto_sub_self_zero_of_isMetricFirmlyNonexpansive
    (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
    (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep) hFix hu).2

end MetricAndConvergence

end LPBoxProblem

end Papers.arxiv_2508_08062

end
