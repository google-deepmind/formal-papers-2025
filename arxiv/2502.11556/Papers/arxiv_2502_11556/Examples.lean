module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar, "Lyapunov-like Stability
   Inequality with an Asymmetric Matrix and Application to Suboptimal LQ Control Design",
   arXiv:2502.11556, https://arxiv.org/abs/2502.11556. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2502_11556.SuboptimalLQR

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Numerical Examples and Multi-Agent Suboptimal Consensus Protocol

This module formalizes the two numerical case studies and Remark 4 from Section 4 of Avinash Kumar,
*"Lyapunov-like Stability Inequality with an Asymmetric Matrix and application to Suboptimal Linear
Quadratic Control"* (`arXiv:2502.11556v7`), under standard Lean axioms:

1. **Unstable asymmetric-open-loop `2 × 2` LTI system (Remark 4 and Example 1)**:
   - Open-loop system data `ex1A`, `ex1B`, `ex1Q`, `ex1R`, `ex1x0` and exact rational LMI witness
     `ex1X`, `ex1Y`, `ex1W`, `ex1PUnder`, `ex1PHat`.
   - `Papers.arxiv_2502_11556.ex1_not_isHurwitzStable`,
     `Papers.arxiv_2502_11556.ex1_not_isSymm`,
     `Papers.arxiv_2502_11556.ex1_isControllable`,
     `Papers.arxiv_2502_11556.ex1_P_eq`,
     `Papers.arxiv_2502_11556.ex1_not_isSymm_P`,
     `Papers.arxiv_2502_11556.ex1_closedLoop_eq`,
     `Papers.arxiv_2502_11556.ex1_suboptimal_solution`, and
     `Papers.arxiv_2502_11556.ex1_paper_numerical_lmis`: verification that an unstable,
     asymmetric open-loop system admits an asymmetric design matrix `P = Y * X⁻¹` yielding a
     symmetric Hurwitz-stable closed-loop matrix and explicit `γ`-suboptimality
     `γ = 66125927 / 57720000`, together with strict feasibility of the paper's 4-decimal LMI
     solution.
2. **Four-agent suboptimal consensus protocol (Example 2)**:
   - Consensus error system data `ex2A`, `ex2B`, `ex2Q`, `ex2R`, `ex2e0` and relative error map
     `Papers.arxiv_2502_11556.consensusErrorVec`.
   - `Papers.arxiv_2502_11556.ex2_initial_error`,
     `Papers.arxiv_2502_11556.ex2_error_dynamics`,
     `Papers.arxiv_2502_11556.ex2_stageCost_eq`, and
     `Papers.arxiv_2502_11556.consensus_stateAgreement_of_tendsto_error_zero`: exact equivalence
     between four-agent state agreement and LQR regulation of the three relative error coordinates.
   - `Papers.arxiv_2502_11556.HasConsensusGainPattern`,
     `Papers.arxiv_2502_11556.HasConsensusDesignPattern`,
     `Papers.arxiv_2502_11556.consensusGainPattern_iff_designPattern`, and
     `Papers.arxiv_2502_11556.not_isHurwitzStable_of_isSymm_of_consensusDesignPattern`:
     characterization of the communication-topology sparsity pattern and proof that no symmetric
     design matrix `P` with the required structural pattern can stabilize the error dynamics.
   - Exact rational witness `ex2X`, `ex2Y`, `ex2W`, `ex2PUnder`, `ex2PHat`,
     `Papers.arxiv_2502_11556.ex2_suboptimal_consensus` (including asymptotic state agreement
     `|x_i(t) - x_j(t)| → 0` for all agent pairs `i, j`), and
     `Papers.arxiv_2502_11556.ex2_paper_numerical_lmis`.

## Main declarations

* `Papers.arxiv_2502_11556.ex1A`, `Papers.arxiv_2502_11556.ex1B`,
  `Papers.arxiv_2502_11556.ex1Q`, `Papers.arxiv_2502_11556.ex1R`,
  `Papers.arxiv_2502_11556.ex1x0`, `Papers.arxiv_2502_11556.ex1X`,
  `Papers.arxiv_2502_11556.ex1Y`, `Papers.arxiv_2502_11556.ex1W`,
  `Papers.arxiv_2502_11556.ex1PUnder`, `Papers.arxiv_2502_11556.ex1PHat`.
* `Papers.arxiv_2502_11556.ex1_not_isHurwitzStable`,
  `Papers.arxiv_2502_11556.ex1_not_isSymm`,
  `Papers.arxiv_2502_11556.ex1_isControllable`,
  `Papers.arxiv_2502_11556.ex1_P_eq`,
  `Papers.arxiv_2502_11556.ex1_not_isSymm_P`,
  `Papers.arxiv_2502_11556.ex1_closedLoop_eq`,
  `Papers.arxiv_2502_11556.ex1_suboptimal_solution`,
  `Papers.arxiv_2502_11556.ex1_paper_numerical_lmis`.
* `Papers.arxiv_2502_11556.ex2A`, `Papers.arxiv_2502_11556.ex2B`,
  `Papers.arxiv_2502_11556.ex2Q`, `Papers.arxiv_2502_11556.ex2R`,
  `Papers.arxiv_2502_11556.ex2e0`, `Papers.arxiv_2502_11556.consensusErrorVec`,
  `Papers.arxiv_2502_11556.HasConsensusGainPattern`,
  `Papers.arxiv_2502_11556.HasConsensusDesignPattern`.
* `Papers.arxiv_2502_11556.ex2_initial_error`,
  `Papers.arxiv_2502_11556.ex2_error_dynamics`,
  `Papers.arxiv_2502_11556.ex2_stageCost_eq`,
  `Papers.arxiv_2502_11556.consensus_stateAgreement_of_tendsto_error_zero`,
  `Papers.arxiv_2502_11556.consensusGainPattern_iff_designPattern`,
  `Papers.arxiv_2502_11556.not_isHurwitzStable_of_isSymm_of_consensusDesignPattern`.
* `Papers.arxiv_2502_11556.ex2X`, `Papers.arxiv_2502_11556.ex2Y`,
  `Papers.arxiv_2502_11556.ex2W`, `Papers.arxiv_2502_11556.ex2PUnder`,
  `Papers.arxiv_2502_11556.ex2PHat`,
  `Papers.arxiv_2502_11556.ex2_suboptimal_consensus`,
  `Papers.arxiv_2502_11556.ex2_paper_numerical_lmis`.

## Source correspondence

- Source file: `v5.tex` (`arXiv:2502.11556v7`).
- Section 3.2, Remark 4 and Section 4, Example 1: `ex1A`, `ex1B`, `ex1Q`,
  `ex1R`, `ex1x0`, `ex1X`, `ex1Y`, `ex1W`, `ex1PUnder`, `ex1PHat`, `ex1_not_isHurwitzStable`,
  `ex1_not_isSymm`, `ex1_isControllable`, `ex1_P_eq`, `ex1_not_isSymm_P`, `ex1_closedLoop_eq`,
  `ex1_suboptimal_solution`, `ex1_paper_numerical_lmis`.
- Section 4, Example 2, Eqs. (17)–(19): `ex2A`,
  `ex2B`, `ex2Q`, `ex2R`, `ex2e0`, `consensusErrorVec`, `ex2_initial_error`,
  `ex2_error_dynamics`, `ex2_stageCost_eq`, `consensus_stateAgreement_of_tendsto_error_zero`,
  `HasConsensusGainPattern`, `HasConsensusDesignPattern`,
  `consensusGainPattern_iff_designPattern`,
  `not_isHurwitzStable_of_isSymm_of_consensusDesignPattern`, `ex2X`, `ex2Y`, `ex2W`, `ex2PUnder`,
  `ex2PHat`, `ex2_suboptimal_consensus`, `ex2_paper_numerical_lmis`.
-/

@[expose] public section

open Filter
open scoped Matrix

namespace Papers.arxiv_2502_11556

/-! ### 1. Private Matrix Positivity, Inverse, and Schur Helpers -/

section PrivateHelpers

private lemma inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M_inv : Matrix ι ι ℝ} (h : M * M_inv = 1) : M⁻¹ = M_inv :=
  Matrix.inv_eq_right_inv h

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine inv_eq_of_mul_eq_one ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma suboptimalLMIBlock_posDef_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W : Matrix ι ι ℝ}
    (hR : R.PosDef) (hX : X.PosDef) :
    (suboptimalLMIBlock A B Q R X Y P_under W).PosDef ↔
      (Aᵀ * P_under + P_underᵀ * A - Q + W - P_underᵀ * B * R⁻¹ * Bᵀ * P_under -
        (1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A)).PosDef := by
  set M₁₁ : Matrix ι ι ℝ := Aᵀ * P_under + P_underᵀ * A - Q + W
  set M₁₂ : Matrix ι ι ℝ := (1 + Yᵀ * A)ᵀ
  set M₂₁ : Matrix ι ι ℝ := 1 + Yᵀ * A
  set N₁₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ X
  set N₁₂ : Matrix (ι ⊕ ι) κ ℝ := Matrix.fromRows (P_underᵀ * B) 0
  have hN₁₂H : N₁₂ᴴ = Matrix.fromCols (Bᵀ * P_under) 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [N₁₂]
    rw [Matrix.transpose_fromRows, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
  have hblk : suboptimalLMIBlock A B Q R X Y P_under W = Matrix.fromBlocks N₁₁ N₁₂ N₁₂ᴴ R := by
    rw [suboptimalLMIBlock_def, hN₁₂H]
  have hprod : N₁₂ * R⁻¹ * N₁₂ᴴ =
      Matrix.fromBlocks (P_underᵀ * B * R⁻¹ * Bᵀ * P_under) 0 0 0 := by
    rw [hN₁₂H]
    dsimp only [N₁₂]
    rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp [Matrix.mul_assoc]
  have hsub : N₁₁ - N₁₂ * R⁻¹ * N₁₂ᴴ =
      Matrix.fromBlocks (M₁₁ - P_underᵀ * B * R⁻¹ * Bᵀ * P_under) M₁₂ M₂₁ X := by
    rw [hprod]
    ext (i | i) (j | j) <;> simp [N₁₁]
  have hM₁₂H : M₁₂ᴴ = M₂₁ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [M₁₂, M₂₁]
    rw [Matrix.transpose_transpose]
  rw [hblk, posDef_fromBlocks₂₂ hR, hsub, ← hM₁₂H, posDef_fromBlocks₂₂ hX, hM₁₂H]

private lemma finTwo_posDef_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = M 1 0) (hm1 : 0 < M 0 0)
    (hm2 : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01]
  · have hquad : M 0 0 * (star v ⬝ᵥ (M *ᵥ v)) =
        (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
      ring
    have hpos_prod : 0 < M 0 0 * (star v ⬝ᵥ (M *ᵥ v)) := by
      rw [hquad]
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
        have hterm : 0 < (M 0 0 * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hm1.ne' hv0)
        simp only [hv1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact hterm
      · have h1 : 0 ≤ (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 := sq_nonneg _
        have h2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 ^ 2 :=
          mul_pos hm2 (sq_pos_of_ne_zero hv1)
        linarith
    exact pos_of_mul_pos_right hpos_prod hm1.le

private lemma finThree_posDef_of_entries {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 = M 1 0) (h02 : M 0 2 = M 2 0) (h12 : M 1 2 = M 2 1)
    (hm1 : 0 < M 0 0) (hm2 : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) (hm3 : 0 < M.det) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12]
  · set d2 : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0
    set s0 : ℝ := M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2
    set s1 : ℝ := d2 * v 1 + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * v 2
    have hquad : M 0 0 * d2 * (star v ⬝ᵥ (M *ᵥ v)) =
        d2 * s0 ^ 2 + s1 ^ 2 + M 0 0 * M.det * v 2 ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [d2, s0, s1, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
        h01, h02, h12]
      ring
    have hpos_prod : 0 < M 0 0 * d2 * (star v ⬝ᵥ (M *ᵥ v)) := by
      rw [hquad]
      by_cases hv2 : v 2 = 0
      · simp only [hv2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1, hv2])
          have hs0 : s0 = M 0 0 * v 0 := by simp [s0, hv1, hv2]
          have hs1 : s1 = 0 := by simp [s1, hv1, hv2]
          rw [hs0, hs1]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact mul_pos hm2 (sq_pos_of_ne_zero (mul_ne_zero hm1.ne' hv0))
        · have hs1 : s1 = d2 * v 1 := by simp [s1, hv2]
          rw [hs1]
          have h1 : 0 ≤ d2 * s0 ^ 2 := mul_nonneg hm2.le (sq_nonneg _)
          have h2 : 0 < (d2 * v 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hm2.ne' hv1)
          linarith
      · have h1 : 0 ≤ d2 * s0 ^ 2 := mul_nonneg hm2.le (sq_nonneg _)
        have h2 : 0 ≤ s1 ^ 2 := sq_nonneg _
        have h3 : 0 < M 0 0 * M.det * v 2 ^ 2 :=
          mul_pos (mul_pos hm1 hm3) (sq_pos_of_ne_zero hv2)
        linarith
    exact pos_of_mul_pos_right hpos_prod (mul_pos hm1 hm2).le

end PrivateHelpers

/-! ### 2. Example 1: Unstable Asymmetric-Open-Loop `2 × 2` LTI System -/

section ExampleOne

/-- Open-loop `2 × 2` state matrix `[[1, 2], [0, 2]]` for the first numerical example. -/
def ex1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![0, 2]]

/-- Definitional expansion of `ex1A`. -/
theorem ex1A_def : ex1A = Matrix.of ![![1, 2], ![0, 2]] := rfl

/-- Entrywise evaluation of `ex1A`. -/
@[simp, grind =]
theorem ex1A_apply (i j : Fin 2) : ex1A i j = ![![(1 : ℝ), 2], ![0, 2]] i j := rfl

/-- Input `2 × 2` matrix `[[4, 2], [0, 2]]` for the first numerical example. -/
def ex1B : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 2], ![0, 2]]

/-- Definitional expansion of `ex1B`. -/
theorem ex1B_def : ex1B = Matrix.of ![![4, 2], ![0, 2]] := rfl

/-- Entrywise evaluation of `ex1B`. -/
@[simp, grind =]
theorem ex1B_apply (i j : Fin 2) : ex1B i j = ![![(4 : ℝ), 2], ![0, 2]] i j := rfl

/-- State weighting matrix `10 • 1` for the first numerical example. -/
def ex1Q : Matrix (Fin 2) (Fin 2) ℝ :=
  (10 : ℝ) • 1

/-- Definitional expansion of `ex1Q`. -/
theorem ex1Q_def : ex1Q = (10 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex1Q`. -/
@[simp, grind =]
theorem ex1Q_apply (i j : Fin 2) :
    ex1Q i j = ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := rfl

/-- Control weighting matrix `(1 / 20) • 1` for the first numerical example. -/
noncomputable def ex1R : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 20 : ℝ) • 1

/-- Definitional expansion of `ex1R`. -/
theorem ex1R_def : ex1R = (1 / 20 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex1R`. -/
@[simp, grind =]
theorem ex1R_apply (i j : Fin 2) :
    ex1R i j = ((1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := rfl

/-- Initial state vector `![1 / 10, -1 / 5]` for the first numerical example. -/
noncomputable def ex1x0 : Fin 2 → ℝ :=
  ![1 / 10, -1 / 5]

/-- Definitional expansion of `ex1x0`. -/
theorem ex1x0_def : ex1x0 = ![1 / 10, -1 / 5] := rfl

/-- Coordinatewise evaluation of `ex1x0`. -/
@[simp, grind =]
theorem ex1x0_apply (i : Fin 2) : ex1x0 i = ![(1 / 10 : ℝ), -1 / 5] i := rfl

/-- Exact rational LMI variable `X = 100 • 1` for the first numerical example. -/
def ex1X : Matrix (Fin 2) (Fin 2) ℝ :=
  (100 : ℝ) • 1

/-- Definitional expansion of `ex1X`. -/
theorem ex1X_def : ex1X = (100 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex1X`. -/
@[simp, grind =]
theorem ex1X_apply (i j : Fin 2) :
    ex1X i j = ((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := rfl

/-- Exact rational LMI variable `Y = [[17 / 10, -13 / 10], [-17 / 10, 9]]` for the first
numerical example. -/
noncomputable def ex1Y : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![17 / 10, -13 / 10], ![-17 / 10, 9]]

/-- Definitional expansion of `ex1Y`. -/
theorem ex1Y_def : ex1Y = Matrix.of ![![17 / 10, -13 / 10], ![-17 / 10, 9]] := rfl

/-- Entrywise evaluation of `ex1Y`. -/
@[simp, grind =]
theorem ex1Y_apply (i j : Fin 2) :
    ex1Y i j = ![![(17 / 10 : ℝ), -13 / 10], ![-17 / 10, 9]] i j := rfl

/-- Exact rational slack matrix `W = diagonal (110, 95)` for the first numerical example. -/
def ex1W : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(110 : ℝ), 95]

/-- Definitional expansion of `ex1W`. -/
theorem ex1W_def : ex1W = Matrix.diagonal ![(110 : ℝ), 95] := rfl

/-- Entrywise evaluation of `ex1W`. -/
@[simp, grind =]
theorem ex1W_apply (i j : Fin 2) :
    ex1W i j = Matrix.diagonal ![(110 : ℝ), 95] i j := rfl

/-- Exact rational lower-bound matrix `PUnder = diagonal (0, 1)` for the first numerical
example. -/
def ex1PUnder : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(0 : ℝ), 1]

/-- Definitional expansion of `ex1PUnder`. -/
theorem ex1PUnder_def : ex1PUnder = Matrix.diagonal ![(0 : ℝ), 1] := rfl

/-- Entrywise evaluation of `ex1PUnder`. -/
@[simp, grind =]
theorem ex1PUnder_apply (i j : Fin 2) :
    ex1PUnder i j = Matrix.diagonal ![(0 : ℝ), 1] i j := rfl

/-- Exact rational Lyapunov matrix `PHat = diagonal (1375 / 111, 2375 / 208)` for the first
numerical example. -/
noncomputable def ex1PHat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1375 / 111 : ℝ), 2375 / 208]

/-- Definitional expansion of `ex1PHat`. -/
theorem ex1PHat_def : ex1PHat = Matrix.diagonal ![(1375 / 111 : ℝ), 2375 / 208] := rfl

/-- Entrywise evaluation of `ex1PHat`. -/
@[simp, grind =]
theorem ex1PHat_apply (i j : Fin 2) :
    ex1PHat i j = Matrix.diagonal ![(1375 / 111 : ℝ), 2375 / 208] i j := rfl

/-- The open-loop system matrix `ex1A` is not Hurwitz stable (its trace is `3 > 0`). -/
theorem ex1_not_isHurwitzStable : ¬ ex1A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two]
  norm_num

/-- The open-loop system matrix `ex1A` is asymmetric (`ex1A 0 1 = 2 ≠ 0 = ex1A 1 0`). -/
theorem ex1_not_isSymm : ¬ ex1A.IsSymm := by
  intro h
  have h01 := h.apply 0 1
  norm_num at h01

/-- The open-loop pair `(ex1A, ex1B)` is controllable over `ℝ`. -/
theorem ex1_isControllable : Matrix.IsControllable ex1A ex1B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hv : v = ex1B *ᵥ ![(v 0 - v 1) / 4, v 1 / 2] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hv]
  exact Matrix.mulVec_mem_reachableSubmodule ex1A ex1B _

/-- Exact rational evaluation of the asymmetric design matrix `ex1Y * ex1X⁻¹`. -/
theorem ex1_P_eq :
    ex1Y * ex1X⁻¹ = Matrix.of ![![17 / 1000, -13 / 1000], ![-17 / 1000, 9 / 100]] := by
  rw [ex1X_def, smul_one_inv (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The design matrix `ex1Y * ex1X⁻¹` is not symmetric. -/
theorem ex1_not_isSymm_P : ¬ (ex1Y * ex1X⁻¹).IsSymm := by
  rw [ex1_P_eq]
  intro h
  have h01 := h.apply 0 1
  norm_num at h01

/-- Exact rational evaluation of the closed-loop drift matrix
`ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)`, which is diagonal and symmetric. -/
theorem ex1_closedLoop_eq :
    ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹) =
      Matrix.diagonal ![-111 / 25, -104 / 25] := by
  rw [ex1_P_eq, ex1R_def, smul_one_inv (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Complete verification of the suboptimal LQR synthesis theorem on the exact rational witness
`(ex1X, ex1Y, ex1W, ex1PUnder, ex1PHat)` for `(ex1A, ex1B, ex1Q, ex1R, ex1x0)`. -/
theorem ex1_suboptimal_solution :
    ex1X.PosDef ∧
      ex1W.PosDef ∧
      (-((ex1X * ex1Aᵀ + ex1A * ex1X) - ex1Yᵀ * ex1B * ex1R⁻¹ * ex1Bᵀ -
        ex1B * ex1R⁻¹ * ex1Bᵀ * ex1Y)).PosDef ∧
      (suboptimalLMIBlock ex1A ex1B ex1Q ex1R ex1X ex1Y ex1PUnder ex1W).PosDef ∧
      (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)).IsSymm ∧
      ((ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)) * ex1PHat +
        ex1PHatᵀ * (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)) + ex1W = 0) ∧
      suboptimalCostBound (ex1Y * ex1X⁻¹) ex1PUnder ex1PHat ex1x0 = 66125927 / 57720000 ∧
      IsGammaSuboptimalLQR ex1A ex1B ex1Q ex1R 0 ex1x0 (ex1Y * ex1X⁻¹)
        (66125927 / 57720000) ∧
      (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)).IsHurwitzStable := by
  have hQ : ex1Q.PosSemidef := by
    rw [ex1Q_def]
    exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hR : ex1R.PosDef := by
    rw [ex1R_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hRinv : ex1R⁻¹ = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ex1R_def, smul_one_inv (by norm_num)]
    norm_num
  have hX : ex1X.PosDef := by
    rw [ex1X_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hXinv : ex1X⁻¹ = (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ex1X_def, smul_one_inv (by norm_num), inv_eq_one_div]
  have hW : ex1W.PosDef := by
    rw [ex1W_def]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hStab_eq :
      -((ex1X * ex1Aᵀ + ex1A * ex1X) - ex1Yᵀ * ex1B * ex1R⁻¹ * ex1Bᵀ -
        ex1B * ex1R⁻¹ * ex1Bᵀ * ex1Y) = Matrix.diagonal ![(888 : ℝ), 832] := by
    rw [hRinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hStab :
      (-((ex1X * ex1Aᵀ + ex1A * ex1X) - ex1Yᵀ * ex1B * ex1R⁻¹ * ex1Bᵀ -
        ex1B * ex1R⁻¹ * ex1Bᵀ * ex1Y)).PosDef := by
    rw [hStab_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLMI : (suboptimalLMIBlock ex1A ex1B ex1Q ex1R ex1X ex1Y ex1PUnder ex1W).PosDef := by
    rw [suboptimalLMIBlock_posDef_iff hR hX, hRinv, hXinv]
    refine finTwo_posDef_of_entries ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSymm : (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)).IsSymm := by
    rw [ex1_closedLoop_eq]
    exact Matrix.isSymm_diagonal _
  have hPh :
      (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)) * ex1PHat +
        ex1PHatᵀ * (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1Y * ex1X⁻¹)) + ex1W = 0 := by
    rw [ex1_closedLoop_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBound :
      suboptimalCostBound (ex1Y * ex1X⁻¹) ex1PUnder ex1PHat ex1x0 = 66125927 / 57720000 := by
    rw [suboptimalCostBound_apply, ex1_P_eq, Matrix.trace_fin_two]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hx0_ne : ex1x0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hSub : IsGammaSuboptimalLQR ex1A ex1B ex1Q ex1R 0 ex1x0 (ex1Y * ex1X⁻¹)
      (66125927 / 57720000) := by
    rw [← hBound]
    exact quantification_of_suboptimality hQ hR hX hW hStab hLMI hSymm hPh 0 hx0_ne
  exact ⟨hX, hW, hStab, hLMI, hSymm, hPh, hBound, hSub,
    quantification_of_suboptimality_hurwitz hR hX hStab⟩

/-- Strict LMI feasibility and closed-loop Hurwitz stability for the paper's 4-decimal numerical
matrices `ex1PaperX`, `ex1PaperY`, `ex1PaperW`, `ex1PaperPUnder`. -/
theorem ex1_paper_numerical_lmis :
    let ex1PaperX : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1010514 / 10000, -1038 / 10000], ![-1038 / 10000, 1049348 / 10000]]
    let ex1PaperY : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![17197 / 10000, -13530 / 10000], ![-17190 / 10000, 93904 / 10000]]
    let ex1PaperW : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1093360 / 10000, 18990 / 10000], ![18990 / 10000, 931398 / 10000]]
    let ex1PaperPUnder : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![0, -136 / 10000], ![-1104 / 10000, 9284 / 10000]]
    ex1PaperX.PosDef ∧
      ex1PaperW.PosDef ∧
      (-((ex1PaperX * ex1Aᵀ + ex1A * ex1PaperX) - ex1PaperYᵀ * ex1B * ex1R⁻¹ * ex1Bᵀ -
        ex1B * ex1R⁻¹ * ex1Bᵀ * ex1PaperY)).PosDef ∧
      (suboptimalLMIBlock ex1A ex1B ex1Q ex1R ex1PaperX ex1PaperY ex1PaperPUnder
        ex1PaperW).PosDef ∧
      (ex1A - ex1B * ex1R⁻¹ * ex1Bᵀ * (ex1PaperY * ex1PaperX⁻¹)).IsHurwitzStable := by
  intro ex1PaperX ex1PaperY ex1PaperW ex1PaperPUnder
  have hR : ex1R.PosDef := by
    rw [ex1R_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hRinv : ex1R⁻¹ = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ex1R_def, smul_one_inv (by norm_num)]
    norm_num
  have hX : ex1PaperX.PosDef := by
    refine finTwo_posDef_of_entries ?_ ?_ ?_ <;> norm_num [ex1PaperX]
  have hW : ex1PaperW.PosDef := by
    refine finTwo_posDef_of_entries ?_ ?_ ?_ <;> norm_num [ex1PaperW]
  have hStab :
      (-((ex1PaperX * ex1Aᵀ + ex1A * ex1PaperX) - ex1PaperYᵀ * ex1B * ex1R⁻¹ * ex1Bᵀ -
        ex1B * ex1R⁻¹ * ex1Bᵀ * ex1PaperY)).PosDef := by
    rw [hRinv]
    refine finTwo_posDef_of_entries ?_ ?_ ?_ <;>
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply] <;>
      simp [ex1PaperX, ex1PaperY, Fin.sum_univ_two] <;>
      norm_num
  have hXinv :
      ex1PaperX⁻¹ = Matrix.of
        ![![2623370000 / 265094941857, 865000 / 88364980619],
          ![865000 / 88364980619, 842095000 / 88364980619]] := by
    refine inv_eq_of_mul_eq_one ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex1PaperX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLMI :
      (suboptimalLMIBlock ex1A ex1B ex1Q ex1R ex1PaperX ex1PaperY ex1PaperPUnder
        ex1PaperW).PosDef := by
    rw [suboptimalLMIBlock_posDef_iff hR hX, hRinv, hXinv]
    refine finTwo_posDef_of_entries ?_ ?_ ?_ <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply] <;>
      simp [ex1PaperY, ex1PaperW, ex1PaperPUnder, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨hX, hW, hStab, hLMI, quantification_of_suboptimality_hurwitz hR hX hStab⟩

end ExampleOne

/-! ### 3. Example 2: Four-Agent Suboptimal Consensus Protocol -/

section ExampleTwo

/-- Error-dynamics state matrix `1 : Matrix (Fin 3) (Fin 3) ℝ` for the four-agent consensus
protocol. -/
def ex2A : Matrix (Fin 3) (Fin 3) ℝ :=
  1

/-- Definitional expansion of `ex2A`. -/
theorem ex2A_def : ex2A = 1 := rfl

/-- Entrywise evaluation of `ex2A`. -/
@[simp, grind =]
theorem ex2A_apply (i j : Fin 3) : ex2A i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

/-- Error-dynamics input matrix `[[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1]]` for the
four-agent consensus protocol. -/
def ex2B : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]]

/-- Definitional expansion of `ex2B`. -/
theorem ex2B_def :
    ex2B = Matrix.of ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]] := rfl

/-- Entrywise evaluation of `ex2B`. -/
@[simp, grind =]
theorem ex2B_apply (i : Fin 3) (j : Fin 4) :
    ex2B i j = ![![(1 : ℝ), -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]] i j := rfl

/-- Error weighting matrix `10 • 1` for the four-agent consensus protocol. -/
def ex2Q : Matrix (Fin 3) (Fin 3) ℝ :=
  (10 : ℝ) • 1

/-- Definitional expansion of `ex2Q`. -/
theorem ex2Q_def : ex2Q = (10 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex2Q`. -/
@[simp, grind =]
theorem ex2Q_apply (i j : Fin 3) :
    ex2Q i j = ((10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := rfl

/-- Control weighting matrix `(1 / 100) • 1` for the four-agent consensus protocol. -/
noncomputable def ex2R : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 100 : ℝ) • 1

/-- Definitional expansion of `ex2R`. -/
theorem ex2R_def : ex2R = (1 / 100 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex2R`. -/
@[simp, grind =]
theorem ex2R_apply (i j : Fin 4) :
    ex2R i j = ((1 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j := rfl

/-- Initial relative error vector `![-1 / 10, 2 / 5, 1 / 5]` for the four-agent consensus
protocol. -/
noncomputable def ex2e0 : Fin 3 → ℝ :=
  ![-1 / 10, 2 / 5, 1 / 5]

/-- Definitional expansion of `ex2e0`. -/
theorem ex2e0_def : ex2e0 = ![-1 / 10, 2 / 5, 1 / 5] := rfl

/-- Coordinatewise evaluation of `ex2e0`. -/
@[simp, grind =]
theorem ex2e0_apply (i : Fin 3) : ex2e0 i = ![(-1 / 10 : ℝ), 2 / 5, 1 / 5] i := rfl

/-- Relative inter-agent error vector `![x 0 - x 1, x 1 - x 2, x 2 - x 3]` for four scalar
agents. -/
def consensusErrorVec (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 1, x 1 - x 2, x 2 - x 3]

/-- Definitional expansion of `consensusErrorVec`. -/
theorem consensusErrorVec_def (x : Fin 4 → ℝ) :
    consensusErrorVec x = ![x 0 - x 1, x 1 - x 2, x 2 - x 3] := rfl

/-- Coordinatewise evaluation of `consensusErrorVec`. -/
@[simp, grind =]
theorem consensusErrorVec_apply (x : Fin 4 → ℝ) (i : Fin 3) :
    consensusErrorVec x i = ![x 0 - x 1, x 1 - x 2, x 2 - x 3] i := rfl

/-- At the initial agent states `![9 / 10, 1, 3 / 5, 2 / 5]`, the relative error vector equals
`ex2e0`. -/
theorem ex2_initial_error :
    consensusErrorVec ![9 / 10, 1, 3 / 5, 2 / 5] = ex2e0 := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Whenever four scalar agents satisfy `x'(t) = x(t) + u(t)`, their relative error vector
`e(t) = consensusErrorVec (x t)` satisfies `e'(t) = ex2A *ᵥ e(t) + ex2B *ᵥ u(t)`. -/
theorem ex2_error_dynamics (x u : ℝ → Fin 4 → ℝ)
    (hx : ∀ t : ℝ, HasDerivAt x (x t + u t) t) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ consensusErrorVec (x s))
      (ex2A *ᵥ consensusErrorVec (x t) + ex2B *ᵥ u t) t := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    { toFun := consensusErrorVec
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
      cont := continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_apply 0).sub (continuous_apply 1)
        · exact (continuous_apply 1).sub (continuous_apply 2)
        · exact (continuous_apply 2).sub (continuous_apply 3) }
  intro t
  refine (L.hasFDerivAt.comp_hasDerivAt t (hx t)).congr_deriv ?_
  ext i
  fin_cases i <;>
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

/-- The consensus instantaneous stage cost in agent coordinates equals
`lqrStageCost ex2Q ex2R (consensusErrorVec x) u`. -/
theorem ex2_stageCost_eq (x u : Fin 4 → ℝ) :
    10 * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2) +
        (1 / 100 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) =
      lqrStageCost ex2Q ex2R (consensusErrorVec x) u := by
  rw [lqrStageCost_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private lemma tendsto_abs_sub_comm {α : Type*} {f g : α → ℝ} {l : Filter α}
    (h : Filter.Tendsto (fun t ↦ |f t - g t|) l (nhds 0)) :
    Filter.Tendsto (fun t ↦ |g t - f t|) l (nhds 0) := by
  simpa only [abs_sub_comm] using h

/-- Convergence of the three relative error coordinates `consensusErrorVec (x t) → 0` implies
pairwise state agreement `|x t i - x t j| → 0` for all `i, j : Fin 4`. -/
theorem consensus_stateAgreement_of_tendsto_error_zero {x : ℝ → Fin 4 → ℝ}
    (herr : Filter.Tendsto (fun t ↦ consensusErrorVec (x t)) Filter.atTop (nhds 0)) :
    ∀ i j : Fin 4, Filter.Tendsto (fun t ↦ |x t i - x t j|) Filter.atTop (nhds 0) := by
  have hpi := tendsto_pi_nhds.1 herr
  have h01 : Filter.Tendsto (fun t ↦ x t 0 - x t 1) Filter.atTop (nhds 0) := by
    simpa using hpi 0
  have h12 : Filter.Tendsto (fun t ↦ x t 1 - x t 2) Filter.atTop (nhds 0) := by
    simpa using hpi 1
  have h23 : Filter.Tendsto (fun t ↦ x t 2 - x t 3) Filter.atTop (nhds 0) := by
    simpa using hpi 2
  have h02 : Filter.Tendsto (fun t ↦ x t 0 - x t 2) Filter.atTop (nhds 0) := by
    simpa [sub_add_sub_cancel] using h01.add h12
  have h13 : Filter.Tendsto (fun t ↦ x t 1 - x t 3) Filter.atTop (nhds 0) := by
    simpa [sub_add_sub_cancel] using h12.add h23
  have h03 : Filter.Tendsto (fun t ↦ x t 0 - x t 3) Filter.atTop (nhds 0) := by
    simpa [sub_add_sub_cancel] using h02.add h23
  have a01 : Filter.Tendsto (fun t ↦ |x t 0 - x t 1|) Filter.atTop (nhds 0) := by
    simpa using h01.abs
  have a12 : Filter.Tendsto (fun t ↦ |x t 1 - x t 2|) Filter.atTop (nhds 0) := by
    simpa using h12.abs
  have a23 : Filter.Tendsto (fun t ↦ |x t 2 - x t 3|) Filter.atTop (nhds 0) := by
    simpa using h23.abs
  have a02 : Filter.Tendsto (fun t ↦ |x t 0 - x t 2|) Filter.atTop (nhds 0) := by
    simpa using h02.abs
  have a13 : Filter.Tendsto (fun t ↦ |x t 1 - x t 3|) Filter.atTop (nhds 0) := by
    simpa using h13.abs
  have a03 : Filter.Tendsto (fun t ↦ |x t 0 - x t 3|) Filter.atTop (nhds 0) := by
    simpa using h03.abs
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · exact a01
  · exact a02
  · exact a03
  · exact tendsto_abs_sub_comm a01
  · simp
  · exact a12
  · exact a13
  · exact tendsto_abs_sub_comm a02
  · exact tendsto_abs_sub_comm a12
  · simp
  · exact a23
  · exact tendsto_abs_sub_comm a03
  · exact tendsto_abs_sub_comm a13
  · exact tendsto_abs_sub_comm a23
  · simp

/-- Communication-topology sparsity pattern on the `4 × 3` feedback gain matrix `K` for the
four-agent consensus protocol. -/
def HasConsensusGainPattern (K : Matrix (Fin 4) (Fin 3) ℝ) : Prop :=
  K 0 0 = K 0 1 ∧ K 0 2 = 0 ∧ K 1 2 = 0 ∧ K 2 0 = 0 ∧ K 3 0 = 0 ∧ K 3 1 = 0

/-- Definitional expansion of `HasConsensusGainPattern`. -/
theorem hasConsensusGainPattern_def (K : Matrix (Fin 4) (Fin 3) ℝ) :
    HasConsensusGainPattern K =
      (K 0 0 = K 0 1 ∧ K 0 2 = 0 ∧ K 1 2 = 0 ∧ K 2 0 = 0 ∧ K 3 0 = 0 ∧ K 3 1 = 0) := rfl

/-- Equational characterization of `HasConsensusGainPattern`. -/
@[simp, grind =]
theorem hasConsensusGainPattern_iff {K : Matrix (Fin 4) (Fin 3) ℝ} :
    HasConsensusGainPattern K ↔
      K 0 0 = K 0 1 ∧ K 0 2 = 0 ∧ K 1 2 = 0 ∧ K 2 0 = 0 ∧ K 3 0 = 0 ∧ K 3 1 = 0 := Iff.rfl

/-- Structural pattern on the `3 × 3` design matrix `P` corresponding to the consensus feedback
gain sparsity constraint. -/
def HasConsensusDesignPattern (P : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  P 0 0 = P 0 1 ∧ P 0 2 = 0 ∧ P 1 0 = 0 ∧ P 1 2 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0

/-- Definitional expansion of `HasConsensusDesignPattern`. -/
theorem hasConsensusDesignPattern_def (P : Matrix (Fin 3) (Fin 3) ℝ) :
    HasConsensusDesignPattern P =
      (P 0 0 = P 0 1 ∧ P 0 2 = 0 ∧ P 1 0 = 0 ∧ P 1 2 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0) := rfl

/-- Equational characterization of `HasConsensusDesignPattern`. -/
@[simp, grind =]
theorem hasConsensusDesignPattern_iff {P : Matrix (Fin 3) (Fin 3) ℝ} :
    HasConsensusDesignPattern P ↔
      P 0 0 = P 0 1 ∧ P 0 2 = 0 ∧ P 1 0 = 0 ∧ P 1 2 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0 := Iff.rfl

/-- The feedback gain matrix `ex2R⁻¹ * ex2Bᵀ * P` satisfies `HasConsensusGainPattern` if and only
if `P` satisfies `HasConsensusDesignPattern`. -/
theorem consensusGainPattern_iff_designPattern (P : Matrix (Fin 3) (Fin 3) ℝ) :
    HasConsensusGainPattern (ex2R⁻¹ * ex2Bᵀ * P) ↔ HasConsensusDesignPattern P := by
  have hRinv : ex2R⁻¹ = (100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [ex2R_def, smul_one_inv (by norm_num)]
    norm_num
  rw [hasConsensusGainPattern_iff, hasConsensusDesignPattern_iff, hRinv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ex2B_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue]
  norm_num
  rintro _ h02
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩

/-- No symmetric matrix `P` satisfying `HasConsensusDesignPattern P` can stabilize the consensus
error system `ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * P` (since symmetry forces `P 0 0 = P 0 1 = 0`,
leaving `1` as an eigenvalue of the closed-loop matrix). -/
theorem not_isHurwitzStable_of_isSymm_of_consensusDesignPattern (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : P.IsSymm) (hPat : HasConsensusDesignPattern P) :
    ¬ (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * P).IsHurwitzStable := by
  rw [hasConsensusDesignPattern_iff] at hPat
  rcases hPat with ⟨h00_01, _, h10, _, h20, _⟩
  have h01 : P 0 1 = 0 := by rw [← hSymm.apply 0 1, h10]
  have h00 : P 0 0 = 0 := h00_01.trans h01
  have hRinv : ex2R⁻¹ = (100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [ex2R_def, smul_one_inv (by norm_num)]
    norm_num
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro hHurw
  let v : Fin 3 → ℂ := ![1, 0, 0]
  have hv : v ≠ 0 := by
    intro h0
    simpa [v] using congrFun h0 0
  have heig :
      ((ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * P).map (algebraMap ℝ ℂ)) *ᵥ v = (1 : ℂ) • v := by
    rw [hRinv]
    ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20]
  have hre := hHurw (1 : ℂ) v hv heig
  norm_num at hre

/-- Exact rational LMI variable `ex2X = 20 • 1` for the consensus protocol example. -/
def ex2X : Matrix (Fin 3) (Fin 3) ℝ :=
  (20 : ℝ) • 1

/-- Definitional expansion of `ex2X`. -/
theorem ex2X_def : ex2X = (20 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex2X`. -/
@[simp, grind =]
theorem ex2X_apply (i j : Fin 3) :
    ex2X i j = ((20 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := rfl

/-- Exact rational asymmetric LMI variable
`ex2Y = [[7 / 10, 7 / 10, 0], [0, 21 / 10, 0], [0, 0, 21 / 10]]` for the consensus protocol
example. -/
noncomputable def ex2Y : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![7 / 10, 7 / 10, 0], ![0, 21 / 10, 0], ![0, 0, 21 / 10]]

/-- Definitional expansion of `ex2Y`. -/
theorem ex2Y_def :
    ex2Y = Matrix.of ![![7 / 10, 7 / 10, 0], ![0, 21 / 10, 0], ![0, 0, 21 / 10]] := rfl

/-- Entrywise evaluation of `ex2Y`. -/
@[simp, grind =]
theorem ex2Y_apply (i j : Fin 3) :
    ex2Y i j = ![![(7 / 10 : ℝ), 7 / 10, 0], ![0, 21 / 10, 0], ![0, 0, 21 / 10]] i j := rfl

/-- Exact rational slack matrix `ex2W = 15 • 1` for the consensus protocol example. -/
def ex2W : Matrix (Fin 3) (Fin 3) ℝ :=
  (15 : ℝ) • 1

/-- Definitional expansion of `ex2W`. -/
theorem ex2W_def : ex2W = (15 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex2W`. -/
@[simp, grind =]
theorem ex2W_apply (i j : Fin 3) :
    ex2W i j = ((15 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := rfl

/-- Exact rational lower-bound matrix `ex2PUnder = (1 / 20) • 1` for the consensus protocol
example. -/
noncomputable def ex2PUnder : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 20 : ℝ) • 1

/-- Definitional expansion of `ex2PUnder`. -/
theorem ex2PUnder_def : ex2PUnder = (1 / 20 : ℝ) • 1 := rfl

/-- Entrywise evaluation of `ex2PUnder`. -/
@[simp, grind =]
theorem ex2PUnder_apply (i j : Fin 3) :
    ex2PUnder i j = ((1 / 20 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := rfl

/-- Exact rational closed-loop Lyapunov matrix `ex2PHat` for the consensus protocol example. -/
noncomputable def ex2PHat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![13185 / 8588, 1050 / 2147, 2205 / 8588],
      ![1050 / 2147, 1800 / 2147, 945 / 2147],
      ![2205 / 8588, 945 / 2147, 5205 / 8588]]

/-- Definitional expansion of `ex2PHat`. -/
theorem ex2PHat_def :
    ex2PHat = Matrix.of
      ![![13185 / 8588, 1050 / 2147, 2205 / 8588],
        ![1050 / 2147, 1800 / 2147, 945 / 2147],
        ![2205 / 8588, 945 / 2147, 5205 / 8588]] := rfl

/-- Entrywise evaluation of `ex2PHat`. -/
@[simp, grind =]
theorem ex2PHat_apply (i j : Fin 3) :
    ex2PHat i j =
      ![![(13185 / 8588 : ℝ), 1050 / 2147, 2205 / 8588],
        ![1050 / 2147, 1800 / 2147, 945 / 2147],
        ![2205 / 8588, 945 / 2147, 5205 / 8588]] i j := rfl

/-- Complete verification of the suboptimal LQR consensus protocol on the exact rational witness
`(ex2X, ex2Y, ex2W, ex2PUnder, ex2PHat)`, including structural sparsity, asymmetry of
`ex2Y * ex2X⁻¹`, `γ`-suboptimality with `γ = 27726153 / 42940000`, closed-loop Hurwitz stability,
and asymptotic pairwise state agreement `|x t i - x t j| → 0` for all four agents. -/
theorem ex2_suboptimal_consensus :
    HasConsensusDesignPattern (ex2Y * ex2X⁻¹) ∧
      HasConsensusGainPattern (ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) ∧
      ¬ (ex2Y * ex2X⁻¹).IsSymm ∧
      ex2X.PosDef ∧
      ex2W.PosDef ∧
      (-((ex2X * ex2Aᵀ + ex2A * ex2X) - ex2Yᵀ * ex2B * ex2R⁻¹ * ex2Bᵀ -
        ex2B * ex2R⁻¹ * ex2Bᵀ * ex2Y)).PosDef ∧
      (suboptimalLMIBlock ex2A ex2B ex2Q ex2R ex2X ex2Y ex2PUnder ex2W).PosDef ∧
      (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)).IsSymm ∧
      ((ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) * ex2PHat +
        ex2PHatᵀ * (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) + ex2W = 0) ∧
      suboptimalCostBound (ex2Y * ex2X⁻¹) ex2PUnder ex2PHat ex2e0 = 27726153 / 42940000 ∧
      IsGammaSuboptimalLQR ex2A ex2B ex2Q ex2R 0 ex2e0 (ex2Y * ex2X⁻¹)
        (27726153 / 42940000) ∧
      (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)).IsHurwitzStable ∧
      ∀ x : ℝ → Fin 4 → ℝ,
        x 0 = ![9 / 10, 1, 3 / 5, 2 / 5] →
        (∀ t : ℝ, HasDerivAt x
          (x t + closedLoopFeedback ex2B ex2R (ex2Y * ex2X⁻¹) (consensusErrorVec (x t))) t) →
        ∀ i j : Fin 4, Filter.Tendsto (fun t ↦ |x t i - x t j|) Filter.atTop (nhds 0) := by
  have hQ : ex2Q.PosSemidef := by
    rw [ex2Q_def]
    exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hR : ex2R.PosDef := by
    rw [ex2R_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hRinv : ex2R⁻¹ = (100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [ex2R_def, smul_one_inv (by norm_num)]
    norm_num
  have hX : ex2X.PosDef := by
    rw [ex2X_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hXinv : ex2X⁻¹ = (1 / 20 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [ex2X_def, smul_one_inv (by norm_num), inv_eq_one_div]
  have hW : ex2W.PosDef := by
    rw [ex2W_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hP_eq :
      ex2Y * ex2X⁻¹ =
        Matrix.of ![![7 / 200, 7 / 200, 0], ![0, 21 / 200, 0], ![0, 0, 21 / 200]] := by
    rw [hXinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hPatP : HasConsensusDesignPattern (ex2Y * ex2X⁻¹) := by
    rw [hP_eq, hasConsensusDesignPattern_iff]
    norm_num
  have hPatK : HasConsensusGainPattern (ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) :=
    (consensusGainPattern_iff_designPattern (ex2Y * ex2X⁻¹)).mpr hPatP
  have hNotSymmP : ¬ (ex2Y * ex2X⁻¹).IsSymm := by
    rw [hP_eq]
    intro h
    have h01 := h.apply 0 1
    norm_num at h01
  have hStab :
      (-((ex2X * ex2Aᵀ + ex2A * ex2X) - ex2Yᵀ * ex2B * ex2R⁻¹ * ex2Bᵀ -
        ex2B * ex2R⁻¹ * ex2Bᵀ * ex2Y)).PosDef := by
    rw [hRinv]
    refine finThree_posDef_of_entries ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hLMI : (suboptimalLMIBlock ex2A ex2B ex2Q ex2R ex2X ex2Y ex2PUnder ex2W).PosDef := by
    rw [suboptimalLMIBlock_posDef_iff hR hX, hRinv, hXinv]
    refine finThree_posDef_of_entries ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hAcl_eq :
      ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹) =
        Matrix.of ![![-6, 7 / 2, 0], ![7 / 2, -33 / 2, 21 / 2], ![0, 21 / 2, -20]] := by
    rw [hP_eq, hRinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
  have hSymm : (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)).IsSymm := by
    rw [hAcl_eq, Matrix.IsSymm]
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hPh :
      (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) * ex2PHat +
        ex2PHatᵀ * (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)) + ex2W = 0 := by
    rw [hAcl_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hBound :
      suboptimalCostBound (ex2Y * ex2X⁻¹) ex2PUnder ex2PHat ex2e0 = 27726153 / 42940000 := by
    rw [suboptimalCostBound_apply, hP_eq, Matrix.trace_fin_three]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  have he0_ne : ex2e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hSub : IsGammaSuboptimalLQR ex2A ex2B ex2Q ex2R 0 ex2e0 (ex2Y * ex2X⁻¹)
      (27726153 / 42940000) := by
    rw [← hBound]
    exact quantification_of_suboptimality hQ hR hX hW hStab hLMI hSymm hPh 0 he0_ne
  have hHurw : (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2Y * ex2X⁻¹)).IsHurwitzStable :=
    quantification_of_suboptimality_hurwitz hR hX hStab
  refine ⟨hPatP, hPatK, hNotSymmP, hX, hW, hStab, hLMI, hSymm, hPh, hBound, hSub, hHurw, ?_⟩
  intro x hx0 hdx
  let P : Matrix (Fin 3) (Fin 3) ℝ := ex2Y * ex2X⁻¹
  let Acl : Matrix (Fin 3) (Fin 3) ℝ := ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * P
  let u : ℝ → Fin 4 → ℝ := fun t ↦ closedLoopFeedback ex2B ex2R P (consensusErrorVec (x t))
  let e : ℝ → Fin 3 → ℝ := fun t ↦ consensusErrorVec (x t)
  have hde : ∀ t : ℝ, HasDerivAt e (Acl *ᵥ e t) t := fun t ↦ by
    refine (ex2_error_dynamics x u hdx t).congr_deriv ?_
    dsimp only [Acl, u, e]
    rw [closedLoopFeedback_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  have he0 : e 0 = ex2e0 := by
    dsimp only [e]
    rw [hx0, ex2_initial_error]
  have he_eq : e = autonomousTrajectory Acl 0 ex2e0 :=
    funext fun t ↦ eq_autonomousTrajectory_of_hasDerivAt hde he0 t
  have he_lim : Filter.Tendsto e Filter.atTop (nhds 0) := by
    rw [he_eq]
    exact tendsto_autonomousTrajectory_atTop_zero_of_isHurwitzStable hHurw 0 ex2e0
  exact consensus_stateAgreement_of_tendsto_error_zero he_lim

/-- Strict LMI feasibility and closed-loop Hurwitz stability for the paper's 4-decimal numerical
matrices `ex2PaperX`, `ex2PaperY`, `ex2PaperW`, `ex2PaperPUnder`, with `ex2PaperW` recovered
from the reported closed-loop Lyapunov matrix via `(A - B R⁻¹ Bᵀ P) \hat{P} +
\hat{P}ᵀ (A - B R⁻¹ Bᵀ P) + W = 0`. -/
theorem ex2_paper_numerical_lmis :
    let ex2PaperX : Matrix (Fin 3) (Fin 3) ℝ := (194505 / 10000 : ℝ) • 1
    let ex2PaperY : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![6804 / 10000, 6804 / 10000, 0], ![0, 20412 / 10000, 0],
        ![0, 0, 20412 / 10000]]
    let ex2PaperPHat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![45077 / 10000, 14237 / 10000, 74569 / 100000],
        ![14237 / 10000, 24549 / 10000, 12849 / 10000],
        ![74569 / 100000, 12849 / 10000, 17771 / 10000]]
    let ex2PaperW : Matrix (Fin 3) (Fin 3) ℝ :=
      -((ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2PaperY * ex2PaperX⁻¹)) * ex2PaperPHat +
        ex2PaperPHatᵀ * (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2PaperY * ex2PaperX⁻¹)))
    let ex2PaperPUnder : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![501 / 10000, 528 / 10000, 207 / 10000],
        ![418 / 10000, 919 / 10000, 442 / 10000],
        ![195 / 10000, 459 / 10000, 678 / 10000]]
    ex2PaperX.PosDef ∧
      ex2PaperW.PosDef ∧
      (-((ex2PaperX * ex2Aᵀ + ex2A * ex2PaperX) - ex2PaperYᵀ * ex2B * ex2R⁻¹ * ex2Bᵀ -
        ex2B * ex2R⁻¹ * ex2Bᵀ * ex2PaperY)).PosDef ∧
      (suboptimalLMIBlock ex2A ex2B ex2Q ex2R ex2PaperX ex2PaperY ex2PaperPUnder
        ex2PaperW).PosDef ∧
      (ex2A - ex2B * ex2R⁻¹ * ex2Bᵀ * (ex2PaperY * ex2PaperX⁻¹)).IsHurwitzStable := by
  intro ex2PaperX ex2PaperY ex2PaperPHat ex2PaperW ex2PaperPUnder
  have hR : ex2R.PosDef := by
    rw [ex2R_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hRinv : ex2R⁻¹ = (100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [ex2R_def, smul_one_inv (by norm_num)]
    norm_num
  have hX : ex2PaperX.PosDef := by
    dsimp only [ex2PaperX]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hXinv : ex2PaperX⁻¹ = (10000 / 194505 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    dsimp only [ex2PaperX]
    rw [smul_one_inv (by norm_num)]
    norm_num
  have hW_eq :
      ex2PaperW = Matrix.of
        ![![2859081661 / 64835000, -2166043 / 12967000, -38144863 / 648350000],
          ![-2166043 / 12967000, 2855104077 / 64835000, -1923951 / 12967000],
          ![-38144863 / 648350000, -1923951 / 12967000, 2857626883 / 64835000]] := by
    dsimp only [ex2PaperW]
    rw [hRinv, hXinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply] <;>
      simp [ex2PaperY, ex2PaperPHat, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hW : ex2PaperW.PosDef := by
    rw [hW_eq]
    refine finThree_posDef_of_entries ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.det_fin_three] <;> norm_num
  have hStab :
      (-((ex2PaperX * ex2Aᵀ + ex2A * ex2PaperX) - ex2PaperYᵀ * ex2B * ex2R⁻¹ * ex2Bᵀ -
        ex2B * ex2R⁻¹ * ex2Bᵀ * ex2PaperY)).PosDef := by
    rw [hRinv]
    refine finThree_posDef_of_entries ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.det_fin_three, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply] <;>
      simp [ex2PaperX, ex2PaperY, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  have hLMI :
      (suboptimalLMIBlock ex2A ex2B ex2Q ex2R ex2PaperX ex2PaperY ex2PaperPUnder
        ex2PaperW).PosDef := by
    rw [suboptimalLMIBlock_posDef_iff hR hX, hRinv, hXinv, hW_eq]
    refine finThree_posDef_of_entries ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply] <;>
      simp [ex2PaperY, ex2PaperPUnder, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num
  exact ⟨hX, hW, hStab, hLMI, quantification_of_suboptimality_hurwitz hR hX hStab⟩

end ExampleTwo

end Papers.arxiv_2502_11556
