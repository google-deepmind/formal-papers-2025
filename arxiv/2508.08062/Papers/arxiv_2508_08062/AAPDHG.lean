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

public import Papers.arxiv_2508_08062.PDHGOperator

/-!
# Safeguarded Anderson Accelerated PDHG (Algorithm 2) and Global Convergence

Formalization of Algorithm 2 (`INFORMS-IJOC-Template.tex:407–470`), Remark 2
(`INFORMS-IJOC-Template.tex:475–477`), and Section 3.1 convergence analysis
(`INFORMS-IJOC-Template.tex:485–678`) of Zhou–Cipolla–Vuong, *"Anderson Accelerated Primal-Dual
Hybrid Gradient for solving LP"* (`arXiv:2508.08062`, dated 2026-07-10).

## Main declarations

- **History difference matrices**: `deltaUMatrixFromHist`, `deltaUMatrixFromHist_def`,
  `deltaUMatrixFromHist_col`, `deltaGMatrixFromHist`, `deltaGMatrixFromHist_def`,
  `deltaGMatrixFromHist_col`.
- **Algorithm 2 recursive state machine**: `LPBoxProblem.aaPDHGTrace`,
  `LPBoxProblem.aaPDHGIter`, `LPBoxProblem.aaPDHGCount`, `LPBoxProblem.aaPDHGFallbackCount`,
  `LPBoxProblem.aaPDHGResidual`, `LPBoxProblem.aaPDHGMatrix`, `LPBoxProblem.aaPDHGKaa`,
  `LPBoxProblem.aaPDHGKpd`, prefix coherence `LPBoxProblem.aaPDHGTrace_fst_eq_iter`, and exact
  bridge `LPBoxProblem.aaPDHG_eq_aaSafeguardSeq`.
- **Feasibility invariance & Remark 2**:
  `LPBoxProblem.aaPDHGIter_mem_feasible_of_one_le`, `LPBoxProblem.aaPDHGIter_mem_feasible`,
  `LPBoxProblem.convexCombination_mem_feasible`.
- **Section 3.1 convergence theory**: `LPBoxProblem.aaPDHG_infinite_aaSteps`,
  `LPBoxProblem.aaPDHG_metricNorm_sub_le`, `LPBoxProblem.aaPDHG_isMetricQuasiFejerMonotone`,
  `LPBoxProblem.aaPDHG_tendsto_fixedPoint`, `LPBoxProblem.aaPDHG_tendsto_kkt`,
  `aaPDHG_tikhonov_unfiltered_unbounded_remark`.

## Source correspondence

- Algorithm 2 (`INFORMS-IJOC-Template.tex:407–470`): `deltaUMatrixFromHist`,
  `deltaGMatrixFromHist`, `LPBoxProblem.aaPDHGTrace`, `LPBoxProblem.aaPDHGIter`,
  `LPBoxProblem.aaPDHGCount`, `LPBoxProblem.aaPDHGFallbackCount`, `LPBoxProblem.aaPDHGResidual`,
  `LPBoxProblem.aaPDHGMatrix`.
- Remark 2 (`INFORMS-IJOC-Template.tex:475–477`): `LPBoxProblem.convexCombination_mem_feasible`.
- Lemma 3 / Supplementary Material Section 0.4 (`INFORMS-IJOC-Template.tex:504–510, 1558–1568`):
  `LPBoxProblem.aaPDHG_infinite_aaSteps`.
- Index partition `$K_{aa}$`, `$K_{pd}$` (`INFORMS-IJOC-Template.tex:513–514`):
  `LPBoxProblem.aaPDHGKaa`, `LPBoxProblem.aaPDHGKpd`.
- Lemma 4 / Supplementary Material Section 0.5 (`INFORMS-IJOC-Template.tex:518–520, 1570–1642`):
  `LPBoxProblem.aaPDHG_metricNorm_sub_le`, `LPBoxProblem.aaPDHG_isMetricQuasiFejerMonotone`.
- Remark 4 (`INFORMS-IJOC-Template.tex:592–594`):
  `aaPDHG_tikhonov_unfiltered_unbounded_remark`.
- Theorem 2 (`INFORMS-IJOC-Template.tex:598–678`): `LPBoxProblem.aaPDHG_tendsto_fixedPoint`,
  `LPBoxProblem.aaPDHG_tendsto_kkt`.

## Formalization Notes

The formalized convergence statements carry explicitly the paper's standing assumptions
`P.IsBoxWellPosed`, `0 < τ`, `0 < σ`, `(Function.fixedPoints (P.pdhgOp τ σ)).Nonempty`, `0 < ε`,
and `0 ≤ D` (with `0 < D` for infinite accepted AA steps). See `README.md#formalization-notes`.
-/

public section

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2508_08062

/-! ### 1. History Difference Matrices -/

section HistoryMatrices

/-- History primal–dual iterate difference matrix `ΔU^{k - m_k}` formed from the last
`min mA k` steps of a history prefix `hist : Fin (k + 1) → PDState m₁ m₂ n`. -/
def deltaUMatrixFromHist {m₁ m₂ n k : ℕ} (hist : Fin (k + 1) → PDState m₁ m₂ n) (mA : ℕ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (min mA k)) ℝ :=
  Matrix.of fun r j ↦
    (hist ⟨k - min mA k + j.1 + 1, by omega⟩ - hist ⟨k - min mA k + j.1, by omega⟩).ofLp r

theorem deltaUMatrixFromHist_def {m₁ m₂ n k : ℕ} (hist : Fin (k + 1) → PDState m₁ m₂ n)
    (mA : ℕ) :
    deltaUMatrixFromHist hist mA =
      Matrix.of fun r j ↦
        (hist ⟨k - min mA k + j.1 + 1, by omega⟩ -
          hist ⟨k - min mA k + j.1, by omega⟩).ofLp r := by rfl

@[simp]
theorem deltaUMatrixFromHist_col {m₁ m₂ n k : ℕ} (hist : Fin (k + 1) → PDState m₁ m₂ n)
    (mA : ℕ) (j : Fin (min mA k)) :
    (deltaUMatrixFromHist hist mA).col j =
      (hist ⟨k - min mA k + j.1 + 1, by omega⟩ -
        hist ⟨k - min mA k + j.1, by omega⟩).ofLp := by
  ext r; rw [Matrix.col_apply, deltaUMatrixFromHist_def, Matrix.of_apply]

/-- History residual difference matrix `ΔG^{k - m_k}` formed from fixed-point residuals
`T (hist t) - hist t` over the last `min mA k` steps of `hist`. -/
def deltaGMatrixFromHist {m₁ m₂ n k : ℕ} (T : PDState m₁ m₂ n → PDState m₁ m₂ n)
    (hist : Fin (k + 1) → PDState m₁ m₂ n) (mA : ℕ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (min mA k)) ℝ :=
  Matrix.of fun r j ↦
    let idx := k - min mA k + j.1
    ((T (hist ⟨idx + 1, by omega⟩) - hist ⟨idx + 1, by omega⟩) -
      (T (hist ⟨idx, by omega⟩) - hist ⟨idx, by omega⟩)).ofLp r

theorem deltaGMatrixFromHist_def {m₁ m₂ n k : ℕ} (T : PDState m₁ m₂ n → PDState m₁ m₂ n)
    (hist : Fin (k + 1) → PDState m₁ m₂ n) (mA : ℕ) :
    deltaGMatrixFromHist T hist mA =
      Matrix.of fun r j ↦
        let idx := k - min mA k + j.1
        ((T (hist ⟨idx + 1, by omega⟩) - hist ⟨idx + 1, by omega⟩) -
          (T (hist ⟨idx, by omega⟩) - hist ⟨idx, by omega⟩)).ofLp r := by rfl

@[simp]
theorem deltaGMatrixFromHist_col {m₁ m₂ n k : ℕ} (T : PDState m₁ m₂ n → PDState m₁ m₂ n)
    (hist : Fin (k + 1) → PDState m₁ m₂ n) (mA : ℕ) (j : Fin (min mA k)) :
    (deltaGMatrixFromHist T hist mA).col j =
      let idx := k - min mA k + j.1
      ((T (hist ⟨idx + 1, by omega⟩) - hist ⟨idx + 1, by omega⟩) -
        (T (hist ⟨idx, by omega⟩) - hist ⟨idx, by omega⟩)).ofLp := by
  ext r; rw [Matrix.col_apply, deltaGMatrixFromHist_def, Matrix.of_apply]

end HistoryMatrices

namespace LPBoxProblem

/-! ### 2. Recursive Algorithm 2 (`al-PD-safe`) State Machine and Safeguard Bridge -/

section Algorithm2

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n) (τ σ D ε β η : ℝ)
  (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
  (u₀ : PDState m₁ m₂ n)

/-- Recursive state-machine trace `(hist, i^k, j^k)` for safeguarded Tikhonov AA-PDHG: at step
`0`, `(fun _ ↦ u₀, 0, 0)`; at step `k + 1` with `k = 0`, appends `T u₀` with `(0, 0)`; at step
`k + 1` with `k ≥ 1`, checks the residual safeguard `‖g^k‖ ≤ D * ‖g^0‖ * (i^k + 1)^{-(1+ε)}` and
either applies the projected Tikhonov-AA step incrementing `i^k` or falls back to `T u^k`
incrementing `j^k`. -/
noncomputable def aaPDHGTrace : ∀ k : ℕ, (Fin (k + 1) → PDState m₁ m₂ n) × ℕ × ℕ
  | 0 => (fun _ ↦ u₀, 0, 0)
  | k + 1 =>
    let prev := aaPDHGTrace k
    let hist := prev.1
    let ik := prev.2.1
    let jk := prev.2.2
    let uk := hist (Fin.last k)
    let T := P.pdhgOp τ σ
    let uHat := T uk
    if k = 0 then
      (Fin.snoc hist uHat, ik, jk)
    else
      let gk := uHat - uk
      let g0 := T u₀ - u₀
      if ‖gk‖ ≤ D * ‖g0‖ * ((ik : ℝ) + 1) ^ (-(1 + ε)) then
        let ΔU := deltaUMatrixFromHist hist mA
        let ΔG := deltaGMatrixFromHist T hist mA
        let Hk := Optimization.tikhonovAAOperator ΔU ΔG Dhat β η
        (Fin.snoc hist (P.pdProj (uk - Hk.toEuclideanLin gk)), ik + 1, jk)
      else
        (Fin.snoc hist uHat, ik, jk + 1)

theorem aaPDHGTrace_zero :
    P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ 0 = (fun _ ↦ u₀, 0, 0) := by rfl

theorem aaPDHGTrace_one :
    P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ 1 =
      (Fin.snoc (fun _ : Fin 1 ↦ u₀) (P.pdhgOp τ σ u₀), 0, 0) := by rfl

theorem aaPDHGTrace_succ (k : ℕ) :
    P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1) =
      let prev := P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k
      let hist := prev.1
      let ik := prev.2.1
      let jk := prev.2.2
      let uk := hist (Fin.last k)
      let T := P.pdhgOp τ σ
      let uHat := T uk
      if k = 0 then
        (Fin.snoc hist uHat, ik, jk)
      else
        let gk := uHat - uk
        let g0 := T u₀ - u₀
        if ‖gk‖ ≤ D * ‖g0‖ * ((ik : ℝ) + 1) ^ (-(1 + ε)) then
          let ΔU := deltaUMatrixFromHist hist mA
          let ΔG := deltaGMatrixFromHist T hist mA
          let Hk := Optimization.tikhonovAAOperator ΔU ΔG Dhat β η
          (Fin.snoc hist (P.pdProj (uk - Hk.toEuclideanLin gk)), ik + 1, jk)
        else
          (Fin.snoc hist uHat, ik, jk + 1) := by rfl

/-- `k`-th iterate `u^k` produced by safeguarded Tikhonov AA-PDHG. -/
noncomputable def aaPDHGIter (k : ℕ) : PDState m₁ m₂ n :=
  (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1 (Fin.last k)

theorem aaPDHGIter_def (k : ℕ) :
    P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1 (Fin.last k) := by rfl

@[simp]
theorem aaPDHGIter_zero : P.aaPDHGIter τ σ D ε β η Dhat mA u₀ 0 = u₀ := by rfl

@[simp]
theorem aaPDHGIter_one : P.aaPDHGIter τ σ D ε β η Dhat mA u₀ 1 = P.pdhgOp τ σ u₀ := by
  rw [aaPDHGIter_def, aaPDHGTrace_one]; simp only [Fin.snoc_last]

theorem aaPDHGIter_succ (k : ℕ) :
    P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1) =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1)).1 (Fin.last (k + 1)) := by rfl

/-- Accepted Anderson Acceleration step counter `i^k` at iteration `k` of safeguarded AA-PDHG. -/
noncomputable def aaPDHGCount (k : ℕ) : ℕ :=
  (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).2.1

theorem aaPDHGCount_def (k : ℕ) :
    P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).2.1 := by rfl

@[simp]
theorem aaPDHGCount_zero : P.aaPDHGCount τ σ D ε β η Dhat mA u₀ 0 = 0 := by rfl

@[simp]
theorem aaPDHGCount_one : P.aaPDHGCount τ σ D ε β η Dhat mA u₀ 1 = 0 := by rfl

theorem aaPDHGCount_succ (k : ℕ) :
    P.aaPDHGCount τ σ D ε β η Dhat mA u₀ (k + 1) =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1)).2.1 := by rfl

/-- Fallback vanilla PDHG step counter `j^k` at iteration `k` of safeguarded AA-PDHG. -/
noncomputable def aaPDHGFallbackCount (k : ℕ) : ℕ :=
  (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).2.2

theorem aaPDHGFallbackCount_def (k : ℕ) :
    P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).2.2 := by rfl

@[simp]
theorem aaPDHGFallbackCount_zero : P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ 0 = 0 := by rfl

@[simp]
theorem aaPDHGFallbackCount_one : P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ 1 = 0 := by rfl

theorem aaPDHGFallbackCount_succ (k : ℕ) :
    P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ (k + 1) =
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1)).2.2 := by rfl

/-- Fixed-point residual `g^k = T u^k - u^k` along the safeguarded AA-PDHG trajectory. -/
noncomputable def aaPDHGResidual (k : ℕ) : PDState m₁ m₂ n :=
  P.pdhgOp τ σ (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) -
    P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k

theorem aaPDHGResidual_def (k : ℕ) :
    P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k =
      P.pdhgOp τ σ (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) -
        P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k := by rfl

@[simp]
theorem aaPDHGResidual_zero :
    P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ 0 = P.pdhgOp τ σ u₀ - u₀ := by
  rw [aaPDHGResidual_def, aaPDHGIter_zero]

@[simp]
theorem aaPDHGResidual_one :
    P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ 1 =
      P.pdhgOp τ σ (P.pdhgOp τ σ u₀) - P.pdhgOp τ σ u₀ := by
  rw [aaPDHGResidual_def, aaPDHGIter_one]

theorem aaPDHGResidual_succ (k : ℕ) :
    P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ (k + 1) =
      P.pdhgOp τ σ (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1)) -
        P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1) := by rfl

/-- Tikhonov-regularized AA mixing matrix `H^k` constructed from the history trace at step `k`. -/
noncomputable def aaPDHGMatrix (k : ℕ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  let hist := (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1
  Optimization.tikhonovAAOperator (deltaUMatrixFromHist hist mA)
    (deltaGMatrixFromHist (P.pdhgOp τ σ) hist mA) Dhat β η

theorem aaPDHGMatrix_def (k : ℕ) :
    P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k =
      let hist := (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1
      Optimization.tikhonovAAOperator (deltaUMatrixFromHist hist mA)
        (deltaGMatrixFromHist (P.pdhgOp τ σ) hist mA) Dhat β η := by rfl

/-- Set `K_{aa}` of iteration indices `k ≥ 1` where safeguarded AA-PDHG passes the residual
safeguard test and executes an Anderson Acceleration step. -/
def aaPDHGKaa : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧
    ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
      D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
        ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε))}

theorem aaPDHGKaa_def :
    P.aaPDHGKaa τ σ D ε β η Dhat mA u₀ =
      {k : ℕ | 1 ≤ k ∧
        ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε))} := by rfl

@[simp]
theorem mem_aaPDHGKaa_iff {k : ℕ} :
    k ∈ P.aaPDHGKaa τ σ D ε β η Dhat mA u₀ ↔
      1 ≤ k ∧
        ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε)) := by exact Iff.rfl

/-- Set `K_{pd}` of iteration indices `k ≥ 1` where safeguarded AA-PDHG falls back to vanilla
PDHG. -/
def aaPDHGKpd : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ k ∉ P.aaPDHGKaa τ σ D ε β η Dhat mA u₀}

theorem aaPDHGKpd_def :
    P.aaPDHGKpd τ σ D ε β η Dhat mA u₀ =
      {k : ℕ | 1 ≤ k ∧ k ∉ P.aaPDHGKaa τ σ D ε β η Dhat mA u₀} := by rfl

@[simp]
theorem mem_aaPDHGKpd_iff {k : ℕ} :
    k ∈ P.aaPDHGKpd τ σ D ε β η Dhat mA u₀ ↔
      1 ≤ k ∧ k ∉ P.aaPDHGKaa τ σ D ε β η Dhat mA u₀ := by exact Iff.rfl

/-- Prefix coherence: every entry `t` of the trace history at step `k` equals `aaPDHGIter ... t.1`.
-/
theorem aaPDHGTrace_fst_eq_iter :
    ∀ (k : ℕ) (t : Fin (k + 1)),
      (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1 t =
        P.aaPDHGIter τ σ D ε β η Dhat mA u₀ t.1 := by
  intro k
  induction k with
  | zero => intro t; fin_cases t; rfl
  | succ k ih =>
    intro t
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t.isLt) with ht_lt | ht_eq
    · let t' : Fin (k + 1) := ⟨t.1, ht_lt⟩
      have hcast : t = t'.castSucc := by ext; rfl
      rw [hcast]
      have happend :
          (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1)).1 t'.castSucc =
            (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1 t' := by
        rw [aaPDHGTrace_succ]
        dsimp only
        split_ifs <;> simp only [Fin.snoc_castSucc]
      rw [happend, ih t']
      rfl
    · have hlast : t = Fin.last (k + 1) := by ext; exact ht_eq
      rw [hlast]
      change (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1)).1 (Fin.last (k + 1)) =
        P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1)
      rfl

private lemma aaPDHGTrace_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ (k + 1) =
      if ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        (Fin.snoc (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1
            (P.pdProj (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k -
              (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k).toEuclideanLin
                (P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k))),
          P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k + 1,
          P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k)
      else
        (Fin.snoc (P.aaPDHGTrace τ σ D ε β η Dhat mA u₀ k).1
            (P.pdhgOp τ σ (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k)),
          P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k,
          P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k + 1) := by
  have hne : k ≠ 0 := by omega
  rw [aaPDHGTrace_succ]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

theorem aaPDHGIter_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1) =
      if ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        P.pdProj (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k -
          (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k).toEuclideanLin
            (P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k))
      else
        P.pdhgOp τ σ (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) := by
  rw [aaPDHGIter_def, P.aaPDHGTrace_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk]
  split_ifs <;> simp only [Fin.snoc_last]

theorem aaPDHGCount_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    P.aaPDHGCount τ σ D ε β η Dhat mA u₀ (k + 1) =
      if ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k + 1
      else
        P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k := by
  rw [aaPDHGCount_def, P.aaPDHGTrace_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk]
  split_ifs <;> rfl

theorem aaPDHGFallbackCount_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ (k + 1) =
      if ‖P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ k‖ ≤
          D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
            ((P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k
      else
        P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k + 1 := by
  rw [aaPDHGFallbackCount_def, P.aaPDHGTrace_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk]
  split_ifs <;> rfl

/-- Exact equivalence identifying the safeguarded Tikhonov AA-PDHG iterate and counters
`(u^k, i^k, j^k)` with the generic safeguarded AA state machine `Optimization.aaSafeguardSeq`
instantiated with `T = P.pdhgOp τ σ`, `P = P.pdProj`, and
`H_op j = (P.aaPDHGMatrix ... j).toEuclideanLin`. -/
theorem aaPDHG_eq_aaSafeguardSeq :
    ∀ k : ℕ,
      (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k, P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k,
          P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k) =
        Optimization.aaSafeguardSeq (P.pdhgOp τ σ) P.pdProj
          (fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap)
          D ε u₀ k := by
  intro k
  let H_op : ℕ → PDState m₁ m₂ n →L[ℝ] PDState m₁ m₂ n :=
    fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k =
        Optimization.aaSafeguardIter (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ k := by
      simpa [Optimization.aaSafeguardIter_def] using congrArg Prod.fst ih
    have hi : P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k =
        Optimization.aaSafeguardCount (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ k := by
      simpa [Optimization.aaSafeguardCount_def] using congrArg (fun x ↦ x.2.1) ih
    have hj : P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k =
        Optimization.aaSafeguardFallbackCount (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ k := by
      simpa [Optimization.aaSafeguardFallbackCount_def] using congrArg (fun x ↦ x.2.2) ih
    cases k with
    | zero => simp
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [Optimization.aaSafeguardSeq_succ, Optimization.aaSafeguardStep_succ,
        P.aaPDHGIter_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk,
        P.aaPDHGCount_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk,
        P.aaPDHGFallbackCount_succ_of_one_le τ σ D ε β η Dhat mA u₀ hk]
      have hres : P.aaPDHGResidual τ σ D ε β η Dhat mA u₀ (m + 1) =
          P.pdhgOp τ σ (Optimization.aaSafeguardSeq (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ (m + 1)).1 -
            (Optimization.aaSafeguardSeq (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ (m + 1)).1 := by
        rw [aaPDHGResidual_def, hu, Optimization.aaSafeguardIter_def]
      have hcnt : P.aaPDHGCount τ σ D ε β η Dhat mA u₀ (m + 1) =
          (Optimization.aaSafeguardSeq (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ (m + 1)).2.1 := by
        rw [hi, Optimization.aaSafeguardCount_def]
      rw [hres, hcnt]
      split_ifs with hcond
      · refine Prod.ext ?_ (Prod.ext rfl hj)
        rw [hu, Optimization.aaSafeguardIter_def]; rfl
      · refine Prod.ext ?_ (Prod.ext rfl (congrArg (· + 1) hj))
        rw [hu, Optimization.aaSafeguardIter_def]

theorem aaPDHGIter_eq_aaSafeguardIter (k : ℕ) :
    P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k =
      Optimization.aaSafeguardIter (P.pdhgOp τ σ) P.pdProj
        (fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap)
        D ε u₀ k := by
  simpa [Optimization.aaSafeguardIter_def] using
    congrArg Prod.fst (P.aaPDHG_eq_aaSafeguardSeq τ σ D ε β η Dhat mA u₀ k)

theorem aaPDHGCount_eq_aaSafeguardCount (k : ℕ) :
    P.aaPDHGCount τ σ D ε β η Dhat mA u₀ k =
      Optimization.aaSafeguardCount (P.pdhgOp τ σ) P.pdProj
        (fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap)
        D ε u₀ k := by
  simpa [Optimization.aaSafeguardCount_def] using
    congrArg (fun x ↦ x.2.1) (P.aaPDHG_eq_aaSafeguardSeq τ σ D ε β η Dhat mA u₀ k)

theorem aaPDHGFallbackCount_eq_aaSafeguardFallbackCount (k : ℕ) :
    P.aaPDHGFallbackCount τ σ D ε β η Dhat mA u₀ k =
      Optimization.aaSafeguardFallbackCount (P.pdhgOp τ σ) P.pdProj
        (fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap)
        D ε u₀ k := by
  simpa [Optimization.aaSafeguardFallbackCount_def] using
    congrArg (fun x ↦ x.2.2) (P.aaPDHG_eq_aaSafeguardSeq τ σ D ε β η Dhat mA u₀ k)

end Algorithm2

/-! ### 3. Feasibility Invariance and Remark 2 -/

section FeasibilityAndConvexRemark

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Every iterate `u^k` (`k ≥ 1`) generated by safeguarded AA-PDHG belongs to the primal–dual
feasible set `P.primalBox × P.dualCone`. -/
theorem aaPDHGIter_mem_feasible_of_one_le (hBox : P.IsBoxWellPosed)
    (τ σ D ε β η : ℝ) (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ)
    (mA : ℕ) (u₀ : PDState m₁ m₂ n) {k : ℕ} (hk : 1 ≤ k) :
    pdPrimal (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) ∈ P.primalBox ∧
      pdDual (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) ∈ P.dualCone := by
  rw [← P.pdProj_eq_self_iff hBox, P.aaPDHGIter_eq_aaSafeguardIter]
  exact Optimization.aaSafeguardIter_eq_proj_of_one_le (P.pdProj_pdhgOp hBox τ σ)
    (P.pdProj_idem hBox) _ D ε u₀ hk

/-- All iterates `u^k` (`k : ℕ`) of safeguarded AA-PDHG stay inside `P.primalBox × P.dualCone`
when the initial state `u₀` is feasible. -/
theorem aaPDHGIter_mem_feasible (hBox : P.IsBoxWellPosed) (τ σ D ε β η : ℝ)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    {u₀ : PDState m₁ m₂ n} (hu₀ : pdPrimal u₀ ∈ P.primalBox ∧ pdDual u₀ ∈ P.dualCone)
    (k : ℕ) :
    pdPrimal (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) ∈ P.primalBox ∧
      pdDual (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k) ∈ P.dualCone := by
  cases k with
  | zero => simpa only [aaPDHGIter_zero] using hu₀
  | succ m =>
    exact P.aaPDHGIter_mem_feasible_of_one_le hBox τ σ D ε β η Dhat mA u₀ (Nat.succ_pos m)

/-- Any convex combination `∑ i ∈ s, w i • u i` of primal–dual states lying in
`P.primalBox × P.dualCone` remains in `P.primalBox × P.dualCone`. -/
theorem convexCombination_mem_feasible {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (u : ι → PDState m₁ m₂ n) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hu : ∀ i ∈ s, pdPrimal (u i) ∈ P.primalBox ∧ pdDual (u i) ∈ P.dualCone) :
    pdPrimal (∑ i ∈ s, w i • u i) ∈ P.primalBox ∧
      pdDual (∑ i ∈ s, w i • u i) ∈ P.dualCone := by
  have hprimal : ∀ t : Finset ι,
      pdPrimal (∑ i ∈ t, w i • u i) = ∑ i ∈ t, w i • pdPrimal (u i) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => simp [Finset.sum_cons, ih]
  have hdual : ∀ t : Finset ι,
      pdDual (∑ i ∈ t, w i • u i) = ∑ i ∈ t, w i • pdDual (u i) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => simp [Finset.sum_cons, ih]
  rw [hprimal s, hdual s]
  exact ⟨P.convex_primalBox.sum_mem hw_nn hw_sum fun i hi ↦ (hu i hi).1,
    P.convex_dualCone.sum_mem hw_nn hw_sum fun i hi ↦ (hu i hi).2⟩

end FeasibilityAndConvexRemark

/-! ### 4. Section 3.1 Global Convergence Analysis -/

section ConvergenceAnalysis

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

private noncomputable def aaPDHGCLM (P : LPBoxProblem m₁ m₂ n) (τ σ D ε β η : ℝ)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n) : ℕ → PDState m₁ m₂ n →L[ℝ] PDState m₁ m₂ n :=
  fun j ↦ (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j).toEuclideanLin.toContinuousLinearMap

private lemma norm_aaPDHGCLM_le {P : LPBoxProblem m₁ m₂ n} {τ σ D ε β η M : ℝ}
    {Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ} {mA : ℕ}
    {u₀ : PDState m₁ m₂ n}
    (hH : ∀ k : ℕ,
      open scoped Matrix.Norms.L2Operator in
      ‖P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k‖ ≤ M) (j : ℕ) :
    ‖P.aaPDHGCLM τ σ D ε β η Dhat mA u₀ j‖ ≤ M := by
  open scoped Matrix.Norms.L2Operator in
  rw [aaPDHGCLM, show LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j)) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ j) from rfl,
    ← Matrix.l2_opNorm_def]
  exact hH j

/-- Infinite AA step activation: whenever `P.IsBoxWellPosed`, `0 < τ`, `0 < σ`,
`σ * τ * ‖P.K‖₂^2 < 1`, the fixed-point set of `P.pdhgOp τ σ` is nonempty, and `0 < D`, safeguarded
AA-PDHG passes the residual safeguard test infinitely many times (`K_{aa}` is infinite). -/
theorem aaPDHG_infinite_aaSteps (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    {D : ℝ} (hD : 0 < D) (ε β η : ℝ)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n) :
    (P.aaPDHGKaa τ σ D ε β η Dhat mA u₀).Infinite := by
  have hinf := Optimization.infinite_aaSteps_of_aaSafeguardSeq
    (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
    (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
    hFix (P.pdProj_pdhgOp hBox τ σ) (P.aaPDHGCLM τ σ D ε β η Dhat mA u₀) hD ε u₀
  refine hinf.mono fun k hk ↦ ?_
  rw [P.mem_aaPDHGKaa_iff, P.aaPDHGResidual_def,
    P.aaPDHGIter_eq_aaSafeguardIter τ σ D ε β η Dhat mA u₀ k,
    P.aaPDHGCount_eq_aaSafeguardCount τ σ D ε β η Dhat mA u₀ k]
  exact hk

/-- Uniform weighted anchor-ball bound: whenever `P.IsBoxWellPosed`, `0 < τ`, `0 < σ`,
`σ * τ * ‖P.K‖₂^2 < 1`, `0 ≤ D`, `0 < ε`, and `‖H^k‖₂ ≤ M` for all `k`, every safeguarded AA-PDHG
iterate stays within the uniform weighted ball around any fixed point `u* ∈ Fix(T)`. -/
theorem aaPDHG_metricNorm_sub_le (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    {D ε β η M : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n)
    (hH : ∀ k : ℕ,
      open scoped Matrix.Norms.L2Operator in
      ‖P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k‖ ≤ M)
    {uStar : PDState m₁ m₂ n} (huStar : uStar ∈ Function.fixedPoints (P.pdhgOp τ σ))
    (k : ℕ) :
    metricNorm (P.pdhgMetricOp τ σ) (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k - uStar) ≤
      metricNorm (P.pdhgMetricOp τ σ) (u₀ - uStar) +
        M * Real.sqrt (P.pdhgMetricUpperBound τ σ) * D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
          ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ε)) := by
  rw [P.aaPDHGIter_eq_aaSafeguardIter]
  exact Optimization.metricNorm_aaSafeguardIter_sub_le
    (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
    (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
    P.lipschitzWith_one_pdProj (P.pdProj_pdhgOp hBox τ σ) (P.pdProj_idem hBox)
    (P.aaPDHGCLM τ σ D ε β η Dhat mA u₀) hD hε (norm_aaPDHGCLM_le hH) u₀ huStar k

/-- Weighted-metric quasi-Fejér monotonicity: whenever `P.IsBoxWellPosed`, `0 < τ`, `0 < σ`,
`σ * τ * ‖P.K‖₂^2 < 1`, `0 < ε`, and `‖H^k‖₂ ≤ M` for all `k`, the safeguarded AA-PDHG iterate
sequence is `P.pdhgMetricOp τ σ`-metric quasi-Fejér monotone with respect to `Fix(T)`. -/
theorem aaPDHG_isMetricQuasiFejerMonotone (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (D : ℝ) {ε β η M : ℝ} (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n)
    (hH : ∀ k : ℕ,
      open scoped Matrix.Norms.L2Operator in
      ‖P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k‖ ≤ M) :
    Optimization.IsMetricQuasiFejerMonotone (P.pdhgMetricOp τ σ)
      (Function.fixedPoints (P.pdhgOp τ σ)) (P.aaPDHGIter τ σ D ε β η Dhat mA u₀) := by
  have hqf := Optimization.isMetricQuasiFejerMonotone_aaSafeguardIter
    (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
    (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
    P.lipschitzWith_one_pdProj (P.pdProj_pdhgOp hBox τ σ) (P.pdProj_idem hBox)
    (P.aaPDHGCLM τ σ D ε β η Dhat mA u₀) D hε (norm_aaPDHGCLM_le hH) u₀
  intro z hz
  obtain ⟨e, he_nn, he_sum, he_rec⟩ := hqf z hz
  refine ⟨e, he_nn, he_sum, fun k ↦ ?_⟩
  change metricNorm (P.pdhgMetricOp τ σ)
      (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ (k + 1) - z) ^ 2 ≤
    metricNorm (P.pdhgMetricOp τ σ)
      (P.aaPDHGIter τ σ D ε β η Dhat mA u₀ k - z) ^ 2 + e k
  rw [P.aaPDHGIter_eq_aaSafeguardIter, P.aaPDHGIter_eq_aaSafeguardIter]
  exact he_rec k

/-- Global strong convergence of safeguarded AA-PDHG to a fixed point: whenever `P.IsBoxWellPosed`,
`0 < τ`, `0 < σ`, `σ * τ * ‖P.K‖₂^2 < 1`, `Fix(T)` is nonempty, `0 < ε`, and `‖H^k‖₂ ≤ M` for all
`k`, the safeguarded AA-PDHG sequence `{u^k}` converges strongly to some `u* ∈ Fix(T)`. -/
theorem aaPDHG_tendsto_fixedPoint (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    (D : ℝ) {ε β η M : ℝ} (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n)
    (hH : ∀ k : ℕ,
      open scoped Matrix.Norms.L2Operator in
      ‖P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k‖ ≤ M) :
    ∃ uStar ∈ Function.fixedPoints (P.pdhgOp τ σ),
      Tendsto (P.aaPDHGIter τ σ D ε β η Dhat mA u₀) atTop (𝓝 uStar) := by
  obtain ⟨uStar, huStar_mem, huStar_lim⟩ :=
    Optimization.exists_mem_fixedPoints_tendsto_aaSafeguardIter
      (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
      (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
      P.lipschitzWith_one_pdProj (P.pdProj_pdhgOp hBox τ σ) (P.pdProj_idem hBox)
      hFix (P.aaPDHGCLM τ σ D ε β η Dhat mA u₀) D hε (norm_aaPDHGCLM_le hH) u₀
  refine ⟨uStar, huStar_mem, ?_⟩
  have hfun : P.aaPDHGIter τ σ D ε β η Dhat mA u₀ =
      Optimization.aaSafeguardIter (P.pdhgOp τ σ) P.pdProj (P.aaPDHGCLM τ σ D ε β η Dhat mA u₀)
        D ε u₀ :=
    funext fun k ↦ P.aaPDHGIter_eq_aaSafeguardIter τ σ D ε β η Dhat mA u₀ k
  rw [hfun]
  exact huStar_lim

/-- KKT and primal–dual optimality of the safeguarded AA-PDHG limit: under the hypotheses of
`aaPDHG_tendsto_fixedPoint`, the iterates converge to a point `u*` whose primal–dual components
`(pdPrimal u*, pdDual u*)` extend to a KKT (hence primal and dual optimal) solution of `P`. -/
theorem aaPDHG_tendsto_kkt (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    (D : ℝ) {ε β η M : ℝ} (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (mA : ℕ)
    (u₀ : PDState m₁ m₂ n)
    (hH : ∀ k : ℕ,
      open scoped Matrix.Norms.L2Operator in
      ‖P.aaPDHGMatrix τ σ D ε β η Dhat mA u₀ k‖ ≤ M) :
    ∃ (uStar : PDState m₁ m₂ n) (lamPlus lamMinus : Fin n → ℝ),
      P.IsKKTSolution (pdPrimal uStar) (pdDual uStar) lamPlus lamMinus ∧
        P.IsPrimalOptimal (pdPrimal uStar) ∧
        P.IsDualOptimal (pdDual uStar) lamPlus lamMinus ∧
        Tendsto (P.aaPDHGIter τ σ D ε β η Dhat mA u₀) atTop (𝓝 uStar) := by
  obtain ⟨uStar, huStar_mem, huStar_lim⟩ :=
    P.aaPDHG_tendsto_fixedPoint hBox hτ hσ hstep hFix D hε Dhat mA u₀ hH
  obtain ⟨lamPlus, lamMinus, hKKT⟩ :=
    (P.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution hBox hτ hσ).mp huStar_mem
  exact ⟨uStar, lamPlus, lamMinus, hKKT, hKKT.primalOptimal, hKKT.dualOptimal, huStar_lim⟩

end ConvergenceAnalysis

end LPBoxProblem

section BoundednessRemark

/-- Tikhonov regularization with fixed `η = 1` ensures well-posedness of each individual AA step,
but without column filtering does not uniformly bound `‖H^k‖₂` across all matrices `(ΔU, ΔG)`:
for every target bound `C : ℝ`, there exists `ΔU : Matrix (Fin 2) (Fin 2) ℝ` with
`C < ‖Optimization.tikhonovAAOperator ΔU 1 1 0 1‖₂`. -/
theorem aaPDHG_tikhonov_unfiltered_unbounded_remark (C : ℝ) :
    ∃ ΔU : Matrix (Fin 2) (Fin 2) ℝ,
      open scoped Matrix.Norms.L2Operator in
      C < ‖Optimization.tikhonovAAOperator ΔU 1 1 0 1‖ :=
  Optimization.exists_tikhonovAAOperator_unfiltered_unbounded_fin_two C

end BoundednessRemark

end Papers.arxiv_2508_08062

end
