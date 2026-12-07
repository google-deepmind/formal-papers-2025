module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Yahao Ding, Zhaohui Yang,
   Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei, "Toward Efficient and
   Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication
   Approach", arXiv:2510.11514 (v2), https://arxiv.org/abs/2510.11514. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11514.IMMFilter
public import Papers.arxiv_2510_11514.RobustBeamforming

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Refutation of Proposition 1, Sub-problem 2 Analysis, and Joint System Witness
  (`arXiv:2510.11514v2`)

This module formalizes Sub-problem 2 (`\eqref{eq52}`, `main.tex:800-818`), Appendix A
(`main.tex:1114-1133`), the Case-2 refutation of `Proposition 1`, the sharp characterization of
Sub-problem 2, and a joint non-vacuity witness across the entire system model:

- Sub-problem 2 feasibility and objectives (`\eqref{eq52}`, `\eqref{appendix1a}`):
  `subproblem2Feasible`, `subproblem2SumObj`, `subproblem2TermObj`, and the Proposition 1 clamped
  candidate `prop1Candidate`.
- Appendix A Lagrangian analysis (`\eqref{appendix1a}`–`\eqref{appendixeq2}`): exact first and
  second partial derivatives showing that the stationary point has strictly positive second
  derivative `(η F)³ / (ι D_k)² > 0` and in fact **globally minimizes** `appendixALagrangian` over
  the box `[ρ_{LB,k}, ρ_{UB,k}]` (`prop1Candidate_minimizes_appendixALagrangian`), rather than
  maximizing it.
- Literal Case-2 refutation (`proposition1_refuted`): under all standing and local hypotheses
  (`K = 2, N = 4, L = 2`, `0 < ι, F, P_{c&s}, P_t, λ`, `0 < D_k`, `0 < ρ_{LB,k} < ρ_{UB,k} < 1`),
  there exists a feasible asymmetric semantic extraction ratio `ρ̃` strictly outperforming every
  feasible `prop1Candidate · η` in both the summed objective `\eqref{appendix1a}` and the
  coordinate objective `\eqref{eq52a}`.
- Sharp Sub-problem 2 characterizations: exact closed-form optimum for `K = 1`
  (`subproblem2_fin1_optimal`) and the general-`K` extreme-point condition proving that any global
  maximizer has at most one coordinate strictly inside `(ρ_{LB,k}, min(ρ_{UB,k}, ι D_k / λ))`
  (`subproblem2_at_most_one_interior_of_isMax`).
- Joint non-vacuity (`exists_joint_system_witness`): inhabits `IsUncorrelatedUnitSignal`, IMM filter
  covariances, `eq40Feasible`/`eq41Feasible` with nonnegative secrecy gaps, positive-definite
  `fimBetaBeta` and `crbLMI`, repaired `subproblem1Feasible`, and `subproblem2Feasible` together
  with the refutation of `Proposition 1` on a non-degenerate `N = 4, K = 2, L = 2` system.

## Main declarations

- `Papers.arxiv_2510_11514.subproblem2Feasible`,
  `Papers.arxiv_2510_11514.subproblem2SumObj`,
  `Papers.arxiv_2510_11514.subproblem2TermObj`,
  `Papers.arxiv_2510_11514.prop1Candidate`.
- `Papers.arxiv_2510_11514.appendixALagrangian`,
  `Papers.arxiv_2510_11514.hasDerivAt_appendixALagrangianCoord`,
  `Papers.arxiv_2510_11514.hasDerivAt_deriv_appendixALagrangianCoord`,
  `Papers.arxiv_2510_11514.prop1Candidate_minimizes_appendixALagrangian`.
- `Papers.arxiv_2510_11514.proposition1_refuted`.
- `Papers.arxiv_2510_11514.subproblem2_fin1_optimal`,
  `Papers.arxiv_2510_11514.subproblem2_at_most_one_interior_of_isMax`.
- `Papers.arxiv_2510_11514.exists_joint_system_witness`.

## Source correspondence

- `main.tex`, Section V.B.2 (`L800-L818`) and Appendix A
  (`L1114-L1133`).

## Formalization Notes

- Proposition 1 (`main.tex:810-812`) and Appendix A (`main.tex:1114-1133`) are refuted (`Case 2`):
  the Appendix A Lagrangian summand `ι D_k / ρ_k + η F ln ρ_k` is strictly quasiconvex on
  `(0, ∞)` with positive second derivative at `ι D_k / (η F)`, so `prop1Candidate` globally
  minimizes the Lagrangian on the box `[ρ_{LB,k}, ρ_{UB,k}]` and fails to solve `\eqref{eq52}`.
-/

public section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2510_11514

section Subproblem2Definitions

variable {K : ℕ}

/-- Feasibility predicate for Sub-problem 2 (`\eqref{eq52}`, `main.tex:805`, together with upper
bound `ρUB` from `\eqref{appendix1b}`, `main.tex:1122`). -/
def subproblem2Feasible (D : Fin K → ℝ) (ι F : ℝ) (ρLB ρUB : Fin K → ℝ) (Pcs Pt lam : ℝ)
    (ρ : Fin K → ℝ) : Prop :=
  (∀ k, ρLB k ≤ ρ k ∧ ρ k ≤ ρUB k) ∧
  computingPower F ρ + Pcs ≤ Pt ∧
  (∀ k, (ι / ρ k) * D k ≥ lam)

/-- Definitional unfolding of `subproblem2Feasible`. -/
lemma subproblem2Feasible_iff (D : Fin K → ℝ) (ι F : ℝ) (ρLB ρUB : Fin K → ℝ) (Pcs Pt lam : ℝ)
    (ρ : Fin K → ℝ) :
    subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρ ↔
      (∀ k, ρLB k ≤ ρ k ∧ ρ k ≤ ρUB k) ∧
        computingPower F ρ + Pcs ≤ Pt ∧
        (∀ k, (ι / ρ k) * D k ≥ lam) := by rfl

/-- When `∀ k, ρUB k ≤ 1`, every `subproblem2Feasible` extraction vector satisfies `\eqref{eqGOPb}`.
-/
theorem subproblem2Feasible_box_one {D : Fin K → ℝ} {ι F : ℝ} {ρLB ρUB : Fin K → ℝ}
    {Pcs Pt lam : ℝ} {ρ : Fin K → ℝ} (hUB : ∀ k, ρUB k ≤ 1)
    (h : subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρ) (k : Fin K) :
    ρLB k ≤ ρ k ∧ ρ k ≤ 1 :=
  ⟨(h.1 k).1, (h.1 k).2.trans (hUB k)⟩

/-- Summed Sub-problem 2 objective `∑ k, (ι / ρ_k) D_k` appearing in Appendix A
(`\eqref{appendix1a}`, `main.tex:1121`). -/
noncomputable def subproblem2SumObj (D : Fin K → ℝ) (ι : ℝ) (ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (ι / ρ k) * D k

/-- Definitional unfolding of `subproblem2SumObj`. -/
lemma subproblem2SumObj_def (D : Fin K → ℝ) (ι : ℝ) (ρ : Fin K → ℝ) :
    subproblem2SumObj D ι ρ = ∑ k : Fin K, (ι / ρ k) * D k := by rfl

/-- Per-device objective `(ι / ρ_k) D_k` written literally in `\eqref{eq52a}` (`main.tex:804`). -/
noncomputable def subproblem2TermObj (D : Fin K → ℝ) (ι : ℝ) (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (ι / ρ k) * D k

/-- Definitional unfolding of `subproblem2TermObj`. -/
lemma subproblem2TermObj_def (D : Fin K → ℝ) (ι : ℝ) (ρ : Fin K → ℝ) (k : Fin K) :
    subproblem2TermObj D ι ρ k = (ι / ρ k) * D k := by rfl

/-- Closed-form candidate formula `ρ_k*(η) = min(max(ι D_k / (η F), ρ_{LB,k}), ρ_{UB,k})` claimed
by Proposition 1 (`main.tex:811, 1132`). -/
noncomputable def prop1Candidate (D : Fin K → ℝ) (ι F : ℝ) (ρLB ρUB : Fin K → ℝ) (η : ℝ)
    (k : Fin K) : ℝ :=
  min (max ((ι * D k) / (η * F)) (ρLB k)) (ρUB k)

/-- Definitional unfolding of `prop1Candidate`. -/
lemma prop1Candidate_def (D : Fin K → ℝ) (ι F : ℝ) (ρLB ρUB : Fin K → ℝ) (η : ℝ) (k : Fin K) :
    prop1Candidate D ι F ρLB ρUB η k =
      min (max ((ι * D k) / (η * F)) (ρLB k)) (ρUB k) := by rfl

/-- When `η ≤ 0` and `0 < ι D_k`, `0 < F`, `0 < ρ_{LB,k} ≤ ρ_{UB,k}`, Proposition 1 collapses to
the lower bound `ρ_{LB,k}`. -/
theorem prop1Candidate_eq_lb_of_nonpos {D : Fin K → ℝ} {ι F : ℝ} {ρLB ρUB : Fin K → ℝ} {η : ℝ}
    (hι : 0 < ι) (hF : 0 < F) (hD : ∀ k, 0 < D k) (hLB : ∀ k, 0 < ρLB k)
    (hOrder : ∀ k, ρLB k ≤ ρUB k) (hη : η ≤ 0) (k : Fin K) :
    prop1Candidate D ι F ρLB ρUB η k = ρLB k := by
  rw [prop1Candidate_def]
  have hle : (ι * D k) / (η * F) ≤ ρLB k := by
    have hnum : 0 ≤ ι * D k := (mul_pos hι (hD k)).le
    have hden : η * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hη hF.le
    exact (div_nonpos_of_nonneg_of_nonpos hnum hden).trans (hLB k).le
  rw [max_eq_right hle, min_eq_left (hOrder k)]

end Subproblem2Definitions

section AppendixALagrangianAnalysis

variable {K : ℕ}

/-- Appendix A Lagrangian `∑ k, (ι / ρ_k) D_k + η (F ∑ k, ln ρ_k - P_{c&s} + P_t)`
(`\eqref{appendix1a}`, `main.tex:1121`). -/
noncomputable def appendixALagrangian (ι F Pcs Pt : ℝ) (D ρ : Fin K → ℝ) (η : ℝ) : ℝ :=
  (∑ k : Fin K, (ι / ρ k) * D k) + η * (F * (∑ k : Fin K, Real.log (ρ k)) - Pcs + Pt)

/-- Definitional unfolding of `appendixALagrangian`. -/
lemma appendixALagrangian_def (ι F Pcs Pt : ℝ) (D ρ : Fin K → ℝ) (η : ℝ) :
    appendixALagrangian ι F Pcs Pt D ρ η =
      (∑ k : Fin K, (ι / ρ k) * D k) + η * (F * (∑ k : Fin K, Real.log (ρ k)) - Pcs + Pt) := by
  rfl

/-- Single-coordinate Lagrangian summand `(ι D_val) / x + η F ln x`. -/
noncomputable def appendixALagrangianCoord (ι F dVal η x : ℝ) : ℝ :=
  (ι * dVal) / x + η * F * Real.log x

/-- Definitional unfolding of `appendixALagrangianCoord`. -/
lemma appendixALagrangianCoord_def (ι F dVal η x : ℝ) :
    appendixALagrangianCoord ι F dVal η x = (ι * dVal) / x + η * F * Real.log x := by rfl

/-- Exact decomposition of `appendixALagrangian` into coordinate summands plus the
`η (P_t - P_{c&s})` constant. -/
theorem appendixALagrangian_eq_sum (ι F Pcs Pt : ℝ) (D ρ : Fin K → ℝ) (η : ℝ) :
    appendixALagrangian ι F Pcs Pt D ρ η =
      (∑ k : Fin K, appendixALagrangianCoord ι F (D k) η (ρ k)) + η * (Pt - Pcs) := by
  simp only [appendixALagrangian_def, appendixALagrangianCoord_def, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hsum : ∑ k : Fin K, (ι / ρ k) * D k = ∑ k : Fin K, (ι * D k) / ρ k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- First partial derivative of the Appendix A Lagrangian along coordinate `k`
(`\eqref{appendixeq2}`, `main.tex:1129`). -/
theorem hasDerivAt_appendixALagrangianCoord (ι F dVal η : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (appendixALagrangianCoord ι F dVal η)
      (-(ι * dVal) / x ^ 2 + (η * F) / x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (ι * dVal) * t⁻¹) (-(ι * dVal) / x ^ 2) x := by
    have hinv := hasDerivAt_inv hx
    simpa [div_eq_mul_inv, mul_neg] using hinv.const_mul (ι * dVal)
  have h2 : HasDerivAt (fun t : ℝ ↦ (η * F) * Real.log t) ((η * F) / x) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx).const_mul (η * F)
  have hfun : appendixALagrangianCoord ι F dVal η =
      fun t : ℝ ↦ (ι * dVal) * t⁻¹ + (η * F) * Real.log t := by
    ext t
    simp [appendixALagrangianCoord, div_eq_mul_inv]
  rw [hfun]
  exact h1.add h2

/-- Second derivative of the Appendix A Lagrangian summand: at any nonzero `x`, it equals
`(2 ι D_val - η F x) / x³`, which is strictly positive at `x = (ι D_val) / (η F)`. -/
theorem hasDerivAt_deriv_appendixALagrangianCoord (ι F dVal η : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(ι * dVal) / t ^ 2 + (η * F) / t)
      ((2 * ι * dVal - η * F * x) / x ^ 3) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2) x :=
    (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
  have h1 : HasDerivAt (fun t : ℝ ↦ -(ι * dVal) * (t ^ 2)⁻¹)
      (-(ι * dVal) * (-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2)) x :=
    hsq.const_mul (-(ι * dVal))
  have h2 : HasDerivAt (fun t : ℝ ↦ (η * F) * t⁻¹) ((η * F) * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx).const_mul (η * F)
  have hadd := h1.add h2
  have heqDeriv :
      -(ι * dVal) * (-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2) + (η * F) * (-(x ^ 2)⁻¹) =
        (2 * ι * dVal - η * F * x) / x ^ 3 := by
    field_simp [hx]
    ring
  rw [heqDeriv] at hadd
  have heqFun : (fun t : ℝ ↦ -(ι * dVal) / t ^ 2 + (η * F) / t) =
      fun t : ℝ ↦ -(ι * dVal) * (t ^ 2)⁻¹ + (η * F) * t⁻¹ := by
    ext t
    simp [div_eq_mul_inv]
  rw [heqFun]
  exact hadd

/-- At the stationary point `x₀ = (ι D_val) / (η F)` with `0 < ι D_val` and `0 < η F`, the second
derivative of the Appendix A Lagrangian equals `(η F)³ / (ι D_val)² > 0` (strict minimum). -/
theorem secondDeriv_appendixALagrangianCoord_pos {ι F dVal η : ℝ}
    (hc : 0 < ι * dVal) (hm : 0 < η * F) :
    let x₀ := (ι * dVal) / (η * F)
    (2 * ι * dVal - η * F * x₀) / x₀ ^ 3 = (η * F) ^ 3 / (ι * dVal) ^ 2 ∧
      0 < (2 * ι * dVal - η * F * x₀) / x₀ ^ 3 := by
  intro x₀
  have hι : ι ≠ 0 := left_ne_zero_of_mul hc.ne'
  have hd : dVal ≠ 0 := right_ne_zero_of_mul hc.ne'
  have hη : η ≠ 0 := left_ne_zero_of_mul hm.ne'
  have hF : F ≠ 0 := right_ne_zero_of_mul hm.ne'
  have heq : (2 * ι * dVal - η * F * x₀) / x₀ ^ 3 = (η * F) ^ 3 / (ι * dVal) ^ 2 := by
    dsimp only [x₀]
    field_simp [hι, hd, hη, hF]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

private lemma coord_min_bound {c m a b x : ℝ} (hc : 0 < c) (hm : 0 < m)
    (ha : 0 < a) (hab : a ≤ b) (hxa : a ≤ x) (hxb : x ≤ b) :
    let xStar := min (max (c / m) a) b
    c / xStar + m * Real.log xStar ≤ c / x + m * Real.log x ∧
      (x ≠ xStar → c / xStar + m * Real.log xStar < c / x + m * Real.log x) := by
  intro xStar
  have hxpos : 0 < x := lt_of_lt_of_le ha hxa
  have log_sub_lt : ∀ {t : ℝ}, 0 < t → t ≠ 1 → Real.log t < t - 1 := by
    intro t ht ht1
    have hne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
    have h := Real.add_one_lt_exp hne
    rw [Real.exp_log ht] at h
    linarith
  have log_sub_le : ∀ {t : ℝ}, 0 < t → Real.log t ≤ t - 1 := by
    intro t ht
    have h := Real.add_one_le_exp (Real.log t)
    rw [Real.exp_log ht] at h
    linarith
  by_cases h1 : c / m ≤ a
  · have hxStar : xStar = a := by
      dsimp only [xStar]
      rw [max_eq_right h1, min_eq_left hab]
    have hma : c ≤ m * a := by
      rw [mul_comm]
      exact (div_le_iff₀ hm).mp h1
    have hlog : 1 - a / x ≤ Real.log (x / a) := by
      have h := log_sub_le (div_pos ha hxpos)
      rw [Real.log_div ha.ne' hxpos.ne'] at h
      rw [Real.log_div hxpos.ne' ha.ne']
      linarith
    have hdiff : c / a + m * Real.log a ≤ c / x + m * Real.log x := by
      rw [← sub_nonneg]
      have hid : c / x + m * Real.log x - (c / a + m * Real.log a) =
          c * (1 / x - 1 / a) + m * Real.log (x / a) := by
        rw [Real.log_div hxpos.ne' ha.ne']
        ring
      have hlin : (m * a - c) * (x - a) / (a * x) ≤ c * (1 / x - 1 / a) + m * (1 - a / x) := by
        have heq : c * (1 / x - 1 / a) + m * (1 - a / x) =
            (m * a - c) * (x - a) / (a * x) := by
          field_simp [ha.ne', hxpos.ne']
          ring
        rw [heq]
      have hnn : 0 ≤ (m * a - c) * (x - a) / (a * x) := by
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr hxa))
          (mul_pos ha hxpos).le
      nlinarith [mul_le_mul_of_nonneg_left hlog hm.le]
    refine ⟨by simpa [hxStar] using hdiff, fun hne ↦ ?_⟩
    rw [hxStar] at hne ⊢
    have hax : a < x := lt_of_le_of_ne hxa hne.symm
    have hdivne : a / x ≠ 1 := (div_lt_one hxpos).mpr hax |>.ne
    have hlogStrict : 1 - a / x < Real.log (x / a) := by
      have h := log_sub_lt (div_pos ha hxpos) hdivne
      rw [Real.log_div ha.ne' hxpos.ne'] at h
      rw [Real.log_div hxpos.ne' ha.ne']
      linarith
    have hid : c / x + m * Real.log x - (c / a + m * Real.log a) =
        c * (1 / x - 1 / a) + m * Real.log (x / a) := by
      rw [Real.log_div hxpos.ne' ha.ne']
      ring
    have heq : c * (1 / x - 1 / a) + m * (1 - a / x) =
        (m * a - c) * (x - a) / (a * x) := by
      field_simp [ha.ne', hxpos.ne']
      ring
    have hnn : 0 ≤ (m * a - c) * (x - a) / (a * x) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr hxa)) (mul_pos ha hxpos).le
    have hmul : m * (1 - a / x) < m * Real.log (x / a) :=
      mul_lt_mul_of_pos_left hlogStrict hm
    linarith
  · push Not at h1
    by_cases h2 : b ≤ c / m
    · have hxStar : xStar = b := by
        dsimp only [xStar]
        rw [max_eq_left h1.le, min_eq_right h2]
      have hmb : m * b ≤ c := by
        rw [mul_comm]
        exact (le_div_iff₀ hm).mp h2
      have hlog : -(b / x - 1) ≤ Real.log (x / b) := by
        have h := log_sub_le (div_pos (lt_of_lt_of_le ha hab) hxpos)
        rw [Real.log_div (lt_of_lt_of_le ha hab).ne' hxpos.ne'] at h
        rw [Real.log_div hxpos.ne' (lt_of_lt_of_le ha hab).ne']
        linarith
      have hdiff : c / b + m * Real.log b ≤ c / x + m * Real.log x := by
        rw [← sub_nonneg]
        have hid : c / x + m * Real.log x - (c / b + m * Real.log b) =
            c * (1 / x - 1 / b) + m * Real.log (x / b) := by
          rw [Real.log_div hxpos.ne' (lt_of_lt_of_le ha hab).ne']
          ring
        have heq : c * (1 / x - 1 / b) - m * (b / x - 1) =
            (c - m * b) * (b - x) / (b * x) := by
          field_simp [(lt_of_lt_of_le ha hab).ne', hxpos.ne']
        have hnn : 0 ≤ (c - m * b) * (b - x) / (b * x) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hmb) (sub_nonneg.mpr hxb))
            (mul_pos (lt_of_lt_of_le ha hab) hxpos).le
        nlinarith [mul_le_mul_of_nonneg_left hlog hm.le]
      refine ⟨by simpa [hxStar] using hdiff, fun hne ↦ ?_⟩
      rw [hxStar] at hne ⊢
      have hxb' : x < b := lt_of_le_of_ne hxb hne
      have hbpos : 0 < b := lt_of_lt_of_le ha hab
      have hdivne : b / x ≠ 1 := (one_lt_div hxpos).mpr hxb' |>.ne'
      have hlogStrict : -(b / x - 1) < Real.log (x / b) := by
        have h := log_sub_lt (div_pos hbpos hxpos) hdivne
        rw [Real.log_div hbpos.ne' hxpos.ne'] at h
        rw [Real.log_div hxpos.ne' hbpos.ne']
        linarith
      have hid : c / x + m * Real.log x - (c / b + m * Real.log b) =
          c * (1 / x - 1 / b) + m * Real.log (x / b) := by
        rw [Real.log_div hxpos.ne' hbpos.ne']
        ring
      have heq : c * (1 / x - 1 / (b : ℝ)) - m * (b / x - 1) =
          (c - m * b) * (b - x) / (b * x) := by
        field_simp [hbpos.ne', hxpos.ne']
      have hnn : 0 ≤ (c - m * b) * (b - x) / (b * x) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hmb) (sub_nonneg.mpr hxb))
          (mul_pos hbpos hxpos).le
      have hmul : m * (-(b / x - 1)) < m * Real.log (x / b) :=
        mul_lt_mul_of_pos_left hlogStrict hm
      linarith
    · push Not at h2
      have hxStar : xStar = c / m := by
        dsimp only [xStar]
        rw [max_eq_left h1.le, min_eq_left h2.le]
      have hx0pos : 0 < c / m := div_pos hc hm
      have hdiff : c / (c / m) + m * Real.log (c / m) ≤ c / x + m * Real.log x := by
        rw [← sub_nonneg]
        have hid : c / x + m * Real.log x - (c / (c / m) + m * Real.log (c / m)) =
            c * (1 / x - 1 / (c / m)) - m * Real.log ((c / m) / x) := by
          rw [Real.log_div hx0pos.ne' hxpos.ne']
          ring
        have hlog := log_sub_le (div_pos hx0pos hxpos)
        have heq : c * (1 / x - 1 / (c / m)) - m * ((c / m) / x - 1) = 0 := by
          field_simp [hc.ne', hm.ne', hxpos.ne']
          ring
        nlinarith [mul_le_mul_of_nonneg_left hlog hm.le]
      refine ⟨by simpa [hxStar] using hdiff, fun hne ↦ ?_⟩
      rw [hxStar] at hne ⊢
      have hdivne : (c / m) / x ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq hxpos.ne').mp hdiv).symm
      have hlogStrict := log_sub_lt (div_pos hx0pos hxpos) hdivne
      have hid : c / x + m * Real.log x - (c / (c / m) + m * Real.log (c / m)) =
          c * (1 / x - 1 / (c / m)) - m * Real.log ((c / m) / x) := by
        rw [Real.log_div hx0pos.ne' hxpos.ne']
        ring
      have heq : c * (1 / x - 1 / (c / m)) - m * ((c / m) / x - 1) = 0 := by
        field_simp [hc.ne', hm.ne', hxpos.ne']
        ring
      have hmul : m * Real.log ((c / m) / x) < m * ((c / m) / x - 1) :=
        mul_lt_mul_of_pos_left hlogStrict hm
      linarith

/-- Global minimization theorem explaining why Appendix A fails: for `0 < η`, `0 < F`, `0 < ι`,
`∀ k, 0 < D k`, and `∀ k, 0 < ρLB k ≤ ρUB k`, the Proposition 1 candidate `prop1Candidate · η`
**globally minimizes** (and strictly minimizes when `ρ ≠ prop1Candidate · η`) the Appendix A
Lagrangian `\eqref{appendix1a}` over the box `\eqref{appendix1b}`. -/
theorem prop1Candidate_minimizes_appendixALagrangian {ι F Pcs Pt η : ℝ}
    (hι : 0 < ι) (hF : 0 < F) (hη : 0 < η) {D ρLB ρUB ρ : Fin K → ℝ}
    (hD : ∀ k, 0 < D k) (hLB : ∀ k, 0 < ρLB k) (hOrder : ∀ k, ρLB k ≤ ρUB k)
    (hBox : ∀ k, ρLB k ≤ ρ k ∧ ρ k ≤ ρUB k) :
    appendixALagrangian ι F Pcs Pt D (prop1Candidate D ι F ρLB ρUB η) η ≤
      appendixALagrangian ι F Pcs Pt D ρ η ∧
      (ρ ≠ prop1Candidate D ι F ρLB ρUB η →
        appendixALagrangian ι F Pcs Pt D (prop1Candidate D ι F ρLB ρUB η) η <
          appendixALagrangian ι F Pcs Pt D ρ η) := by
  rw [appendixALagrangian_eq_sum, appendixALagrangian_eq_sum]
  have hcoord : ∀ k : Fin K,
      appendixALagrangianCoord ι F (D k) η (prop1Candidate D ι F ρLB ρUB η k) ≤
        appendixALagrangianCoord ι F (D k) η (ρ k) ∧
        (ρ k ≠ prop1Candidate D ι F ρLB ρUB η k →
          appendixALagrangianCoord ι F (D k) η (prop1Candidate D ι F ρLB ρUB η k) <
            appendixALagrangianCoord ι F (D k) η (ρ k)) := by
    intro k
    have hm : 0 < η * F := mul_pos hη hF
    have hc : 0 < ι * D k := mul_pos hι (hD k)
    have hcm := coord_min_bound hc hm (hLB k) (hOrder k) (hBox k).1 (hBox k).2
    simpa [appendixALagrangianCoord, prop1Candidate_def, div_eq_mul_inv, mul_assoc,
      mul_comm, mul_left_comm] using hcm
  refine ⟨?_, fun hne ↦ ?_⟩
  · linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hcoord k).1]
  · have hex : ∃ k₀ : Fin K, ρ k₀ ≠ prop1Candidate D ι F ρLB ρUB η k₀ := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k₀, hk₀⟩ := hex
    have hsum :
        (∑ k : Fin K, appendixALagrangianCoord ι F (D k) η (prop1Candidate D ι F ρLB ρUB η k)) <
          ∑ k : Fin K, appendixALagrangianCoord ι F (D k) η (ρ k) :=
      Finset.sum_lt_sum (fun k _ ↦ (hcoord k).1) ⟨k₀, Finset.mem_univ k₀, (hcoord k₀).2 hk₀⟩
    linarith

end AppendixALagrangianAnalysis

section RefutationAndCharacterization

/-- Case-2 refutation of `Proposition 1` (`main.tex:810-812`) and Appendix A (`main.tex:1114-1133`):
under all standing and local assumptions (`0 < ι, F, P_{c&s}, P_t, λ`, `0 < D_k`,
`0 < ρ_{LB,k} < ρ_{UB,k} < 1`), there exist `subproblem2Feasible` parameters and feasible vectors
`ρ̃` strictly beating **every** feasible `prop1Candidate · η` in both the summed objective
`\eqref{appendix1a}` and every coordinate objective `\eqref{eq52a}`. -/
theorem proposition1_refuted :
    ∃ (ι F Pcs Pt lam : ℝ) (D ρLB ρUB : Fin 2 → ℝ),
      0 < ι ∧ 0 < F ∧ 0 < Pcs ∧ 0 < Pt ∧ 0 < lam ∧
      (∀ k, 0 < D k) ∧
      (∀ k, 0 < ρLB k ∧ ρLB k < ρUB k ∧ ρUB k < 1) ∧
      (∃ ρSum : Fin 2 → ℝ, subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρSum ∧
        ∀ η : ℝ,
          subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam (prop1Candidate D ι F ρLB ρUB η) →
            subproblem2SumObj D ι (prop1Candidate D ι F ρLB ρUB η) <
              subproblem2SumObj D ι ρSum) ∧
      (∀ k₀ : Fin 2, ∃ ρk : Fin 2 → ℝ, subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρk ∧
        ∀ η : ℝ,
          subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam (prop1Candidate D ι F ρLB ρUB η) →
            subproblem2TermObj D ι (prop1Candidate D ι F ρLB ρUB η) k₀ <
              subproblem2TermObj D ι ρk k₀) := by
  let D : Fin 2 → ℝ := fun _ ↦ 1
  let ρLB : Fin 2 → ℝ := fun _ ↦ Real.exp (-2)
  let ρUB : Fin 2 → ℝ := fun _ ↦ Real.exp (-1)
  let ρ₀ : Fin 2 → ℝ := ![Real.exp (-2), Real.exp (-1)]
  let ρ₁ : Fin 2 → ℝ := ![Real.exp (-1), Real.exp (-2)]
  have h12 : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have hu1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hfeas₀ : subproblem2Feasible D 1 1 ρLB ρUB 1 4 1 ρ₀ := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k <;> simp [ρ₀, ρLB, ρUB, h12.le]
    · rw [computingPower_def, Fin.sum_univ_two]
      simp [ρ₀, Real.log_exp]
      norm_num
    · fin_cases k
      · simp [ρ₀, D, ← Real.exp_neg]
      · simp [ρ₀, D, ← Real.exp_neg]
  have hfeas₁ : subproblem2Feasible D 1 1 ρLB ρUB 1 4 1 ρ₁ := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k <;> simp [ρ₁, ρLB, ρUB, h12.le]
    · rw [computingPower_def, Fin.sum_univ_two]
      simp [ρ₁, Real.log_exp]
      norm_num
    · fin_cases k
      · simp [ρ₁, D, ← Real.exp_neg]
      · simp [ρ₁, D, ← Real.exp_neg]
  have hcandBound : ∀ η : ℝ,
      subproblem2Feasible D 1 1 ρLB ρUB 1 4 1 (prop1Candidate D 1 1 ρLB ρUB η) →
      1 / prop1Candidate D 1 1 ρLB ρUB η 0 ≤ Real.exp (3 / 2) ∧
        prop1Candidate D 1 1 ρLB ρUB η 1 = prop1Candidate D 1 1 ρLB ρUB η 0 := by
    intro η hfeas
    have heq : prop1Candidate D 1 1 ρLB ρUB η 1 = prop1Candidate D 1 1 ρLB ρUB η 0 := by
      simp [prop1Candidate_def, D, ρLB, ρUB]
    have hcpos : 0 < prop1Candidate D 1 1 ρLB ρUB η 0 :=
      lt_of_lt_of_le (Real.exp_pos _) (hfeas.1 0).1
    have hpow := hfeas.2.1
    rw [computingPower_def, Fin.sum_univ_two, heq] at hpow
    have hlog : -(3 / 2 : ℝ) ≤ Real.log (prop1Candidate D 1 1 ρLB ρUB η 0) := by linarith
    have hexp : Real.exp (-(3 / 2 : ℝ)) ≤ prop1Candidate D 1 1 ρLB ρUB η 0 := by
      calc
        Real.exp (-(3 / 2 : ℝ)) ≤ Real.exp (Real.log (prop1Candidate D 1 1 ρLB ρUB η 0)) :=
          Real.exp_le_exp.mpr hlog
        _ = prop1Candidate D 1 1 ρLB ρUB η 0 := Real.exp_log hcpos
    have hinv : 1 / prop1Candidate D 1 1 ρLB ρUB η 0 ≤ (Real.exp (-(3 / 2 : ℝ)))⁻¹ := by
      simpa only [one_div] using inv_anti₀ (Real.exp_pos _) hexp
    rw [← Real.exp_neg, neg_neg] at hinv
    exact ⟨hinv, heq⟩
  have hρ₀0 : ρ₀ 0 = Real.exp (-2) := rfl
  have hρ₀1 : ρ₀ 1 = Real.exp (-1) := rfl
  have hρ₁0 : ρ₁ 0 = Real.exp (-1) := rfl
  have hρ₁1 : ρ₁ 1 = Real.exp (-2) := rfl
  refine ⟨1, 1, 1, 4, 1, D, ρLB, ρUB, one_pos, one_pos, one_pos, by norm_num, one_pos,
    fun k ↦ one_pos, fun k ↦ ⟨Real.exp_pos _, h12, hu1⟩, ⟨ρ₀, hfeas₀, ?_⟩, ?_⟩
  · intro η hfeas
    rcases hcandBound η hfeas with ⟨hinv, heq⟩
    rw [subproblem2SumObj_def, subproblem2SumObj_def, Fin.sum_univ_two, Fin.sum_univ_two, heq]
    simp only [D, mul_one, one_div]
    rw [hρ₀0, hρ₀1, ← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg]
    have ht : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    have he1 : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he32 : Real.exp (3 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hid : Real.exp (2 : ℝ) + Real.exp (1 : ℝ) - 2 * Real.exp (3 / 2 : ℝ) =
        Real.exp (1 / 2 : ℝ) ^ 2 * (Real.exp (1 / 2 : ℝ) - 1) ^ 2 := by
      rw [he1, he32, he2]
      ring
    have hstrict : 0 < Real.exp (1 / 2 : ℝ) ^ 2 * (Real.exp (1 / 2 : ℝ) - 1) ^ 2 := by
      positivity
    simp only [one_div] at hinv
    linarith
  · intro k₀
    fin_cases k₀
    · refine ⟨ρ₀, hfeas₀, fun η hfeas ↦ ?_⟩
      rcases hcandBound η hfeas with ⟨hinv, _⟩
      rw [subproblem2TermObj_def, subproblem2TermObj_def]
      simp only [D, mul_one, one_div]
      change (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0)⁻¹ < (ρ₀ 0)⁻¹
      rw [hρ₀0, ← Real.exp_neg, neg_neg]
      have hlt : Real.exp (3 / 2 : ℝ) < Real.exp (2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
      simp only [one_div] at hinv
      linarith
    · refine ⟨ρ₁, hfeas₁, fun η hfeas ↦ ?_⟩
      rcases hcandBound η hfeas with ⟨hinv, heq⟩
      rw [subproblem2TermObj_def, subproblem2TermObj_def]
      simp only [D, mul_one, one_div]
      change (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 1)⁻¹ < (ρ₁ 1)⁻¹
      rw [heq, hρ₁1, ← Real.exp_neg, neg_neg]
      have hlt : Real.exp (3 / 2 : ℝ) < Real.exp (2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
      simp only [one_div] at hinv
      linarith

/-- Closed-form sharp solution for Sub-problem 2 in the single-device case (`K = 1`): when
`0 < ι, F, D 0, ρLB 0`, the unique optimal extraction ratio is the minimum feasible ratio
`max (ρLB 0) (Real.exp (-(Pt - Pcs) / F))` (without Lagrange bisection). -/
theorem subproblem2_fin1_optimal {D ρLB ρUB : Fin 1 → ℝ} {ι F Pcs Pt lam : ℝ}
    (hι : 0 < ι) (hF : 0 < F) (hD : 0 < D 0) (hLB : 0 < ρLB 0) :
    let ρOpt : Fin 1 → ℝ := fun _ ↦ max (ρLB 0) (Real.exp (-(Pt - Pcs) / F))
    (∀ ρ : Fin 1 → ℝ, subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρ →
      ρOpt 0 ≤ ρ 0 ∧
      subproblem2SumObj D ι ρ ≤ subproblem2SumObj D ι ρOpt) ∧
    (ρOpt 0 ≤ ρUB 0 → lam ≤ (ι / ρOpt 0) * D 0 →
      subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρOpt) := by
  intro ρOpt
  have hoptPos : 0 < ρOpt 0 := lt_of_lt_of_le hLB (le_max_left _ _)
  refine ⟨fun ρ hfeas ↦ ?_, fun hUB hlam ↦ ?_⟩
  · have hpow := hfeas.2.1
    rw [computingPower_def, Fin.sum_univ_one] at hpow
    have hlog : -(Pt - Pcs) / F ≤ Real.log (ρ 0) := by
      rw [div_le_iff₀ hF]
      linarith
    have hρpos : 0 < ρ 0 := lt_of_lt_of_le hLB (hfeas.1 0).1
    have hexp : Real.exp (-(Pt - Pcs) / F) ≤ ρ 0 := by
      calc
        Real.exp (-(Pt - Pcs) / F) ≤ Real.exp (Real.log (ρ 0)) := Real.exp_le_exp.mpr hlog
        _ = ρ 0 := Real.exp_log hρpos
    have hle : ρOpt 0 ≤ ρ 0 := max_le (hfeas.1 0).1 hexp
    refine ⟨hle, ?_⟩
    rw [subproblem2SumObj_def, subproblem2SumObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hdiv : ι / ρ 0 ≤ ι / ρOpt 0 := div_le_div_of_nonneg_left hι.le hoptPos hle
    exact mul_le_mul_of_nonneg_right hdiv hD.le
  · refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k
      exact ⟨le_max_left _ _, hUB⟩
    · rw [computingPower_def, Fin.sum_univ_one]
      have hlog : Real.log (Real.exp (-(Pt - Pcs) / F)) ≤ Real.log (ρOpt 0) :=
        Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      rw [Real.log_exp] at hlog
      have hmul : F * (-(Pt - Pcs) / F) ≤ F * Real.log (ρOpt 0) :=
        mul_le_mul_of_nonneg_left hlog hF.le
      have hsimp : F * (-(Pt - Pcs) / F) = -(Pt - Pcs) := by
        field_simp [hF.ne']
      linarith
    · fin_cases k
      exact hlam

/-- General-`K` extreme-point characterization of Sub-problem 2 maximization: if `0 < ι, F`,
`∀ k, 0 < D k`, `∀ k, 0 < ρLB k`, and `ρ*` maximizes `subproblem2SumObj` over `subproblem2Feasible`,
then `ρ*` has **at most one** coordinate strictly interior to all box and rate constraints
`(ρ_{LB,k}, ρ_{UB,k})` and `(ι / ρ_k) D_k > λ`. -/
theorem subproblem2_at_most_one_interior_of_isMax {K : ℕ} {D ρLB ρUB ρStar : Fin K → ℝ}
    {ι F Pcs Pt lam : ℝ} (hι : 0 < ι) (hD : ∀ k, 0 < D k) (hLB : ∀ k, 0 < ρLB k)
    (hFeas : subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρStar)
    (hMax : ∀ ρ, subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρ →
      subproblem2SumObj D ι ρ ≤ subproblem2SumObj D ι ρStar)
    {i j : Fin K} (hij : i ≠ j)
    (hiLB : ρLB i < ρStar i) (hiUB : ρStar i < ρUB i) (hiLam : lam < (ι / ρStar i) * D i)
    (hjLB : ρLB j < ρStar j) (hjUB : ρStar j < ρUB j) (hjLam : lam < (ι / ρStar j) * D j) :
    False := by
  have hiPos : 0 < ρStar i := lt_trans (hLB i) hiLB
  have hjPos : 0 < ρStar j := lt_trans (hLB j) hjLB
  have hu1 : 1 < ρStar i / ρLB i := (one_lt_div (hLB i)).mpr hiLB
  have hu2 : 1 < ρUB i / ρStar i := (one_lt_div hiPos).mpr hiUB
  have hu3 : 1 < ρStar j / ρLB j := (one_lt_div (hLB j)).mpr hjLB
  have hu4 : 1 < ρUB j / ρStar j := (one_lt_div hjPos).mpr hjUB
  let M₀ := min (min (ρStar i / ρLB i) (ρUB i / ρStar i))
    (min (ρStar j / ρLB j) (ρUB j / ρStar j))
  have hM₀ : 1 < M₀ := lt_min (lt_min hu1 hu2) (lt_min hu3 hu4)
  have hrateBound : ∀ {a lam' : ℝ}, 0 < a → lam' < a → ∃ u : ℝ, 1 < u ∧ lam' ≤ a / u := by
    intro a lam' ha hlt
    by_cases hlam0 : lam' ≤ 0
    · refine ⟨2, by norm_num, hlam0.trans (div_nonneg ha.le (by norm_num))⟩
    · push Not at hlam0
      refine ⟨(1 + a / lam') / 2, ?_, ?_⟩
      · have h1 : 1 < a / lam' := (one_lt_div hlam0).mpr hlt
        linarith
      · have hpos : 0 < (1 + a / lam') / 2 := by
          have h1 : 1 < a / lam' := (one_lt_div hlam0).mpr hlt
          linarith
        rw [le_div_iff₀ hpos]
        have hle : (1 + a / lam') / 2 ≤ a / lam' := by
          have h1 : 1 < a / lam' := (one_lt_div hlam0).mpr hlt
          linarith
        calc
          lam' * ((1 + a / lam') / 2) ≤ lam' * (a / lam') :=
            mul_le_mul_of_nonneg_left hle hlam0.le
          _ = a := by field_simp [hlam0.ne']
  obtain ⟨ui, hui1, hui⟩ := hrateBound (mul_pos (div_pos hι hiPos) (hD i)) hiLam
  obtain ⟨uj, huj1, huj⟩ := hrateBound (mul_pos (div_pos hι hjPos) (hD j)) hjLam
  let M := min M₀ (min ui uj)
  have hM : 1 < M := lt_min hM₀ (lt_min hui1 huj1)
  let r := (1 + M) / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hrM : r ≤ M := by dsimp only [r]; linarith
  have hrM0 : r ≤ M₀ := hrM.trans (min_le_left _ _)
  have hrui : r ≤ ui := hrM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hruj : r ≤ uj := hrM.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_iLB : ρLB i ≤ ρStar i / r := by
    have hle : r ≤ ρStar i / ρLB i := hrM0.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle' : ρLB i * r ≤ ρStar i := by
      rw [mul_comm]
      exact (le_div_iff₀ (hLB i)).mp hle
    exact (le_div_iff₀ hrpos).mpr hle'
  have hr_iUB : r * ρStar i ≤ ρUB i := by
    have hle : r ≤ ρUB i / ρStar i := hrM0.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ hiPos).mp hle
  have hr_jLB : ρLB j ≤ ρStar j / r := by
    have hle : r ≤ ρStar j / ρLB j := hrM0.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hle' : ρLB j * r ≤ ρStar j := by
      rw [mul_comm]
      exact (le_div_iff₀ (hLB j)).mp hle
    exact (le_div_iff₀ hrpos).mpr hle'
  have hr_jUB : r * ρStar j ≤ ρUB j := by
    have hle : r ≤ ρUB j / ρStar j := hrM0.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ hjPos).mp hle
  have hriLam : lam ≤ (ι / (r * ρStar i)) * D i := by
    have h1 : (ι / ρStar i * D i) / ui ≤ (ι / ρStar i * D i) / r :=
      div_le_div_of_nonneg_left (mul_pos (div_pos hι hiPos) (hD i)).le hrpos hrui
    have heq : (ι / ρStar i * D i) / r = (ι / (r * ρStar i)) * D i := by
      field_simp [hiPos.ne', hrpos.ne']
    exact hui.trans (heq ▸ h1)
  have hrjLam : lam ≤ (ι / (r * ρStar j)) * D j := by
    have h1 : (ι / ρStar j * D j) / uj ≤ (ι / ρStar j * D j) / r :=
      div_le_div_of_nonneg_left (mul_pos (div_pos hι hjPos) (hD j)).le hrpos hruj
    have heq : (ι / ρStar j * D j) / r = (ι / (r * ρStar j)) * D j := by
      field_simp [hjPos.ne', hrpos.ne']
    exact huj.trans (heq ▸ h1)
  let ρPlus : Fin K → ℝ := fun k ↦
    if k = i then r * ρStar i else if k = j then ρStar j / r else ρStar k
  let ρMinus : Fin K → ℝ := fun k ↦
    if k = i then ρStar i / r else if k = j then r * ρStar j else ρStar k
  have hcompEq : ∀ ρ : Fin K → ℝ,
      (∀ k, k ≠ i → k ≠ j → ρ k = ρStar k) →
      ρ i * ρ j = ρStar i * ρStar j →
      0 < ρ i → 0 < ρ j →
      computingPower F ρ = computingPower F ρStar := by
    intro ρ hother hprod hpi hpj
    rw [computingPower_def, computingPower_def]
    have hs1 : ∑ k : Fin K, -F * Real.log (ρ k) =
        (-F * Real.log (ρ i) + -F * Real.log (ρ j)) +
          ∑ k ∈ (Finset.univ.erase i).erase j, -F * Real.log (ρ k) := by
      have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ -F * Real.log (ρ k)) (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ -F * Real.log (ρ k)) hmemj]
      ring
    have hs2 : ∑ k : Fin K, -F * Real.log (ρStar k) =
        (-F * Real.log (ρStar i) + -F * Real.log (ρStar j)) +
          ∑ k ∈ (Finset.univ.erase i).erase j, -F * Real.log (ρStar k) := by
      have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ -F * Real.log (ρStar k))
          (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ -F * Real.log (ρStar k)) hmemj]
      ring
    have hlogSum : Real.log (ρ i) + Real.log (ρ j) = Real.log (ρStar i) + Real.log (ρStar j) := by
      rw [← Real.log_mul hpi.ne' hpj.ne', ← Real.log_mul hiPos.ne' hjPos.ne', hprod]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i).erase j, -F * Real.log (ρ k) =
          ∑ k ∈ (Finset.univ.erase i).erase j, -F * Real.log (ρStar k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hother k hki hkj]
    rw [hs1, hs2, hrest]
    linear_combination -F * hlogSum
  have hfeasPlus : subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρPlus := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · by_cases hki : k = i
      · rw [hki]
        simp only [ρPlus, ↓reduceIte]
        exact ⟨(le_mul_of_one_le_left hiPos.le hr1.le).trans' hiLB.le, hr_iUB⟩
      · by_cases hkj : k = j
        · rw [hkj]
          simp only [ρPlus, ite_eq_right hij.symm, ↓reduceIte]
          exact ⟨hr_jLB, (div_le_self hjPos.le hr1.le).trans hjUB.le⟩
        · simp only [ρPlus, hki, hkj, ↓reduceIte]; exact hFeas.1 k
    · have hcp : computingPower F ρPlus = computingPower F ρStar :=
        hcompEq ρPlus (fun k hki hkj ↦ by simp [ρPlus, hki, hkj])
          (by simp only [ρPlus, ↓reduceIte, ite_eq_right hij.symm]; field_simp [hrpos.ne'])
          (by simp only [ρPlus, ↓reduceIte]; exact mul_pos hrpos hiPos)
          (by simp only [ρPlus, ite_eq_right hij.symm, ↓reduceIte]; exact div_pos hjPos hrpos)
      rw [hcp]
      exact hFeas.2.1
    · by_cases hki : k = i
      · rw [hki]; simp only [ρPlus, ↓reduceIte]; exact hriLam
      · by_cases hkj : k = j
        · rw [hkj]
          simp only [ρPlus, ite_eq_right hij.symm, ↓reduceIte]
          have hinc : (ι / ρStar j) * D j ≤ (ι / (ρStar j / r)) * D j := by
            have h1 : ι / ρStar j ≤ ι / (ρStar j / r) :=
              div_le_div_of_nonneg_left hι.le (div_pos hjPos hrpos) (div_le_self hjPos.le hr1.le)
            exact mul_le_mul_of_nonneg_right h1 (hD j).le
          exact (hFeas.2.2 j).trans hinc
        · simp only [ρPlus, hki, hkj, ↓reduceIte]; exact hFeas.2.2 k
  have hfeasMinus : subproblem2Feasible D ι F ρLB ρUB Pcs Pt lam ρMinus := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · by_cases hki : k = i
      · rw [hki]
        simp only [ρMinus, ↓reduceIte]
        exact ⟨hr_iLB, (div_le_self hiPos.le hr1.le).trans hiUB.le⟩
      · by_cases hkj : k = j
        · rw [hkj]
          simp only [ρMinus, ite_eq_right hij.symm, ↓reduceIte]
          exact ⟨(le_mul_of_one_le_left hjPos.le hr1.le).trans' hjLB.le, hr_jUB⟩
        · simp only [ρMinus, hki, hkj, ↓reduceIte]; exact hFeas.1 k
    · have hcp : computingPower F ρMinus = computingPower F ρStar :=
        hcompEq ρMinus (fun k hki hkj ↦ by simp [ρMinus, hki, hkj])
          (by simp only [ρMinus, ↓reduceIte, ite_eq_right hij.symm]; field_simp [hrpos.ne'])
          (by simp only [ρMinus, ↓reduceIte]; exact div_pos hiPos hrpos)
          (by simp only [ρMinus, ite_eq_right hij.symm, ↓reduceIte]; exact mul_pos hrpos hjPos)
      rw [hcp]
      exact hFeas.2.1
    · by_cases hki : k = i
      · rw [hki]
        simp only [ρMinus, ↓reduceIte]
        have hinc : (ι / ρStar i) * D i ≤ (ι / (ρStar i / r)) * D i := by
          have h1 : ι / ρStar i ≤ ι / (ρStar i / r) :=
            div_le_div_of_nonneg_left hι.le (div_pos hiPos hrpos) (div_le_self hiPos.le hr1.le)
          exact mul_le_mul_of_nonneg_right h1 (hD i).le
        exact (hFeas.2.2 i).trans hinc
      · by_cases hkj : k = j
        · rw [hkj]; simp only [ρMinus, ite_eq_right hij.symm, ↓reduceIte]; exact hrjLam
        · simp only [ρMinus, hki, hkj, ↓reduceIte]; exact hFeas.2.2 k
  have hObj : subproblem2SumObj D ι ρPlus + subproblem2SumObj D ι ρMinus -
      2 * subproblem2SumObj D ι ρStar =
      ((ι / ρStar i) * D i + (ι / ρStar j) * D j) * ((r - 1) ^ 2 / r) := by
    have hsplitObj : ∀ ρ : Fin K → ℝ,
        subproblem2SumObj D ι ρ =
          ((ι / ρ i) * D i + (ι / ρ j) * D j) +
            ∑ k ∈ (Finset.univ.erase i).erase j, (ι / ρ k) * D k := by
      intro ρ
      have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [subproblem2SumObj_def,
        ← Finset.add_sum_erase Finset.univ (fun k ↦ (ι / ρ k) * D k) (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (ι / ρ k) * D k) hmemj]
      ring
    have hrest1 :
        ∑ k ∈ (Finset.univ.erase i).erase j, (ι / ρPlus k) * D k =
          ∑ k ∈ (Finset.univ.erase i).erase j, (ι / ρStar k) * D k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [ρPlus, hki, hkj]
    have hrest2 :
        ∑ k ∈ (Finset.univ.erase i).erase j, (ι / ρMinus k) * D k =
          ∑ k ∈ (Finset.univ.erase i).erase j, (ι / ρStar k) * D k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [ρMinus, hki, hkj]
    rw [hsplitObj ρPlus, hsplitObj ρMinus, hsplitObj ρStar, hrest1, hrest2]
    simp only [ρPlus, ρMinus, ↓reduceIte, ite_eq_right hij.symm]
    field_simp [hiPos.ne', hjPos.ne', hrpos.ne']
    ring
  have hposDiff : 0 < ((ι / ρStar i) * D i + (ι / ρStar j) * D j) * ((r - 1) ^ 2 / r) := by
    have hsumPos : 0 < (ι / ρStar i) * D i + (ι / ρStar j) * D j :=
      add_pos (mul_pos (div_pos hι hiPos) (hD i)) (mul_pos (div_pos hι hjPos) (hD j))
    have hquadPos : 0 < (r - 1) ^ 2 / r := div_pos (sq_pos_of_pos (sub_pos.mpr hr1)) hrpos
    exact mul_pos hsumPos hquadPos
  have hm1 := hMax ρPlus hfeasPlus
  have hm2 := hMax ρMinus hfeasMinus
  linarith

end RefutationAndCharacterization

section JointSystemWitness

/-- Joint non-vacuity witness on a non-degenerate `N = 4, K = 2, L = 2` system inhabiting
`IsUncorrelatedUnitSignal`, IMM filter covariance/probability preservation, `eq40Feasible` and
`eq41Feasible` with nonnegative secrecy gaps (`eq40 = eq41`), positive-definite `fimBetaBeta`,
positive `crbDenom` and `crbLMI`, repaired `subproblem1Feasible`, and `subproblem2Feasible`
alongside the refutation of `Proposition 1`. -/
theorem exists_joint_system_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c z : Ω → Fin 2 → ℂ)
      (hDev hPat : Fin 2 → (Fin 4 → ℂ)) (w r : Fin 2 → (Fin 4 → ℂ))
      (W R : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (ρLB ρUB ρTilde : Fin 2 → ℝ) (p : Subproblem1Point 4 2 2)
      (πMat : Matrix (Fin 2) (Fin 2) ℝ) (pPrev : Fin 2 → ℝ) (qHat : Fin 2 → (Fin 4 → ℝ))
      (MHat : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (G₁ : Matrix (Fin 4) (Fin 4) ℝ) (G₂ : Matrix (Fin 3) (Fin 4) ℝ)
      (rBar : Fin 2 → (Fin 3 → ℝ)),
      @IsUncorrelatedUnitSignal Ω mΩ μ 2 2 c z ∧
      (∀ k, W k = rankOneMatrix (w k)) ∧
      (∀ l, R l = rankOneMatrix (r l)) ∧
      (∀ k, (W k).rank = 1) ∧
      eq40Feasible ρLB 1 7 W R ρTilde ∧
      (∀ k l, 0 ≤ semanticRate 1 (ρTilde k) (sinrDevMat (hDev k) W R 1 k) -
        eavesdropperSemanticRate 1 (ρTilde k) (sinrPatMat (hPat l) W R 1 k)) ∧
      (∀ l : Fin 2, (fimBetaBeta 1 1 (steeringMat 4 (1 / 2) 0)
        (totalCovarianceMat W R)).PosDef ∧
        0 < p.2.2.1 l ∧
        crbLMI (fimThetaTheta 1 1 1 (steeringMatDeriv 4 (1 / 2) 0) (totalCovarianceMat W R))
          (fimThetaBeta 1 1 1 (steeringMat 4 (1 / 2) 0) (totalCovarianceMat W R)
            (steeringMatDeriv 4 (1 / 2) 0))
          (fimBetaBeta 1 1 (steeringMat 4 (1 / 2) 0) (totalCovarianceMat W R)) (p.2.2.1 l)) ∧
      subproblem1Feasible 1 1 1 1 1 1 7 hDev (fun _ ↦ 0) hPat (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ steeringMat 4 (1 / 2) 0) (fun _ ↦ steeringMatDeriv 4 (1 / 2) 0)
        ρTilde (fun _ ↦ 0) (fun _ _ ↦ Real.log 2) p ∧
      subproblem2Feasible (fun _ ↦ 1) 1 1 ρLB ρUB 4 7 (1 / 2) ρTilde ∧
      (∀ η : ℝ, subproblem2Feasible (fun _ ↦ 1) 1 1 ρLB ρUB 4 7 (1 / 2)
        (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η) →
        subproblem2SumObj (fun _ ↦ 1) 1 (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η) <
          subproblem2SumObj (fun _ ↦ 1) 1 ρTilde) ∧
      (∑ i : Fin 2, immModelProbUpdate
        (fun m ↦ immLikelihood (rBar m)
          (ekfInnovCov G₂ (measNoiseCov 1 1 1 1)
            (ekfPredCov G₁ (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m)
              (stateProcessCov 1 1 1 1))))
        πMat pPrev i = 1) ∧
      (immCombinedCov pPrev qHat
        (fun m ↦ ekfUpdateCov G₂ (measNoiseCov 1 1 1 1)
          (ekfPredCov G₁ (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m)
            (stateProcessCov 1 1 1 1)))).PosSemidef := by
  obtain ⟨Ω, mΩ, μ, hprob, c, z, hsig⟩ := exists_isUncorrelatedUnitSignal 2 2
  let w : Fin 2 → (Fin 4 → ℂ) := ![Pi.single 0 1, Pi.single 1 1]
  let r : Fin 2 → (Fin 4 → ℂ) := ![Pi.single 2 1, Pi.single 3 1]
  let hDev : Fin 2 → (Fin 4 → ℂ) := w
  let hPat : Fin 2 → (Fin 4 → ℂ) := r
  let W : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun k ↦ rankOneMatrix (w k)
  let R : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun l ↦ rankOneMatrix (r l)
  let ρLB : Fin 2 → ℝ := fun _ ↦ Real.exp (-2)
  let ρUB : Fin 2 → ℝ := fun _ ↦ Real.exp (-1)
  let ρTilde : Fin 2 → ℝ := ![Real.exp (-2), Real.exp (-1)]
  let B0 := steeringMat 4 (1 / 2) 0
  let BDot0 := steeringMatDeriv 4 (1 / 2) 0
  have hRx : totalCovarianceMat W R = 1 := by
    rw [show totalCovarianceMat W R = transmitCovariance w r from totalCovarianceMat_rankOne_eq w r]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transmitCovariance_apply, w, r]
  have hWpsd : ∀ k, (W k).PosSemidef := fun k ↦ posSemidef_rankOneMatrix (w k)
  have hRpsd : ∀ l, (R l).PosSemidef := fun l ↦ posSemidef_rankOneMatrix (r l)
  have hWrank : ∀ k, (W k).rank = 1 := by
    intro k
    refine rank_rankOneMatrix_eq_one ?_
    intro hz
    fin_cases k
    · simpa [w] using congrFun hz 0
    · simpa [w] using congrFun hz 1
  have htrW : ∑ k : Fin 2, ((W k).trace).re = 2 := by
    rw [Fin.sum_univ_two]
    simp [W, w, Matrix.trace, rankOneMatrix_apply, Pi.single_apply]
    norm_num
  have htrR : ∑ l : Fin 2, ((R l).trace).re = 2 := by
    rw [Fin.sum_univ_two]
    simp [R, r, Matrix.trace, rankOneMatrix_apply, Pi.single_apply]
    norm_num
  have hcomp : computingPower 1 ρTilde = 3 := by
    rw [computingPower_def, Fin.sum_univ_two]
    simp [ρTilde, Real.log_exp]
    norm_num
  have hBtr : (Matrix.trace (B0 * 1 * B0ᴴ)).re = 16 := by
    have hB0 : B0 = Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℂ)) := by
      ext i j
      simp [B0, steeringMat_def, rankOneMatrix_apply, steeringVec_apply]
    rw [hB0, Matrix.mul_one]
    simp [Matrix.trace, Matrix.mul_apply]
    norm_num
  have hBBdot : Matrix.trace (B0 * 1 * BDot0ᴴ) = 0 := by
    have hB0 : ∀ i j : Fin 4, B0 i j = 1 := by
      intro i j; simp [B0, steeringMat_def, rankOneMatrix_apply, steeringVec_apply]
    have hBD : ∀ i j : Fin 4, BDot0 i j =
        Complex.I * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * Real.pi := by
      intro i j
      simp only [BDot0, steeringMatDeriv_def, Matrix.add_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, steeringVecDeriv_def, steeringVec_apply, Real.sin_zero, Real.cos_zero]
      simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, star_one]
      push_cast
      ring
    rw [Matrix.mul_one, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hB0, one_mul,
      hBD, Complex.star_def, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal,
      Fin.sum_univ_four]
    push_cast
    ring
  have hJθβ0 : fimThetaBeta 1 1 1 B0 1 BDot0 = 0 := by
    rw [fimThetaBeta_def, hBBdot]
    ext i j
    fin_cases j <;> simp
  have hJββPos : (fimBetaBeta 1 1 B0 1).PosDef :=
    posDef_fimBetaBeta one_pos one_pos (by linarith [hBtr])
  have hBDotPos : 0 < (Matrix.trace (BDot0 * 1 * BDot0ᴴ)).re := by
    have hpsd : (BDot0 * 1 * BDot0ᴴ).PosSemidef :=
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
    have hdiag0 : ∀ i : Fin 4, 0 ≤ ((BDot0 * 1 * BDot0ᴴ : Matrix (Fin 4) (Fin 4) ℂ) i i).re := by
      intro i
      simpa using hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    have h01 : 0 < ((BDot0 * 1 * BDot0ᴴ : Matrix (Fin 4) (Fin 4) ℂ) 0 0).re := by
      have hBD : ∀ i j : Fin 4, BDot0 i j =
          Complex.I * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * Real.pi := by
        intro i j
        simp only [BDot0, steeringMatDeriv_def, Matrix.add_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, steeringVecDeriv_def, steeringVec_apply, Real.sin_zero, Real.cos_zero]
        simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, star_one]
        push_cast
        ring
      rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.conjTranspose_apply, hBD, Complex.star_def, map_mul, map_sub,
        Complex.conj_I, Complex.conj_ofReal]
      suffices 0 < Real.pi * Real.pi + 2 * Real.pi * (2 * Real.pi) + 3 * Real.pi * (3 * Real.pi) by
        simpa [Complex.add_re, Complex.mul_re]
      positivity
    rw [Matrix.trace, Complex.re_sum, Fin.sum_univ_four]
    simp only [Matrix.diag_apply]
    linarith [hdiag0 1, hdiag0 2, hdiag0 3]
  have hJθθPos : 0 < fimThetaTheta 1 1 1 BDot0 1 := by
    rw [fimThetaTheta_def]
    simp only [norm_one, one_pow, mul_one, div_one]
    rw [Matrix.mul_one] at hBDotPos
    linarith
  let uVal := crbDenom (fimThetaTheta 1 1 1 BDot0 1) (fimThetaBeta 1 1 1 B0 1 BDot0)
    (fimBetaBeta 1 1 B0 1)
  have huEq : uVal = fimThetaTheta 1 1 1 BDot0 1 := by
    dsimp only [uVal]
    rw [crbDenom_def, hJθβ0]
    simp
  have huPos : 0 < uVal := huEq ▸ hJθθPos
  let p : Subproblem1Point 4 2 2 :=
    (W, R, fun _ ↦ uVal, 1 / 2, fun _ ↦ Real.log 2, fun _ ↦ 0,
      fun _ _ ↦ Real.log 2, fun _ _ ↦ Real.log 2)
  have hsinrDev : ∀ k : Fin 2, sinrDevMat (hDev k) W R 1 k = 1 := by
    intro k
    fin_cases k <;>
    · rw [sinrDevMat_def, quadFormRe_def, quadFormRe_def, quadFormRe_def]
      simp [hDev, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hsinrPat : ∀ l k : Fin 2, sinrPatMat (hPat l) W R 1 k = 0 := by
    intro l k
    fin_cases l <;> fin_cases k <;>
    · rw [sinrPatMat_def, quadFormRe_def, quadFormRe_def, quadFormRe_def]
      simp [hPat, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hterm1 : ∀ k : Fin 2, term1 (hDev k) 0 1 W R = 2 := by
    intro k
    fin_cases k <;>
    · rw [term1_def, quadFormRe_def, quadFormRe_def]
      simp [hDev, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
      norm_num
  have hterm2 : ∀ k : Fin 2, term2 (hDev k) 0 1 W R k = 1 := by
    intro k
    fin_cases k <;>
    · rw [term2_def, quadFormRe_def, quadFormRe_def]
      simp [hDev, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hterm3 : ∀ l : Fin 2, term3 (hPat l) 0 1 W R = 2 := by
    intro l
    fin_cases l <;>
    · rw [term3_def, quadFormRe_def, quadFormRe_def]
      simp [hPat, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
      norm_num
  have hterm4 : ∀ l k : Fin 2, term4 (hPat l) 0 1 W R k = 2 := by
    intro l k
    fin_cases l <;> fin_cases k <;>
    · rw [term4_def, quadFormRe_def, quadFormRe_def]
      simp [hPat, W, R, w, r, dotProduct, Matrix.mulVec, Pi.single_apply]
      norm_num
  have hsub2 : subproblem2Feasible (fun _ ↦ 1) 1 1 ρLB ρUB 4 7 (1 / 2) ρTilde := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k <;>
        simp [ρTilde, ρLB, ρUB, (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)).le]
    · linarith [hcomp]
    · fin_cases k
      · suffices (1 / 2 : ℝ) ≤ Real.exp 2 by simpa [ρTilde, ← Real.exp_neg]
        exact (Real.one_le_exp (by norm_num)).trans' (by norm_num)
      · suffices (1 / 2 : ℝ) ≤ Real.exp 1 by simpa [ρTilde, ← Real.exp_neg]
        exact (Real.one_le_exp (by norm_num)).trans' (by norm_num)
  let πMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let pPrev : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let qHat : Fin 2 → (Fin 4 → ℝ) := fun _ ↦ 0
  let MHat : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
  let G₁ : Matrix (Fin 4) (Fin 4) ℝ := 1
  let G₂ : Matrix (Fin 3) (Fin 4) ℝ := 0
  let rBar : Fin 2 → (Fin 3 → ℝ) := fun _ ↦ 0
  refine ⟨Ω, mΩ, μ, hprob, c, z, hDev, hPat, w, r, W, R, ρLB, ρUB, ρTilde, p, πMat, pPrev,
    qHat, MHat, G₁, G₂, rBar, hsig, (fun _ ↦ rfl), (fun _ ↦ rfl), hWrank, ?_, ?_, ?_, ?_,
    hsub2, ?_, ?_, ?_⟩
  · rw [eq40Feasible_iff]
    refine ⟨fun k ↦ ?_, ?_, hWpsd, hRpsd, hWrank⟩
    · fin_cases k <;> simp [ρTilde, ρLB]
    · linarith [hcomp, htrW, htrR]
  · intro k l
    rw [hsinrDev k, hsinrPat l, eavesdropperSemanticRate_def, semanticRate_def, semanticRate_def]
    simp only [add_zero, Real.logb_one, mul_zero, sub_zero]
    have hρpos : 0 < ρTilde k := by fin_cases k <;> exact Real.exp_pos _
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h12, Real.logb_self_eq_one (by norm_num)]
    positivity
  · intro l
    rw [hRx]
    refine ⟨hJββPos, huPos, ?_⟩
    exact (crbLMI_and_eq_of_crbDenom_pos (fimThetaBeta 1 1 1 B0 1 BDot0) hJββPos).1
  · rw [subproblem1Feasible_iff, subproblem1FeasibleLiteral_iff]
    refine ⟨⟨hWpsd, hRpsd, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l
      rw [hRx]
      exact ⟨huPos, (crbLMI_and_eq_of_crbDenom_pos (fimThetaBeta 1 1 1 B0 1 BDot0) hJββPos).1⟩
    · intro k l
      dsimp only [p]
      simp only [sub_zero, add_sub_cancel_right, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      have hge1 : 1 ≤ 1 / ρTilde k := by
        fin_cases k <;> simp [ρTilde, one_div, ← Real.exp_neg]
      linarith
    · intro k
      dsimp only [p]
      rw [hterm1 k, Real.exp_log (by norm_num)]
    · intro l k
      dsimp only [p]
      rw [hterm4 l k, Real.exp_log (by norm_num)]
    · intro k
      dsimp only [p]
      rw [hterm2 k, Real.exp_zero]
      norm_num
    · intro l k
      dsimp only [p]
      rw [hterm3 l, Real.exp_log (by norm_num)]
      ring_nf
      exact le_rfl
    · dsimp only [p]
      linarith [hcomp, htrW, htrR]
  · intro η hfeas
    have heq : prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 1 =
        prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0 := by
      simp [prop1Candidate_def, ρLB, ρUB]
    have hcpos : 0 < prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0 :=
      lt_of_lt_of_le (Real.exp_pos _) (hfeas.1 0).1
    have hpow := hfeas.2.1
    rw [computingPower_def, Fin.sum_univ_two, heq] at hpow
    have hlog : -(3 / 2 : ℝ) ≤ Real.log (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0) := by linarith
    have hexp : Real.exp (-(3 / 2 : ℝ)) ≤ prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0 := by
      calc
        Real.exp (-(3 / 2 : ℝ)) ≤
            Real.exp (Real.log (prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0)) :=
          Real.exp_le_exp.mpr hlog
        _ = prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0 := Real.exp_log hcpos
    have hinv : 1 / prop1Candidate (fun _ ↦ 1) 1 1 ρLB ρUB η 0 ≤ Real.exp (3 / 2) := by
      have h := inv_anti₀ (Real.exp_pos _) hexp
      simpa [one_div, ← Real.exp_neg] using h
    rw [subproblem2SumObj_def, subproblem2SumObj_def, Fin.sum_univ_two, Fin.sum_univ_two, heq]
    simp only [mul_one, ρTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_div]
    rw [← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg]
    have he1 : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have he32 : Real.exp (3 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have ht : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hstrict : 0 < Real.exp (1 / 2 : ℝ) ^ 2 * (Real.exp (1 / 2 : ℝ) - 1) ^ 2 := by positivity
    have hid : Real.exp (2 : ℝ) + Real.exp (1 : ℝ) - 2 * Real.exp (3 / 2 : ℝ) =
        Real.exp (1 / 2 : ℝ) ^ 2 * (Real.exp (1 / 2 : ℝ) - 1) ^ 2 := by
      rw [he1, he32, he2]; ring
    simp only [one_div] at hinv
    linarith
  · have hQ1 : (stateProcessCov 1 1 1 1).PosSemidef :=
      posSemidef_stateProcessCov zero_le_one zero_le_one zero_le_one zero_le_one
    have hQ2 : (measNoiseCov 1 1 1 1).PosDef := posDef_measNoiseCov 1 one_pos one_pos one_pos
    have hπ : ∀ j i : Fin 2, 0 ≤ πMat j i := fun _ _ ↦ by norm_num [πMat]
    have hp : ∀ j : Fin 2, 0 ≤ pPrev j := fun _ ↦ by norm_num [pPrev]
    have hw : ∀ i j : Fin 2, 0 ≤ immMixingWeight πMat pPrev i j :=
      immMixingWeight_nonneg hπ hp
    have hMix : ∀ m : Fin 2, (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m).PosSemidef :=
      fun m ↦ posSemidef_immMixedCov (hw m) fun _ ↦ Matrix.PosSemidef.one
    have hPred : ∀ m : Fin 2,
        (ekfPredCov G₁ (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m)
          (stateProcessCov 1 1 1 1)).PosSemidef :=
      fun m ↦ posSemidef_ekfPredCov G₁ (hMix m) hQ1
    let innovCov : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun m ↦
      ekfInnovCov G₂ (measNoiseCov 1 1 1 1)
        (ekfPredCov G₁ (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m)
          (stateProcessCov 1 1 1 1))
    have hInnov : ∀ m : Fin 2, (innovCov m).PosDef :=
      fun m ↦ posDef_ekfInnovCov G₂ (hPred m) hQ2
    have hLikPos : ∀ m : Fin 2, 0 < immLikelihood (rBar m) (innovCov m) :=
      fun m ↦ immLikelihood_pos (rBar m) (hInnov m)
    have hdenPos : 0 < ∑ m : Fin 2,
        immLikelihood (rBar m) (innovCov m) * immNormConst πMat pPrev m := by
      refine Finset.sum_pos (fun m _ ↦ mul_pos (hLikPos m) ?_) Finset.univ_nonempty
      simp [immNormConst_def, πMat, pPrev]
    exact sum_immModelProbUpdate_eq_one hdenPos.ne'
  · have hQ1 : (stateProcessCov 1 1 1 1).PosSemidef :=
      posSemidef_stateProcessCov zero_le_one zero_le_one zero_le_one zero_le_one
    have hQ2 : (measNoiseCov 1 1 1 1).PosDef := posDef_measNoiseCov 1 one_pos one_pos one_pos
    have hπ : ∀ j i : Fin 2, 0 ≤ πMat j i := fun _ _ ↦ by norm_num [πMat]
    have hp : ∀ j : Fin 2, 0 ≤ pPrev j := fun _ ↦ by norm_num [pPrev]
    have hw : ∀ i j : Fin 2, 0 ≤ immMixingWeight πMat pPrev i j :=
      immMixingWeight_nonneg hπ hp
    have hUpd : ∀ m : Fin 2,
        (ekfUpdateCov G₂ (measNoiseCov 1 1 1 1)
          (ekfPredCov G₁ (immMixedCov (immMixingWeight πMat pPrev) qHat MHat m)
            (stateProcessCov 1 1 1 1))).PosSemidef := fun m ↦
      posSemidef_ekfUpdateCov G₂
        (posSemidef_ekfPredCov G₁ (posSemidef_immMixedCov (hw m) fun _ ↦ Matrix.PosSemidef.one)
          hQ1)
        hQ2
    exact posSemidef_immCombinedCov hp hUpd

end JointSystemWitness

end Papers.arxiv_2510_11514
